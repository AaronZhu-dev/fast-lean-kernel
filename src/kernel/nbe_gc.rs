//! Invocation-local tracing and stable-handle reuse for transient NbE nodes.
//!
//! Collection runs only between evaluator states, never while Rust locals hold
//! unregistered handles. Nodes predating the invocation are protected without
//! rescanning them. A write journal traces mutated prefix thunks, the only way
//! an old node can acquire references to nodes allocated by this invocation.
//! Universe slices and expression IDs are not reclaimed. Cold BigUint slots
//! follow the same invocation boundary and are traced through values/frames.

use super::*;
use crate::arena::scratch::TypedBumpMark;

pub(crate) enum Root {
    Val(ValId),
    Env(EnvId),
    Spine(SpineId),
}

#[cfg(test)]
#[derive(Debug)]
pub(super) struct CollectionSample {
    pub prefix_protected: usize,
    pub prefix_scanned: usize,
    pub suffix_slots: usize,
    pub live_slots: usize,
    pub used_limb_bytes_before: u64,
}

#[cfg(test)]
thread_local! {
    static SAMPLES: std::cell::RefCell<Vec<CollectionSample>> = const { std::cell::RefCell::new(Vec::new()) };
    static NODE_ONLY_REFERENCE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
pub(super) fn node_only_reference(enabled: bool) {
    NODE_ONLY_REFERENCE.with(|v| v.set(enabled));
}

const MIN_BIG_BUDGET: u64 = 8 * 1024 * 1024;

#[cfg(test)]
pub(super) fn take_samples() -> Vec<CollectionSample> {
    SAMPLES.with(|s| std::mem::take(&mut *s.borrow_mut()))
}

#[inline(always)]
fn bitset_reset(bits: &mut Vec<u64>, n: usize) {
    let words = n.div_ceil(64);
    bits.clear();
    bits.resize(words, 0);
}

#[inline(always)]
fn bitset_test(bits: &[u64], idx: usize) -> bool {
    (bits[idx >> 6] & (1u64 << (idx & 63))) != 0
}

#[inline(always)]
fn bitset_test_and_set(bits: &mut [u64], idx: usize) -> bool {
    let w = idx >> 6;
    let mask = 1u64 << (idx & 63);
    let was = (bits[w] & mask) != 0;
    bits[w] |= mask;
    was
}

#[inline(always)]
fn bitset_set(bits: &mut [u64], idx: usize) {
    bits[idx >> 6] |= 1u64 << (idx & 63);
}

#[inline(always)]
fn for_each_dead_word(bits: &[u64], n: usize, mut f: impl FnMut(usize, u64)) {
    for (w, &word) in bits.iter().enumerate() {
        let base = w << 6;
        let rem = n - base;
        let valid_mask = if rem >= 64 {
            u64::MAX
        } else {
            (1u64 << rem) - 1
        };
        let dead = (!word) & valid_mask;
        if dead != 0 {
            f(base, dead);
        }
    }
}

#[inline(always)]
fn for_each_set_bit(mut dead: u64, mut f: impl FnMut(usize)) {
    while dead != 0 {
        f(dead.trailing_zeros() as usize);
        dead &= dead - 1;
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn drain_mark_queue(
    tc: &TcState<'_>,
    floor: TypedBumpMark,
    big_floor: usize,
    vals: &mut [u64],
    envs: &mut [u64],
    spines: &mut [u64],
    bigs: &mut [u64],
    pending: &mut Vec<Root>,
) {
    // The LIFO traversal immediately consumes the last edge it pushes.
    // Follow that edge in a register and queue only the other branch.
    // Environments often share a tail. Leave an unmarked tail on the
    // worklist and consume the directly captured value first.
    while let Some(mut root) = pending.pop() {
        loop {
            root = match root {
                Root::Val(id) => {
                    let i = id.0 as usize;
                    if i < floor.vals || bitset_test_and_set(vals, i - floor.vals) {
                        break;
                    }
                    let Some(edge) = trace_value(tc.nbe.get_val(id), bigs, big_floor) else {
                        break;
                    };
                    edge
                }
                Root::Env(id) => {
                    let i = id.0 as usize;
                    if id == EMPTY_ENV || i < floor.envs || bitset_test_and_set(envs, i - floor.envs) {
                        break;
                    }
                    let frame = tc.nbe.get_env(id);
                    let p = frame.prev.0 as usize;
                    if (frame.val.0 as usize) < floor.vals {
                        Root::Env(frame.prev)
                    } else if frame.prev == EMPTY_ENV || p < floor.envs
                        || bitset_test(envs, p - floor.envs)
                    {
                        Root::Val(frame.val)
                    } else if pending.len() < 4096 {
                        pending.push(Root::Env(frame.prev));
                        Root::Val(frame.val)
                    } else {
                        // A chain of captures can defer the same tail many
                        // times. Drain predecessors first under pressure.
                        pending.push(Root::Val(frame.val));
                        Root::Env(frame.prev)
                    }
                }
                Root::Spine(id) => {
                    let i = id.0 as usize;
                    if id == EMPTY_SPINE || i < floor.spines || bitset_test_and_set(spines, i - floor.spines) {
                        break;
                    }
                    let frame = tc.nbe.get_spine(id);
                    pending.push(Root::Val(frame.arg));
                    Root::Spine(frame.prev)
                }
            };
        }
    }
}

enum NestedReuse {
    Enclosing,
    Borrowed,
    Suspended(crate::arena::scratch::ReuseSlots),
}

pub(crate) struct Collector {
    reuse: NestedReuse,
    floor: TypedBumpMark,
    big_floor: usize,
    last: u64,
    budget: u64,
    mutation_start: usize,
    last_big_bytes: u64,
    big_budget: u64,
    vals_bits: Vec<u64>,
    envs_bits: Vec<u64>,
    spines_bits: Vec<u64>,
    bigs_bits: Vec<u64>,
    pending: Vec<Root>,
}

// Pack only Add, RestoreDelta, Add triples with identical operands,
// direction and mode. Any observable update or pending argument splits
// the run. The compact frame remains a root for the shared operand.
fn pack_additions(frames: &mut [WhnfFrame]) -> usize {
    fn extend(outer: WhnfFrame, restore: WhnfFrame, inner: WhnfFrame) -> Option<WhnfFrame> {
        let WhnfFrame::NatBinOp2 {
            op: NativeNatBinOp::Add, name, first_val, arg1_first: true,
            const_ls: EMPTY_LEVEL_SLICE, trailing: FrameArgs(0), prev_delta,
        } = inner else { return None };
        if prev_delta == DeltaMode::Off
            || !matches!(restore, WhnfFrame::RestoreDelta(m) if m == prev_delta)
        {
            return None;
        }
        let count = if let WhnfFrame::AddRun {
            name: n, first_val: v, prev_delta: m, count,
        } = outer {
            if (n, v, m) != (name, first_val, prev_delta) {
                return None;
            }
            count.checked_add(1)?
        } else if matches!(outer, WhnfFrame::NatBinOp2 {
            op: NativeNatBinOp::Add, name: n, first_val: v, arg1_first: true,
            const_ls: EMPTY_LEVEL_SLICE, trailing: FrameArgs(0), prev_delta: m,
        } if (n, v, m) == (name, first_val, prev_delta)) {
            2
        } else {
            return None;
        };
        Some(WhnfFrame::AddRun { name, first_val, prev_delta, count })
    }

    let mut written = 0;
    for i in 0..frames.len() {
        let frame = frames[i];
        if let [.., outer, restore] = frames[..written] {
            if let Some(run) = extend(outer, restore, frame) {
                written -= 1;
                frames[written - 1] = run;
                continue;
            }
        }
        if written != i {
            frames[written] = frame;
        }
        written += 1;
    }
    written
}

impl Collector {
    pub(crate) fn new(tc: &TcState<'_>) -> Self {
        Self {
            reuse: NestedReuse::Enclosing,
            floor: tc.nbe.mark(),
            big_floor: tc.scratch.big_nats.len(),
            last: tc.nbe.allocations(),
            budget: 65_536,
            mutation_start: tc.nbe.mutation_mark(),
            last_big_bytes: tc.scratch.big_nat_allocated_bytes,
            big_budget: MIN_BIG_BUDGET,
            vals_bits: Vec::new(),
            envs_bits: Vec::new(),
            spines_bits: Vec::new(),
            bigs_bits: Vec::new(),
            pending: Vec::new(),
        }
    }

    /// A non-rolling-back type/prop helper can consume slots already known to
    /// be dead in its caller. While borrowing these slots, no local collection
    /// may recycle handles. A long-running helper switches to a private suffix
    /// at its first collection boundary, protecting the entire prefix then in
    /// use, including newly populated holes and their dependencies.
    pub(super) fn nested(tc: &mut TcState<'_>) -> Self {
        let free = tc.nbe.reuse_slots();
        let reuse = if free.vals.is_empty() && free.envs.is_empty() && free.spines.is_empty() {
            NestedReuse::Suspended(tc.nbe.begin_reuse_scope())
        } else {
            NestedReuse::Borrowed
        };
        let mut result = Self::new(tc);
        result.reuse = reuse;
        result
    }

    pub(super) fn finish_nested(self, tc: &mut TcState<'_>) {
        if let NestedReuse::Suspended(previous) = self.reuse {
            tc.nbe.end_reuse_scope(previous);
        }
    }

    #[inline]
    pub(super) fn due(&self, tc: &TcState<'_>) -> bool {
        let nodes_due = tc.nbe.allocations().wrapping_sub(self.last) >= self.budget;
        let bytes_due = tc.scratch.big_nat_allocated_bytes.wrapping_sub(self.last_big_bytes) >= self.big_budget;
        #[cfg(test)]
        let bytes_due = bytes_due && !NODE_ONLY_REFERENCE.with(|v| v.get());
        nodes_due || bytes_due
    }

    #[cfg(test)]
    #[cold]
    #[inline(never)]
    pub(super) fn collect(
        &mut self,
        tc: &mut TcState<'_>,
        state: &EvalState,
        frames: &mut [WhnfFrame],
        fvars: &GenMap<DeltaKey, ValId>,
        closed: &GenMap<DeltaKey, ValId>,
    ) {
        let kept = self.collect_with_roots(tc, state, frames, fvars, closed, None, None, &[], None, None);
        assert_eq!(kept, frames.len());
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    #[must_use = "truncate the evaluation stack to the returned number of live frames"]
    pub(super) fn collect_with_roots(
        &mut self,
        tc: &mut TcState<'_>,
        state: &EvalState,
        frames: &mut [WhnfFrame],
        fvars: &GenMap<DeltaKey, ValId>,
        closed: &GenMap<DeltaKey, ValId>,
        thunk_delta: Option<&mut GenMap<DeltaKey, ValId>>,
        mut val_app_memo: Option<&mut AppMemo>,
        memo_app_keys: &[Prehashed<ValAppMemoKey>],
        lam_nat_memo: Option<&mut GenMap<(ValId, u64), ValId>>,
        defeq_gc: Option<&mut DefEqGcRoots<'_>>,
    ) -> usize {
        if matches!(self.reuse, NestedReuse::Borrowed) {
            // A borrowed handle may point anywhere in the current pool. Set
            // the floor *after* those writes, then suspend the unused holes
            // before allocating the first collectable suffix node.
            let previous = tc.nbe.begin_reuse_scope();
            *self = Self::new(tc);
            self.reuse = NestedReuse::Suspended(previous);
            return frames.len();
        }
        let n_vals = tc.nbe.vals.len() - self.floor.vals;
        let n_envs = tc.nbe.envs.len() - self.floor.envs;
        let n_spines = tc.nbe.spines.len() - self.floor.spines;
        let n_bigs = tc.scratch.big_nats.len() - self.big_floor;
        bitset_reset(&mut self.vals_bits, n_vals);
        bitset_reset(&mut self.envs_bits, n_envs);
        bitset_reset(&mut self.spines_bits, n_spines);
        bitset_reset(&mut self.bigs_bits, n_bigs);
        self.pending.clear();
        #[cfg(test)]
        let limb_bytes_before = tc.scratch.big_nats.iter().map(|n| n.bits().div_ceil(64) * 8).sum();
        let vals = &mut self.vals_bits;
        let envs = &mut self.envs_bits;
        let spines = &mut self.spines_bits;
        let bigs = &mut self.bigs_bits;
        let pending = &mut self.pending;
        // An unchanged prefix can only refer to older prefix nodes. Trace the
        // current payload of every old value written since this invocation,
        // including writes propagated by nested evaluators. Prefix links are
        // not followed: each changed prefix value is an independent root.
        for &id in tc.nbe.prefix_writes_since(self.mutation_start) {
            if (id.0 as usize) < self.floor.vals {
                if let Some(edge) = trace_value(tc.nbe.get_val(id), bigs, self.big_floor) {
                    pending.push(edge);
                }
            }
        }
        match state {
            EvalState::EvalExpr { env, spine, .. } => {
                pending.push(Root::Env(*env));
                pending.push(Root::Spine(*spine));
            }
            EvalState::ApplySpine { val, spine, .. } => {
                pending.push(Root::Val(*val));
                pending.push(Root::Spine(*spine));
            }
            EvalState::ApplyConst { spine, .. } | EvalState::DeltaUnfold { spine, .. } => {
                pending.push(Root::Spine(*spine));
            }
            EvalState::ReturnVal(val) => pending.push(Root::Val(*val)),
        }
        let mut weak_updates = false;
        for frame in frames.iter() {
            match frame {
                WhnfFrame::RestoreDelta(_) => {}
                // With no pending arguments the result goes straight to the
                // caller. The target is needed only to update another alias.
                WhnfFrame::MemoThunk { spine: EMPTY_SPINE, spine_len: 0, .. } => {
                    weak_updates = true;
                }
                WhnfFrame::MemoThunk { thunk_val, spine, .. } => {
                    pending.push(Root::Val(*thunk_val));
                    if *spine != EMPTY_SPINE { pending.push(Root::Spine(*spine)); }
                }
                WhnfFrame::MemoLamNat { lam_val, .. } => {
                    pending.push(Root::Val(*lam_val));
                }
                WhnfFrame::MemoFVar { spine, .. }
                | WhnfFrame::MemoClosedExpr { spine, .. }
                | WhnfFrame::MemoApp { spine, .. }
                | WhnfFrame::ReduceProj { spine, .. }
                | WhnfFrame::StringExpandProj { spine, .. } => {
                    if *spine != EMPTY_SPINE { pending.push(Root::Spine(*spine)); }
                }
                WhnfFrame::NatSucc { .. } => {}
                WhnfFrame::NatBinOp1 { other_arg, .. } => {
                    pending.push(Root::Val(*other_arg));
                }
                WhnfFrame::NatBinOp2 { first_val, .. } | WhnfFrame::AddRun { first_val, .. } => {
                    // The same root keeps both the value and its big limbs live.
                    // Repeated arithmetic often shares one literal across
                    // an entire run of continuations. Trace that edge once.
                    if !matches!(pending.last(), Some(Root::Val(last)) if last == first_val) {
                        pending.push(Root::Val(*first_val));
                    }
                }
                WhnfFrame::QuotReduce { .. }
                | WhnfFrame::RecursorMajor { .. }
                | WhnfFrame::StringExpandRec { .. } => {}
            }
        }
        for key in memo_app_keys {
            key.key().for_each_val(|v| pending.push(Root::Val(v)));
        }
        // Frames borrow ValSliceRefs from this stack buffer. Include the whole
        // live buffer, including any slices owned by suspended outer evaluators.
        pending.extend(tc.scratch.val_buf.iter().copied().map(Root::Val));
        pending.extend(fvars.values_current().copied().map(Root::Val));
        pending.extend(closed.values_current().copied().map(Root::Val));
        if let Some(dgc) = defeq_gc.as_deref() {
            pending.push(Root::Val(dgc.cur_v1));
            pending.push(Root::Val(dgc.cur_v2));
            for &(a, b) in &tc.scratch.defeq_val_pair_buf {
                pending.push(Root::Val(a));
                pending.push(Root::Val(b));
            }
            dgc.ds.for_each_stack_root(|r| pending.push(r));
        }
        drain_mark_queue(tc, self.floor, self.big_floor, vals, envs, spines, bigs, pending);
        // Active recursive applications and lambda results are ephemerons:
        // a live key keeps its result reachable. A dormant table can retain
        // an expanding graph as shared thunks are forced elsewhere. After
        // a whole interval without an application hit or write, treat its
        // results as weak until the table is used again. Outstanding calls
        // still own their key roots and may publish into the same generation.
        let trace_apps = val_app_memo.as_deref_mut().is_some_and(AppMemo::take_activity);
        let has_ephemerons = val_app_memo.as_deref().is_some_and(|m| !m.is_empty())
            || lam_nat_memo.as_deref().is_some_and(|m| !m.is_empty());
        if has_ephemerons {
            let floor_vals = self.floor.vals;
            loop {
                let mut newly_marked = false;
                if let Some(vam) = val_app_memo.as_deref().filter(|_| trace_apps) {
                    for (k, &v) in vam.entries_current() {
                        if k.all_vals_live(|id| {
                            let idx = id.0 as usize;
                            idx < floor_vals || bitset_test(vals, idx - floor_vals)
                        }) {
                            let vi = v.0 as usize;
                            if vi >= floor_vals && !bitset_test(vals, vi - floor_vals) {
                                pending.push(Root::Val(v));
                                newly_marked = true;
                            }
                        }
                    }
                }
                if let Some(lnm) = lam_nat_memo.as_deref() {
                    for (&(lam_val, _), &v) in lnm.entries_current() {
                        let li = lam_val.0 as usize;
                        if li < floor_vals || bitset_test(vals, li - floor_vals) {
                            let vi = v.0 as usize;
                            if vi >= floor_vals && !bitset_test(vals, vi - floor_vals) {
                                pending.push(Root::Val(v));
                                newly_marked = true;
                            }
                        }
                    }
                }
                if !newly_marked {
                    break;
                }
                drain_mark_queue(tc, self.floor, self.big_floor, vals, envs, spines, bigs, pending);
            }
            if let Some(vam) = val_app_memo {
                // Only retain handles reachable at the fixed point. This
                // includes results reached through the lambda memo.
                let live = |id: ValId| {
                    let idx = id.0 as usize;
                    idx < floor_vals || bitset_test(vals, idx - floor_vals)
                };
                vam.retain_current(|k, &v| live(v) && k.all_vals_live(live));
            }
            if let Some(lnm) = lam_nat_memo {
                lnm.retain_current(|&(lam_val, _), _| {
                    let li = lam_val.0 as usize;
                    li < floor_vals || bitset_test(vals, li - floor_vals)
                });
            }
        }
        // Wait for the ephemeron fixed point. A surviving memo entry may
        // itself reach the target. Detach unreachable handles before any
        // slot can be assigned to another value, retaining the mode boundary.
        let mut retired = 0usize;
        if weak_updates {
            for frame in frames.iter_mut() {
                if let WhnfFrame::MemoThunk {
                    thunk_val, prev_delta, spine: EMPTY_SPINE, spine_len: 0,
                } = *frame
                {
                    let index = thunk_val.0 as usize;
                    if index >= self.floor.vals && !bitset_test(vals, index - self.floor.vals) {
                        *frame = WhnfFrame::RestoreDelta(prev_delta);
                        retired += 1;
                    }
                }
            }
        }
        // Rebuild free sets without writing each dead slot. These pools
        // hold Copy payloads, and allocation overwrites the entire slot before
        // publishing a reused ID. BigUint limbs still need release below.
        //
        // Small naturals can also be found by index. If a caller cleared the
        // arena, disarm dead entries in that range before a nested evaluator
        // can suspend this free list and mistake them for protected values.
        for i in self.floor.vals..tc.nbe.vals.len().min(SMALL_NAT_COUNT) {
            if !bitset_test(vals, i - self.floor.vals) {
                *tc.nbe.vals.get_mut(i as u32) = NbeVal::Sort(LevelId::ZERO);
            }
        }
        tc.nbe.reuse_slots().vals.clear();
        tc.nbe.reuse_slots().envs.clear();
        tc.nbe.reuse_slots().spines.clear();
        let mut live = n_vals + n_envs + n_spines;
        for_each_dead_word(vals, n_vals, |offset, dead| {
            let base = self.floor.vals + offset;
            tc.nbe.reuse_slots().vals.push_word(base, dead);
            live -= dead.count_ones() as usize;
        });
        for_each_dead_word(envs, n_envs, |offset, dead| {
            let base = self.floor.envs + offset;
            tc.nbe.reuse_slots().envs.push_word(base, dead);
            live -= dead.count_ones() as usize;
        });
        for_each_dead_word(spines, n_spines, |offset, dead| {
            let base = self.floor.spines + offset;
            tc.nbe.reuse_slots().spines.push_word(base, dead);
            live -= dead.count_ones() as usize;
        });
        let recycled_any = !tc.nbe.reuse_slots().vals.is_empty()
            || !tc.nbe.reuse_slots().envs.is_empty()
            || !tc.nbe.reuse_slots().spines.is_empty();
        let mut defeq_gc_epoch = 0u32;
        if recycled_any {
            // Prevent ABA aliasing: any cache keyed by untraced ValId/EnvId/SpineId must be
            // invalidated before recycled handles are handed out to new nodes.
            // Both application and lambda memo handles were checked for liveness above.
            tc.scratch.nbe_intern.clear_o1();
            if let Some(td) = thunk_delta {
                td.clear_o1();
            }
            if let Some(dgc) = defeq_gc {
                dgc.ds.invalidate_after_gc();
                defeq_gc_epoch = dgc.ds.gc_epoch;
            }
        }
        tc.scratch.big_nat_free.clear();
        for_each_dead_word(bigs, n_bigs, |base, dead| {
            for_each_set_bit(dead, |bit| {
                let i = self.big_floor + base + bit;
                // Release the limbs as well as recycling the cold handle.
                tc.scratch.big_nats[i] = BigUint::default();
                tc.scratch.big_nat_free.push(i as u32);
            });
        });
        #[cfg(test)]
        let suffix_slots = n_vals + n_envs + n_spines;
        #[cfg(test)]
        SAMPLES.with(|s| s.borrow_mut().push(CollectionSample {
            prefix_protected: self.floor.vals + self.floor.envs + self.floor.spines,
            prefix_scanned: tc.nbe.prefix_writes_since(self.mutation_start).iter()
                .filter(|id| (id.0 as usize) < self.floor.vals).count(),
            suffix_slots,
            live_slots: live,
            used_limb_bytes_before: limb_bytes_before,
        }));
        // Avoid GC thrashing on legitimately live-growing proof trees or cached recursive tables
        // while keeping small low-survival loops (and unit-test collection budgets) tightly bounded.
        // Combines PR #289's tapered node GC pacing (`min(live * 24, live + 3M)`) with
        // defeq-session epoch backoff so long value-level defeq loops do not wipe caches repeatedly.
        let min_budget: u64 = if defeq_gc_epoch >= 4 {
            2_097_152
        } else if defeq_gc_epoch >= 2 {
            1_048_576
        } else {
            65_536
        };
        // In a long chain of single-use thunks, detached updates may
        // outnumber the whole surviving graph. Limit backoff in that case
        // but allow at least one allocation per frame to amortize scanning.
        // Keep the usual policy for other reductions.
        let kept = if retired >= 64 { pack_additions(frames) } else { frames.len() };
        let min_budget = if retired > live {
            let allowance = if kept < frames.len() / 2 { 65_536 } else { 524_288 };
            min_budget.min(allowance.max(kept as u64))
        } else {
            min_budget
        };
        let live_u64 = live as u64;
        self.budget = min_budget.max(
            live_u64
                .saturating_mul(24)
                .min(live_u64.saturating_add(3_000_000)),
        );
        // Live cold values can be large even when there are very few nodes.
        // Account for their payload in allocation pressure, independently of
        // the node budget. Do not count the suspended caller's protected data.
        let live_big_bytes = tc.scratch.big_nats[self.big_floor..].iter()
            .map(|n| n.bits().div_ceil(64).saturating_mul(8)).sum::<u64>();
        self.big_budget = MIN_BIG_BUDGET.max(live_big_bytes.saturating_mul(2));
        self.last_big_bytes = tc.scratch.big_nat_allocated_bytes;
        self.last = tc.nbe.allocations();
        kept
    }
}

#[inline(always)]
fn mark_big(bigs: &mut [u64], floor: usize, id: u32) {
    if (id as usize) >= floor { bitset_set(bigs, id as usize - floor); }
}

#[inline(always)]
fn trace_value(value: &NbeVal, bigs: &mut [u64], big_floor: usize) -> Option<Root> {
    match value {
        NbeVal::Lam { env, .. } | NbeVal::Pi { env, .. }
        | NbeVal::Thunk { env, .. } => Some(Root::Env(*env)),
        NbeVal::ConstLazy { spine, .. }
        | NbeVal::MemoConst { spine, .. }
        | NbeVal::NeutralFVar { spine, .. }
        | NbeVal::NeutralBVar { spine, .. } => Some(Root::Spine(*spine)),
        NbeVal::NeutralProj { pair, .. } => Some(Root::Spine(*pair)),
        NbeVal::LitNatBig(id) => {
            mark_big(bigs, big_floor, *id);
            None
        }
        NbeVal::Sort(_) | NbeVal::LitNatSmall(_) | NbeVal::LitStr(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::intern::GlobalArena;

    #[test]
    fn addition_runs_stop_at_observable_boundaries() {
        let mode = DeltaMode::Full;
        let restore = WhnfFrame::RestoreDelta(mode);
        let add = |v, direction, args, prev_delta| WhnfFrame::NatBinOp2 {
            op: NativeNatBinOp::Add, name: NameId(1), first_val: ValId(v),
            arg1_first: direction, const_ls: EMPTY_LEVEL_SLICE,
            trailing: FrameArgs(args), prev_delta,
        };
        let step = add(7, true, 0, mode);
        let mut chain = [step, restore, step, restore, step];
        assert_eq!(pack_additions(&mut chain), 1);
        assert!(matches!(chain[0], WhnfFrame::AddRun { count: 3, .. }));
        for other in [
            add(8, true, 0, mode), add(7, false, 0, mode), add(7, true, 1, mode),
            add(7, true, 0, DeltaMode::Off),
        ] {
            assert_eq!(pack_additions(&mut [step, restore, other]), 3);
        }
        for barrier in [
            WhnfFrame::RestoreDelta(DeltaMode::AbbrevNat),
            WhnfFrame::MemoThunk {
                thunk_val: ValId(7), spine: EMPTY_SPINE, spine_len: 0, prev_delta: mode,
            },
        ] {
            assert_eq!(pack_additions(&mut [step, barrier, step]), 3);
        }
        let full = WhnfFrame::AddRun {
            first_val: ValId(7), name: NameId(1), prev_delta: mode, count: u32::MAX,
        };
        assert_eq!(pack_additions(&mut [full, restore, step]), 3);
    }

    #[test]
    fn collected_addition_run_roots_its_operand_across_the_next_collection() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let scope = tc.nbe.begin_reuse_scope();
        let mut gc = Collector::new(&tc);
        let first_val = tc.nbe.alloc_val(NbeVal::LitNatSmall(81));
        let mut frames = Vec::new();
        for _ in 0..128 {
            let thunk_val = tc.nbe.alloc_val(NbeVal::Thunk {
                expr: ExprId(0), env: EMPTY_ENV, lsubst: EMPTY_LEVEL_SUBST,
                alloc_delta: DeltaMode::Full,
            });
            frames.push(WhnfFrame::NatBinOp2 {
                op: NativeNatBinOp::Add, name: NameId(1), first_val, arg1_first: true,
                const_ls: EMPTY_LEVEL_SLICE, trailing: FrameArgs(0), prev_delta: DeltaMode::Full,
            });
            frames.push(WhnfFrame::MemoThunk {
                thunk_val, spine: EMPTY_SPINE, spine_len: 0, prev_delta: DeltaMode::Full,
            });
        }
        let empty = GenMap::with_capacity_pow2(16);
        for _ in 0..2 {
            let kept = gc.collect_with_roots(
                &mut tc, &EvalState::ReturnVal(ValId(0)), &mut frames, &empty, &empty,
                None, None, &[], None, None,
            );
            frames.truncate(kept);
            assert!(matches!(frames.as_slice(), [
                WhnfFrame::AddRun { count: 128, .. }, WhnfFrame::RestoreDelta(DeltaMode::Full),
            ]));
            assert!(!tc.nbe.reuse_slots().vals.contains(&first_val.0));
        }
        tc.nbe.end_reuse_scope(scope);
    }

    #[test]
    fn keep_prefix_applied_and_transitively_reachable_updates() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let scope = tc.nbe.begin_reuse_scope();
        let thunk = NbeVal::Thunk {
            expr: ExprId(0), env: EMPTY_ENV, lsubst: EMPTY_LEVEL_SUBST, alloc_delta: DeltaMode::Full,
        };
        let prefix = tc.nbe.alloc_val(thunk);
        let mut gc = Collector::new(&tc);
        let applied = tc.nbe.alloc_val(thunk);
        let live = tc.nbe.alloc_val(thunk);
        let bridge = tc.nbe.alloc_val(thunk);
        let target = tc.nbe.alloc_val(thunk);
        let dead = tc.nbe.alloc_val(thunk);
        let spine = tc.nbe.alloc_spine(NbeSpine { arg: live, prev: EMPTY_SPINE });
        let update = |thunk_val| WhnfFrame::MemoThunk {
            thunk_val, spine: EMPTY_SPINE, spine_len: 0, prev_delta: DeltaMode::Off,
        };
        let mut frames = [
            update(prefix), update(target), update(dead),
            WhnfFrame::MemoThunk {
                thunk_val: applied, spine, spine_len: 1, prev_delta: DeltaMode::Full,
            },
        ];
        let empty = GenMap::with_capacity_pow2(16);
        let mut memo = GenMap::with_capacity_pow2(16);
        memo.insert((live, 1u64), bridge);
        memo.insert((bridge, 2), target);
        for _ in 0..2 {
            let kept = gc.collect_with_roots(
                &mut tc, &EvalState::ReturnVal(live), &mut frames, &empty, &empty,
                None, None, &[], Some(&mut memo), None,
            );
            assert_eq!(kept, frames.len());
            assert!(matches!(frames[2], WhnfFrame::RestoreDelta(DeltaMode::Off)));
            for i in [0, 1, 3] {
                assert!(matches!(frames[i], WhnfFrame::MemoThunk { .. }));
            }
            let recycled = &tc.nbe.reuse_slots().vals;
            assert!(recycled.contains(&dead.0));
            for id in [prefix, applied, live, bridge, target] {
                assert!(!recycled.contains(&id.0));
            }
            assert!(tc.nbe.reuse_slots().spines.is_empty());
        }
        tc.nbe.end_reuse_scope(scope);
    }

    #[test]
    fn nested_small_nat_lookup_cannot_republish_a_vacant_outer_slot() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        // A caller can clear the public arena, losing the protected prefix.
        tc.nbe.clear();
        let previous = tc.nbe.begin_reuse_scope();
        let mut gc = Collector::new(&tc);
        for n in 0..SMALL_NAT_COUNT as u64 {
            tc.nbe.alloc_val(NbeVal::LitNatSmall(n));
        }
        let empty = GenMap::with_capacity_pow2(16);
        gc.collect(&mut tc, &EvalState::ReturnVal(ValId(1)), &mut [], &empty, &empty);
        assert!(tc.nbe.reuse_slots().vals.contains(&7));
        let nested = tc.nbe.begin_reuse_scope();
        assert_eq!(tc.nbe.alloc_small_nat(1), ValId(1));
        let seven = tc.nbe.alloc_small_nat(7);
        tc.nbe.end_reuse_scope(nested);
        assert_ne!(seven, ValId(7));
        for _ in 1..SMALL_NAT_COUNT {
            tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        }
        assert_eq!(*tc.nbe.get_val(seven), NbeVal::LitNatSmall(7));
        tc.nbe.end_reuse_scope(previous);
    }

    #[test]
    fn mark_follows_cycles_and_keeps_sibling_payloads() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let previous = tc.nbe.begin_reuse_scope();
        let mut gc = Collector::new(&tc);
        let root = tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        let leaf = alloc_big_nat_val(&mut tc, BigUint::from(1u64) << 130usize);
        let tail = tc.nbe.alloc_spine(NbeSpine { arg: root, prev: EMPTY_SPINE });
        let head = tc.nbe.alloc_spine(NbeSpine { arg: leaf, prev: tail });
        let fun = tc.nbe.alloc_val(NbeVal::ConstLazy {
            name: NameId::ANONYMOUS, levels: EMPTY_LEVEL_SLICE, spine: head,
        });
        let base = tc.nbe.alloc_env(NbeEnvFrame { val: fun, prev: EMPTY_ENV, len: 1 });
        let env = tc.nbe.alloc_env(NbeEnvFrame { val: root, prev: base, len: 2 });
        *tc.nbe.get_val_mut(root) = NbeVal::Thunk {
            expr: ExprId(0), env, lsubst: EMPTY_LEVEL_SUBST, alloc_delta: DeltaMode::Full,
        };
        let dead = tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        let empty = GenMap::with_capacity_pow2(16);
        gc.collect(&mut tc, &EvalState::ReturnVal(root), &mut [], &empty, &empty);
        assert!(tc.nbe.reuse_slots().envs.is_empty());
        assert!(tc.nbe.reuse_slots().spines.is_empty());
        assert!(tc.scratch.big_nat_free.is_empty());
        assert_eq!(tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO)), dead);
        assert!(tc.nbe.reuse_slots().vals.is_empty());

        // Once unrooted the cycle itself must not keep its nodes alive.
        gc.collect(&mut tc, &EvalState::ReturnVal(dead), &mut [], &empty, &empty);
        assert_eq!(tc.scratch.big_nat_free.len(), 1);
        for id in [root, fun, leaf] {
            assert!(tc.nbe.reuse_slots().vals.contains(&id.0));
        }
        for id in [tail, head] {
            assert!(tc.nbe.reuse_slots().spines.contains(&id.0));
        }
        for id in [base, env] {
            assert!(tc.nbe.reuse_slots().envs.contains(&id.0));
        }
        tc.nbe.end_reuse_scope(previous);
    }

    #[test]
    fn canonical_readback_does_not_pin_dead_values_or_alias_reused_handles() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let previous = tc.nbe.begin_reuse_scope();
        let mut gc = Collector::new(&tc);
        let dead = tc.nbe.alloc_val(NbeVal::LitNatSmall(5));
        let live = tc.nbe.alloc_val(NbeVal::LitNatSmall(7));
        let mut ds = defeq::DefEqValScratch::new();
        let old = ds.canonical_pair(&mut tc, dead, dead).unwrap().0;
        let cache = GenMap::with_capacity_pow2(16);
        let mut roots = DefEqGcRoots {
            ds: &mut ds,
            cur_v1: live,
            cur_v2: live,
        };
        let kept = gc.collect_with_roots(
            &mut tc,
            &EvalState::ReturnVal(live),
            &mut [],
            &cache,
            &cache,
            None,
            None,
            &[],
            None,
            Some(&mut roots),
        );
        assert_eq!(kept, 0);
        let reused = tc.nbe.alloc_val(NbeVal::LitNatSmall(6));
        assert_eq!(reused, dead, "the readback memo must remain weak");
        let fresh = ds.canonical_pair(&mut tc, reused, reused).unwrap().0;
        assert_ne!(
            fresh, old,
            "a recycled ValId must not hit the old representative"
        );
        assert_eq!(fresh, tc.pool.mk_nat_u64(6));
        tc.nbe.end_reuse_scope(previous);
    }

    #[test]
    fn reused_nodes_do_not_trace_edges_from_the_previous_payload() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let previous = tc.nbe.begin_reuse_scope();
        let mut gc = Collector::new(&tc);
        let empty = GenMap::with_capacity_pow2(16);
        let old = tc.nbe.alloc_val(NbeVal::LitNatSmall(90));
        let env = tc.nbe.alloc_env(NbeEnvFrame { val: old, prev: EMPTY_ENV, len: 1 });
        let spine = tc.nbe.alloc_spine(NbeSpine { arg: old, prev: EMPTY_SPINE });
        let dead = tc.nbe.alloc_val(NbeVal::Thunk {
            expr: ExprId(0), env, lsubst: EMPTY_LEVEL_SUBST, alloc_delta: DeltaMode::Off,
        });
        for _ in 0..2 {
            gc.collect(&mut tc, &EvalState::ReturnVal(ValId(1)), &mut [], &empty, &empty);
        }
        let root = tc.nbe.alloc_val(NbeVal::NeutralBVar { idx: 0, spine: EMPTY_SPINE });
        assert_eq!(root, dead);
        assert_eq!(tc.nbe.alloc_env(NbeEnvFrame { val: root, prev: EMPTY_ENV, len: 1 }), env);
        assert_eq!(tc.nbe.alloc_spine(NbeSpine { arg: root, prev: EMPTY_SPINE }), spine);
        assert_eq!(tc.nbe.get_env(env).val, root);
        assert_eq!(tc.nbe.get_spine(spine).arg, root);
        gc.collect(&mut tc, &EvalState::ReturnVal(root), &mut [], &empty, &empty);
        assert!(tc.nbe.reuse_slots().vals.contains(&old.0));
        assert!(tc.nbe.reuse_slots().envs.contains(&env.0));
        assert!(tc.nbe.reuse_slots().spines.contains(&spine.0));
        assert!(!tc.nbe.reuse_slots().vals.contains(&root.0));
        tc.nbe.end_reuse_scope(previous);
    }

    #[test]
    fn sweep_masks_match_reference_at_partial_words_and_nested_floors() {
        let mut slots = crate::arena::scratch::FreeSlots::default();
        for n in [0, 1, 31, 32, 33, 63, 64, 65, 127, 128, 129, 4097, 100_000] {
            for floor in [0, 37, u32::MAX as usize - n] {
                for stride in [1, 2, 7, 64, usize::MAX] {
                    let mut bits = Vec::new();
                    bitset_reset(&mut bits, n);
                    let mut expected = Vec::new();
                    for i in 0..n {
                        if i % stride == 0 {
                            bitset_set(&mut bits, i);
                        } else {
                            expected.push((floor + i) as u32);
                        }
                    }
                    slots.clear();
                    let mut live = n;
                    for_each_dead_word(&bits, n, |offset, dead| {
                        slots.push_word(floor + offset, dead);
                        live -= dead.count_ones() as usize;
                    });
                    assert_eq!(live, n - expected.len());
                    while let Some(id) = expected.pop() {
                        assert_eq!(slots.pop(), Some(id));
                    }
                    assert!(slots.is_empty());
                }
            }
        }
    }

    #[test]
    fn large_prefix_small_live_suffix_collection_cost() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        for _ in 0..1_000_000 { tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO)); }
        let previous = tc.nbe.begin_reuse_scope();
        let mut gc = Collector::new(&tc);
        let root = tc.nbe.alloc_val(NbeVal::LitNatSmall(7));
        let cache = GenMap::with_capacity_pow2(1 << 18); // Empty maps must not be scanned.
        take_samples();
        for _ in 0..4 {
            for _ in 0..65_536 { tc.nbe.alloc_val(NbeVal::LitNatSmall(99)); }
            assert!(gc.due(&tc));
            gc.collect(&mut tc, &EvalState::ReturnVal(root), &mut [], &cache, &cache);
            assert!(matches!(tc.nbe.get_val(root), NbeVal::LitNatSmall(7)));
        }
        let samples = take_samples();
        assert_eq!(samples.len(), 4);
        for sample in &samples {
            assert_eq!(sample.prefix_protected, 1_000_032);
            assert_eq!(sample.prefix_scanned, 0);
            assert_eq!(sample.live_slots, 1);
            assert!(sample.suffix_slots <= 65_537);
        }
        println!("SMALL_LIVE_SUFFIX collections={} samples={samples:?}", samples.len());
        tc.nbe.end_reuse_scope(previous);
    }

    fn collect_from_one_root(gc: &mut Collector, tc: &mut TcState<'_>, root: ValId) {
        let empty = GenMap::with_capacity_pow2(16);
        gc.collect(tc, &EvalState::ReturnVal(root), &mut [], &empty, &empty);
    }

    fn drain_free_slots(slots: &crate::arena::scratch::FreeSlots) -> Vec<u32> {
        let mut copy = slots.clone();
        let mut out = Vec::new();
        while let Some(id) = copy.pop() {
            out.push(id);
        }
        out.reverse();
        out
    }

    #[test]
    fn nested_short_helper_consumes_only_borrowed_handles() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let scope = tc.nbe.begin_reuse_scope();
        let mut outer = Collector::new(&tc);
        let root = tc.nbe.alloc_val(NbeVal::LitNatSmall(111));
        let old_arg = tc.nbe.alloc_val(NbeVal::LitNatSmall(112));
        let old_spine = tc.nbe.alloc_spine(NbeSpine { arg: old_arg, prev: EMPTY_SPINE });
        let old = tc.nbe.alloc_val(NbeVal::NeutralBVar { idx: 1, spine: old_spine });
        let canonical = reintern_val_dag(&mut tc, old);
        let old_env = intern_env(&mut tc, old, EMPTY_ENV, 1);
        intern_env(&mut tc, canonical, old_env, 2);
        assert!(tc.scratch.nbe_intern.is_val_interned(canonical));

        collect_from_one_root(&mut outer, &mut tc, root);
        assert!(!tc.scratch.nbe_intern.is_val_interned(canonical));
        assert!(!tc.scratch.nbe_intern.is_env_interned(old_env));
        let mark = tc.nbe.mark();
        let mut remaining = tc.nbe.reuse_slots().clone();
        let child = Collector::nested(&mut tc);
        assert!(matches!(child.reuse, NestedReuse::Borrowed));
        let env = tc.nbe.alloc_env(NbeEnvFrame { val: root, prev: EMPTY_ENV, len: 1 });
        let arg = tc.nbe.alloc_val(NbeVal::Thunk {
            expr: tc.pool.mk_bvar(0),
            env,
            lsubst: EMPTY_LEVEL_SUBST,
            alloc_delta: DeltaMode::Full,
        });
        let spine = tc.nbe.alloc_spine(NbeSpine { arg, prev: EMPTY_SPINE });
        let result = tc.nbe.alloc_val(NbeVal::NeutralBVar { idx: 2, spine });
        child.finish_nested(&mut tc);
        assert_eq!(tc.nbe.mark(), mark);
        assert_eq!(remaining.envs.pop(), Some(env.0));
        assert_eq!(remaining.vals.pop(), Some(arg.0));
        assert_eq!(remaining.spines.pop(), Some(spine.0));
        assert_eq!(remaining.vals.pop(), Some(result.0));
        let free = tc.nbe.reuse_slots();
        assert_eq!(drain_free_slots(&free.vals), drain_free_slots(&remaining.vals));
        assert_eq!(drain_free_slots(&free.envs), drain_free_slots(&remaining.envs));
        assert_eq!(drain_free_slots(&free.spines), drain_free_slots(&remaining.spines));
        let mapped = reintern_val_dag(&mut tc, result);
        assert!(matches!(tc.nbe.get_val(mapped), NbeVal::NeutralBVar { idx: 2, .. }));
        collect_from_one_root(&mut outer, &mut tc, result);
        assert_eq!(tc.nbe.get_spine(spine).arg, arg);
        assert_eq!(tc.nbe.get_env(env).val, root);
        assert!(matches!(tc.nbe.get_val(root), NbeVal::LitNatSmall(111)));
        tc.nbe.end_reuse_scope(scope);
    }

    #[test]
    fn nested_transition_tracks_writes_across_three_collectors() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let first = tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        let second = tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        let scope = tc.nbe.begin_reuse_scope();
        let mut outer = Collector::new(&tc);
        let root = tc.nbe.alloc_val(NbeVal::LitNatSmall(105));
        let hole = tc.nbe.alloc_spine(NbeSpine { arg: root, prev: EMPTY_SPINE });
        collect_from_one_root(&mut outer, &mut tc, root);
        assert!(tc.nbe.reuse_slots().vals.is_empty());
        assert!(tc.nbe.reuse_slots().envs.is_empty());

        // An old spine slot can point at a value appended during the loan.
        let mut child = Collector::nested(&mut tc);
        let arg = tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        let spine = tc.nbe.alloc_spine(NbeSpine { arg, prev: EMPTY_SPINE });
        assert_eq!(spine, hole);
        *tc.nbe.get_val_mut(first) = NbeVal::NeutralBVar { idx: 3, spine };
        collect_from_one_root(&mut child, &mut tc, root);
        assert!(matches!(child.reuse, NestedReuse::Suspended(_)));
        assert_eq!(child.floor, tc.nbe.mark());

        // Only the journaled write to the newly protected arg keeps the tail alive.
        let leaf = tc.nbe.alloc_val(NbeVal::LitNatSmall(107));
        let frame = tc.nbe.alloc_env(NbeEnvFrame { val: leaf, prev: EMPTY_ENV, len: 1 });
        *tc.nbe.get_val_mut(arg) = NbeVal::Thunk {
            expr: tc.pool.mk_bvar(0),
            env: frame,
            lsubst: EMPTY_LEVEL_SUBST,
            alloc_delta: DeltaMode::Full,
        };
        let dead = tc.nbe.alloc_val(NbeVal::LitNatSmall(108));
        collect_from_one_root(&mut child, &mut tc, root);
        assert_eq!(drain_free_slots(&tc.nbe.reuse_slots().vals), vec![dead.0]);
        assert!(tc.nbe.reuse_slots().envs.is_empty());

        let mut grandchild = Collector::nested(&mut tc);
        let recycled = tc.nbe.alloc_val(NbeVal::LitNatSmall(109));
        assert_eq!(recycled, dead);
        collect_from_one_root(&mut grandchild, &mut tc, root);
        let edge = tc.nbe.alloc_spine(NbeSpine { arg: recycled, prev: EMPTY_SPINE });
        *tc.nbe.get_val_mut(second) = NbeVal::NeutralBVar { idx: 4, spine: edge };
        collect_from_one_root(&mut grandchild, &mut tc, root);
        grandchild.finish_nested(&mut tc);
        collect_from_one_root(&mut child, &mut tc, root);
        child.finish_nested(&mut tc);

        // The outer roots have no path to either graph except the prefix writes.
        for _ in 0..2 {
            collect_from_one_root(&mut outer, &mut tc, root);
            assert_eq!(tc.nbe.get_spine(spine).arg, arg);
            assert_eq!(tc.nbe.get_env(frame).val, leaf);
            assert!(matches!(tc.nbe.get_val(leaf), NbeVal::LitNatSmall(107)));
            assert_eq!(tc.nbe.get_spine(edge).arg, recycled);
            assert!(matches!(tc.nbe.get_val(recycled), NbeVal::LitNatSmall(109)));
        }
        tc.nbe.end_reuse_scope(scope);
        assert_eq!(tc.nbe.mutation_mark(), 0);
    }

    #[test]
    fn nested_byte_boundary_protects_borrowed_environment_and_cold_value() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let prefix = tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        let scope = tc.nbe.begin_reuse_scope();
        let mut outer = Collector::new(&tc);
        let root = tc.nbe.alloc_val(NbeVal::LitNatSmall(105));
        let hole = tc.nbe.alloc_env(NbeEnvFrame { val: root, prev: EMPTY_ENV, len: 1 });
        let large = BigUint::from(1u64) << 128usize;
        let old = tc.scratch.alloc_big_nat(large.clone());
        collect_from_one_root(&mut outer, &mut tc, root);
        assert_eq!(tc.scratch.big_nat_free, vec![old]);
        let previous = std::mem::take(&mut tc.scratch.big_nat_free);
        let mut child = Collector::nested(&mut tc);
        child.big_budget = 1;
        let big = tc.scratch.alloc_big_nat(large.clone());
        assert_ne!(big, old);
        let value = tc.nbe.alloc_val(NbeVal::LitNatBig(big));
        let env = tc.nbe.alloc_env(NbeEnvFrame { val: value, prev: EMPTY_ENV, len: 1 });
        assert_eq!(env, hole);
        *tc.nbe.get_val_mut(prefix) = NbeVal::Thunk {
            expr: tc.pool.mk_bvar(0),
            env,
            lsubst: EMPTY_LEVEL_SUBST,
            alloc_delta: DeltaMode::Full,
        };
        assert!(child.due(&tc));
        collect_from_one_root(&mut child, &mut tc, root);
        assert!(!child.due(&tc));
        assert_eq!(child.big_floor, tc.scratch.big_nats.len());
        let dead = tc.scratch.alloc_big_nat(large.clone());
        collect_from_one_root(&mut child, &mut tc, root);
        assert_eq!(tc.scratch.big_nat_free, vec![dead]);
        child.finish_nested(&mut tc);
        tc.scratch.big_nat_free = previous;
        assert_eq!(tc.scratch.alloc_big_nat(large.clone()), old);
        collect_from_one_root(&mut outer, &mut tc, root);
        assert_eq!(tc.nbe.get_env(env).val, value);
        assert_eq!(tc.scratch.big_nats[big as usize], large);
        assert_eq!(tc.scratch.big_nats[dead as usize].bits(), 0);
        tc.nbe.end_reuse_scope(scope);
    }

    #[test]
    fn nested_eval_error_restores_caller_scratch_and_free_lists() {
        let arena = GlobalArena::new();
        let env = KernelEnv::new(&arena);
        let mut tc = TcState::new(&arena);
        let scope = tc.nbe.begin_reuse_scope();
        let mut outer = Collector::new(&tc);
        let lit = tc.pool.mk_nat_u64(300);
        let bad = tc.pool.mk_app(lit, lit);
        let root = tc.nbe.alloc_val(NbeVal::Thunk {
            expr: bad,
            env: EMPTY_ENV,
            lsubst: EMPTY_LEVEL_SUBST,
            alloc_delta: DeltaMode::Full,
        });
        let cold = tc.scratch.alloc_big_nat(BigUint::from(1u64) << 96usize);
        tc.nbe.alloc_val(NbeVal::LitNatSmall(99));
        tc.scratch.val_buf.push(root);
        collect_from_one_root(&mut outer, &mut tc, root);
        tc.scratch.nbe_intern.enabled = true;
        let error = eval_val_to_whnf(&env, &mut tc, root, DeltaMode::Full, None, None).unwrap_err();
        assert_eq!(error.code, "APP_NON_FUNCTION");
        assert!(tc.scratch.nbe_intern.enabled);
        assert_eq!(tc.scratch.val_buf, vec![root]);
        assert_eq!(tc.scratch.big_nat_free, vec![cold]);
        assert!(tc.nbe.reuse_slots().vals.is_empty());
        collect_from_one_root(&mut outer, &mut tc, root);
        assert!(matches!(tc.nbe.get_val(root), NbeVal::Thunk { .. }));
        assert_eq!(drain_free_slots(&tc.nbe.reuse_slots().vals).len(), 1);
        tc.nbe.end_reuse_scope(scope);
    }

    #[test]
    fn nested_writes_to_outer_prefix_survive_both_collectors() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let prefix = tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        let outer_scope = tc.nbe.begin_reuse_scope();
        let mut outer = Collector::new(&tc);
        let outer_local = tc.nbe.alloc_val(NbeVal::LitNatSmall(17));
        let inner_scope = tc.nbe.begin_reuse_scope();
        let mut inner = Collector::new(&tc);
        let value = tc.nbe.alloc_val(NbeVal::LitNatSmall(23));
        let frame = tc.nbe.alloc_env(NbeEnvFrame { val: value, prev: EMPTY_ENV, len: 1 });
        *tc.nbe.get_val_mut(prefix) = NbeVal::Thunk {
            expr: ExprId(0), env: frame, lsubst: EMPTY_LEVEL_SUBST, alloc_delta: DeltaMode::Off,
        };
        let cache = GenMap::with_capacity_pow2(16);
        inner.collect(&mut tc, &EvalState::ReturnVal(outer_local), &mut [], &cache, &cache);
        assert!(!tc.nbe.reuse_slots().vals.contains(&value.0));
        tc.nbe.end_reuse_scope(inner_scope);
        for _ in 0..2 {
            outer.collect(&mut tc, &EvalState::ReturnVal(outer_local), &mut [], &cache, &cache);
            assert!(!tc.nbe.reuse_slots().vals.contains(&value.0));
            assert!(!tc.nbe.reuse_slots().envs.contains(&frame.0));
        }
        assert!(matches!(tc.nbe.get_val(value), NbeVal::LitNatSmall(23)));
        tc.nbe.end_reuse_scope(outer_scope);
        assert_eq!(tc.nbe.mutation_mark(), 0);
    }

    #[test]
    fn projection_pair_stays_live_through_a_nested_prefix_write() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let prefix = tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        let outer_scope = tc.nbe.begin_reuse_scope();
        let mut outer = Collector::new(&tc);
        let inner_scope = tc.nbe.begin_reuse_scope();
        let mut inner = Collector::new(&tc);
        let object = intern_val(&mut tc, NbeVal::LitNatSmall(u64::MAX));
        let arg = intern_val(&mut tc, NbeVal::LitNatSmall(93));
        let tail = intern_spine(&mut tc, arg, EMPTY_SPINE);
        let name = NameId(u32::MAX);
        let proj = alloc_projection(&mut tc, name, u32::MAX, object, tail, true);
        let mark = tc.nbe.mark();
        assert_eq!(alloc_projection(&mut tc, name, u32::MAX, object, tail, true), proj);
        assert_eq!(tc.nbe.mark(), mark);
        assert_ne!(alloc_projection(&mut tc, name, 0, object, tail, true), proj);
        let raw = alloc_projection(&mut tc, name, u32::MAX, object, tail, false);
        tc.scratch.nbe_intern.enabled = true;
        assert_eq!(reintern_val_dag(&mut tc, raw), proj);
        *tc.nbe.get_val_mut(prefix) = *tc.nbe.get_val(proj);
        let cache = GenMap::with_capacity_pow2(16);
        let state = EvalState::ReturnVal(prefix);
        inner.collect(&mut tc, &state, &mut [], &cache, &cache);
        tc.nbe.end_reuse_scope(inner_scope);
        outer.collect(&mut tc, &state, &mut [], &cache, &cache);
        let NbeVal::NeutralProj { pair, field_idx, struct_name } = *tc.nbe.get_val(prefix) else {
            panic!("expected a projection");
        };
        assert_eq!((struct_name, field_idx), (name, u32::MAX));
        for id in [pair, tail] {
            assert!(!tc.nbe.reuse_slots().spines.contains(&id.0));
        }
        for id in [object, arg] {
            assert!(!tc.nbe.reuse_slots().vals.contains(&id.0));
        }
        assert_eq!(tc.nbe.get_spine(pair).arg, object);
        assert_eq!(tc.nbe.get_spine(pair).prev, tail);
        assert_eq!(tc.nbe.get_spine(tail).arg, arg);
        tc.nbe.end_reuse_scope(outer_scope);
    }

    #[test]
    fn traces_mutated_prefix_closures_caches_frames_and_reused_handles() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let prefix = tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        let previous = tc.nbe.begin_reuse_scope();
        let mut gc = Collector::new(&tc);
        let env_value = tc.nbe.alloc_val(NbeVal::Sort(LevelId(1)));
        let env = tc.nbe.alloc_env(NbeEnvFrame { val: env_value, prev: EMPTY_ENV, len: 1 });
        // A suspended caller's thunk can be forced to reference newer nodes.
        *tc.nbe.get_val_mut(prefix) = NbeVal::Thunk {
            expr: ExprId(0), env, lsubst: EMPTY_LEVEL_SUBST, alloc_delta: DeltaMode::Off,
        };
        let arg = tc.nbe.alloc_val(NbeVal::Sort(LevelId(2)));
        let spine = tc.nbe.alloc_spine(NbeSpine { arg, prev: EMPTY_SPINE });
        let projected = alloc_projection(&mut tc, NameId::ANONYMOUS, 0, prefix, spine, false);
        let cached = tc.nbe.alloc_val(NbeVal::Sort(LevelId(3)));
        let in_frame = tc.nbe.alloc_val(NbeVal::Sort(LevelId(4)));
        let buffered = tc.nbe.alloc_val(NbeVal::Sort(LevelId(6)));
        let dead = tc.nbe.alloc_val(NbeVal::Sort(LevelId(5)));
        let dead_env = tc.nbe.alloc_env(NbeEnvFrame { val: dead, prev: EMPTY_ENV, len: 1 });
        let dead_spine = tc.nbe.alloc_spine(NbeSpine { arg: dead, prev: EMPTY_SPINE });
        tc.scratch.val_buf.push(buffered);
        let mut frames = vec![WhnfFrame::NatBinOp1 {
            op: NativeNatBinOp::Add, name: NameId::ANONYMOUS, const_ls: EMPTY_LEVEL_SLICE,
            other_arg: in_frame, arg1_first: false, trailing: FrameArgs(1), prev_delta: DeltaMode::Off,
        }];
        let mut closed = GenMap::with_capacity_pow2(16);
        closed.insert(closed_memo_key(ExprId(1), DeltaMode::Off), dead);
        closed.clear_o1();
        closed.insert(closed_memo_key(ExprId(0), DeltaMode::Off), cached);
        let state = EvalState::ReturnVal(projected);
        gc.collect(&mut tc, &state, &mut frames, &GenMap::with_capacity_pow2(16), &closed);
        let mut free = tc.nbe.reuse_slots().vals.clone();
        assert_eq!(free.pop(), Some(dead.0));
        assert!(free.is_empty());
        let mut free = tc.nbe.reuse_slots().envs.clone();
        assert_eq!(free.pop(), Some(dead_env.0));
        assert!(free.is_empty());
        let mut free = tc.nbe.reuse_slots().spines.clone();
        assert_eq!(free.pop(), Some(dead_spine.0));
        assert!(free.is_empty());
        let before = tc.nbe.mark();
        assert_eq!(tc.nbe.alloc_val(NbeVal::Sort(LevelId(6))), dead);
        assert_eq!(tc.nbe.alloc_env(NbeEnvFrame { val: arg, prev: env, len: 2 }), dead_env);
        assert_eq!(tc.nbe.alloc_spine(NbeSpine { arg, prev: spine }), dead_spine);
        assert_eq!(tc.nbe.mark(), before);
        assert!(matches!(tc.nbe.get_val(env_value), NbeVal::Sort(LevelId(1))));
        assert_eq!(tc.nbe.get_spine(spine).arg, arg);
        tc.nbe.end_reuse_scope(previous);
        assert!(tc.nbe.reuse_slots().vals.is_empty());
    }

    #[test]
    fn cold_nat_roots_release_limbs_and_reuse_without_crossing_nested_floors() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let large = BigUint::from(1u64) << 128usize;
        let prefix = tc.scratch.alloc_big_nat(large.clone());
        let mut gc = Collector::new(&tc);
        let value = alloc_big_nat_val(&mut tc, large.clone() + 1u64);
        let framed = tc.scratch.alloc_big_nat(large.clone() + 2u64);
        let unused = tc.scratch.alloc_big_nat(large.clone() + 3u64);
        let first_val = tc.nbe.alloc_val(NbeVal::LitNatBig(framed));
        let mut frames = [WhnfFrame::NatBinOp2 {
            op: NativeNatBinOp::Add, name: NameId::ANONYMOUS,
            const_ls: EMPTY_LEVEL_SLICE,
            first_val, arg1_first: true, trailing: FrameArgs(0),
            prev_delta: DeltaMode::Off,
        }];
        gc.collect(&mut tc, &EvalState::ReturnVal(value), &mut frames,
            &GenMap::with_capacity_pow2(16), &GenMap::with_capacity_pow2(16));
        assert_eq!(tc.scratch.big_nat_free, vec![unused]);
        assert!(matches!(tc.nbe.get_val(first_val), NbeVal::LitNatBig(id) if *id == framed));
        assert_eq!(tc.scratch.big_nats[prefix as usize], large);
        assert_eq!(tc.scratch.big_nats[framed as usize], large.clone() + 2u64);
        assert_eq!(tc.scratch.big_nats[unused as usize].bits(), 0);
        let mark = tc.scratch.big_nats.len();
        let suspended = std::mem::take(&mut tc.scratch.big_nat_free);
        let inner = tc.scratch.alloc_big_nat(large.clone());
        assert_eq!(inner as usize, mark);
        tc.scratch.big_nats.truncate(mark);
        tc.scratch.big_nat_free = suspended;
        assert_eq!(tc.scratch.alloc_big_nat(large.clone() + 4u64), unused);
        assert_eq!(tc.scratch.big_nats.len(), mark);
        assert!(matches!(tc.nbe.get_val(value), NbeVal::LitNatBig(id)
            if tc.scratch.big_nats[*id as usize] == large + 1u64));
    }

    #[test]
    fn nested_reuse_scopes_do_not_allocate_below_inner_rollback_mark() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let outer = tc.nbe.begin_reuse_scope();
        let mut gc = Collector::new(&tc);
        let root = tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        let dead = tc.nbe.alloc_val(NbeVal::Sort(LevelId(1)));
        gc.collect(&mut tc, &EvalState::ReturnVal(root), &mut [], &GenMap::with_capacity_pow2(16), &GenMap::with_capacity_pow2(16));
        let mark = tc.nbe.mark();
        let inner = tc.nbe.begin_reuse_scope();
        let inside = tc.nbe.alloc_val(NbeVal::Sort(LevelId(2)));
        assert_eq!(inside.0 as usize, mark.vals);
        tc.nbe.end_reuse_scope(inner);
        tc.nbe.rollback(mark);
        assert_eq!(tc.nbe.alloc_val(NbeVal::Sort(LevelId(3))), dead);
        tc.nbe.end_reuse_scope(outer);
    }

    #[test]
    fn idle_application_results_release_graphs_without_stale_hits() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let scope = tc.nbe.begin_reuse_scope();
        let mut gc = Collector::new(&tc);
        let root = tc.nbe.alloc_val(NbeVal::LitNatSmall(50));
        let child = tc.nbe.alloc_val(NbeVal::LitNatSmall(51));
        let spine = tc.nbe.alloc_spine(NbeSpine { arg: child, prev: EMPTY_SPINE });
        let result = tc.nbe.alloc_val(NbeVal::ConstLazy {
            name: NameId::ANONYMOUS,
            levels: EMPTY_LEVEL_SLICE,
            spine,
        });
        let alias = tc.nbe.alloc_val(NbeVal::LitNatSmall(52));
        let key = |id| Prehashed::new(ValAppMemoKey {
            name: NameId(id),
            levels: EMPTY_LEVEL_SLICE,
            arity: 1,
            args: [
                SmallValKey::Leaf(SmallValLeaf::Val(root)),
                SmallValKey::Unused,
                SmallValKey::Unused,
                SmallValKey::Unused,
            ],
        });
        let mut apps = AppMemo::new(16, 128);
        let generation = apps.generation();
        apps.insert_prehashed(key(1), result);
        apps.insert_prehashed(key(2), alias);
        let mut lambdas = GenMap::with_capacity_pow2(16);
        lambdas.insert((root, 7), alias);
        let empty = GenMap::with_capacity_pow2(16);
        let mut collect = |tc: &mut TcState<'_>, apps: &mut AppMemo| {
            let kept = gc.collect_with_roots(
                tc, &EvalState::ReturnVal(root), &mut [], &empty, &empty,
                None, Some(apps), &[], Some(&mut lambdas), None,
            );
            assert_eq!(kept, 0);
        };
        // Writes, then a hit, each preserve the full reachable result graph.
        collect(&mut tc, &mut apps);
        assert_eq!(apps.get_prehashed(&key(1)), Some(&result));
        collect(&mut tc, &mut apps);
        assert!(!tc.nbe.reuse_slots().vals.contains(&child.0));
        assert!(!tc.nbe.reuse_slots().spines.contains(&spine.0));
        assert_eq!(apps.get_prehashed(&key(3)), None);

        // A miss alone must not keep it alive. The second result is
        // reachable through the lambda memo after the fixed point.
        collect(&mut tc, &mut apps);
        assert_eq!(apps.generation(), generation);
        assert!(tc.nbe.reuse_slots().vals.contains(&result.0));
        assert!(tc.nbe.reuse_slots().vals.contains(&child.0));
        assert!(tc.nbe.reuse_slots().spines.contains(&spine.0));
        assert!(!tc.nbe.reuse_slots().vals.contains(&alias.0));
        let a = tc.nbe.alloc_val(NbeVal::LitNatSmall(70));
        let b = tc.nbe.alloc_val(NbeVal::LitNatSmall(71));
        assert!([a, b].contains(&result));
        assert_eq!(apps.get_prehashed(&key(1)), None);
        assert_eq!(apps.get_prehashed(&key(2)), Some(&alias));
        apps.insert_prehashed(key(1), b);
        collect(&mut tc, &mut apps);
        assert_eq!(apps.get_prehashed(&key(1)), Some(&b));
        tc.nbe.end_reuse_scope(scope);
    }

    #[test]
    fn ephemeron_val_app_memo_and_lam_nat_memo_gc() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let scope = tc.nbe.begin_reuse_scope();
        let mut gc = Collector::new(&tc);

        let live_key_val = tc.nbe.alloc_val(NbeVal::LitNatSmall(10));
        let dead_key_val = tc.nbe.alloc_val(NbeVal::LitNatSmall(11));
        let live_app_res = tc.nbe.alloc_val(NbeVal::LitNatSmall(100));
        let dead_app_res = tc.nbe.alloc_val(NbeVal::LitNatSmall(101));

        let live_lam_val = tc.nbe.alloc_val(NbeVal::LitNatSmall(20));
        let dead_lam_val = tc.nbe.alloc_val(NbeVal::LitNatSmall(21));
        let live_lam_res = tc.nbe.alloc_val(NbeVal::LitNatSmall(200));
        let dead_lam_res = tc.nbe.alloc_val(NbeVal::LitNatSmall(201));

        let frame_app_key_val = tc.nbe.alloc_val(NbeVal::LitNatSmall(30));
        let frame_lam_val = tc.nbe.alloc_val(NbeVal::LitNatSmall(31));

        let mk_app_key = |v: ValId| ValAppMemoKey {
            name: NameId::ANONYMOUS,
            levels: EMPTY_LEVEL_SLICE,
            arity: 1,
            args: [
                SmallValKey::Leaf(SmallValLeaf::Val(v)),
                SmallValKey::Unused,
                SmallValKey::Unused,
                SmallValKey::Unused,
            ],
        };
        let live_app_key = mk_app_key(live_key_val);
        let dead_app_key = mk_app_key(dead_key_val);
        let active_frame_key = mk_app_key(frame_app_key_val);

        let mut val_app_memo = AppMemo::new(16, 128);
        val_app_memo.insert_prehashed(Prehashed::new(live_app_key), live_app_res);
        val_app_memo.insert_prehashed(Prehashed::new(dead_app_key), dead_app_res);

        let mut lam_nat_memo = GenMap::with_capacity_pow2(16);
        lam_nat_memo.insert((live_lam_val, 7), live_lam_res);
        lam_nat_memo.insert((dead_lam_val, 7), dead_lam_res);

        let root_spine = tc.nbe.alloc_spine(NbeSpine {
            arg: live_key_val,
            prev: EMPTY_SPINE,
        });
        let state = EvalState::ApplySpine {
            val: live_lam_val,
            spine: root_spine,
            spine_len: 1,
        };
        let mut frames = [WhnfFrame::MemoLamNat {
            lam_val: frame_lam_val,
            arg_nat: 5u64.to_ne_bytes(),
            prev_expr: ExprId(u32::MAX),
        }];
        let empty = GenMap::with_capacity_pow2(16);
        let kept = gc.collect_with_roots(
            &mut tc,
            &state,
            &mut frames,
            &empty,
            &empty,
            None,
            Some(&mut val_app_memo),
            &[Prehashed::new(active_frame_key)],
            Some(&mut lam_nat_memo),
            None,
        );

        assert_eq!(kept, frames.len());
        assert_eq!(val_app_memo.get_prehashed(&Prehashed::new(live_app_key)), Some(&live_app_res));
        assert_eq!(val_app_memo.get_prehashed(&Prehashed::new(dead_app_key)), None);
        assert_eq!(lam_nat_memo.get(&(live_lam_val, 7)), Some(&live_lam_res));
        assert_eq!(lam_nat_memo.get(&(dead_lam_val, 7)), None);

        let recycled = &tc.nbe.reuse_slots().vals;
        for kept in [
            live_key_val,
            live_app_res,
            live_lam_val,
            live_lam_res,
            frame_app_key_val,
            frame_lam_val,
        ] {
            assert!(!recycled.contains(&kept.0), "live handle {:?} was recycled", kept);
        }
        for dropped in [dead_key_val, dead_app_res, dead_lam_val, dead_lam_res] {
            assert!(recycled.contains(&dropped.0), "dead handle {:?} was not recycled", dropped);
        }
        tc.nbe.end_reuse_scope(scope);
    }
}
