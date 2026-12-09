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

// One bit per suffix slot. Padding bits are permanently marked so sweeping
// whole words cannot manufacture a free handle beyond the end of an arena.
struct MarkBits {
    words: Vec<u64>,
    len: usize,
}

impl MarkBits {
    fn new(len: usize) -> Self {
        let mut words = vec![0; len.div_ceil(64)];
        if !len.is_multiple_of(64) { *words.last_mut().unwrap() = u64::MAX << (len % 64); }
        Self { words, len }
    }

    #[inline]
    fn claim(&mut self, index: usize) -> bool {
        assert!(index < self.len, "GC suffix handle out of bounds");
        let word = &mut self.words[index / 64];
        let bit = 1u64 << (index % 64);
        let unseen = *word & bit == 0;
        *word |= bit;
        unseen
    }

    fn dead_indices(&self) -> impl Iterator<Item = usize> + '_ {
        self.words.iter().enumerate().flat_map(|(index, &word)| {
            let mut dead = !word;
            std::iter::from_fn(move || {
                if dead == 0 { return None; }
                let bit = dead.trailing_zeros() as usize;
                dead &= dead - 1;
                Some(index * 64 + bit)
            })
        })
    }

    #[cold]
    #[inline(never)]
    fn write_free_handles(&self, floor: usize, free: &mut Vec<u32>) {
        free.clear();
        let count = self.words.iter().map(|word| (!word).count_ones() as usize).sum();
        // The first collection already knows its exact number of holes.
        // Avoid repeated growth and a power-of-two over-allocation, while
        // retaining geometric growth for later collections in this scope.
        if free.capacity() == 0 { free.reserve_exact(count); } else { free.reserve(count); }
        let mut partial = [0u32; 64];
        for (index, &word) in self.words.iter().enumerate() {
            let mut dead = !word;
            if dead == 0 { continue; }
            let base = floor + index * 64;
            if dead == u64::MAX {
                // Range + map has an exact length: Vec reserves once and
                // fills a whole word without a capacity check per free ID.
                free.extend((0..64).map(|bit| (base + bit) as u32));
            } else {
                let n = dead.count_ones() as usize;
                for id in &mut partial[..n] {
                    *id = (base + dead.trailing_zeros() as usize) as u32;
                    dead &= dead - 1;
                }
                free.extend_from_slice(&partial[..n]);
            }
        }
    }
}

// Mark before enqueueing: sentinels, protected prefixes and repeated graph
// edges never occupy the worklist. Every queued node is visited exactly once.
struct MarkWork {
    floor: TypedBumpMark,
    big_floor: usize,
    vals: MarkBits,
    envs: MarkBits,
    spines: MarkBits,
    bigs: MarkBits,
    // Environment/spine predecessor chains are traced at discovery. Only
    // value edges branch back into the graph, so the frontier needs no tag.
    pending: Vec<ValId>,
    #[cfg(test)]
    queued_nodes: usize,
}

impl MarkWork {
    fn new(tc: &TcState<'_>, floor: TypedBumpMark, big_floor: usize) -> Self {
        Self { floor, big_floor,
            vals: MarkBits::new(tc.nbe.vals.len() - floor.vals),
            envs: MarkBits::new(tc.nbe.envs.len() - floor.envs),
            spines: MarkBits::new(tc.nbe.spines.len() - floor.spines),
            bigs: MarkBits::new(tc.scratch.big_nats.len() - big_floor),
            pending: Vec::new(),
            #[cfg(test)] queued_nodes: 0,
        }
    }

    #[inline]
    fn mark_val(&mut self, id: ValId) {
        if (id.0 as usize) < self.floor.vals { return; }
        if self.vals.claim(id.0 as usize - self.floor.vals) {
            self.pending.push(id);
            #[cfg(test)] { self.queued_nodes += 1; }
        }
    }

    #[inline]
    fn claim_env(&mut self, id: EnvId) -> bool {
        id != EMPTY_ENV && (id.0 as usize) >= self.floor.envs
            && self.envs.claim(id.0 as usize - self.floor.envs)
    }

    #[inline]
    fn mark_env(&mut self, tc: &TcState<'_>, mut id: EnvId) {
        while self.claim_env(id) {
            let frame = tc.nbe.get_env(id);
            self.mark_val(frame.val);
            id = frame.prev;
        }
    }

    #[inline]
    fn claim_spine(&mut self, id: SpineId) -> bool {
        id != EMPTY_SPINE && (id.0 as usize) >= self.floor.spines
            && self.spines.claim(id.0 as usize - self.floor.spines)
    }

    #[inline]
    fn mark_spine(&mut self, tc: &TcState<'_>, mut id: SpineId) {
        while self.claim_spine(id) {
            let frame = tc.nbe.get_spine(id);
            self.mark_val(frame.arg);
            id = frame.prev;
        }
    }

    fn mark_big(&mut self, id: u32) {
        if (id as usize) >= self.big_floor { self.bigs.claim(id as usize - self.big_floor); }
    }
}

#[cfg(test)]
#[derive(Debug)]
pub(super) struct CollectionSample {
    pub prefix_protected: usize,
    pub prefix_scanned: usize,
    pub suffix_slots: usize,
    pub live_slots: usize,
    pub used_limb_bytes_before: u64,
    pub queued_nodes: usize,
    pub worklist_capacity: usize,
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

pub(super) struct Collector {
    floor: TypedBumpMark,
    big_floor: usize,
    last: u64,
    budget: u64,
    mutation_start: usize,
    last_big_bytes: u64,
    big_budget: u64,
}

impl Collector {
    pub(super) fn new(tc: &TcState<'_>) -> Self {
        Self { floor: tc.nbe.mark(), big_floor: tc.scratch.big_nats.len(),
            last: tc.nbe.allocations(), budget: 65_536,
            mutation_start: tc.nbe.mutation_mark(),
            last_big_bytes: tc.scratch.big_nat_allocated_bytes,
            big_budget: MIN_BIG_BUDGET }
    }

    #[inline]
    pub(super) fn due(&self, tc: &TcState<'_>) -> bool {
        let nodes_due = tc.nbe.allocations().wrapping_sub(self.last) >= self.budget;
        let bytes_due = tc.scratch.big_nat_allocated_bytes.wrapping_sub(self.last_big_bytes) >= self.big_budget;
        #[cfg(test)]
        let bytes_due = bytes_due && !NODE_ONLY_REFERENCE.with(|v| v.get());
        nodes_due || bytes_due
    }

    #[cold]
    #[inline(never)]
    pub(super) fn collect(
        &mut self,
        tc: &mut TcState<'_>,
        state: &EvalState,
        frames: &[WhnfFrame],
        fvars: &GenMap<u64, ValId>,
        closed: &GenMap<u64, ValId>,
    ) {
        let mut marks = MarkWork::new(tc, self.floor, self.big_floor);
        #[cfg(test)]
        let limb_bytes_before = tc.scratch.big_nats.iter().map(|n| n.bits().div_ceil(64) * 8).sum();
        // An unchanged prefix can only refer to older prefix nodes. Trace the
        // current payload of every old value written since this invocation,
        // including writes propagated by nested evaluators. Prefix links are
        // not followed: each changed prefix value is an independent root.
        for &id in tc.nbe.prefix_writes_since(self.mutation_start) {
            if (id.0 as usize) < self.floor.vals {
                trace_value(tc, tc.nbe.get_val(id), &mut marks);
            }
        }
        match state {
            EvalState::EvalExpr { expr: _, env, env_len: _, lp: _, la: _, spine, spine_len: _ } => {
                marks.mark_env(tc, *env);
                marks.mark_spine(tc, *spine);
            }
            EvalState::ApplySpine { val, spine, spine_len: _ } => {
                marks.mark_val(*val);
                marks.mark_spine(tc, *spine);
            }
            EvalState::ApplyConst { name: _, const_ls: _, spine, spine_len: _ }
            | EvalState::DeltaUnfold { name: _, const_ls: _, spine, spine_len: _ } => {
                marks.mark_spine(tc, *spine);
            }
            EvalState::ReturnVal(val) => marks.mark_val(*val),
        }
        // Deliberately list every field: upstream additions require a root audit.
        for frame in frames {
            match frame {
                WhnfFrame::MemoThunk { thunk_val, spine, spine_len: _, prev_delta: _ } => {
                    marks.mark_val(*thunk_val);
                    marks.mark_spine(tc, *spine);
                }
                WhnfFrame::MemoFVar { fvar: _, delta_used: _, spine, spine_len: _ }
                | WhnfFrame::MemoClosedExpr { expr: _, delta_used: _, spine, spine_len: _ }
                | WhnfFrame::ReduceProj { struct_name: _, field_idx: _, spine, spine_len: _, prev_delta: _ }
                | WhnfFrame::StringExpandProj { struct_name: _, field_idx: _, spine, spine_len: _, prev_delta: _ } => {
                    marks.mark_spine(tc, *spine);
                }
                WhnfFrame::NatSucc { const_ls: _, trailing: _, prev_delta: _ } => {}
                WhnfFrame::NatBinOp1 { op: _, name: _, const_ls: _, other_arg,
                    arg1_first: _, trailing: _, prev_delta: _ } => {
                    marks.mark_val(*other_arg);
                }
                WhnfFrame::NatBinOp2 { op: _, name: _, const_ls: _, first_nat, first_val,
                    arg1_first: _, trailing: _, prev_delta: _ } => {
                    marks.mark_val(*first_val);
                    if let NatArg::Big(id) = first_nat {
                        marks.mark_big(*id);
                    }
                }
                WhnfFrame::QuotReduce { kind: _, name: _, const_ls: _, args: _, prev_delta: _ }
                | WhnfFrame::RecursorMajor { name: _, const_ls: _, args: _, major_idx: _, prev_delta: _ }
                | WhnfFrame::StringExpandRec { rec_name: _, const_ls: _, args: _, major_idx: _, prev_delta: _ } => {}
            }
        }
        // Frames borrow ValSliceRefs from this stack buffer. Include the whole
        // live buffer, including any slices owned by suspended outer evaluators.
        for &id in &tc.scratch.val_buf { marks.mark_val(id); }
        for &id in fvars.values_current() { marks.mark_val(id); }
        for &id in closed.values_current() { marks.mark_val(id); }
        while let Some(id) = marks.pending.pop() {
            trace_value(tc, tc.nbe.get_val(id), &mut marks);
        }
        #[cfg(test)]
        let queued_nodes = marks.queued_nodes;
        #[cfg(test)]
        let worklist_capacity = marks.pending.capacity();
        let MarkWork { vals, envs, spines, bigs, .. } = marks;
        // Rebuild each free set, including holes left from a previous collection.
        // Handles of live nodes never change, preserving thunk and cache identity.
        // NbE nodes are Copy and own no heap payload. Do not scrub dead nodes:
        // tracing only follows marked reachable nodes, and allocation overwrites
        // the entire slot before publishing a recycled handle. Leaving obsolete
        // handles in unreachable slots avoids writes across the much larger node
        // arenas. Cold BigUint slots below still need their heap limbs released.
        let free = tc.nbe.reuse_slots();
        vals.write_free_handles(self.floor.vals, &mut free.vals);
        envs.write_free_handles(self.floor.envs, &mut free.envs);
        spines.write_free_handles(self.floor.spines, &mut free.spines);
        tc.scratch.big_nat_free.clear();
        for i in bigs.dead_indices() {
            let i = i + self.big_floor;
            // Release the limbs as well as recycling the cold handle.
            tc.scratch.big_nats[i] = BigUint::default();
            tc.scratch.big_nat_free.push(i as u32);
        }
        // The rebuilt lists contain exactly the unmarked suffix handles.
        // Derive the live count without scanning the marks a second time.
        let free = tc.nbe.reuse_slots();
        let live = vals.len + envs.len + spines.len
            - free.vals.len() - free.envs.len() - free.spines.len();
        #[cfg(test)]
        SAMPLES.with(|s| s.borrow_mut().push(CollectionSample {
            prefix_protected: self.floor.vals + self.floor.envs + self.floor.spines,
            prefix_scanned: tc.nbe.prefix_writes_since(self.mutation_start).iter()
                .filter(|id| (id.0 as usize) < self.floor.vals).count(),
            suffix_slots: vals.len + envs.len + spines.len,
            live_slots: live,
            used_limb_bytes_before: limb_bytes_before,
            queued_nodes,
            worklist_capacity,
        }));
        self.budget = 65_536.max((live as u64).saturating_mul(2));
        // Live cold values can be large even when there are very few nodes.
        // Account for their payload in allocation pressure, independently of
        // the node budget. Do not count the suspended caller's protected data.
        let live_big_bytes = tc.scratch.big_nats[self.big_floor..].iter()
            .map(|n| n.bits().div_ceil(64).saturating_mul(8)).sum::<u64>();
        self.big_budget = MIN_BIG_BUDGET.max(live_big_bytes.saturating_mul(2));
        self.last_big_bytes = tc.scratch.big_nat_allocated_bytes;
        self.last = tc.nbe.allocations();
    }
}

fn trace_value(tc: &TcState<'_>, value: &NbeVal, marks: &mut MarkWork) {
    match value {
        NbeVal::Lam { binder_name: _, binder_info: _, domain_ty: _, body: _, env,
            level_params: _, level_args: _ }
        | NbeVal::Pi { binder_name: _, binder_info: _, domain_ty: _, body: _, env,
            level_params: _, level_args: _ }
        | NbeVal::Thunk { expr: _, env, level_params: _, level_args: _ } => marks.mark_env(tc, *env),
        NbeVal::ConstLazy { name: _, levels: _, spine }
        | NbeVal::NeutralFVar { fvar: _, spine }
        | NbeVal::NeutralBVar { idx: _, spine } => marks.mark_spine(tc, *spine),
        NbeVal::NeutralProj { struct_name: _, field_idx: _, struct_val, spine } => {
            marks.mark_val(*struct_val);
            marks.mark_spine(tc, *spine);
        }
        NbeVal::LitNatBig(id) => marks.mark_big(*id),
        NbeVal::Sort(_) | NbeVal::LitNatSmall(_) | NbeVal::LitStr(_) => {},
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::intern::GlobalArena;

    #[test]
    fn packed_marks_cover_empty_partial_and_full_words_without_padding_handles() {
        for len in [0, 1, 7, 8, 63, 64, 65, 127, 128, 129, 1001] {
            let mut marks = MarkBits::new(len);
            assert_eq!(marks.dead_indices().collect::<Vec<_>>(), (0..len).collect::<Vec<_>>());
            for i in (0..len).step_by(3) {
                assert!(marks.claim(i));
                assert!(!marks.claim(i));
            }
            assert_eq!(marks.dead_indices().collect::<Vec<_>>(),
                (0..len).filter(|i| i % 3 != 0).collect::<Vec<_>>());
            for floor in [0, 37, u32::MAX as usize - len.saturating_sub(1)] {
                let expected: Vec<u32> = (0..len).filter(|i| i % 3 != 0).map(|i| (floor + i) as u32).collect();
                let mut free = vec![u32::MAX; 19];
                marks.write_free_handles(floor, &mut free);
                assert_eq!(free, expected);
                // Rebuilding replaces stale holes rather than appending.
                marks.write_free_handles(floor, &mut free);
                assert_eq!(free, expected);
            }
            for i in 0..len { marks.claim(i); }
            assert_eq!(marks.dead_indices().next(), None);
        }
        let marks = MarkBits::new(1_048_576);
        assert_eq!(marks.words.len() * std::mem::size_of::<u64>(), 131_072);
        let mut free = Vec::new();
        marks.write_free_handles(37, &mut free);
        assert_eq!(free, (37..37 + 1_048_576).collect::<Vec<_>>());
    }

    #[test]
    fn dense_alias_roots_queue_each_reachable_node_once() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let scope = tc.nbe.begin_reuse_scope();
        let mut gc = Collector::new(&tc);
        let value = tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        let spine = tc.nbe.alloc_spine(NbeSpine { arg: value, prev: EMPTY_SPINE });
        let root = tc.nbe.alloc_val(NbeVal::NeutralProj {
            struct_name: NameId::ANONYMOUS, field_idx: 0, struct_val: value, spine,
        });
        let dead = tc.nbe.alloc_val(NbeVal::Sort(LevelId(1)));
        tc.scratch.val_buf.resize(10_000, root);
        let empty = GenMap::with_capacity_pow2(16);
        take_samples();
        gc.collect(&mut tc, &EvalState::ReturnVal(root), &[], &empty, &empty);
        let sample = take_samples().pop().unwrap();
        assert_eq!(sample.live_slots, 3);
        assert_eq!(sample.queued_nodes, 2, "only the two distinct values need queue entries");
        assert!(sample.worklist_capacity < 100, "worklist memory must not scale with 10000 alias roots");
        assert_eq!(tc.nbe.reuse_slots().vals, vec![dead.0]);
        assert!(tc.nbe.reuse_slots().spines.is_empty());
        assert_eq!(tc.nbe.get_spine(spine).arg, value);
        tc.nbe.end_reuse_scope(scope);
    }

    #[test]
    fn shared_env_and_spine_chains_are_walked_without_queueing_every_link() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let scope = tc.nbe.begin_reuse_scope();
        let mut gc = Collector::new(&tc);
        let value = tc.nbe.alloc_val(NbeVal::LitNatSmall(17));
        let (mut env, mut spine) = (EMPTY_ENV, EMPTY_SPINE);
        let (mut shared_env, mut shared_spine) = (EMPTY_ENV, EMPTY_SPINE);
        for len in 1..=1024 {
            env = tc.nbe.alloc_env(NbeEnvFrame { val: value, prev: env, len });
            spine = tc.nbe.alloc_spine(NbeSpine { arg: value, prev: spine });
            if len == 512 { (shared_env, shared_spine) = (env, spine); }
        }
        let mut roots = Vec::new();
        for (env, spine) in [(env, spine), (shared_env, shared_spine)] {
            let thunk = tc.nbe.alloc_val(NbeVal::Thunk {
                expr: ExprId(0), env, level_params: EMPTY_LEVEL_SLICE, level_args: EMPTY_LEVEL_SLICE,
            });
            roots.push(tc.nbe.alloc_val(NbeVal::NeutralProj {
                struct_name: NameId::ANONYMOUS, field_idx: 0, struct_val: thunk, spine,
            }));
        }
        tc.scratch.val_buf.push(roots[1]);
        let empty = GenMap::with_capacity_pow2(16);
        take_samples();
        gc.collect(&mut tc, &EvalState::ReturnVal(roots[0]), &[], &empty, &empty);
        let sample = take_samples().pop().unwrap();
        assert_eq!(sample.live_slots, 2 * 1024 + 5);
        assert_eq!(sample.queued_nodes, 5, "environment/spine links never enter the value frontier");
        assert!(sample.worklist_capacity < 100);
        assert!(tc.nbe.reuse_slots().vals.is_empty());
        assert!(tc.nbe.reuse_slots().envs.is_empty());
        assert!(tc.nbe.reuse_slots().spines.is_empty());
        // Visit a shared tail again with the full heads already queued as roots.
        tc.scratch.val_buf.push(roots[0]);
        gc.collect(&mut tc, &EvalState::ReturnVal(roots[1]), &[], &empty, &empty);
        assert!(tc.nbe.reuse_slots().envs.is_empty());
        assert!(tc.nbe.reuse_slots().spines.is_empty());
        tc.nbe.end_reuse_scope(scope);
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
            gc.collect(&mut tc, &EvalState::ReturnVal(root), &[], &cache, &cache);
            assert!(matches!(tc.nbe.get_val(root), NbeVal::LitNatSmall(7)));
        }
        let samples = take_samples();
        assert_eq!(samples.len(), 4);
        for sample in &samples {
            assert_eq!(sample.prefix_protected, 1_000_000);
            assert_eq!(sample.prefix_scanned, 0);
            assert_eq!(sample.live_slots, 1);
            assert!(sample.suffix_slots <= 65_537);
        }
        println!("SMALL_LIVE_SUFFIX collections={} samples={samples:?}", samples.len());
        tc.nbe.end_reuse_scope(previous);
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
            expr: ExprId(0), env: frame, level_params: EMPTY_LEVEL_SLICE, level_args: EMPTY_LEVEL_SLICE,
        };
        let cache = GenMap::with_capacity_pow2(16);
        inner.collect(&mut tc, &EvalState::ReturnVal(outer_local), &[], &cache, &cache);
        assert!(!tc.nbe.reuse_slots().vals.contains(&value.0));
        tc.nbe.end_reuse_scope(inner_scope);
        for _ in 0..2 {
            outer.collect(&mut tc, &EvalState::ReturnVal(outer_local), &[], &cache, &cache);
            assert!(!tc.nbe.reuse_slots().vals.contains(&value.0));
            assert!(!tc.nbe.reuse_slots().envs.contains(&frame.0));
        }
        assert!(matches!(tc.nbe.get_val(value), NbeVal::LitNatSmall(23)));
        tc.nbe.end_reuse_scope(outer_scope);
        assert_eq!(tc.nbe.mutation_mark(), 0);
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
            expr: ExprId(0), env, level_params: EMPTY_LEVEL_SLICE, level_args: EMPTY_LEVEL_SLICE,
        };
        let arg = tc.nbe.alloc_val(NbeVal::Sort(LevelId(2)));
        let spine = tc.nbe.alloc_spine(NbeSpine { arg, prev: EMPTY_SPINE });
        let projected = tc.nbe.alloc_val(NbeVal::NeutralProj {
            struct_name: NameId::ANONYMOUS, field_idx: 0, struct_val: prefix, spine,
        });
        let cached = tc.nbe.alloc_val(NbeVal::Sort(LevelId(3)));
        let in_frame = tc.nbe.alloc_val(NbeVal::Sort(LevelId(4)));
        let buffered = tc.nbe.alloc_val(NbeVal::Sort(LevelId(6)));
        let dead = tc.nbe.alloc_val(NbeVal::Sort(LevelId(5)));
        let dead_env = tc.nbe.alloc_env(NbeEnvFrame { val: dead, prev: EMPTY_ENV, len: 1 });
        let dead_spine = tc.nbe.alloc_spine(NbeSpine { arg: dead, prev: EMPTY_SPINE });
        tc.scratch.val_buf.push(buffered);
        let frames = vec![WhnfFrame::NatBinOp1 {
            op: NativeNatBinOp::Add, name: NameId::ANONYMOUS, const_ls: EMPTY_LEVEL_SLICE,
            other_arg: in_frame, arg1_first: false, trailing: ValSliceRef { start: 0, len: 1 }, prev_delta: DeltaMode::Off,
        }];
        let mut closed = GenMap::with_capacity_pow2(16);
        closed.insert(closed_memo_key(ExprId(1), DeltaMode::Off), dead);
        closed.clear_o1();
        closed.insert(closed_memo_key(ExprId(0), DeltaMode::Off), cached);
        let state = EvalState::ReturnVal(projected);
        gc.collect(&mut tc, &state, &frames, &GenMap::with_capacity_pow2(16), &closed);
        assert_eq!(tc.nbe.reuse_slots().vals, vec![dead.0]);
        assert_eq!(tc.nbe.reuse_slots().envs, vec![dead_env.0]);
        assert_eq!(tc.nbe.reuse_slots().spines, vec![dead_spine.0]);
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
        let first_val = tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        let frames = [WhnfFrame::NatBinOp2 {
            op: NativeNatBinOp::Add, name: NameId::ANONYMOUS,
            const_ls: EMPTY_LEVEL_SLICE, first_nat: NatArg::Big(framed),
            first_val, arg1_first: true, trailing: EMPTY_VAL_SLICE,
            prev_delta: DeltaMode::Off,
        }];
        gc.collect(&mut tc, &EvalState::ReturnVal(value), &frames,
            &GenMap::with_capacity_pow2(16), &GenMap::with_capacity_pow2(16));
        assert_eq!(tc.scratch.big_nat_free, vec![unused]);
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
            if tc.scratch.big_nats[*id as usize] == &large + 1u64));
        // Retired Copy nodes can retain obsolete links, including cold handles.
        // A later collection must not follow those unreachable links or retain
        // their heap limbs. Repeating without allocation also covers old holes.
        for _ in 0..2 {
            gc.collect(&mut tc, &EvalState::ReturnVal(first_val), &[],
                &GenMap::with_capacity_pow2(16), &GenMap::with_capacity_pow2(16));
            assert!(tc.scratch.big_nats[gc.big_floor..].iter().all(|n| n.bits() == 0));
            assert!(tc.nbe.reuse_slots().vals.contains(&value.0));
            assert_eq!(tc.scratch.big_nats[prefix as usize], large);
        }
    }

    #[test]
    fn nested_reuse_scopes_do_not_allocate_below_inner_rollback_mark() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let outer = tc.nbe.begin_reuse_scope();
        let mut gc = Collector::new(&tc);
        let root = tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO));
        let dead = tc.nbe.alloc_val(NbeVal::Sort(LevelId(1)));
        gc.collect(&mut tc, &EvalState::ReturnVal(root), &[], &GenMap::with_capacity_pow2(16), &GenMap::with_capacity_pow2(16));
        let mark = tc.nbe.mark();
        let inner = tc.nbe.begin_reuse_scope();
        let inside = tc.nbe.alloc_val(NbeVal::Sort(LevelId(2)));
        assert_eq!(inside.0 as usize, mark.vals);
        tc.nbe.end_reuse_scope(inner);
        tc.nbe.rollback(mark);
        assert_eq!(tc.nbe.alloc_val(NbeVal::Sort(LevelId(3))), dead);
        tc.nbe.end_reuse_scope(outer);
    }
}
