//! Invocation-local tracing and stable-handle reuse for transient NbE nodes.
//!
//! Collection runs only between evaluator states, never while Rust locals hold
//! unregistered handles. Every node predating the invocation is conservatively
//! rooted: this protects suspended outer evaluators, readback and their caches.
//! Universe slices and expression IDs are not reclaimed. Cold BigUint slots
//! follow the same invocation boundary and are traced through values/frames.

use super::*;
use crate::arena::scratch::TypedBumpMark;

enum Root {
    Val(ValId),
    Env(EnvId),
    Spine(SpineId),
}

pub(super) struct Collector {
    floor: TypedBumpMark,
    big_floor: usize,
    last: u64,
    budget: u64,
}

impl Collector {
    pub(super) fn new(tc: &TcState<'_>) -> Self {
        Self { floor: tc.nbe.mark(), big_floor: tc.scratch.big_nats.len(),
            last: tc.nbe.allocations(), budget: 65_536 }
    }

    #[inline]
    pub(super) fn due(&self, tc: &TcState<'_>) -> bool {
        tc.nbe.allocations().wrapping_sub(self.last) >= self.budget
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
        let mut vals = vec![false; tc.nbe.vals.len()];
        let mut envs = vec![false; tc.nbe.envs.len()];
        let mut spines = vec![false; tc.nbe.spines.len()];
        let mut bigs = vec![false; tc.scratch.big_nats.len()];
        bigs[..self.big_floor].fill(true);
        let mut pending = Vec::new();
        pending.extend((0..self.floor.vals).map(|i| Root::Val(ValId(i as u32))));
        pending.extend((0..self.floor.envs).map(|i| Root::Env(EnvId(i as u32))));
        pending.extend((0..self.floor.spines).map(|i| Root::Spine(SpineId(i as u32))));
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
        for frame in frames {
            match frame {
                WhnfFrame::MemoThunk { thunk_val, spine, .. } => {
                    pending.push(Root::Val(*thunk_val));
                    pending.push(Root::Spine(*spine));
                }
                WhnfFrame::MemoFVar { spine, .. }
                | WhnfFrame::MemoClosedExpr { spine, .. }
                | WhnfFrame::ReduceProj { spine, .. }
                | WhnfFrame::StringExpandProj { spine, .. } => {
                    pending.push(Root::Spine(*spine));
                }
                WhnfFrame::NatSucc { .. } => {}
                WhnfFrame::NatBinOp1 { other_arg, .. } => {
                    pending.push(Root::Val(*other_arg));
                }
                WhnfFrame::NatBinOp2 { first_val, first_nat, .. } => {
                    pending.push(Root::Val(*first_val));
                    if let NatArg::Big(id) = first_nat {
                        bigs[*id as usize] = true;
                    }
                }
                WhnfFrame::QuotReduce { .. }
                | WhnfFrame::RecursorMajor { .. }
                | WhnfFrame::StringExpandRec { .. } => {}
            }
        }
        // Frames borrow ValSliceRefs from this stack buffer. Include the whole
        // live buffer, including any slices owned by suspended outer evaluators.
        pending.extend(tc.scratch.val_buf.iter().copied().map(Root::Val));
        pending.extend(fvars.values_current().copied().map(Root::Val));
        pending.extend(closed.values_current().copied().map(Root::Val));
        while let Some(root) = pending.pop() {
            match root {
                Root::Val(id) => {
                    if std::mem::replace(&mut vals[id.0 as usize], true) { continue; }
                    match tc.nbe.get_val(id) {
                        NbeVal::Lam { env, .. } | NbeVal::Pi { env, .. }
                        | NbeVal::Thunk { env, .. } => pending.push(Root::Env(*env)),
                        NbeVal::ConstLazy { spine, .. } | NbeVal::NeutralFVar { spine, .. }
                        | NbeVal::NeutralBVar { spine, .. } => pending.push(Root::Spine(*spine)),
                        NbeVal::NeutralProj { struct_val, spine, .. } => {
                            pending.push(Root::Val(*struct_val));
                            pending.push(Root::Spine(*spine));
                        }
                        NbeVal::LitNatBig(id) => bigs[*id as usize] = true,
                        NbeVal::Sort(_) | NbeVal::LitNatSmall(_) | NbeVal::LitStr(_) => {},
                    }
                }
                Root::Env(id) => {
                    if id == EMPTY_ENV || std::mem::replace(&mut envs[id.0 as usize], true) { continue; }
                    let frame = tc.nbe.get_env(id);
                    pending.push(Root::Val(frame.val));
                    pending.push(Root::Env(frame.prev));
                }
                Root::Spine(id) => {
                    if id == EMPTY_SPINE || std::mem::replace(&mut spines[id.0 as usize], true) { continue; }
                    let frame = tc.nbe.get_spine(id);
                    pending.push(Root::Val(frame.arg));
                    pending.push(Root::Spine(frame.prev));
                }
            }
        }
        // Rebuild each free set, including holes left from a previous collection.
        // Handles of live nodes never change, preserving thunk and cache identity.
        tc.nbe.reuse_slots().vals.clear();
        tc.nbe.reuse_slots().envs.clear();
        tc.nbe.reuse_slots().spines.clear();
        for (i, live) in vals.iter().enumerate().skip(self.floor.vals) {
            if !live {
                *tc.nbe.vals.get_mut(i as u32) = NbeVal::Sort(LevelId::ZERO);
                tc.nbe.reuse_slots().vals.push(i as u32);
            }
        }
        for (i, live) in envs.iter().enumerate().skip(self.floor.envs) {
            if !live {
                *tc.nbe.envs.get_mut(i as u32) = NbeEnvFrame::default();
                tc.nbe.reuse_slots().envs.push(i as u32);
            }
        }
        for (i, live) in spines.iter().enumerate().skip(self.floor.spines) {
            if !live {
                *tc.nbe.spines.get_mut(i as u32) = NbeSpine::default();
                tc.nbe.reuse_slots().spines.push(i as u32);
            }
        }
        tc.scratch.big_nat_free.clear();
        for (i, live) in bigs.iter().enumerate().skip(self.big_floor) {
            if !live {
                // Release the limbs as well as recycling the cold handle.
                tc.scratch.big_nats[i] = BigUint::default();
                tc.scratch.big_nat_free.push(i as u32);
            }
        }
        let live = vals.iter().skip(self.floor.vals).filter(|&&x| x).count()
            + envs.iter().skip(self.floor.envs).filter(|&&x| x).count()
            + spines.iter().skip(self.floor.spines).filter(|&&x| x).count();
        self.budget = 65_536.max((live as u64).saturating_mul(2));
        self.last = tc.nbe.allocations();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::intern::GlobalArena;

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
