//! Definitional Equality Engine (`is_def_eq`):
//! Value-Level NbE (`is_def_eq_val`) with Local Structural Hash-Consing, Proof Irrelevance,
//! Cheap-First Spine, Lazy Delta, Lam-Eta, Structure-Eta, and Native Nat & Str Literals.
//! 100% iterative explicit-stack engine (zero `is_def_eq` OS stack recursion).
//! OWNER: Role 2 (`nbe-defeq`).

use crate::arena::scratch::GenMap;
use crate::kernel::expr_pool::ExprPool;
use crate::kernel::whnf::{
    self, unwrap_app_spine_into, DeltaMode, LevelSliceId, LevelSubstId, NbeVal, EMPTY_ENV,
    EMPTY_LEVEL_SUBST, EMPTY_SPINE,
};
use crate::kernel::{infer, ExprStore, KernelEnv, LocalCtx, TcState};
use crate::sched::ClosedExprId;
use crate::types::{
    expr_flags, BinderInfo, ColdBinder, Decl, DefinitionSafety, EnvId, ExprId, ExprTag, FVarId,
    KernelError, LevelId, NameId, QuotKind, ReducibilityHints, SpineId, ValId,
};
use num_bigint::BigUint;
use num_traits::ToPrimitive;

pub fn is_def_eq_with_levels<'a>(
    _env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    l1: LevelId,
    l2: LevelId,
) -> bool {
    tc.pool.levels.is_equiv(l1, l2)
}

#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
pub(crate) struct PairSliceRef {
    pub(crate) start: u32,
    pub(crate) len: u32,
}

const EMPTY_PAIR_SLICE: PairSliceRef = PairSliceRef { start: 0, len: 0 };

#[derive(Debug)]
pub(crate) struct DefEqValScratch {
    stack: Vec<DefEqValFrame>,
    /// Exact order-independent `(min(v1, v2), max(v1, v2)) -> bool` cache.
    /// Defense #1: NEVER use transitive Union-Find!
    val_defeq_cache: GenMap<(u32, u32), bool>,
    /// Value-level `whnf_core` (`DeltaMode::Off`) cache within this `is_def_eq` call.
    whnf_core_val_cache: GenMap<ValId, ValId>,
    /// Value-level Proof Irrelevance cache: `None` = non-Prop, `Some(ty_val)` = Prop with type `ty_val`.
    val_prop_cache: GenMap<ValId, Option<ValId>>,
    /// Open-expression `is_prop` fallback cache.
    expr_prop_cache: GenMap<ExprId, bool>,
    /// Monotonic counter bumped on Cheney GC so stale `CacheResult` frames skip insertion.
    gc_epoch: u32,
}

impl DefEqValScratch {
    pub(crate) fn new() -> Self {
        Self {
            stack: Vec::with_capacity(64),
            val_defeq_cache: GenMap::with_growable_pow2(1 << 8, 1 << 18),
            whnf_core_val_cache: GenMap::with_growable_pow2(1 << 8, 1 << 18),
            val_prop_cache: GenMap::with_growable_pow2(1 << 6, 1 << 16),
            expr_prop_cache: GenMap::with_growable_pow2(1 << 6, 1 << 16),
            gc_epoch: 0,
        }
    }

    #[inline]
    pub(crate) fn clear_o1(&mut self) {
        self.stack.clear();
        self.val_defeq_cache.clear_o1();
        self.whnf_core_val_cache.clear_o1();
        self.val_prop_cache.clear_o1();
        self.expr_prop_cache.clear_o1();
        self.gc_epoch = 0;
    }

    #[inline]
    pub(crate) fn invalidate_after_gc(&mut self) {
        self.val_defeq_cache.clear_o1();
        self.whnf_core_val_cache.clear_o1();
        self.val_prop_cache.clear_o1();
        self.expr_prop_cache.clear_o1();
        self.gc_epoch = self.gc_epoch.wrapping_add(1);
    }

    pub(crate) fn for_each_stack_root(&self, mut visit: impl FnMut(whnf::NbeGcRoot)) {
        for frame in &self.stack {
            match *frame {
                DefEqValFrame::CacheResult { .. }
                | DefEqValFrame::RestoreCtx { .. }
                | DefEqValFrame::AndList { .. }
                | DefEqValFrame::StructEtaType { .. }
                | DefEqValFrame::ProjArgsThen { .. } => {}
                DefEqValFrame::DefShortcutArgs { cur1, cur2, .. }
                | DefEqValFrame::ProjShortcutArgs { cur1, cur2, .. }
                | DefEqValFrame::ClosureEnvShortcut { cur1, cur2, .. } => {
                    visit(whnf::NbeGcRoot::Val(cur1));
                    visit(whnf::NbeGcRoot::Val(cur2));
                }
                DefEqValFrame::RecShortcutArgs { t1, t2, .. } => {
                    visit(whnf::NbeGcRoot::Val(t1));
                    visit(whnf::NbeGcRoot::Val(t2));
                }
                DefEqValFrame::ForallDomVal {
                    env1,
                    env2,
                    dom1_val,
                    ..
                }
                | DefEqValFrame::LamDomVal {
                    env1,
                    env2,
                    dom1_val,
                    ..
                } => {
                    visit(whnf::NbeGcRoot::Env(env1));
                    visit(whnf::NbeGcRoot::Env(env2));
                    visit(whnf::NbeGcRoot::Val(dom1_val));
                }
                DefEqValFrame::LamEtaDomVal {
                    dom1_val,
                    env1,
                    other_val,
                    ..
                } => {
                    visit(whnf::NbeGcRoot::Val(dom1_val));
                    visit(whnf::NbeGcRoot::Env(env1));
                    visit(whnf::NbeGcRoot::Val(other_val));
                }
            }
        }
    }

    pub(crate) fn shrink_if_bloated(&mut self) {
        if self.stack.capacity() > 16_384 {
            self.stack.clear();
            self.stack.shrink_to(1_024);
        }
        self.val_defeq_cache.shrink_to_if_gt(1 << 14, 1 << 8);
        self.whnf_core_val_cache.shrink_to_if_gt(1 << 14, 1 << 8);
        self.val_prop_cache.shrink_to_if_gt(1 << 12, 1 << 6);
        self.expr_prop_cache.shrink_to_if_gt(1 << 12, 1 << 6);
    }
}

/// Definitional equality check following the exact 8-step order from `SPEC.md §2.4`
/// in the NbE value domain (`ValId`, zero `eval ↔ readback` ping-pong):
/// 1. Strip `MData`, syntactic / hash-consed `==`
/// 2. Order-independent exact pair cache `(min(a,b), max(a,b))` (Defense #1: NO Union-Find!)
/// 3. Value-level `whnf_core` (`DeltaMode::Off`) on both sides
/// 4. Structural fast-paths (`==`, `Sort`, `LitNat`, `LitStr`, `Pi` telescope)
/// 5. Proof Irrelevance BEFORE comparing `Prop` ctor args or `Lam` bodies (Defense #2)
/// 6. Lazy Delta + Same-Head Spine loop (`Lam`, cheap-first `Constructor`, positive-only `Definition`/`Theorem`)
/// 7. Post-delta normal-form checks (`LitNat`, `LitStr`, `Lam`-Eta, Structure-Eta, stuck neutrals)
/// 8. Store final `bool` in `tc.scratch.defeq_cache` (+ `SessionCache` when closed & true)
pub fn is_def_eq<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    t1: ExprId,
    t2: ExprId,
) -> Result<bool, KernelError> {
    let t1 = tc.pool.strip_mdata(t1);
    let t2 = tc.pool.strip_mdata(t2);
    if t1 == t2 {
        return Ok(true);
    }
    let cache_key = if t1.0 <= t2.0 {
        (t1.0, t2.0)
    } else {
        (t2.0, t1.0)
    };
    if let Some(&cached) = tc.scratch.defeq_cache.get(&cache_key) {
        return Ok(cached);
    }
    if let Some(sc) = env.session_cache {
        if let (Some(c1), Some(c2)) = (
            ClosedExprId::try_from_arena(env.arena, t1),
            ClosedExprId::try_from_arena(env.arena, t2),
        ) {
            if sc.get_defeq_true(c1, c2, tc.current_decl_id) {
                tc.scratch.defeq_cache.insert(cache_key, true);
                return Ok(true);
            }
        }
    }

    let entry_ctx_len = tc.local_ctx.len();
    let nbe_mark = tc.nbe.mark();
    let big_nat_mark = tc.scratch.big_nats.len();
    let pair_mark = tc.scratch.defeq_val_pair_buf.len();
    let val_mark = tc.scratch.val_buf.len();
    let expr_mark = tc.scratch.expr_buf.len();
    let prev_reuse = tc.nbe.begin_reuse_scope();
    let prev_big_free = std::mem::take(&mut tc.scratch.big_nat_free);
    let mut collector = whnf::NbeCollector::new(tc);
    let prev_intern_enabled = tc.scratch.nbe_intern.enabled;
    tc.scratch.nbe_intern.clear_o1();
    tc.scratch.nbe_intern.enabled = true;

    let v1 = whnf::intern_expr_to_val(env, tc, t1);
    let v2 = whnf::intern_expr_to_val(env, tc, t2);
    let mut ds = tc.scratch.take_defeq_val_scratch();
    let res = is_def_eq_val_loop(env, tc, v1, v2, &mut collector, &mut ds);

    if res.is_err() {
        tc.local_ctx.pop_to(entry_ctx_len);
    }
    tc.scratch.return_defeq_val_scratch(ds);
    tc.scratch.defeq_val_pair_buf.truncate(pair_mark);
    tc.scratch.val_buf.truncate(val_mark);
    tc.scratch.expr_buf.truncate(expr_mark);
    tc.nbe.end_reuse_scope(prev_reuse);
    tc.scratch.big_nat_free = prev_big_free;
    tc.nbe.rollback(nbe_mark);
    tc.scratch.big_nats.truncate(big_nat_mark);
    tc.scratch
        .big_nat_free
        .retain(|&id| (id as usize) < big_nat_mark);
    tc.scratch.nbe_intern.clear_o1();
    tc.scratch.nbe_intern.enabled = prev_intern_enabled;

    if let Ok(eq) = res {
        tc.scratch.defeq_cache.insert(cache_key, eq);
        if eq {
            if let Some(sc) = env.session_cache {
                if let (Some(c1), Some(c2)) = (
                    ClosedExprId::try_from_arena(env.arena, t1),
                    ClosedExprId::try_from_arena(env.arena, t2),
                ) {
                    sc.insert_defeq_true(c1, c2, tc.current_decl_id);
                }
            }
        }
    }
    res
}

#[derive(Debug)]
enum DefEqValFrame {
    CacheResult {
        cache_key: (u32, u32),
        expr_key: Option<(u32, u32)>,
        epoch: u32,
    },
    RestoreCtx {
        saved_len: usize,
    },
    AndList {
        pairs: PairSliceRef,
        idx: usize,
    },
    DefShortcutArgs {
        cur1: ValId,
        cur2: ValId,
        pairs: PairSliceRef,
        idx: usize,
    },
    ProjShortcutArgs {
        cur1: ValId,
        cur2: ValId,
        pairs: PairSliceRef,
        idx: usize,
    },
    RecShortcutArgs {
        t1: ValId,
        t2: ValId,
        pairs: PairSliceRef,
        idx: usize,
    },
    ClosureEnvShortcut {
        cur1: ValId,
        cur2: ValId,
        pairs: PairSliceRef,
        idx: usize,
    },
    ForallDomVal {
        b1: ExprId,
        env1: EnvId,
        env1_len: u32,
        ls1: LevelSubstId,
        b2: ExprId,
        env2: EnvId,
        env2_len: u32,
        ls2: LevelSubstId,
        info: BinderInfo,
        dom1_raw: ExprId,
        dom1_val: ValId,
        saved_len: usize,
    },
    LamDomVal {
        b1: ExprId,
        env1: EnvId,
        env1_len: u32,
        ls1: LevelSubstId,
        b2: ExprId,
        env2: EnvId,
        env2_len: u32,
        ls2: LevelSubstId,
        info: BinderInfo,
        dom1_raw: ExprId,
        dom1_val: ValId,
        saved_len: usize,
    },
    LamEtaDomVal {
        dom1_raw: ExprId,
        dom1_val: ValId,
        body1: ExprId,
        env1: EnvId,
        env1_len: u32,
        ls1: LevelSubstId,
        info1: BinderInfo,
        other_val: ValId,
    },
    StructEtaType {
        pairs: PairSliceRef,
    },
    ProjArgsThen {
        pairs: PairSliceRef,
    },
}

enum DefEqValState {
    CheckPair {
        v1: ValId,
        v2: ValId,
    },
    CheckPairWhnfCore {
        v1: ValId,
        v2: ValId,
    },
    Step6Loop {
        cur1: ValId,
        cur2: ValId,
        first_iter: bool,
    },
    ContinueLazyDelta {
        cur1: ValId,
        cur2: ValId,
    },
    ForallValLoop {
        e1: ExprId,
        env1: EnvId,
        env1_len: u32,
        ls1: LevelSubstId,
        e2: ExprId,
        env2: EnvId,
        env2_len: u32,
        ls2: LevelSubstId,
        saved_len: usize,
    },
    LamValLoop {
        e1: ExprId,
        env1: EnvId,
        env1_len: u32,
        ls1: LevelSubstId,
        e2: ExprId,
        env2: EnvId,
        env2_len: u32,
        ls2: LevelSubstId,
        saved_len: usize,
    },
    PostDelta {
        cur1: ValId,
        cur2: ValId,
    },
    Return(bool),
}

#[inline]
fn pop_val_pair_slice(pair_buf: &mut Vec<(ValId, ValId)>, pairs: PairSliceRef) {
    if pairs.len > 0 {
        debug_assert!(pairs.start as usize <= pair_buf.len());
        pair_buf.truncate(pairs.start as usize);
    }
}

#[inline]
fn enter_val_and_list_buf(
    pairs: PairSliceRef,
    pair_buf: &mut Vec<(ValId, ValId)>,
    stack: &mut Vec<DefEqValFrame>,
) -> DefEqValState {
    if pairs.len == 0 {
        return DefEqValState::Return(true);
    }
    let first = pair_buf[pairs.start as usize];
    if pairs.len == 1 {
        pop_val_pair_slice(pair_buf, pairs);
        return DefEqValState::CheckPair {
            v1: first.0,
            v2: first.1,
        };
    }
    stack.push(DefEqValFrame::AndList { pairs, idx: 1 });
    DefEqValState::CheckPair {
        v1: first.0,
        v2: first.1,
    }
}

#[inline]
fn eval_val_with_roots<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    val: ValId,
    other: ValId,
    mode: DeltaMode,
    collector: &mut whnf::NbeCollector,
    ds: &mut DefEqValScratch,
) -> Result<ValId, KernelError> {
    let mut roots = whnf::DefEqGcRoots {
        ds,
        cur_v1: val,
        cur_v2: other,
    };
    whnf::eval_val_to_whnf(env, tc, val, mode, Some(collector), Some(&mut roots))
}

#[inline]
fn whnf_core_val_cached<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    val: ValId,
    other: ValId,
    collector: &mut whnf::NbeCollector,
    ds: &mut DefEqValScratch,
) -> Result<ValId, KernelError> {
    if let Some(&cached) = ds.whnf_core_val_cache.get(&val) {
        return Ok(cached);
    }
    let res = eval_val_with_roots(env, tc, val, other, DeltaMode::Off, collector, ds)?;
    ds.whnf_core_val_cache.insert(val, res);
    Ok(res)
}

#[inline]
fn unfold_val_with_roots<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    val: ValId,
    other: ValId,
    collector: &mut whnf::NbeCollector,
    ds: &mut DefEqValScratch,
) -> Result<Option<ValId>, KernelError> {
    let mut roots = whnf::DefEqGcRoots {
        ds,
        cur_v1: val,
        cur_v2: other,
    };
    whnf::unfold_val_one_step_whnf_core(env, tc, val, collector, Some(&mut roots))
}

#[inline]
fn step_proj_val_with_roots<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    val: ValId,
    other: ValId,
    collector: &mut whnf::NbeCollector,
    ds: &mut DefEqValScratch,
) -> Result<Option<ValId>, KernelError> {
    let mut roots = whnf::DefEqGcRoots {
        ds,
        cur_v1: val,
        cur_v2: other,
    };
    whnf::step_proj_val_once_whnf_core(env, tc, val, collector, Some(&mut roots))
}

#[inline]
fn materialize_dom_expr<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    dom_raw: ExprId,
    env_id: EnvId,
    ls_id: LevelSubstId,
    dom_val: ValId,
) -> Result<ExprId, KernelError> {
    if let Some(hot) = tc.pool.get_expr(dom_raw) {
        if (hot.loose_bvar_range == 0 || env_id == EMPTY_ENV)
            && ((hot.flags & expr_flags::HAS_LEVEL_PARAM) == 0 || ls_id.is_empty())
        {
            return Ok(dom_raw);
        }
    }
    whnf::readback_val_public(env, tc, dom_val)
}

#[inline]
fn unwrap_val_spine_into(tc: &mut TcState<'_>, mut spine: SpineId) -> usize {
    let start = tc.scratch.val_buf.len();
    while spine != EMPTY_SPINE {
        let node = *tc.nbe.get_spine(spine);
        tc.scratch.val_buf.push(node.arg);
        spine = node.prev;
    }
    tc.scratch.val_buf.len() - start
}

fn is_def_eq_val_loop<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    root1: ValId,
    root2: ValId,
    collector: &mut whnf::NbeCollector,
    ds: &mut DefEqValScratch,
) -> Result<bool, KernelError> {
    let mut state = DefEqValState::CheckPair {
        v1: root1,
        v2: root2,
    };

    loop {
        match state {
            DefEqValState::CheckPair { v1, v2 } => {
                // Step 1: Structural hash-consed pointer equality fast-path.
                if v1 == v2 {
                    state = DefEqValState::Return(true);
                    continue;
                }

                // Step 1.5: Same-syntax closure fast-path (`Lam`/`Pi`/`Thunk` with identical
                // `ExprId` and equivalent `lsubst` whose live `0..loose_bvar_range` env entries
                // are already pointer-equal or cached `true` in `val_defeq_cache`).
                if same_expr_closure_envs_already_eq(tc, v1, v2, ds) {
                    state = DefEqValState::Return(true);
                    continue;
                }

                // Step 2: Order-independent exact pair cache (Defense #1: ZERO Union-Find).
                let cache_key = if v1.0 <= v2.0 {
                    (v1.0, v2.0)
                } else {
                    (v2.0, v1.0)
                };
                if let Some(&cached) = ds.val_defeq_cache.get(&cache_key) {
                    state = DefEqValState::Return(cached);
                    continue;
                }

                // Cross-call cache hit for closed thunks (reuses `defeq_cache` / `session_cache`).
                let expr_key = if let (
                    NbeVal::Thunk {
                        expr: e1,
                        env: EMPTY_ENV,
                        lsubst: EMPTY_LEVEL_SUBST,
                    },
                    NbeVal::Thunk {
                        expr: e2,
                        env: EMPTY_ENV,
                        lsubst: EMPTY_LEVEL_SUBST,
                    },
                ) = (*tc.nbe.get_val(v1), *tc.nbe.get_val(v2))
                {
                    let ekey = if e1.0 <= e2.0 {
                        (e1.0, e2.0)
                    } else {
                        (e2.0, e1.0)
                    };
                    if let Some(&cached) = tc.scratch.defeq_cache.get(&ekey) {
                        ds.val_defeq_cache.insert(cache_key, cached);
                        state = DefEqValState::Return(cached);
                        continue;
                    }
                    if let Some(sc) = env.session_cache {
                        if let (Some(c1), Some(c2)) = (
                            ClosedExprId::try_from_arena(env.arena, e1),
                            ClosedExprId::try_from_arena(env.arena, e2),
                        ) {
                            if sc.get_defeq_true(c1, c2, tc.current_decl_id) {
                                tc.scratch.defeq_cache.insert(ekey, true);
                                ds.val_defeq_cache.insert(cache_key, true);
                                state = DefEqValState::Return(true);
                                continue;
                            }
                        }
                    }
                    Some(ekey)
                } else {
                    None
                };

                ds.stack.push(DefEqValFrame::CacheResult {
                    cache_key,
                    expr_key,
                    epoch: ds.gc_epoch,
                });

                // Step 2.5: Positive-only pre-`whnf_core` structural congruence for same-head
                // `Nat.rec` applications on large numeric majors (`LitNat >= 16`).
                if let Some(pairs) = try_rec_shortcut_val(env, tc, v1, v2, ds)? {
                    if pairs.len == 0 {
                        state = DefEqValState::Return(true);
                    } else {
                        let first = tc.scratch.defeq_val_pair_buf[pairs.start as usize];
                        ds.stack.push(DefEqValFrame::RecShortcutArgs {
                            t1: v1,
                            t2: v2,
                            pairs,
                            idx: 1,
                        });
                        state = DefEqValState::CheckPair {
                            v1: first.0,
                            v2: first.1,
                        };
                    }
                    continue;
                }

                // Step 2.6: Positive-only pre-`whnf_core` environment congruence for same-`ExprId`
                // `Lam`/`Pi`/`Thunk` closures differing only in a handful of live env bindings.
                if let Some(pairs) = try_same_expr_closure_env_shortcut(env, tc, v1, v2, ds) {
                    if pairs.len == 0 {
                        state = DefEqValState::Return(true);
                    } else {
                        let first = tc.scratch.defeq_val_pair_buf[pairs.start as usize];
                        ds.stack.push(DefEqValFrame::RecShortcutArgs {
                            t1: v1,
                            t2: v2,
                            pairs,
                            idx: 1,
                        });
                        state = DefEqValState::CheckPair {
                            v1: first.0,
                            v2: first.1,
                        };
                    }
                    continue;
                }

                state = DefEqValState::CheckPairWhnfCore { v1, v2 };
            }

            DefEqValState::CheckPairWhnfCore { v1, v2 } => {
                let orig_e1 = match *tc.nbe.get_val(v1) {
                    NbeVal::Thunk {
                        expr,
                        env: EMPTY_ENV,
                        lsubst: EMPTY_LEVEL_SUBST,
                    }
                    | NbeVal::Lam {
                        expr,
                        env: EMPTY_ENV,
                        lsubst: EMPTY_LEVEL_SUBST,
                        ..
                    } => Some(expr),
                    _ => None,
                };
                let orig_e2 = match *tc.nbe.get_val(v2) {
                    NbeVal::Thunk {
                        expr,
                        env: EMPTY_ENV,
                        lsubst: EMPTY_LEVEL_SUBST,
                    }
                    | NbeVal::Lam {
                        expr,
                        env: EMPTY_ENV,
                        lsubst: EMPTY_LEVEL_SUBST,
                        ..
                    } => Some(expr),
                    _ => None,
                };

                // Step 3: Value-level `whnf_core` (`DeltaMode::Off`) on both sides.
                let w1 = whnf_core_val_cached(env, tc, v1, v2, collector, ds)?;
                let w2 = whnf_core_val_cached(env, tc, v2, w1, collector, ds)?;

                // Step 4: Safe structural fast-paths (before `infer_type`).
                if let Some(next_state) = try_structural_fast_paths_val(env, tc, w1, w2, ds)? {
                    state = next_state;
                    continue;
                }

                // Step 5: Proof Irrelevance (Defense #2 — BEFORE comparing `Prop` ctor args or
                // `Lam` bodies!). O(1) non-Prop fast bypass ONLY for guaranteed well-typed
                // non-Prop heads; all other values fall back to `infer_cache` / `readback_val`
                // + `infer_type` + strict `ensure_sort` (`#14807`).
                if let Some(ty1_val) = check_val_is_prop(env, tc, w1, orig_e1, ds)? {
                    if let Some(ty2_val) = check_val_is_prop(env, tc, w2, orig_e2, ds)? {
                        state = DefEqValState::CheckPair {
                            v1: ty1_val,
                            v2: ty2_val,
                        };
                        continue;
                    }
                }

                // Step 6: Lazy Delta + Same-Head Spine Loop directly in `NbeVal`.
                state = DefEqValState::Step6Loop {
                    cur1: w1,
                    cur2: w2,
                    first_iter: true,
                };
            }

            DefEqValState::Step6Loop {
                cur1,
                cur2,
                first_iter,
            } => {
                if !first_iter {
                    if let Some(next_state) =
                        try_structural_fast_paths_val(env, tc, cur1, cur2, ds)?
                    {
                        state = next_state;
                        continue;
                    }
                }

                match (*tc.nbe.get_val(cur1), *tc.nbe.get_val(cur2)) {
                    // `Lam` vs `Lam` telescope in O(1) environment extension (no `instantiate_bvars`).
                    (
                        NbeVal::Lam {
                            expr: e1,
                            env: env1,
                            lsubst: ls1,
                            ..
                        },
                        NbeVal::Lam {
                            expr: e2,
                            env: env2,
                            lsubst: ls2,
                            ..
                        },
                    ) => {
                        if e1 == e2 {
                            if let Some(pairs) =
                                try_same_expr_closure_env_shortcut(env, tc, cur1, cur2, ds)
                            {
                                if pairs.len == 0 {
                                    state = DefEqValState::Return(true);
                                } else {
                                    let first =
                                        tc.scratch.defeq_val_pair_buf[pairs.start as usize];
                                    ds.stack.push(DefEqValFrame::ClosureEnvShortcut {
                                        cur1,
                                        cur2,
                                        pairs,
                                        idx: 1,
                                    });
                                    state = DefEqValState::CheckPair {
                                        v1: first.0,
                                        v2: first.1,
                                    };
                                }
                                continue;
                            }
                        }
                        let env1_len = whnf::compute_env_len(tc, env1);
                        let env2_len = whnf::compute_env_len(tc, env2);
                        state = DefEqValState::LamValLoop {
                            e1,
                            env1,
                            env1_len,
                            ls1,
                            e2,
                            env2,
                            env2_len,
                            ls2,
                            saved_len: tc.local_ctx.len(),
                        };
                        continue;
                    }

                    // Same-head `NeutralProj` shortcut.
                    (
                        NbeVal::NeutralProj {
                            struct_name: s1,
                            field_idx: f1,
                            struct_val: sv1,
                            spine: sp1,
                        },
                        NbeVal::NeutralProj {
                            struct_name: s2,
                            field_idx: f2,
                            struct_val: sv2,
                            spine: sp2,
                        },
                    ) if s1 == s2 && f1 == f2 => {
                        let v_mark = tc.scratch.val_buf.len();
                        let a1_len = unwrap_val_spine_into(tc, sp1);
                        let a1_end = tc.scratch.val_buf.len();
                        let a2_len = unwrap_val_spine_into(tc, sp2);
                        let a2_end = tc.scratch.val_buf.len();
                        if a1_len == a2_len {
                            let skip_shortcut =
                                proj_val_may_reduce_to_struct_ctor(env, tc, s1, sv1)
                                    || (sv2 != sv1
                                        && proj_val_may_reduce_to_struct_ctor(env, tc, s1, sv2));
                            if !skip_shortcut {
                                let prefix = (sv1 != sv2).then_some((sv1, sv2));
                                let pairs = build_val_pairs_with_prefix_cheap_first_into(
                                    tc,
                                    env,
                                    prefix,
                                    v_mark,
                                    a1_end,
                                    a1_end,
                                    a2_end,
                                );
                                tc.scratch.val_buf.truncate(v_mark);
                                if pairs.len == 0 {
                                    state = DefEqValState::Return(true);
                                    continue;
                                }
                                let first = tc.scratch.defeq_val_pair_buf[pairs.start as usize];
                                ds.stack.push(DefEqValFrame::ProjShortcutArgs {
                                    cur1,
                                    cur2,
                                    pairs,
                                    idx: 1,
                                });
                                state = DefEqValState::CheckPair {
                                    v1: first.0,
                                    v2: first.1,
                                };
                                continue;
                            }
                        }
                        tc.scratch.val_buf.truncate(v_mark);
                    }

                    // Same-head `ConstLazy` (Constructor injective check OR positive-only Def shortcut).
                    (
                        NbeVal::ConstLazy {
                            name: n1,
                            levels: ls1,
                            spine: sp1,
                        },
                        NbeVal::ConstLazy {
                            name: n2,
                            levels: ls2,
                            spine: sp2,
                        },
                    ) if n1 == n2 => {
                        let v_mark = tc.scratch.val_buf.len();
                        let a1_len = unwrap_val_spine_into(tc, sp1);
                        let a1_end = tc.scratch.val_buf.len();
                        let a2_len = unwrap_val_spine_into(tc, sp2);
                        let a2_end = tc.scratch.val_buf.len();
                        if a1_len == a2_len {
                            if env.has_ctor(tc.decl_cutoff, n1) {
                                if !whnf::level_slices_equiv(
                                    &mut tc.pool,
                                    &tc.scratch.nbe_levels,
                                    ls1,
                                    ls2,
                                ) {
                                    tc.scratch.val_buf.truncate(v_mark);
                                    state = DefEqValState::Return(false);
                                    continue;
                                }
                                let pairs = build_val_pairs_with_prefix_cheap_first_into(
                                    tc, env, None, v_mark, a1_end, a1_end, a2_end,
                                );
                                tc.scratch.val_buf.truncate(v_mark);
                                state = enter_val_and_list_buf(
                                    pairs,
                                    &mut tc.scratch.defeq_val_pair_buf,
                                    &mut ds.stack,
                                );
                                continue;
                            }

                            if is_unfoldable_def(env, tc.decl_cutoff, n1)
                                && whnf::level_slices_equiv(
                                    &mut tc.pool,
                                    &tc.scratch.nbe_levels,
                                    ls1,
                                    ls2,
                                )
                            {
                                let did = env
                                    .get_registered(tc.decl_cutoff, n1)
                                    .expect("unfoldable def must be registered");
                                let meta = env.arena.get_decl_meta(did);
                                let tracked = (meta.lam_arity as usize).min(64);
                                let use_used_mask = tracked > 0 && a1_len >= tracked;

                                let mut all_quick_eq = true;
                                let is_ordinary_regular = matches!(
                                    delta_priority_for_const(env, tc.decl_cutoff, n1, a1_len),
                                    Some((2, _, _))
                                );
                                let mut all_truly_cheap = !is_ordinary_regular;
                                let mut differing_args = 0u64;
                                let mut untracked_difference = false;
                                let mut any_nat_rec_diff = false;
                                let is_abbrev = is_abbrev_def(env, tc.decl_cutoff, n1);
                                let diff_mark = a2_end;

                                for i in 0..a1_len {
                                    if use_used_mask
                                        && i < tracked
                                        && ((meta.used_args >> i) & 1) == 0
                                    {
                                        continue;
                                    }
                                    let a1 = tc.scratch.val_buf[v_mark + i];
                                    let a2 = tc.scratch.val_buf[a1_end + i];
                                    if a1 == a2 {
                                        continue;
                                    }
                                    let key = if a1.0 <= a2.0 {
                                        (a1.0, a2.0)
                                    } else {
                                        (a2.0, a1.0)
                                    };
                                    if ds.val_defeq_cache.get(&key) == Some(&true) {
                                        continue;
                                    }
                                    all_quick_eq = false;
                                    if i < 64 {
                                        differing_args |= 1u64 << i;
                                    } else {
                                        untracked_difference = true;
                                    }
                                    tc.scratch.val_buf.push(a1);
                                    tc.scratch.val_buf.push(a2);
                                    if all_truly_cheap {
                                        let c1 = is_val_cheap_or_ctor_proj(env, tc, a1);
                                        let c2 = c1 && is_val_cheap_or_ctor_proj(env, tc, a2);
                                        if !c2 {
                                            all_truly_cheap = false;
                                        }
                                    }
                                    if is_abbrev
                                        && !any_nat_rec_diff
                                        && is_val_nat_rec_app(env, tc, a1)
                                        && is_val_nat_rec_app(env, tc, a2)
                                    {
                                        any_nat_rec_diff = true;
                                    }
                                }

                                if all_quick_eq {
                                    tc.scratch.val_buf.truncate(v_mark);
                                    state = DefEqValState::Return(true);
                                    continue;
                                }
                                let allow_shortcut = is_ordinary_regular
                                    || all_truly_cheap
                                    || should_try_args_before_unfold(env, tc.decl_cutoff, n1)
                                    || env.well_known.nat_bin_op(n1).is_some()
                                    || any_nat_rec_diff
                                    || (!untracked_difference
                                        && matches!(
                                            env.arena.get_decl(did),
                                            Decl::Definition {
                                                hints: ReducibilityHints::Regular(_),
                                                ..
                                            }
                                        )
                                        && differing_args
                                            & !elim_wrapper_used_mask_val(
                                                env,
                                                tc,
                                                did,
                                                &tc.scratch.val_buf[v_mark..a1_end],
                                            )
                                            == 0);
                                let diff_end = tc.scratch.val_buf.len();
                                if allow_shortcut && diff_end > diff_mark {
                                    let pairs =
                                        build_val_interleaved_pairs_cheap_first_into(
                                            tc, env, None, diff_mark, diff_end,
                                        );
                                    tc.scratch.val_buf.truncate(v_mark);
                                    let first = tc.scratch.defeq_val_pair_buf[pairs.start as usize];
                                    ds.stack.push(DefEqValFrame::DefShortcutArgs {
                                        cur1,
                                        cur2,
                                        pairs,
                                        idx: 1,
                                    });
                                    state = DefEqValState::CheckPair {
                                        v1: first.0,
                                        v2: first.1,
                                    };
                                    continue;
                                }
                            }
                        }
                        tc.scratch.val_buf.truncate(v_mark);
                    }

                    _ => {}
                }

                state = DefEqValState::ContinueLazyDelta { cur1, cur2 };
            }

            DefEqValState::ContinueLazyDelta { mut cur1, mut cur2 } => {
                let p1 = delta_priority_val(env, tc, cur1);
                let p2 = delta_priority_val(env, tc, cur2);
                match (p1, p2) {
                    (None, None) => {
                        let mut changed = false;

                        if matches!(*tc.nbe.get_val(cur1), NbeVal::NeutralProj { .. }) {
                            if let Some(n1) =
                                step_proj_val_with_roots(env, tc, cur1, cur2, collector, ds)?
                            {
                                cur1 = n1;
                                changed = true;
                            }
                        }

                        if matches!(*tc.nbe.get_val(cur2), NbeVal::NeutralProj { .. }) {
                            if let Some(n2) =
                                step_proj_val_with_roots(env, tc, cur2, cur1, collector, ds)?
                            {
                                cur2 = n2;
                                changed = true;
                            }
                        }

                        if changed {
                            state = DefEqValState::Step6Loop {
                                cur1,
                                cur2,
                                first_iter: false,
                            };
                        } else {
                            state = DefEqValState::PostDelta { cur1, cur2 };
                        }
                    }
                    (Some(_), None) => {
                        if is_val_ground_value(env, tc, cur2) {
                            let w1 = eval_val_with_roots(
                                env,
                                tc,
                                cur1,
                                cur2,
                                DeltaMode::Full,
                                collector,
                                ds,
                            )?;
                            if w1 == cur1 {
                                state = DefEqValState::PostDelta { cur1, cur2 };
                            } else {
                                state = DefEqValState::Step6Loop {
                                    cur1: w1,
                                    cur2,
                                    first_iter: false,
                                };
                            }
                        } else if proj_val_head_should_reduce_before_delta(env, tc, cur2, cur1) {
                            if let Some(next2) =
                                step_proj_val_with_roots(env, tc, cur2, cur1, collector, ds)?
                            {
                                state = DefEqValState::Step6Loop {
                                    cur1,
                                    cur2: next2,
                                    first_iter: false,
                                };
                                continue;
                            }
                            let Some(next1) =
                                step_delta_or_native_nat_val(env, tc, cur1, cur2, collector, ds)?
                            else {
                                state = DefEqValState::PostDelta { cur1, cur2 };
                                continue;
                            };
                            state = DefEqValState::Step6Loop {
                                cur1: next1,
                                cur2,
                                first_iter: false,
                            };
                        } else {
                            let Some(next1) =
                                step_delta_or_native_nat_val(env, tc, cur1, cur2, collector, ds)?
                            else {
                                state = DefEqValState::PostDelta { cur1, cur2 };
                                continue;
                            };
                            state = DefEqValState::Step6Loop {
                                cur1: next1,
                                cur2,
                                first_iter: false,
                            };
                        }
                    }
                    (None, Some(_)) => {
                        if is_val_ground_value(env, tc, cur1) {
                            let w2 = eval_val_with_roots(
                                env,
                                tc,
                                cur2,
                                cur1,
                                DeltaMode::Full,
                                collector,
                                ds,
                            )?;
                            if w2 == cur2 {
                                state = DefEqValState::PostDelta { cur1, cur2 };
                            } else {
                                state = DefEqValState::Step6Loop {
                                    cur1,
                                    cur2: w2,
                                    first_iter: false,
                                };
                            }
                        } else if proj_val_head_should_reduce_before_delta(env, tc, cur1, cur2) {
                            if let Some(next1) =
                                step_proj_val_with_roots(env, tc, cur1, cur2, collector, ds)?
                            {
                                state = DefEqValState::Step6Loop {
                                    cur1: next1,
                                    cur2,
                                    first_iter: false,
                                };
                                continue;
                            }
                            let Some(next2) =
                                step_delta_or_native_nat_val(env, tc, cur2, cur1, collector, ds)?
                            else {
                                state = DefEqValState::PostDelta { cur1, cur2 };
                                continue;
                            };
                            state = DefEqValState::Step6Loop {
                                cur1,
                                cur2: next2,
                                first_iter: false,
                            };
                        } else {
                            let Some(next2) =
                                step_delta_or_native_nat_val(env, tc, cur2, cur1, collector, ds)?
                            else {
                                state = DefEqValState::PostDelta { cur1, cur2 };
                                continue;
                            };
                            state = DefEqValState::Step6Loop {
                                cur1,
                                cur2: next2,
                                first_iter: false,
                            };
                        }
                    }
                    (Some(prio1), Some(prio2)) => {
                        if prio1 > prio2 {
                            let Some(next1) =
                                step_delta_or_native_nat_val(env, tc, cur1, cur2, collector, ds)?
                            else {
                                state = DefEqValState::PostDelta { cur1, cur2 };
                                continue;
                            };
                            state = DefEqValState::Step6Loop {
                                cur1: next1,
                                cur2,
                                first_iter: false,
                            };
                        } else if prio2 > prio1 {
                            let Some(next2) =
                                step_delta_or_native_nat_val(env, tc, cur2, cur1, collector, ds)?
                            else {
                                state = DefEqValState::PostDelta { cur1, cur2 };
                                continue;
                            };
                            state = DefEqValState::Step6Loop {
                                cur1,
                                cur2: next2,
                                first_iter: false,
                            };
                        } else {
                            let same_const = matches!(
                                (*tc.nbe.get_val(cur1), *tc.nbe.get_val(cur2)),
                                (
                                    NbeVal::ConstLazy { name: n1, .. },
                                    NbeVal::ConstLazy { name: n2, .. }
                                ) if n1 == n2
                            );
                            if let Some(w1) = try_eval_native_nat_val_before_unfold(
                                env, tc, cur1, cur2, collector, ds,
                            )? {
                                let next_cur2 = if same_const {
                                    try_eval_native_nat_val_before_unfold(
                                        env, tc, cur2, w1, collector, ds,
                                    )?
                                    .unwrap_or(cur2)
                                } else {
                                    cur2
                                };
                                state = DefEqValState::Step6Loop {
                                    cur1: w1,
                                    cur2: next_cur2,
                                    first_iter: false,
                                };
                                continue;
                            }
                            let Some(next1) =
                                unfold_val_with_roots(env, tc, cur1, cur2, collector, ds)?
                            else {
                                state = DefEqValState::PostDelta { cur1, cur2 };
                                continue;
                            };
                            let mut next_cur2 = cur2;
                            if same_const {
                                if let Some(next2) = step_delta_or_native_nat_val(
                                    env, tc, cur2, next1, collector, ds,
                                )? {
                                    next_cur2 = next2;
                                } else {
                                    next_cur2 = cur2;
                                }
                            }
                            state = DefEqValState::Step6Loop {
                                cur1: next1,
                                cur2: next_cur2,
                                first_iter: false,
                            };
                        }
                    }
                }
            }

            DefEqValState::ForallValLoop {
                mut e1,
                mut env1,
                mut env1_len,
                ls1,
                mut e2,
                mut env2,
                mut env2_len,
                ls2,
                saved_len,
            } => loop {
                e1 = tc.pool.strip_mdata(e1);
                e2 = tc.pool.strip_mdata(e2);
                if e1 == e2
                    && envs_agree_on_loose_bvars(tc, e1, env1, ls1, env2, ls2, ds)
                {
                    tc.local_ctx.pop_to(saved_len);
                    state = DefEqValState::Return(true);
                    break;
                }
                let (Some(h1), Some(h2)) = (tc.pool.get_expr(e1), tc.pool.get_expr(e2)) else {
                    return Err(KernelError::new("INVALID_EXPR", "ForallE out of bounds"));
                };
                if h1.tag != ExprTag::ForallE || h2.tag != ExprTag::ForallE {
                    let v1 = whnf::intern_thunk_with_env(env, tc, e1, env1, env1_len, ls1);
                    let v2 = whnf::intern_thunk_with_env(env, tc, e2, env2, env2_len, ls2);
                    ds.stack.push(DefEqValFrame::RestoreCtx { saved_len });
                    state = DefEqValState::CheckPair { v1, v2 };
                    break;
                }
                let dom1_raw = ExprId(h1.a);
                let dom2_raw = ExprId(h2.a);
                let d1_val = whnf::intern_thunk_with_env(env, tc, dom1_raw, env1, env1_len, ls1);
                let d2_val = whnf::intern_thunk_with_env(env, tc, dom2_raw, env2, env2_len, ls2);
                let info = tc
                    .pool
                    .get_binder(e1)
                    .unwrap_or(ColdBinder {
                        name: NameId::ANONYMOUS,
                        info: BinderInfo::Default,
                    })
                    .info;
                if d1_val == d2_val || same_expr_closure_envs_already_eq(tc, d1_val, d2_val, ds) {
                    let d1_expr = materialize_dom_expr(env, tc, dom1_raw, env1, ls1, d1_val)?;
                    let fv = tc.local_ctx.push_local(d1_expr, info);
                    let fv_val = whnf::intern_val(
                        tc,
                        NbeVal::NeutralFVar {
                            fvar: fv,
                            spine: EMPTY_SPINE,
                        },
                    );
                    env1_len += 1;
                    env1 = whnf::intern_env(tc, fv_val, env1, env1_len);
                    env2_len += 1;
                    env2 = whnf::intern_env(tc, fv_val, env2, env2_len);
                    e1 = ExprId(h1.b);
                    e2 = ExprId(h2.b);
                } else {
                    ds.stack.push(DefEqValFrame::ForallDomVal {
                        b1: ExprId(h1.b),
                        env1,
                        env1_len,
                        ls1,
                        b2: ExprId(h2.b),
                        env2,
                        env2_len,
                        ls2,
                        info,
                        dom1_raw,
                        dom1_val: d1_val,
                        saved_len,
                    });
                    state = DefEqValState::CheckPair {
                        v1: d1_val,
                        v2: d2_val,
                    };
                    break;
                }
            },

            DefEqValState::LamValLoop {
                mut e1,
                mut env1,
                mut env1_len,
                ls1,
                mut e2,
                mut env2,
                mut env2_len,
                ls2,
                saved_len,
            } => loop {
                e1 = tc.pool.strip_mdata(e1);
                e2 = tc.pool.strip_mdata(e2);
                if e1 == e2
                    && envs_agree_on_loose_bvars(tc, e1, env1, ls1, env2, ls2, ds)
                {
                    tc.local_ctx.pop_to(saved_len);
                    state = DefEqValState::Return(true);
                    break;
                }
                let (Some(h1), Some(h2)) = (tc.pool.get_expr(e1), tc.pool.get_expr(e2)) else {
                    return Err(KernelError::new("INVALID_EXPR", "Lam out of bounds"));
                };
                if h1.tag != ExprTag::Lam || h2.tag != ExprTag::Lam {
                    let v1 = whnf::intern_thunk_with_env(env, tc, e1, env1, env1_len, ls1);
                    let v2 = whnf::intern_thunk_with_env(env, tc, e2, env2, env2_len, ls2);
                    ds.stack.push(DefEqValFrame::RestoreCtx { saved_len });
                    state = DefEqValState::CheckPair { v1, v2 };
                    break;
                }
                let dom1_raw = ExprId(h1.a);
                let dom2_raw = ExprId(h2.a);
                let d1_val = whnf::intern_thunk_with_env(env, tc, dom1_raw, env1, env1_len, ls1);
                let d2_val = whnf::intern_thunk_with_env(env, tc, dom2_raw, env2, env2_len, ls2);
                let info = tc
                    .pool
                    .get_binder(e1)
                    .unwrap_or(ColdBinder {
                        name: NameId::ANONYMOUS,
                        info: BinderInfo::Default,
                    })
                    .info;
                if d1_val == d2_val || same_expr_closure_envs_already_eq(tc, d1_val, d2_val, ds) {
                    let d1_expr = materialize_dom_expr(env, tc, dom1_raw, env1, ls1, d1_val)?;
                    let fv = tc.local_ctx.push_local(d1_expr, info);
                    let fv_val = whnf::intern_val(
                        tc,
                        NbeVal::NeutralFVar {
                            fvar: fv,
                            spine: EMPTY_SPINE,
                        },
                    );
                    env1_len += 1;
                    env1 = whnf::intern_env(tc, fv_val, env1, env1_len);
                    env2_len += 1;
                    env2 = whnf::intern_env(tc, fv_val, env2, env2_len);
                    e1 = ExprId(h1.b);
                    e2 = ExprId(h2.b);
                } else {
                    ds.stack.push(DefEqValFrame::LamDomVal {
                        b1: ExprId(h1.b),
                        env1,
                        env1_len,
                        ls1,
                        b2: ExprId(h2.b),
                        env2,
                        env2_len,
                        ls2,
                        info,
                        dom1_raw,
                        dom1_val: d1_val,
                        saved_len,
                    });
                    state = DefEqValState::CheckPair {
                        v1: d1_val,
                        v2: d2_val,
                    };
                    break;
                }
            },

            DefEqValState::PostDelta { cur1, cur2 } => {
                if let Some(next_state) = try_structural_fast_paths_val(env, tc, cur1, cur2, ds)? {
                    state = next_state;
                    continue;
                }

                let v1_copy = *tc.nbe.get_val(cur1);
                let v2_copy = *tc.nbe.get_val(cur2);

                if let (
                    NbeVal::Lam {
                        expr: e1,
                        env: env1,
                        lsubst: ls1,
                        ..
                    },
                    NbeVal::Lam {
                        expr: e2,
                        env: env2,
                        lsubst: ls2,
                        ..
                    },
                ) = (v1_copy, v2_copy)
                {
                    let env1_len = whnf::compute_env_len(tc, env1);
                    let env2_len = whnf::compute_env_len(tc, env2);
                    state = DefEqValState::LamValLoop {
                        e1,
                        env1,
                        env1_len,
                        ls1,
                        e2,
                        env2,
                        env2_len,
                        ls2,
                        saved_len: tc.local_ctx.len(),
                    };
                    continue;
                }

                // `LitNat` vs `Nat.zero` / `Nat.succ _`.
                let is_nat1 = matches!(v1_copy, NbeVal::LitNatSmall(_) | NbeVal::LitNatBig(_));
                let is_nat2 = matches!(v2_copy, NbeVal::LitNatSmall(_) | NbeVal::LitNatBig(_));
                if is_nat1 && !is_nat2 {
                    if let Some(next_state) = try_lit_nat_val_vs_val(env, tc, v1_copy, cur2) {
                        state = next_state;
                        continue;
                    }
                } else if is_nat2 && !is_nat1 {
                    if let Some(next_state) = try_lit_nat_val_vs_val(env, tc, v2_copy, cur1) {
                        state = next_state;
                        continue;
                    }
                }

                // `LitStr` vs non-`LitStr`.
                if let (NbeVal::LitStr(s1), _) = (v1_copy, v2_copy) {
                    if !matches!(v2_copy, NbeVal::LitStr(_)) {
                        if let Some(exp1) = whnf::expand_lit_str(env, tc, s1) {
                            let exp1_val = whnf::intern_expr_to_val(env, tc, exp1);
                            state = DefEqValState::CheckPair {
                                v1: exp1_val,
                                v2: cur2,
                            };
                            continue;
                        }
                    }
                } else if let NbeVal::LitStr(s2) = v2_copy {
                    if let Some(exp2) = whnf::expand_lit_str(env, tc, s2) {
                        let exp2_val = whnf::intern_expr_to_val(env, tc, exp2);
                        state = DefEqValState::CheckPair {
                            v1: cur1,
                            v2: exp2_val,
                        };
                        continue;
                    }
                }

                // `Lam`-Eta (always `whnf(infer_type(other)?)` before Eta!).
                if matches!(v1_copy, NbeVal::Lam { .. }) && !matches!(v2_copy, NbeVal::Lam { .. }) {
                    state = enter_lam_eta_val(env, tc, v1_copy, cur2, &mut ds.stack)?;
                    continue;
                }
                if matches!(v2_copy, NbeVal::Lam { .. }) && !matches!(v1_copy, NbeVal::Lam { .. }) {
                    state = enter_lam_eta_val(env, tc, v2_copy, cur1, &mut ds.stack)?;
                    continue;
                }

                // Structure-Eta (gated on `ind_meta.structure_eta.can_apply_at_runtime(is_prop(whnf_ty)?)`).
                if let Some(next_state) =
                    enter_structure_eta_val(env, tc, cur1, cur2, &mut ds.stack)?
                {
                    state = next_state;
                    continue;
                }

                // Stuck neutral heads (`NeutralFVar`, `NeutralBVar`, `NeutralProj`, `ConstLazy`).
                match (v1_copy, v2_copy) {
                    (
                        NbeVal::NeutralFVar {
                            fvar: f1,
                            spine: sp1,
                        },
                        NbeVal::NeutralFVar {
                            fvar: f2,
                            spine: sp2,
                        },
                    ) if f1 == f2 => {
                        let v_mark = tc.scratch.val_buf.len();
                        let a1_len = unwrap_val_spine_into(tc, sp1);
                        let a1_end = tc.scratch.val_buf.len();
                        let a2_len = unwrap_val_spine_into(tc, sp2);
                        let a2_end = tc.scratch.val_buf.len();
                        if a1_len != a2_len {
                            tc.scratch.val_buf.truncate(v_mark);
                            state = DefEqValState::Return(false);
                        } else {
                            let pairs = build_val_pairs_with_prefix_cheap_first_into(
                                tc, env, None, v_mark, a1_end, a1_end, a2_end,
                            );
                            tc.scratch.val_buf.truncate(v_mark);
                            state = enter_val_and_list_buf(
                                pairs,
                                &mut tc.scratch.defeq_val_pair_buf,
                                &mut ds.stack,
                            );
                        }
                    }
                    (
                        NbeVal::NeutralBVar {
                            idx: i1,
                            spine: sp1,
                        },
                        NbeVal::NeutralBVar {
                            idx: i2,
                            spine: sp2,
                        },
                    ) if i1 == i2 => {
                        let v_mark = tc.scratch.val_buf.len();
                        let a1_len = unwrap_val_spine_into(tc, sp1);
                        let a1_end = tc.scratch.val_buf.len();
                        let a2_len = unwrap_val_spine_into(tc, sp2);
                        let a2_end = tc.scratch.val_buf.len();
                        if a1_len != a2_len {
                            tc.scratch.val_buf.truncate(v_mark);
                            state = DefEqValState::Return(false);
                        } else {
                            let pairs = build_val_pairs_with_prefix_cheap_first_into(
                                tc, env, None, v_mark, a1_end, a1_end, a2_end,
                            );
                            tc.scratch.val_buf.truncate(v_mark);
                            state = enter_val_and_list_buf(
                                pairs,
                                &mut tc.scratch.defeq_val_pair_buf,
                                &mut ds.stack,
                            );
                        }
                    }
                    (
                        NbeVal::NeutralProj {
                            struct_name: s1,
                            field_idx: f1,
                            struct_val: sv1,
                            spine: sp1,
                        },
                        NbeVal::NeutralProj {
                            struct_name: s2,
                            field_idx: f2,
                            struct_val: sv2,
                            spine: sp2,
                        },
                    ) if s1 == s2 && f1 == f2 => {
                        let v_mark = tc.scratch.val_buf.len();
                        let a1_len = unwrap_val_spine_into(tc, sp1);
                        let a1_end = tc.scratch.val_buf.len();
                        let a2_len = unwrap_val_spine_into(tc, sp2);
                        let a2_end = tc.scratch.val_buf.len();
                        if a1_len != a2_len {
                            tc.scratch.val_buf.truncate(v_mark);
                            state = DefEqValState::Return(false);
                        } else {
                            let pairs = build_val_pairs_with_prefix_cheap_first_into(
                                tc, env, None, v_mark, a1_end, a1_end, a2_end,
                            );
                            tc.scratch.val_buf.truncate(v_mark);
                            if sv1 == sv2 {
                                state = enter_val_and_list_buf(
                                    pairs,
                                    &mut tc.scratch.defeq_val_pair_buf,
                                    &mut ds.stack,
                                );
                            } else if pairs.len == 0 {
                                state = DefEqValState::CheckPair { v1: sv1, v2: sv2 };
                            } else {
                                ds.stack.push(DefEqValFrame::ProjArgsThen { pairs });
                                state = DefEqValState::CheckPair { v1: sv1, v2: sv2 };
                            }
                        }
                    }
                    (
                        NbeVal::ConstLazy {
                            name: n1,
                            levels: ls1,
                            spine: sp1,
                        },
                        NbeVal::ConstLazy {
                            name: n2,
                            levels: ls2,
                            spine: sp2,
                        },
                    ) if n1 == n2 => {
                        let v_mark = tc.scratch.val_buf.len();
                        let a1_len = unwrap_val_spine_into(tc, sp1);
                        let a1_end = tc.scratch.val_buf.len();
                        let a2_len = unwrap_val_spine_into(tc, sp2);
                        let a2_end = tc.scratch.val_buf.len();
                        if a1_len != a2_len
                            || !whnf::level_slices_equiv(
                                &mut tc.pool,
                                &tc.scratch.nbe_levels,
                                ls1,
                                ls2,
                            )
                        {
                            tc.scratch.val_buf.truncate(v_mark);
                            state = DefEqValState::Return(false);
                        } else {
                            let pairs = build_val_pairs_with_prefix_cheap_first_into(
                                tc, env, None, v_mark, a1_end, a1_end, a2_end,
                            );
                            tc.scratch.val_buf.truncate(v_mark);
                            state = enter_val_and_list_buf(
                                pairs,
                                &mut tc.scratch.defeq_val_pair_buf,
                                &mut ds.stack,
                            );
                        }
                    }
                    _ => {
                        state = DefEqValState::Return(false);
                    }
                }
            }

            DefEqValState::Return(res) => {
                let Some(frame) = ds.stack.pop() else {
                    return Ok(res);
                };
                match frame {
                    DefEqValFrame::CacheResult {
                        cache_key,
                        expr_key,
                        epoch,
                    } => {
                        if epoch == ds.gc_epoch {
                            ds.val_defeq_cache.insert(cache_key, res);
                        }
                        if let Some(ekey) = expr_key {
                            tc.scratch.defeq_cache.insert(ekey, res);
                            if res {
                                if let Some(sc) = env.session_cache {
                                    if let (Some(c1), Some(c2)) = (
                                        ClosedExprId::try_from_arena(env.arena, ExprId(ekey.0)),
                                        ClosedExprId::try_from_arena(env.arena, ExprId(ekey.1)),
                                    ) {
                                        sc.insert_defeq_true(c1, c2, tc.current_decl_id);
                                    }
                                }
                            }
                        }
                        state = DefEqValState::Return(res);
                    }
                    DefEqValFrame::RestoreCtx { saved_len } => {
                        tc.local_ctx.pop_to(saved_len);
                        state = DefEqValState::Return(res);
                    }
                    DefEqValFrame::AndList { pairs, idx } => {
                        if !res {
                            pop_val_pair_slice(&mut tc.scratch.defeq_val_pair_buf, pairs);
                            state = DefEqValState::Return(false);
                        } else if idx + 1 >= pairs.len as usize {
                            let last = tc.scratch.defeq_val_pair_buf[pairs.start as usize + idx];
                            pop_val_pair_slice(&mut tc.scratch.defeq_val_pair_buf, pairs);
                            state = DefEqValState::CheckPair {
                                v1: last.0,
                                v2: last.1,
                            };
                        } else {
                            let next = tc.scratch.defeq_val_pair_buf[pairs.start as usize + idx];
                            ds.stack.push(DefEqValFrame::AndList {
                                pairs,
                                idx: idx + 1,
                            });
                            state = DefEqValState::CheckPair {
                                v1: next.0,
                                v2: next.1,
                            };
                        }
                    }
                    DefEqValFrame::DefShortcutArgs {
                        cur1,
                        cur2,
                        pairs,
                        idx,
                    } => {
                        if !res {
                            pop_val_pair_slice(&mut tc.scratch.defeq_val_pair_buf, pairs);
                            state = DefEqValState::ContinueLazyDelta { cur1, cur2 };
                        } else if idx >= pairs.len as usize {
                            pop_val_pair_slice(&mut tc.scratch.defeq_val_pair_buf, pairs);
                            state = DefEqValState::Return(true);
                        } else {
                            let next = tc.scratch.defeq_val_pair_buf[pairs.start as usize + idx];
                            ds.stack.push(DefEqValFrame::DefShortcutArgs {
                                cur1,
                                cur2,
                                pairs,
                                idx: idx + 1,
                            });
                            state = DefEqValState::CheckPair {
                                v1: next.0,
                                v2: next.1,
                            };
                        }
                    }
                    DefEqValFrame::ProjShortcutArgs {
                        cur1,
                        cur2,
                        pairs,
                        idx,
                    } => {
                        if !res {
                            pop_val_pair_slice(&mut tc.scratch.defeq_val_pair_buf, pairs);
                            state = DefEqValState::ContinueLazyDelta { cur1, cur2 };
                        } else if idx >= pairs.len as usize {
                            pop_val_pair_slice(&mut tc.scratch.defeq_val_pair_buf, pairs);
                            state = DefEqValState::Return(true);
                        } else {
                            let next = tc.scratch.defeq_val_pair_buf[pairs.start as usize + idx];
                            ds.stack.push(DefEqValFrame::ProjShortcutArgs {
                                cur1,
                                cur2,
                                pairs,
                                idx: idx + 1,
                            });
                            state = DefEqValState::CheckPair {
                                v1: next.0,
                                v2: next.1,
                            };
                        }
                    }
                    DefEqValFrame::RecShortcutArgs { t1, t2, pairs, idx } => {
                        if !res {
                            pop_val_pair_slice(&mut tc.scratch.defeq_val_pair_buf, pairs);
                            state = DefEqValState::CheckPairWhnfCore { v1: t1, v2: t2 };
                        } else if idx >= pairs.len as usize {
                            pop_val_pair_slice(&mut tc.scratch.defeq_val_pair_buf, pairs);
                            state = DefEqValState::Return(true);
                        } else {
                            let next = tc.scratch.defeq_val_pair_buf[pairs.start as usize + idx];
                            ds.stack.push(DefEqValFrame::RecShortcutArgs {
                                t1,
                                t2,
                                pairs,
                                idx: idx + 1,
                            });
                            state = DefEqValState::CheckPair {
                                v1: next.0,
                                v2: next.1,
                            };
                        }
                    }
                    DefEqValFrame::ClosureEnvShortcut {
                        cur1,
                        cur2,
                        pairs,
                        idx,
                    } => {
                        if !res {
                            pop_val_pair_slice(&mut tc.scratch.defeq_val_pair_buf, pairs);
                            state = match (*tc.nbe.get_val(cur1), *tc.nbe.get_val(cur2)) {
                                (
                                    NbeVal::Lam {
                                        expr: e1,
                                        env: env1,
                                        lsubst: ls1,
                                        ..
                                    },
                                    NbeVal::Lam {
                                        expr: e2,
                                        env: env2,
                                        lsubst: ls2,
                                        ..
                                    },
                                ) => {
                                    let env1_len = whnf::compute_env_len(tc, env1);
                                    let env2_len = whnf::compute_env_len(tc, env2);
                                    DefEqValState::LamValLoop {
                                        e1,
                                        env1,
                                        env1_len,
                                        ls1,
                                        e2,
                                        env2,
                                        env2_len,
                                        ls2,
                                        saved_len: tc.local_ctx.len(),
                                    }
                                }
                                (
                                    NbeVal::Pi {
                                        expr: e1,
                                        env: env1,
                                        lsubst: ls1,
                                    },
                                    NbeVal::Pi {
                                        expr: e2,
                                        env: env2,
                                        lsubst: ls2,
                                    },
                                ) => {
                                    let env1_len = whnf::compute_env_len(tc, env1);
                                    let env2_len = whnf::compute_env_len(tc, env2);
                                    DefEqValState::ForallValLoop {
                                        e1,
                                        env1,
                                        env1_len,
                                        ls1,
                                        e2,
                                        env2,
                                        env2_len,
                                        ls2,
                                        saved_len: tc.local_ctx.len(),
                                    }
                                }
                                _ => DefEqValState::Return(false),
                            };
                        } else if idx >= pairs.len as usize {
                            pop_val_pair_slice(&mut tc.scratch.defeq_val_pair_buf, pairs);
                            state = DefEqValState::Return(true);
                        } else {
                            let next = tc.scratch.defeq_val_pair_buf[pairs.start as usize + idx];
                            ds.stack.push(DefEqValFrame::ClosureEnvShortcut {
                                cur1,
                                cur2,
                                pairs,
                                idx: idx + 1,
                            });
                            state = DefEqValState::CheckPair {
                                v1: next.0,
                                v2: next.1,
                            };
                        }
                    }
                    DefEqValFrame::ForallDomVal {
                        b1,
                        env1,
                        env1_len,
                        ls1,
                        b2,
                        env2,
                        env2_len,
                        ls2,
                        info,
                        dom1_raw,
                        dom1_val,
                        saved_len,
                    } => {
                        if !res {
                            tc.local_ctx.pop_to(saved_len);
                            state = DefEqValState::Return(false);
                        } else {
                            let d1_expr =
                                materialize_dom_expr(env, tc, dom1_raw, env1, ls1, dom1_val)?;
                            let fv = tc.local_ctx.push_local(d1_expr, info);
                            let fv_val = whnf::intern_val(
                                tc,
                                NbeVal::NeutralFVar {
                                    fvar: fv,
                                    spine: EMPTY_SPINE,
                                },
                            );
                            let next_env1 = whnf::intern_env(tc, fv_val, env1, env1_len + 1);
                            let next_env2 = whnf::intern_env(tc, fv_val, env2, env2_len + 1);
                            state = DefEqValState::ForallValLoop {
                                e1: b1,
                                env1: next_env1,
                                env1_len: env1_len + 1,
                                ls1,
                                e2: b2,
                                env2: next_env2,
                                env2_len: env2_len + 1,
                                ls2,
                                saved_len,
                            };
                        }
                    }
                    DefEqValFrame::LamDomVal {
                        b1,
                        env1,
                        env1_len,
                        ls1,
                        b2,
                        env2,
                        env2_len,
                        ls2,
                        info,
                        dom1_raw,
                        dom1_val,
                        saved_len,
                    } => {
                        if !res {
                            tc.local_ctx.pop_to(saved_len);
                            state = DefEqValState::Return(false);
                        } else {
                            let d1_expr =
                                materialize_dom_expr(env, tc, dom1_raw, env1, ls1, dom1_val)?;
                            let fv = tc.local_ctx.push_local(d1_expr, info);
                            let fv_val = whnf::intern_val(
                                tc,
                                NbeVal::NeutralFVar {
                                    fvar: fv,
                                    spine: EMPTY_SPINE,
                                },
                            );
                            let next_env1 = whnf::intern_env(tc, fv_val, env1, env1_len + 1);
                            let next_env2 = whnf::intern_env(tc, fv_val, env2, env2_len + 1);
                            state = DefEqValState::LamValLoop {
                                e1: b1,
                                env1: next_env1,
                                env1_len: env1_len + 1,
                                ls1,
                                e2: b2,
                                env2: next_env2,
                                env2_len: env2_len + 1,
                                ls2,
                                saved_len,
                            };
                        }
                    }
                    DefEqValFrame::LamEtaDomVal {
                        dom1_raw,
                        dom1_val,
                        body1,
                        env1,
                        env1_len,
                        ls1,
                        info1,
                        other_val,
                    } => {
                        if !res {
                            state = DefEqValState::Return(false);
                        } else {
                            let d1_expr =
                                materialize_dom_expr(env, tc, dom1_raw, env1, ls1, dom1_val)?;
                            let saved_len = tc.local_ctx.len();
                            let fv = tc.local_ctx.push_local(d1_expr, info1);
                            let fv_val = whnf::intern_val(
                                tc,
                                NbeVal::NeutralFVar {
                                    fvar: fv,
                                    spine: EMPTY_SPINE,
                                },
                            );
                            let next_env = whnf::intern_env(tc, fv_val, env1, env1_len + 1);
                            let lhs = whnf::intern_thunk_with_env(
                                env,
                                tc,
                                body1,
                                next_env,
                                env1_len + 1,
                                ls1,
                            );
                            let rhs = match whnf::apply_val_to_arg_intern(tc, other_val, fv_val) {
                                Some(v) => v,
                                None => {
                                    let other_e = whnf::readback_val_public(env, tc, other_val)?;
                                    let fv_e = tc.pool.mk_fvar(fv);
                                    let app = tc.pool.mk_app(other_e, fv_e);
                                    whnf::intern_expr_to_val(env, tc, app)
                                }
                            };
                            ds.stack.push(DefEqValFrame::RestoreCtx { saved_len });
                            state = DefEqValState::CheckPair { v1: lhs, v2: rhs };
                        }
                    }
                    DefEqValFrame::StructEtaType { pairs } => {
                        if !res {
                            pop_val_pair_slice(&mut tc.scratch.defeq_val_pair_buf, pairs);
                            state = DefEqValState::Return(false);
                        } else {
                            state = enter_val_and_list_buf(
                                pairs,
                                &mut tc.scratch.defeq_val_pair_buf,
                                &mut ds.stack,
                            );
                        }
                    }
                    DefEqValFrame::ProjArgsThen { pairs } => {
                        if !res {
                            pop_val_pair_slice(&mut tc.scratch.defeq_val_pair_buf, pairs);
                            state = DefEqValState::Return(false);
                        } else {
                            state = enter_val_and_list_buf(
                                pairs,
                                &mut tc.scratch.defeq_val_pair_buf,
                                &mut ds.stack,
                            );
                        }
                    }
                }
            }
        }
    }
}

const MAX_CLOSURE_ENV_SHORTCUT_PAIRS: usize = 16;

#[inline]
fn level_substs_equiv(
    pool: &mut ExprPool<'_>,
    store: &whnf::NbeLevelStore,
    ls1: LevelSubstId,
    ls2: LevelSubstId,
) -> bool {
    if ls1 == ls2 {
        return true;
    }
    let (lp1, la1) = store.get_subst(ls1);
    let (lp2, la2) = store.get_subst(ls2);
    if lp1 != lp2 {
        let p1 = store.get_levels(lp1);
        let p2 = store.get_levels(lp2);
        if p1.as_slice() != p2.as_slice() {
            return false;
        }
    }
    whnf::level_slices_equiv(pool, store, la1, la2)
}

#[inline]
fn envs_agree_on_loose_bvars(
    tc: &TcState<'_>,
    expr: ExprId,
    env1: EnvId,
    ls1: LevelSubstId,
    env2: EnvId,
    ls2: LevelSubstId,
    ds: &DefEqValScratch,
) -> bool {
    let Some(hot) = tc.pool.get_expr(expr) else {
        return false;
    };
    if ls1 != ls2 && (hot.flags & expr_flags::HAS_LEVEL_PARAM) != 0 {
        return false;
    }
    if env1 == env2 {
        return true;
    }
    let lbr = hot.loose_bvar_range;
    if lbr == u16::MAX {
        return false;
    }
    let mut cur1 = env1;
    let mut cur2 = env2;
    for _ in 0..lbr {
        if cur1 == cur2 {
            return true;
        }
        if cur1 == EMPTY_ENV || cur2 == EMPTY_ENV {
            return false;
        }
        let f1 = *tc.nbe.get_env(cur1);
        let f2 = *tc.nbe.get_env(cur2);
        if f1.val != f2.val {
            let key = if f1.val.0 <= f2.val.0 {
                (f1.val.0, f2.val.0)
            } else {
                (f2.val.0, f1.val.0)
            };
            if ds.val_defeq_cache.get(&key) != Some(&true) {
                return false;
            }
        }
        cur1 = f1.prev;
        cur2 = f2.prev;
    }
    true
}

#[inline]
fn same_expr_closure_envs_already_eq(
    tc: &TcState<'_>,
    v1: ValId,
    v2: ValId,
    ds: &DefEqValScratch,
) -> bool {
    match (*tc.nbe.get_val(v1), *tc.nbe.get_val(v2)) {
        (
            NbeVal::Lam {
                expr: e1,
                env: env1,
                lsubst: ls1,
                ..
            },
            NbeVal::Lam {
                expr: e2,
                env: env2,
                lsubst: ls2,
                ..
            },
        )
        | (
            NbeVal::Pi {
                expr: e1,
                env: env1,
                lsubst: ls1,
            },
            NbeVal::Pi {
                expr: e2,
                env: env2,
                lsubst: ls2,
            },
        )
        | (
            NbeVal::Thunk {
                expr: e1,
                env: env1,
                lsubst: ls1,
            },
            NbeVal::Thunk {
                expr: e2,
                env: env2,
                lsubst: ls2,
            },
        ) if e1 == e2 => envs_agree_on_loose_bvars(tc, e1, env1, ls1, env2, ls2, ds),
        _ => false,
    }
}

fn try_same_expr_closure_env_shortcut(
    env: &KernelEnv<'_>,
    tc: &mut TcState<'_>,
    v1: ValId,
    v2: ValId,
    ds: &DefEqValScratch,
) -> Option<PairSliceRef> {
    let (expr, env1, ls1, env2, ls2) = match (*tc.nbe.get_val(v1), *tc.nbe.get_val(v2)) {
        (
            NbeVal::Lam {
                expr: e1,
                env: env1,
                lsubst: ls1,
                ..
            },
            NbeVal::Lam {
                expr: e2,
                env: env2,
                lsubst: ls2,
                ..
            },
        )
        | (
            NbeVal::Pi {
                expr: e1,
                env: env1,
                lsubst: ls1,
            },
            NbeVal::Pi {
                expr: e2,
                env: env2,
                lsubst: ls2,
            },
        )
        | (
            NbeVal::Thunk {
                expr: e1,
                env: env1,
                lsubst: ls1,
            },
            NbeVal::Thunk {
                expr: e2,
                env: env2,
                lsubst: ls2,
            },
        ) if e1 == e2 => (e1, env1, ls1, env2, ls2),
        _ => return None,
    };
    let hot = tc.pool.get_expr(expr)?;
    let lbr = hot.loose_bvar_range;
    let has_lparam = (hot.flags & expr_flags::HAS_LEVEL_PARAM) != 0;
    if ls1 != ls2
        && has_lparam
        && !level_substs_equiv(&mut tc.pool, &tc.scratch.nbe_levels, ls1, ls2)
    {
        return None;
    }
    if env1 == env2 {
        return Some(EMPTY_PAIR_SLICE);
    }
    if lbr == u16::MAX {
        return None;
    }
    let v_mark = tc.scratch.val_buf.len();
    let mut cur1 = env1;
    let mut cur2 = env2;
    let mut pair_count = 0usize;
    for _ in 0..lbr {
        if cur1 == cur2 {
            break;
        }
        if cur1 == EMPTY_ENV || cur2 == EMPTY_ENV {
            tc.scratch.val_buf.truncate(v_mark);
            return None;
        }
        let f1 = *tc.nbe.get_env(cur1);
        let f2 = *tc.nbe.get_env(cur2);
        if f1.val != f2.val {
            if (f1.val == v1 && f2.val == v2) || (f1.val == v2 && f2.val == v1) {
                tc.scratch.val_buf.truncate(v_mark);
                return None;
            }
            let key = if f1.val.0 <= f2.val.0 {
                (f1.val.0, f2.val.0)
            } else {
                (f2.val.0, f1.val.0)
            };
            match ds.val_defeq_cache.get(&key) {
                Some(&true) => {}
                Some(&false) => {
                    tc.scratch.val_buf.truncate(v_mark);
                    return None;
                }
                None => {
                    let mut dup = false;
                    let mut k = v_mark;
                    while k < tc.scratch.val_buf.len() {
                        let p0 = tc.scratch.val_buf[k];
                        let p1 = tc.scratch.val_buf[k + 1];
                        if (p0 == f1.val && p1 == f2.val) || (p0 == f2.val && p1 == f1.val) {
                            dup = true;
                            break;
                        }
                        k += 2;
                    }
                    if !dup {
                        if pair_count >= MAX_CLOSURE_ENV_SHORTCUT_PAIRS {
                            tc.scratch.val_buf.truncate(v_mark);
                            return None;
                        }
                        tc.scratch.val_buf.push(f1.val);
                        tc.scratch.val_buf.push(f2.val);
                        pair_count += 1;
                    }
                }
            }
        }
        cur1 = f1.prev;
        cur2 = f2.prev;
    }
    let v_end = tc.scratch.val_buf.len();
    let pairs = build_val_interleaved_pairs_cheap_first_into(tc, env, None, v_mark, v_end);
    tc.scratch.val_buf.truncate(v_mark);
    Some(pairs)
}

/// Step 4 structural fast-paths directly on `NbeVal` (`==`, `Sort`, `LitNat`, `LitStr`, `Pi`).
fn try_structural_fast_paths_val(
    env: &KernelEnv<'_>,
    tc: &mut TcState<'_>,
    v1: ValId,
    v2: ValId,
    ds: &mut DefEqValScratch,
) -> Result<Option<DefEqValState>, KernelError> {
    if v1 == v2 || same_expr_closure_envs_already_eq(tc, v1, v2, ds) {
        return Ok(Some(DefEqValState::Return(true)));
    }
    match (*tc.nbe.get_val(v1), *tc.nbe.get_val(v2)) {
        (NbeVal::Sort(l1), NbeVal::Sort(l2)) => Ok(Some(DefEqValState::Return(
            tc.pool.levels.is_equiv(l1, l2),
        ))),
        (NbeVal::LitNatSmall(a), NbeVal::LitNatSmall(b)) => {
            Ok(Some(DefEqValState::Return(a == b)))
        }
        (NbeVal::LitNatSmall(_), NbeVal::LitNatBig(_))
        | (NbeVal::LitNatBig(_), NbeVal::LitNatSmall(_)) => Ok(Some(DefEqValState::Return(false))),
        (NbeVal::LitNatBig(i1), NbeVal::LitNatBig(i2)) => Ok(Some(DefEqValState::Return(
            i1 == i2 || tc.scratch.big_nats[i1 as usize] == tc.scratch.big_nats[i2 as usize],
        ))),
        (NbeVal::LitStr(e1), NbeVal::LitStr(e2)) => Ok(Some(DefEqValState::Return(
            e1 == e2 || tc.pool.get_str(e1) == tc.pool.get_str(e2),
        ))),
        (
            NbeVal::Pi {
                expr: e1,
                env: env1,
                lsubst: ls1,
            },
            NbeVal::Pi {
                expr: e2,
                env: env2,
                lsubst: ls2,
            },
        ) => {
            if e1 == e2 {
                if let Some(pairs) = try_same_expr_closure_env_shortcut(env, tc, v1, v2, ds) {
                    if pairs.len == 0 {
                        return Ok(Some(DefEqValState::Return(true)));
                    }
                    let first = tc.scratch.defeq_val_pair_buf[pairs.start as usize];
                    ds.stack.push(DefEqValFrame::ClosureEnvShortcut {
                        cur1: v1,
                        cur2: v2,
                        pairs,
                        idx: 1,
                    });
                    return Ok(Some(DefEqValState::CheckPair {
                        v1: first.0,
                        v2: first.1,
                    }));
                }
            }
            let env1_len = whnf::compute_env_len(tc, env1);
            let env2_len = whnf::compute_env_len(tc, env2);
            Ok(Some(DefEqValState::ForallValLoop {
                e1,
                env1,
                env1_len,
                ls1,
                e2,
                env2,
                env2_len,
                ls2,
                saved_len: tc.local_ctx.len(),
            }))
        }
        _ => Ok(None),
    }
}

/// O(1) non-Prop check for a constant head `name.{levels}` applied to `spine_len` arguments.
#[inline]
fn decl_const_known_non_prop(
    env: &KernelEnv<'_>,
    tc: &mut TcState<'_>,
    name: NameId,
    levels: LevelSliceId,
    spine_len: u32,
) -> bool {
    if let Some(ctor) = env.get_ctor(tc.decl_cutoff, name) {
        let Some(ind_meta) = env.get_ind_meta(tc.decl_cutoff, ctor.indep_ind) else {
            return false;
        };
        if levels.len(&tc.scratch.nbe_levels) != ctor.level_params.len() {
            return false;
        }
        if spine_len > ctor.num_params + ctor.num_fields {
            return false;
        }
        if whnf::level_is_always_nonzero(&tc.pool, ind_meta.result_level) {
            return true;
        }
        if ind_meta.level_params.is_empty() {
            return !tc.pool.levels.is_zero(ind_meta.result_level);
        }
        let lp = tc
            .scratch
            .nbe_levels
            .intern_names_as_levels(&ind_meta.level_params);
        let lsubst = tc.scratch.nbe_levels.intern_subst(lp, levels);
        let inst_l = whnf::subst_level_with_id(
            &mut tc.pool,
            &tc.scratch.nbe_levels,
            ind_meta.result_level,
            lsubst,
        );
        return !tc.pool.levels.is_zero(inst_l);
    }
    if let Some(ind_meta) = env.get_ind_meta(tc.decl_cutoff, name) {
        return levels.len(&tc.scratch.nbe_levels) == ind_meta.level_params.len()
            && spine_len <= ind_meta.num_params + ind_meta.num_indices;
    }
    let Some(did) = env.get_registered(tc.decl_cutoff, name) else {
        return false;
    };
    let decl_lparams: &[NameId] = match env.arena.get_decl(did) {
        Decl::Definition { level_params, .. }
        | Decl::Axiom { level_params, .. }
        | Decl::Opaque { level_params, .. }
        | Decl::Theorem { level_params, .. } => level_params.as_ref(),
        Decl::Recursor(rec) => rec.level_params.as_ref(),
        _ => return false,
    };
    if levels.len(&tc.scratch.nbe_levels) != decl_lparams.len() {
        return false;
    }
    match whnf::get_or_analyze_decl_prop_info(env, tc, did) {
        whnf::DeclPropInfo::AlwaysNonProp { max_arity } => spine_len <= max_arity as u32,
        whnf::DeclPropInfo::NonPropIfLevelNonZero {
            max_arity,
            level_expr,
        } => {
            if spine_len > max_arity as u32 {
                return false;
            }
            if decl_lparams.is_empty() {
                return !tc.pool.levels.is_zero(level_expr);
            }
            let lp = tc.scratch.nbe_levels.intern_names_as_levels(decl_lparams);
            let lsubst = tc.scratch.nbe_levels.intern_subst(lp, levels);
            let inst_l = whnf::subst_level_with_id(
                &mut tc.pool,
                &tc.scratch.nbe_levels,
                level_expr,
                lsubst,
            );
            !tc.pool.levels.is_zero(inst_l)
        }
        _ => false,
    }
}

/// Conservative O(1) non-Prop bypass (Defense #2): returns `true` ONLY when `val` is guaranteed
/// to have a non-Prop, non-stuck sort (zero `readback_val`, zero `infer_type`).
#[inline]
fn try_val_known_non_prop(env: &KernelEnv<'_>, tc: &mut TcState<'_>, val: ValId) -> bool {
    match *tc.nbe.get_val(val) {
        NbeVal::Sort(_) => true,
        NbeVal::LitNatSmall(_) | NbeVal::LitNatBig(_) => env
            .well_known
            .nat
            .and_then(|n| env.get_ind_meta(tc.decl_cutoff, n))
            .is_some_and(|m| !tc.pool.levels.is_zero(m.result_level)),
        NbeVal::LitStr(_) => env
            .well_known
            .string
            .and_then(|n| env.get_ind_meta(tc.decl_cutoff, n))
            .is_some_and(|m| !tc.pool.levels.is_zero(m.result_level)),
        NbeVal::ConstLazy {
            name,
            levels,
            spine,
        } => {
            let spine_len = whnf::compute_spine_len(tc, spine);
            decl_const_known_non_prop(env, tc, name, levels, spine_len)
        }
        NbeVal::Lam { expr, lsubst, .. } => {
            let mut cur = tc.pool.strip_mdata(expr);
            while let Some(hot) = tc.pool.get_expr(cur) {
                if hot.tag == ExprTag::Lam {
                    cur = tc.pool.strip_mdata(ExprId(hot.b));
                } else {
                    break;
                }
            }
            let Some(bhot) = tc.pool.get_expr(cur) else {
                return false;
            };
            match bhot.tag {
                ExprTag::Sort | ExprTag::ForallE => true,
                ExprTag::LitNat => env
                    .well_known
                    .nat
                    .and_then(|n| env.get_ind_meta(tc.decl_cutoff, n))
                    .is_some_and(|m| !tc.pool.levels.is_zero(m.result_level)),
                ExprTag::LitStr => env
                    .well_known
                    .string
                    .and_then(|n| env.get_ind_meta(tc.decl_cutoff, n))
                    .is_some_and(|m| !tc.pool.levels.is_zero(m.result_level)),
                ExprTag::Const | ExprTag::App => {
                    let mut head = cur;
                    let mut app_args = 0u32;
                    while let Some(hh) = tc.pool.get_expr(head) {
                        if hh.tag == ExprTag::App {
                            app_args += 1;
                            head = tc.pool.strip_mdata(ExprId(hh.a));
                        } else {
                            break;
                        }
                    }
                    let Some(hhot) = tc.pool.get_expr(head) else {
                        return false;
                    };
                    if hhot.tag != ExprTag::Const {
                        return false;
                    }
                    let cname = NameId(hhot.a);
                    let raw_ls_len = hhot.c as usize;
                    let const_ls = if raw_ls_len == 0 {
                        whnf::EMPTY_LEVEL_SLICE
                    } else if lsubst.is_empty() || (hhot.flags & expr_flags::HAS_LEVEL_PARAM) == 0 {
                        let Some(raw_ls) = tc.pool.get_const_levels(head) else {
                            return false;
                        };
                        tc.scratch.nbe_levels.intern_levels(raw_ls)
                    } else if raw_ls_len <= 16 {
                        let mut raw_arr = [LevelId::ZERO; 16];
                        {
                            let Some(raw_ls) = tc.pool.get_const_levels(head) else {
                                return false;
                            };
                            raw_arr[..raw_ls_len].copy_from_slice(raw_ls);
                        }
                        let mut inst_arr = [LevelId::ZERO; 16];
                        for i in 0..raw_ls_len {
                            inst_arr[i] = whnf::subst_level_with_id(
                                &mut tc.pool,
                                &tc.scratch.nbe_levels,
                                raw_arr[i],
                                lsubst,
                            );
                        }
                        tc.scratch.nbe_levels.intern_levels(&inst_arr[..raw_ls_len])
                    } else {
                        return false;
                    };
                    decl_const_known_non_prop(env, tc, cname, const_ls, app_args)
                }
                _ => false,
            }
        }
        _ => false,
    }
}

/// Value-level type peeling for `ConstLazy` applications known to return a `Prop` inductive
/// (`AlwaysPropInd` or `Prop` `Constructor`): computes the instantiated type directly as a `ValId`
/// without reading back ANY unused arguments (e.g., proof trees `h1, h2` in `Eq.trans`).
#[inline]
fn try_const_known_prop_type_val(
    env: &KernelEnv<'_>,
    tc: &mut TcState<'_>,
    name: NameId,
    levels: LevelSliceId,
    spine: SpineId,
) -> Option<ValId> {
    let spine_len = whnf::compute_spine_len(tc, spine);
    let (decl_ty, decl_lparams): (ExprId, &[NameId]) =
        if let Some(ctor) = env.get_ctor(tc.decl_cutoff, name) {
            let ind_meta = env.get_ind_meta(tc.decl_cutoff, ctor.indep_ind)?;
            if !tc.pool.levels.is_zero(ind_meta.result_level)
                || levels.len(&tc.scratch.nbe_levels) != ctor.level_params.len()
                || spine_len > ctor.num_params + ctor.num_fields
            {
                return None;
            }
            (ctor.ty, ctor.level_params.as_ref())
        } else {
            let did = env.get_registered(tc.decl_cutoff, name)?;
            let whnf::DeclPropInfo::AlwaysPropInd { max_arity } =
                whnf::get_or_analyze_decl_prop_info(env, tc, did)
            else {
                return None;
            };
            if spine_len > max_arity as u32 {
                return None;
            }
            let (ty, lps): (ExprId, &[NameId]) = match env.arena.get_decl(did) {
                Decl::Definition {
                    ty, level_params, ..
                }
                | Decl::Axiom {
                    ty, level_params, ..
                }
                | Decl::Opaque {
                    ty, level_params, ..
                }
                | Decl::Theorem {
                    ty, level_params, ..
                } => (*ty, level_params.as_ref()),
                _ => return None,
            };
            if levels.len(&tc.scratch.nbe_levels) != lps.len() {
                return None;
            }
            (ty, lps)
        };

    let mut cur_ty = tc.pool.strip_mdata(decl_ty);
    for _ in 0..spine_len {
        let hot = tc.pool.get_expr(cur_ty)?;
        if hot.tag != ExprTag::ForallE {
            return None;
        }
        cur_ty = tc.pool.strip_mdata(ExprId(hot.b));
    }
    let ret_hot = tc.pool.get_expr(cur_ty)?;
    let (args_env, env_len) = if ret_hot.loose_bvar_range == 0 || spine_len == 0 {
        (EMPTY_ENV, 0u32)
    } else {
        let mut env_acc = EMPTY_ENV;
        let mut len_acc = 0u32;
        let mut cur_sp = spine;
        while cur_sp != EMPTY_SPINE {
            let sp_node = *tc.nbe.get_spine(cur_sp);
            len_acc += 1;
            env_acc = whnf::intern_env(tc, sp_node.arg, env_acc, len_acc);
            cur_sp = sp_node.prev;
        }
        (env_acc, len_acc)
    };
    let lsubst = if !decl_lparams.is_empty() && (ret_hot.flags & expr_flags::HAS_LEVEL_PARAM) != 0 {
        let lp = tc.scratch.nbe_levels.intern_names_as_levels(decl_lparams);
        tc.scratch.nbe_levels.intern_subst(lp, levels)
    } else {
        EMPTY_LEVEL_SUBST
    };
    Some(whnf::intern_thunk_with_env(
        env, tc, cur_ty, args_env, env_len, lsubst,
    ))
}

/// Peels a `ForallE` telescope in `NbeVal` along `spine`, evaluating non-`ForallE` type aliases
/// lazily via `eval_val_to_whnf(DeltaMode::Full)` without ever reading back any argument in `spine`.
fn peel_pi_spine_val<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    head_ty: ExprId,
    head_env: EnvId,
    head_env_len: u32,
    head_lsubst: LevelSubstId,
    mut spine: SpineId,
) -> Result<Option<ValId>, KernelError> {
    let mut cur_ty = head_ty;
    let mut cur_env = head_env;
    let mut cur_env_len = head_env_len;
    let mut cur_lsubst = head_lsubst;

    while spine != EMPTY_SPINE {
        let sp_node = *tc.nbe.get_spine(spine);
        spine = sp_node.prev;

        cur_ty = tc.pool.strip_mdata(cur_ty);
        let Some(mut hot) = tc.pool.get_expr(cur_ty) else {
            return Ok(None);
        };
        if hot.tag != ExprTag::ForallE {
            let ty_thunk =
                whnf::intern_thunk_with_env(env, tc, cur_ty, cur_env, cur_env_len, cur_lsubst);
            let ty_w = whnf::eval_val_to_whnf(env, tc, ty_thunk, DeltaMode::Full, None, None)?;
            match *tc.nbe.get_val(ty_w) {
                NbeVal::Pi {
                    expr,
                    env: pe,
                    lsubst: pl,
                } => {
                    cur_ty = tc.pool.strip_mdata(expr);
                    cur_env = pe;
                    cur_env_len = whnf::compute_env_len(tc, pe);
                    cur_lsubst = pl;
                    let Some(ph) = tc.pool.get_expr(cur_ty) else {
                        return Ok(None);
                    };
                    if ph.tag != ExprTag::ForallE {
                        return Ok(None);
                    }
                    hot = ph;
                }
                _ => return Ok(None),
            }
        }
        let body = ExprId(hot.b);
        let body_closed = tc
            .pool
            .get_expr(body)
            .is_some_and(|h| h.loose_bvar_range == 0);
        if body_closed {
            cur_env = EMPTY_ENV;
            cur_env_len = 0;
        } else {
            cur_env_len += 1;
            cur_env = whnf::intern_env(tc, sp_node.arg, cur_env, cur_env_len);
        }
        cur_ty = body;
    }

    Ok(Some(whnf::intern_thunk_with_env(
        env,
        tc,
        cur_ty,
        cur_env,
        cur_env_len,
        cur_lsubst,
    )))
}

/// Pure value-level unchecked type inference (`infer_only`) for `ConstLazy`, `NeutralFVar`,
/// and `NeutralProj` — computes the result type as a `ValId` without reading back any spine
/// arguments or captured closures.
fn infer_val_type_fast<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    val: ValId,
    depth: u8,
) -> Result<Option<ValId>, KernelError> {
    if depth >= 8 {
        return Ok(None);
    }
    match *tc.nbe.get_val(val) {
        NbeVal::ConstLazy {
            name,
            levels,
            spine,
        } => {
            let Some(did) = env.get_registered(tc.decl_cutoff, name) else {
                return Ok(None);
            };
            let (decl_ty, decl_lparams): (ExprId, &[NameId]) = match env.arena.get_decl(did) {
                Decl::Definition {
                    ty, level_params, ..
                }
                | Decl::Axiom {
                    ty, level_params, ..
                }
                | Decl::Opaque {
                    ty, level_params, ..
                }
                | Decl::Theorem {
                    ty, level_params, ..
                }
                | Decl::Quot {
                    ty, level_params, ..
                } => (*ty, level_params.as_ref()),
                Decl::Inductive(ind) => (ind.ty, ind.level_params.as_ref()),
                Decl::Constructor(ctor) => (ctor.ty, ctor.level_params.as_ref()),
                Decl::Recursor(rec) => (rec.ty, rec.level_params.as_ref()),
            };
            if levels.len(&tc.scratch.nbe_levels) != decl_lparams.len() {
                return Ok(None);
            }
            let lsubst = if !decl_lparams.is_empty()
                && tc
                    .pool
                    .get_expr(decl_ty)
                    .is_some_and(|h| (h.flags & expr_flags::HAS_LEVEL_PARAM) != 0)
            {
                let lp = tc.scratch.nbe_levels.intern_names_as_levels(decl_lparams);
                tc.scratch.nbe_levels.intern_subst(lp, levels)
            } else {
                EMPTY_LEVEL_SUBST
            };
            peel_pi_spine_val(env, tc, decl_ty, EMPTY_ENV, 0, lsubst, spine)
        }
        NbeVal::NeutralFVar { fvar, spine } => {
            let Some(decl) = tc.local_ctx.get(fvar) else {
                return Ok(None);
            };
            let fvar_ty = decl.ty;
            peel_pi_spine_val(env, tc, fvar_ty, EMPTY_ENV, 0, EMPTY_LEVEL_SUBST, spine)
        }
        NbeVal::NeutralProj {
            struct_name,
            field_idx,
            struct_val,
            spine,
        } => {
            let Some(ind_meta) = env.get_ind_meta(tc.decl_cutoff, struct_name) else {
                return Ok(None);
            };
            if ind_meta.all.len() != 1
                || ind_meta.num_indices != 0
                || ind_meta.num_nested != 0
                || ind_meta.ctors.len() != 1
                || ind_meta.is_prop
                || tc.pool.levels.is_zero(ind_meta.result_level)
                || field_idx >= ind_meta.structure_eta.num_fields
            {
                return Ok(None);
            }
            let Some(ctor) = env.get_ctor(tc.decl_cutoff, ind_meta.ctors[0]) else {
                return Ok(None);
            };
            if field_idx >= ctor.num_fields || ctor.num_params != ind_meta.num_params {
                return Ok(None);
            }
            let Some(struct_ty_v) = infer_val_type_fast(env, tc, struct_val, depth + 1)? else {
                return Ok(None);
            };
            let struct_ty_w =
                whnf::eval_val_to_whnf(env, tc, struct_ty_v, DeltaMode::Full, None, None)?;
            let NbeVal::ConstLazy {
                name: ty_name,
                levels: ind_ls,
                spine: ind_sp,
            } = *tc.nbe.get_val(struct_ty_w)
            else {
                return Ok(None);
            };
            if ty_name != struct_name
                || ind_ls.len(&tc.scratch.nbe_levels) != ind_meta.level_params.len()
                || ind_ls.len(&tc.scratch.nbe_levels) != ctor.level_params.len()
            {
                return Ok(None);
            }
            // Fall back to `validate_proj_safety` whenever a universe-polymorphic structure is
            // instantiated into `Prop` (`Sort 0`), so Prop-projection rules are never bypassed.
            if !whnf::level_is_always_nonzero(&tc.pool, ind_meta.result_level) {
                let ind_lsubst = if ind_meta.level_params.is_empty() {
                    EMPTY_LEVEL_SUBST
                } else {
                    let lp = tc
                        .scratch
                        .nbe_levels
                        .intern_names_as_levels(&ind_meta.level_params);
                    tc.scratch.nbe_levels.intern_subst(lp, ind_ls)
                };
                let inst_l = whnf::subst_level_with_id(
                    &mut tc.pool,
                    &tc.scratch.nbe_levels,
                    ind_meta.result_level,
                    ind_lsubst,
                );
                if tc.pool.levels.is_zero(inst_l) {
                    return Ok(None);
                }
            }
            let ctor_lsubst = if !ctor.level_params.is_empty()
                && tc
                    .pool
                    .get_expr(ctor.ty)
                    .is_some_and(|h| (h.flags & expr_flags::HAS_LEVEL_PARAM) != 0)
            {
                let lp = tc
                    .scratch
                    .nbe_levels
                    .intern_names_as_levels(&ctor.level_params);
                tc.scratch.nbe_levels.intern_subst(lp, ind_ls)
            } else {
                EMPTY_LEVEL_SUBST
            };
            let mut cur_ty = tc.pool.strip_mdata(ctor.ty);
            let mut cur_env = EMPTY_ENV;
            let mut cur_env_len = 0u32;
            let mut cur_sp = ind_sp;
            for _ in 0..ctor.num_params {
                if cur_sp == EMPTY_SPINE {
                    return Ok(None);
                }
                let sp_node = *tc.nbe.get_spine(cur_sp);
                cur_sp = sp_node.prev;
                let Some(hot) = tc.pool.get_expr(cur_ty) else {
                    return Ok(None);
                };
                if hot.tag != ExprTag::ForallE {
                    return Ok(None);
                }
                let body = ExprId(hot.b);
                if tc
                    .pool
                    .get_expr(body)
                    .is_some_and(|h| h.loose_bvar_range == 0)
                {
                    cur_env = EMPTY_ENV;
                    cur_env_len = 0;
                } else {
                    cur_env_len += 1;
                    cur_env = whnf::intern_env(tc, sp_node.arg, cur_env, cur_env_len);
                }
                cur_ty = tc.pool.strip_mdata(body);
            }
            if cur_sp != EMPTY_SPINE {
                return Ok(None);
            }
            for f in 0..field_idx {
                let Some(hot) = tc.pool.get_expr(cur_ty) else {
                    return Ok(None);
                };
                if hot.tag != ExprTag::ForallE {
                    return Ok(None);
                }
                let body = ExprId(hot.b);
                if tc
                    .pool
                    .get_expr(body)
                    .is_some_and(|h| h.loose_bvar_range == 0)
                {
                    cur_env = EMPTY_ENV;
                    cur_env_len = 0;
                } else {
                    let prev_proj = whnf::intern_val(
                        tc,
                        NbeVal::NeutralProj {
                            struct_name,
                            field_idx: f,
                            struct_val,
                            spine: EMPTY_SPINE,
                        },
                    );
                    cur_env_len += 1;
                    cur_env = whnf::intern_env(tc, prev_proj, cur_env, cur_env_len);
                }
                cur_ty = tc.pool.strip_mdata(body);
            }
            let Some(fhot) = tc.pool.get_expr(cur_ty) else {
                return Ok(None);
            };
            if fhot.tag != ExprTag::ForallE {
                return Ok(None);
            }
            let field_ty_raw = ExprId(fhot.a);
            peel_pi_spine_val(
                env,
                tc,
                field_ty_raw,
                cur_env,
                cur_env_len,
                ctor_lsubst,
                spine,
            )
        }
        _ => Ok(None),
    }
}

/// Checks whether `ty_val` (a type in `NbeVal`) has sort `Prop` (`Sort 0`), staying in `NbeVal`
/// for `Sort`, `Inductive` types, type aliases, and `Pi` telescopes with `Sort`/`Inductive`
/// codomains; falls back to `readback_val_public` + `is_prop_cached` (strict `ensure_sort`)
/// for stuck or symbolic types (preserving Defense #2 `#14807`).
fn val_type_is_prop<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    ty_val: ValId,
    ds: &mut DefEqValScratch,
) -> Result<bool, KernelError> {
    let mut ty_w = whnf::eval_val_to_whnf(env, tc, ty_val, DeltaMode::Off, None, None)?;
    for _ in 0..32 {
        match *tc.nbe.get_val(ty_w) {
            NbeVal::Sort(_) => return Ok(false),
            NbeVal::ConstLazy {
                name,
                levels,
                spine,
            } => {
                if let Some(ind_meta) = env.get_ind_meta(tc.decl_cutoff, name) {
                    if levels.len(&tc.scratch.nbe_levels) == ind_meta.level_params.len()
                        && whnf::compute_spine_len(tc, spine)
                            == ind_meta.num_params + ind_meta.num_indices
                    {
                        if whnf::level_is_always_nonzero(&tc.pool, ind_meta.result_level) {
                            return Ok(false);
                        }
                        if ind_meta.level_params.is_empty() {
                            return Ok(tc.pool.levels.is_zero(ind_meta.result_level));
                        }
                        let lp = tc
                            .scratch
                            .nbe_levels
                            .intern_names_as_levels(&ind_meta.level_params);
                        let lsubst = tc.scratch.nbe_levels.intern_subst(lp, levels);
                        let inst_l = whnf::subst_level_with_id(
                            &mut tc.pool,
                            &tc.scratch.nbe_levels,
                            ind_meta.result_level,
                            lsubst,
                        );
                        return Ok(tc.pool.levels.is_zero(inst_l));
                    }
                } else if is_unfoldable_def(env, tc.decl_cutoff, name) {
                    let next = whnf::eval_val_to_whnf(env, tc, ty_w, DeltaMode::Full, None, None)?;
                    if next != ty_w {
                        ty_w = next;
                        continue;
                    }
                }
                break;
            }
            NbeVal::Pi { expr, lsubst, .. } => {
                let mut cur = tc.pool.strip_mdata(expr);
                while let Some(hot) = tc.pool.get_expr(cur) {
                    if hot.tag == ExprTag::ForallE {
                        cur = tc.pool.strip_mdata(ExprId(hot.b));
                    } else {
                        break;
                    }
                }
                if let Some(chot) = tc.pool.get_expr(cur) {
                    if chot.tag == ExprTag::Sort {
                        return Ok(false);
                    }
                    if chot.tag == ExprTag::Const || chot.tag == ExprTag::App {
                        let mut head = cur;
                        let mut app_args = 0u32;
                        while let Some(hh) = tc.pool.get_expr(head) {
                            if hh.tag == ExprTag::App {
                                app_args += 1;
                                head = tc.pool.strip_mdata(ExprId(hh.a));
                            } else {
                                break;
                            }
                        }
                        if let Some(hhot) = tc.pool.get_expr(head) {
                            if hhot.tag == ExprTag::Const {
                                if let Some(ind_meta) =
                                    env.get_ind_meta(tc.decl_cutoff, NameId(hhot.a))
                                {
                                    let raw_ls_len = hhot.c as usize;
                                    if raw_ls_len == ind_meta.level_params.len()
                                        && app_args == ind_meta.num_params + ind_meta.num_indices
                                    {
                                        if whnf::level_is_always_nonzero(
                                            &tc.pool,
                                            ind_meta.result_level,
                                        ) {
                                            return Ok(false);
                                        }
                                        if tc.pool.levels.is_zero(ind_meta.result_level) {
                                            return Ok(true);
                                        }
                                        if raw_ls_len <= 16 {
                                            if let Some(raw_ls) = tc.pool.get_const_levels(head) {
                                                let mut raw_arr = [LevelId::ZERO; 16];
                                                raw_arr[..raw_ls_len].copy_from_slice(raw_ls);
                                                let mut inst_arr = [LevelId::ZERO; 16];
                                                for i in 0..raw_ls_len {
                                                    inst_arr[i] = if lsubst.is_empty() {
                                                        raw_arr[i]
                                                    } else {
                                                        whnf::subst_level_with_id(
                                                            &mut tc.pool,
                                                            &tc.scratch.nbe_levels,
                                                            raw_arr[i],
                                                            lsubst,
                                                        )
                                                    };
                                                }
                                                let head_ls_id = tc
                                                    .scratch
                                                    .nbe_levels
                                                    .intern_levels(&inst_arr[..raw_ls_len]);
                                                let lp = tc
                                                    .scratch
                                                    .nbe_levels
                                                    .intern_names_as_levels(&ind_meta.level_params);
                                                let sub = tc
                                                    .scratch
                                                    .nbe_levels
                                                    .intern_subst(lp, head_ls_id);
                                                let inst_l = whnf::subst_level_with_id(
                                                    &mut tc.pool,
                                                    &tc.scratch.nbe_levels,
                                                    ind_meta.result_level,
                                                    sub,
                                                );
                                                return Ok(tc.pool.levels.is_zero(inst_l));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                break;
            }
            _ => break,
        }
    }
    let ty_expr = whnf::readback_val_public(env, tc, ty_w)?;
    is_prop_cached(env, tc, ty_expr, &mut ds.expr_prop_cache)
}

/// Value-level Prop / non-Prop check for `NbeVal::Lam` with `LetE`/`BVar`/`FVar`/`Proj`/`App`
/// bodies: opens the `Lam`/`LetE` telescope directly in `NbeVal` without `finish_lam_pi_readback`
/// on the closure body. Returns `Ok(Some(None))` when proven non-Prop, `Ok(Some(Some(pi_ty_val)))`
/// when proven Prop (reading back only the small body type `body_ty_val`), or `Ok(None)` to fall back.
fn check_lam_val_is_prop_fast<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    expr: ExprId,
    lam_env: EnvId,
    lsubst: LevelSubstId,
    ds: &mut DefEqValScratch,
) -> Result<Option<Option<ValId>>, KernelError> {
    let saved_ctx_len = tc.local_ctx.len();
    let res = (|| -> Result<Option<Option<ValId>>, KernelError> {
        let mut cur = tc.pool.strip_mdata(expr);
        let mut cur_env = lam_env;
        let mut cur_env_len = whnf::compute_env_len(tc, lam_env);
        let mut binders = [(NameId::ANONYMOUS, BinderInfo::Default, ExprId(0), FVarId(0)); 64];
        let mut peeled = 0usize;
        while peeled < binders.len() {
            let Some(hot) = tc.pool.get_expr(cur) else {
                return Ok(None);
            };
            if hot.tag != ExprTag::Lam {
                break;
            }
            let dom_raw = ExprId(hot.a);
            let d_val =
                whnf::intern_thunk_with_env(env, tc, dom_raw, cur_env, cur_env_len, lsubst);
            let d_expr = materialize_dom_expr(env, tc, dom_raw, cur_env, lsubst, d_val)?;
            let cb = tc.pool.get_binder(cur).unwrap_or(ColdBinder {
                name: NameId::ANONYMOUS,
                info: BinderInfo::Default,
            });
            let fv = tc.local_ctx.push_local(d_expr, cb.info);
            binders[peeled] = (cb.name, cb.info, d_expr, fv);
            let fv_val = whnf::intern_val(
                tc,
                NbeVal::NeutralFVar {
                    fvar: fv,
                    spine: EMPTY_SPINE,
                },
            );
            cur_env_len += 1;
            cur_env = whnf::intern_env(tc, fv_val, cur_env, cur_env_len);
            cur = tc.pool.strip_mdata(ExprId(hot.b));
            peeled += 1;
        }
        let mut let_peeled = 0u32;
        while let_peeled < 64 {
            let Some(hot) = tc.pool.get_expr(cur) else {
                return Ok(None);
            };
            if hot.tag != ExprTag::LetE {
                break;
            }
            let val_raw = ExprId(hot.b);
            let val_v =
                whnf::intern_thunk_with_env(env, tc, val_raw, cur_env, cur_env_len, lsubst);
            cur_env_len += 1;
            cur_env = whnf::intern_env(tc, val_v, cur_env, cur_env_len);
            cur = tc.pool.strip_mdata(ExprId(hot.c));
            let_peeled += 1;
        }
        let body_val = whnf::intern_thunk_with_env(env, tc, cur, cur_env, cur_env_len, lsubst);
        let body_w = whnf::eval_val_to_whnf(env, tc, body_val, DeltaMode::Off, None, None)?;
        if try_val_known_non_prop(env, tc, body_w) {
            return Ok(Some(None));
        }
        let body_ty_opt = if let NbeVal::ConstLazy {
            name,
            levels,
            spine,
        } = *tc.nbe.get_val(body_w)
        {
            if let Some(ty_v) = try_const_known_prop_type_val(env, tc, name, levels, spine) {
                Some((ty_v, true))
            } else if let Some(ty_v) = infer_val_type_fast(env, tc, body_w, 0)? {
                let is_p = val_type_is_prop(env, tc, ty_v, ds)?;
                Some((ty_v, is_p))
            } else {
                None
            }
        } else if let Some(ty_v) = infer_val_type_fast(env, tc, body_w, 0)? {
            let is_p = val_type_is_prop(env, tc, ty_v, ds)?;
            Some((ty_v, is_p))
        } else {
            None
        };
        if let Some((body_ty_val, is_p)) = body_ty_opt {
            if !is_p {
                return Ok(Some(None));
            }
            if peeled == 0 {
                return Ok(Some(Some(body_ty_val)));
            }
            // Body has type in `Prop`, so `fun (x_0 : d_0) .. => body` has type `∀ x_0.. => body_ty : Prop`.
            // Read back ONLY the small `body_ty_val` (never the lambda proof body!).
            let mut acc = whnf::readback_val_public(env, tc, body_ty_val)?;
            for i in (0..peeled).rev() {
                let (bname, binfo, bdom, bfv) = binders[i];
                let abs = tc.pool.abstract_fvar(acc, bfv);
                // Keep `bdom` unabstracted here; outer iterations call `abstract_fvar(acc, binders[j].3)`
                // across the enclosing `ForallE`, binding each earlier `FVar` in `bdom` at exact depth `i - 1 - j`.
                acc = tc.pool.mk_forall(bname, bdom, abs, binfo);
            }
            return Ok(Some(Some(whnf::intern_expr_to_val(env, tc, acc))));
        }
        Ok(None)
    })();
    tc.local_ctx.pop_to(saved_ctx_len);
    res
}

/// Returns `Ok(Some(ty_val))` if `val` has type `ty_val : Prop`, or `Ok(None)` if non-Prop.
/// Preserves Defense #2 (`ensure_sort` rejecting stuck `#14807` sorts) on every non-bypassed value.
#[inline]
fn check_val_is_prop<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    val: ValId,
    orig_expr: Option<ExprId>,
    ds: &mut DefEqValScratch,
) -> Result<Option<ValId>, KernelError> {
    if try_val_known_non_prop(env, tc, val) {
        return Ok(None);
    }
    if let Some(&cached) = ds.val_prop_cache.get(&val) {
        return Ok(cached);
    }
    match *tc.nbe.get_val(val) {
        NbeVal::ConstLazy {
            name,
            levels,
            spine,
        } => {
            if let Some(ty_val) = try_const_known_prop_type_val(env, tc, name, levels, spine) {
                let out = Some(ty_val);
                ds.val_prop_cache.insert(val, out);
                return Ok(out);
            }
            if let Some(ty_val) = infer_val_type_fast(env, tc, val, 0)? {
                let is_p = val_type_is_prop(env, tc, ty_val, ds)?;
                let out = is_p.then_some(ty_val);
                ds.val_prop_cache.insert(val, out);
                return Ok(out);
            }
        }
        NbeVal::NeutralFVar { .. } | NbeVal::NeutralProj { .. } => {
            if let Some(ty_val) = infer_val_type_fast(env, tc, val, 0)? {
                let is_p = val_type_is_prop(env, tc, ty_val, ds)?;
                let out = is_p.then_some(ty_val);
                ds.val_prop_cache.insert(val, out);
                return Ok(out);
            }
        }
        NbeVal::Lam {
            expr,
            env: lam_env,
            lsubst,
            ..
        } if lam_env != EMPTY_ENV || !lsubst.is_empty() => {
            if let Some(out) = check_lam_val_is_prop_fast(env, tc, expr, lam_env, lsubst, ds)? {
                ds.val_prop_cache.insert(val, out);
                return Ok(out);
            }
        }
        _ => {}
    }
    let ty = if let Some(oe) = orig_expr.and_then(|e| tc.scratch.infer_cache.get(&e.0).copied()) {
        ExprId(oe)
    } else {
        match *tc.nbe.get_val(val) {
            NbeVal::NeutralFVar {
                fvar,
                spine: EMPTY_SPINE,
            } => {
                if let Some(decl) = tc.local_ctx.get(fvar) {
                    decl.ty
                } else {
                    let expr = whnf::readback_val_public(env, tc, val)?;
                    infer::infer_type_only(env, tc, expr)?
                }
            }
            NbeVal::Lam {
                expr,
                env: EMPTY_ENV,
                lsubst: EMPTY_LEVEL_SUBST,
                ..
            } => {
                if let Some(&c) = tc.scratch.infer_cache.get(&expr.0) {
                    ExprId(c)
                } else {
                    infer::infer_type_only(env, tc, expr)?
                }
            }
            _ => {
                let expr = whnf::readback_val_public(env, tc, val)?;
                if let Some(&c) = tc.scratch.infer_cache.get(&expr.0) {
                    ExprId(c)
                } else {
                    infer::infer_type_only(env, tc, expr)?
                }
            }
        }
    };
    let is_p = is_prop_cached(env, tc, ty, &mut ds.expr_prop_cache)?;
    let out = if is_p {
        Some(whnf::intern_expr_to_val(env, tc, ty))
    } else {
        None
    };
    ds.val_prop_cache.insert(val, out);
    Ok(out)
}

#[inline]
fn is_prop_cached<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    ty: ExprId,
    open_prop_cache: &mut GenMap<ExprId, bool>,
) -> Result<bool, KernelError> {
    let clean = tc.pool.strip_mdata(ty);
    if let Some(hot) = tc.pool.get_expr(clean) {
        if hot.tag == ExprTag::Sort {
            return Ok(false);
        }
        if (hot.flags & expr_flags::HAS_FVAR) == 0 {
            if let Some(&cached) = tc
                .scratch
                .prop_cache
                .get(&ty.0)
                .or_else(|| (clean != ty).then(|| tc.scratch.prop_cache.get(&clean.0)).flatten())
            {
                return Ok(cached);
            }
            let res = infer::is_prop_only(env, tc, ty)?;
            tc.scratch.prop_cache.insert(ty.0, res);
            if clean != ty {
                tc.scratch.prop_cache.insert(clean.0, res);
            }
            return Ok(res);
        }
    }
    if let Some(&cached) = open_prop_cache.get(&ty) {
        return Ok(cached);
    }
    let res = infer::is_prop_only(env, tc, ty)?;
    open_prop_cache.insert(ty, res);
    Ok(res)
}

#[inline]
fn is_unfoldable_def(env: &KernelEnv<'_>, cutoff: u32, name: NameId) -> bool {
    let Some(did) = env.get_registered(cutoff, name) else {
        return false;
    };
    matches!(
        env.arena.get_decl(did),
        Decl::Definition {
            safety: DefinitionSafety::Safe,
            ..
        } | Decl::Theorem { .. }
    )
}

#[inline]
fn is_large_lit_nat(pool: &ExprPool<'_>, e: ExprId) -> bool {
    let clean = pool.strip_mdata(e);
    pool.get_expr(clean)
        .is_some_and(|hot| hot.tag == ExprTag::LitNat && !(hot.c == 0 && hot.b == 0 && hot.a < 16))
}

#[inline]
fn is_large_lit_nat_val(tc: &TcState<'_>, v: ValId) -> bool {
    match *tc.nbe.get_val(v) {
        NbeVal::LitNatSmall(n) => n >= 16,
        NbeVal::LitNatBig(_) => true,
        NbeVal::Thunk { expr, .. } => is_large_lit_nat(&tc.pool, expr),
        _ => false,
    }
}

/// Extracts the head `Nat` recursor name from an unforced `NbeVal` (`ConstLazy`, `MemoConst`, or `Thunk`).
#[inline]
fn peek_nat_rec_head(env: &KernelEnv<'_>, tc: &TcState<'_>, v: ValId) -> Option<NameId> {
    let rname = match *tc.nbe.get_val(v) {
        NbeVal::ConstLazy { name, spine, .. } | NbeVal::MemoConst { name, spine, .. }
            if spine != EMPTY_SPINE =>
        {
            name
        }
        NbeVal::Thunk { expr, .. } => {
            let hot = tc.pool.get_expr(expr)?;
            if hot.tag != ExprTag::App {
                return None;
            }
            unwrap_spine_head_const(&tc.pool, expr)?
        }
        _ => return None,
    };
    let rec = env.get_rec(tc.decl_cutoff, rname)?;
    if rec.k || rec.all.first().copied() != env.well_known.nat {
        return None;
    }
    Some(rname)
}

/// Unwraps a `Nat` recursor `NbeVal` (`ConstLazy`, `MemoConst`, or `Thunk`) into `(const_ls, arg_len)`
/// pushing its argument `ValId`s into `tc.scratch.val_buf`.
fn unwrap_nat_rec_val_into<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    v: ValId,
) -> Result<Option<(LevelSliceId, usize)>, KernelError> {
    match *tc.nbe.get_val(v) {
        NbeVal::ConstLazy { levels, spine, .. } | NbeVal::MemoConst { levels, spine, .. } => {
            let len = unwrap_val_spine_into(tc, spine);
            Ok(Some((levels, len)))
        }
        NbeVal::Thunk {
            expr,
            env: t_env,
            lsubst,
        } => {
            let expr_mark = tc.scratch.expr_buf.len();
            let head = unwrap_app_spine_into(&tc.pool, expr, &mut tc.scratch.expr_buf)?;
            let a_end = tc.scratch.expr_buf.len();
            let a_len = a_end - expr_mark;
            let head_clean = tc.pool.strip_mdata(head);
            let Some(hhot) = tc.pool.get_expr(head_clean) else {
                tc.scratch.expr_buf.truncate(expr_mark);
                return Ok(None);
            };
            let ls_len = hhot.c as usize;
            let const_ls = if ls_len == 0 {
                whnf::EMPTY_LEVEL_SLICE
            } else if lsubst.is_empty() || (hhot.flags & expr_flags::HAS_LEVEL_PARAM) == 0 {
                let Some(raw_ls) = tc.pool.get_const_levels(head_clean) else {
                    tc.scratch.expr_buf.truncate(expr_mark);
                    return Ok(None);
                };
                tc.scratch.nbe_levels.intern_levels(raw_ls)
            } else if ls_len <= 16 {
                let mut raw_arr = [LevelId::ZERO; 16];
                {
                    let Some(raw_ls) = tc.pool.get_const_levels(head_clean) else {
                        tc.scratch.expr_buf.truncate(expr_mark);
                        return Ok(None);
                    };
                    raw_arr[..ls_len].copy_from_slice(raw_ls);
                }
                let mut inst_arr = [LevelId::ZERO; 16];
                for i in 0..ls_len {
                    inst_arr[i] = whnf::subst_level_with_id(
                        &mut tc.pool,
                        &tc.scratch.nbe_levels,
                        raw_arr[i],
                        lsubst,
                    );
                }
                tc.scratch.nbe_levels.intern_levels(&inst_arr[..ls_len])
            } else {
                tc.scratch.expr_buf.truncate(expr_mark);
                return Ok(None);
            };
            let env_len = whnf::compute_env_len(tc, t_env);
            for i in expr_mark..a_end {
                let arg_e = tc.scratch.expr_buf[i];
                let arg_v = whnf::intern_thunk_with_env(env, tc, arg_e, t_env, env_len, lsubst);
                tc.scratch.val_buf.push(arg_v);
            }
            tc.scratch.expr_buf.truncate(expr_mark);
            Ok(Some((const_ls, a_len)))
        }
        _ => Ok(None),
    }
}

/// Positive-only pre-`whnf_core` structural congruence for same-head `Nat.rec` applications
/// on large numeric majors (`LitNat >= 16`), avoiding `O(2^K)` unrolling into `PProd` / `Nat.below`.
fn try_rec_shortcut_val<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    v1: ValId,
    v2: ValId,
    ds: &DefEqValScratch,
) -> Result<Option<PairSliceRef>, KernelError> {
    let Some(rname) = peek_nat_rec_head(env, tc, v1) else {
        return Ok(None);
    };
    if peek_nat_rec_head(env, tc, v2) != Some(rname) {
        return Ok(None);
    }
    let Some(rec) = env.get_rec(tc.decl_cutoff, rname) else {
        return Ok(None);
    };
    let major_idx =
        (rec.num_params + rec.num_motives + rec.num_minors + rec.num_indices) as usize;
    let v_mark = tc.scratch.val_buf.len();
    let Some((ls1, a1_len)) = unwrap_nat_rec_val_into(env, tc, v1)? else {
        tc.scratch.val_buf.truncate(v_mark);
        return Ok(None);
    };
    let a1_end = tc.scratch.val_buf.len();
    let Some((ls2, a2_len)) = unwrap_nat_rec_val_into(env, tc, v2)? else {
        tc.scratch.val_buf.truncate(v_mark);
        return Ok(None);
    };
    let a2_end = tc.scratch.val_buf.len();
    if a1_len != a2_len
        || major_idx >= a1_len
        || !(is_large_lit_nat_val(tc, tc.scratch.val_buf[v_mark + major_idx])
            && is_large_lit_nat_val(tc, tc.scratch.val_buf[a1_end + major_idx]))
        || !whnf::level_slices_equiv(&mut tc.pool, &tc.scratch.nbe_levels, ls1, ls2)
    {
        tc.scratch.val_buf.truncate(v_mark);
        return Ok(None);
    }
    let mut major_pair: Option<(ValId, ValId)> = None;
    let rest_mark = a2_end;
    for i in 0..a1_len {
        let a1 = tc.scratch.val_buf[v_mark + i];
        let a2 = tc.scratch.val_buf[a1_end + i];
        if a1 == a2 {
            continue;
        }
        let key = if a1.0 <= a2.0 {
            (a1.0, a2.0)
        } else {
            (a2.0, a1.0)
        };
        if ds.val_defeq_cache.get(&key) == Some(&true) {
            continue;
        }
        if i == major_idx {
            major_pair = Some((a1, a2));
        } else {
            tc.scratch.val_buf.push(a1);
            tc.scratch.val_buf.push(a2);
        }
    }
    let rest_end = tc.scratch.val_buf.len();
    let pairs =
        build_val_interleaved_pairs_cheap_first_into(tc, env, major_pair, rest_mark, rest_end);
    tc.scratch.val_buf.truncate(v_mark);
    Ok(Some(pairs))
}

#[inline]
fn should_try_args_before_unfold(env: &KernelEnv<'_>, cutoff: u32, name: NameId) -> bool {
    let Some(did) = env.get_registered(cutoff, name) else {
        return false;
    };
    matches!(
        env.arena.get_decl(did),
        Decl::Definition {
            hints: ReducibilityHints::Opaque,
            safety: DefinitionSafety::Safe,
            ..
        } | Decl::Theorem { .. }
    )
}

#[inline]
fn is_abbrev_def(env: &KernelEnv<'_>, cutoff: u32, name: NameId) -> bool {
    let Some(did) = env.get_registered(cutoff, name) else {
        return false;
    };
    matches!(
        env.arena.get_decl(did),
        Decl::Definition {
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            ..
        }
    )
}

#[inline]
fn is_nat_rec_app(pool: &ExprPool<'_>, env: &KernelEnv<'_>, cutoff: u32, e: ExprId) -> bool {
    let mut cur = pool.strip_mdata(e);
    let Some(hot) = pool.get_expr(cur) else {
        return false;
    };
    if hot.tag != ExprTag::App {
        return false;
    }
    loop {
        cur = pool.strip_mdata(cur);
        let Some(h) = pool.get_expr(cur) else {
            return false;
        };
        match h.tag {
            ExprTag::App => cur = ExprId(h.a),
            ExprTag::Const => {
                let Some(rec) = env.get_rec(cutoff, NameId(h.a)) else {
                    return false;
                };
                return !rec.k && rec.all.first().copied() == env.well_known.nat;
            }
            _ => return false,
        }
    }
}

#[inline]
fn is_val_nat_rec_app(env: &KernelEnv<'_>, tc: &TcState<'_>, v: ValId) -> bool {
    match *tc.nbe.get_val(v) {
        NbeVal::ConstLazy { name, spine, .. } | NbeVal::MemoConst { name, spine, .. }
            if spine != EMPTY_SPINE =>
        {
            env.get_rec(tc.decl_cutoff, name)
                .is_some_and(|rec| !rec.k && rec.all.first().copied() == env.well_known.nat)
        }
        NbeVal::Thunk { expr, .. } => is_nat_rec_app(&tc.pool, env, tc.decl_cutoff, expr),
        _ => false,
    }
}

#[inline]
fn unwrap_spine_head_const(pool: &ExprPool<'_>, e: ExprId) -> Option<NameId> {
    let mut cur = pool.strip_mdata(e);
    let max_steps = pool.arena().expr_hot.len() + pool.scratch_len() + 4;
    for _ in 0..max_steps {
        let hot = pool.get_expr(cur)?;
        match hot.tag {
            ExprTag::App => cur = pool.strip_mdata(ExprId(hot.a)),
            ExprTag::Const => return Some(NameId(hot.a)),
            _ => return None,
        }
    }
    None
}

/// Evaluates a pure numeric-literal native `Nat` operator (`Nat.succ` / 14 binary `Nat` ops)
/// with full `DeltaMode::Full` directly in `NbeVal` before `LazyDelta` would otherwise unfold
/// it into Peano `Nat.brecOn` / `Nat.div.go`.
fn try_eval_native_nat_val_before_unfold<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    cur: ValId,
    other: ValId,
    collector: &mut whnf::NbeCollector,
    ds: &mut DefEqValScratch,
) -> Result<Option<ValId>, KernelError> {
    let NbeVal::ConstLazy { name, spine, .. } = *tc.nbe.get_val(cur) else {
        return Ok(None);
    };
    let is_succ = Some(name) == env.well_known.nat_succ;
    let is_bin = !is_succ && env.well_known.nat_bin_op(name).is_some();
    if (!is_succ && !is_bin) || spine == EMPTY_SPINE {
        return Ok(None);
    }
    let sp0 = *tc.nbe.get_spine(spine);
    let eligible = if is_succ {
        is_val_pure_nat_lit(env, tc, sp0.arg)
    } else if sp0.prev != EMPTY_SPINE {
        let sp1 = *tc.nbe.get_spine(sp0.prev);
        is_val_pure_nat_lit(env, tc, sp0.arg) && is_val_pure_nat_lit(env, tc, sp1.arg)
    } else {
        false
    };
    if !eligible {
        return Ok(None);
    }
    let w = eval_val_with_roots(env, tc, cur, other, DeltaMode::Full, collector, ds)?;
    if w != cur {
        Ok(Some(w))
    } else {
        Ok(None)
    }
}

#[inline]
fn step_delta_or_native_nat_val<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    cur: ValId,
    other: ValId,
    collector: &mut whnf::NbeCollector,
    ds: &mut DefEqValScratch,
) -> Result<Option<ValId>, KernelError> {
    if let Some(w) = try_eval_native_nat_val_before_unfold(env, tc, cur, other, collector, ds)? {
        return Ok(Some(w));
    }
    unfold_val_with_roots(env, tc, cur, other, collector, ds)
}

#[inline]
fn unwrap_typeclass_proj_field(
    env: &KernelEnv<'_>,
    pool: &ExprPool<'_>,
    cutoff: u32,
    did: crate::types::DeclId,
    args: &[ExprId],
    expr_buf: &mut Vec<ExprId>,
) -> Option<NameId> {
    let Decl::Definition {
        val,
        safety: DefinitionSafety::Safe,
        ..
    } = env.arena.get_decl(did)
    else {
        return None;
    };
    let mut body = pool.strip_mdata(*val);
    let mut peeled = 0usize;
    while peeled < args.len().min(16) {
        let h = pool.get_expr(body)?;
        if h.tag == ExprTag::Lam {
            body = pool.strip_mdata(ExprId(h.b));
            peeled += 1;
        } else {
            break;
        }
    }
    // Strip outer `App`s from `body` to see `Proj(tc_name, field_idx, BVar(b))`.
    let mut head = body;
    for _ in 0..8 {
        let h = pool.get_expr(head)?;
        if h.tag == ExprTag::App {
            head = pool.strip_mdata(ExprId(h.a));
        } else {
            break;
        }
    }
    let ph = pool.get_expr(head)?;
    if ph.tag != ExprTag::Proj {
        return None;
    }
    let field_idx = ph.b as usize;
    let bh = pool.get_expr(pool.strip_mdata(ExprId(ph.c)))?;
    if bh.tag != ExprTag::BVar || (bh.a as usize) >= peeled {
        return None;
    }
    let mut inst_expr = args[peeled - 1 - (bh.a as usize)];
    for _ in 0..=4 {
        let inst_name = unwrap_spine_head_const(pool, inst_expr)?;
        let inst_did = env.get_registered(cutoff, inst_name)?;
        let Decl::Definition {
            val: inst_val,
            safety: DefinitionSafety::Safe,
            ..
        } = env.arena.get_decl(inst_did)
        else {
            return None;
        };
        let mut iv = pool.strip_mdata(*inst_val);
        while let Some(ih) = pool.get_expr(iv) {
            if ih.tag == ExprTag::Lam {
                iv = pool.strip_mdata(ExprId(ih.b));
            } else {
                break;
            }
        }
        let mark = expr_buf.len();
        let Ok(ctor_h) = unwrap_app_spine_into(pool, iv, expr_buf) else {
            return None;
        };
        let end = expr_buf.len();
        let ch = match pool.get_expr(ctor_h) {
            Some(c) => c,
            None => {
                expr_buf.truncate(mark);
                return None;
            }
        };
        if ch.tag != ExprTag::Const {
            expr_buf.truncate(mark);
            return None;
        }
        let cn = NameId(ch.a);
        if let Some(ctor) = env.get_ctor(cutoff, cn) {
            let f_slot = ctor.num_params as usize + field_idx;
            let ctor_len = end - mark;
            let res = if ctor_len == (ctor.num_params + ctor.num_fields) as usize
                && f_slot < ctor_len
            {
                let mut f_expr = pool.strip_mdata(expr_buf[mark + f_slot]);
                while let Some(fh) = pool.get_expr(f_expr) {
                    if fh.tag == ExprTag::Lam {
                        f_expr = pool.strip_mdata(ExprId(fh.b));
                    } else {
                        break;
                    }
                }
                unwrap_spine_head_const(pool, f_expr)
            } else {
                None
            };
            expr_buf.truncate(mark);
            return res;
        }
        expr_buf.truncate(mark);
        inst_expr = iv;
    }
    None
}

#[inline]
fn proj_se_may_reduce_to_struct_ctor(
    env: &KernelEnv<'_>,
    pool: &ExprPool<'_>,
    cutoff: u32,
    mut struct_name: NameId,
    mut se: ExprId,
    expr_buf: &mut Vec<ExprId>,
) -> bool {
    for _ in 0..4 {
        let clean = pool.strip_mdata(se);
        let Some(hot) = pool.get_expr(clean) else {
            return false;
        };
        if hot.tag == ExprTag::Proj {
            struct_name = NameId(hot.a);
            se = ExprId(hot.c);
        } else {
            break;
        }
    }
    let Some(cname) = unwrap_spine_head_const(pool, se) else {
        return false;
    };
    if env.has_ctor(cutoff, cname) {
        return true;
    }
    let Some(did) = env.get_registered(cutoff, cname) else {
        return false;
    };
    if !matches!(
        env.arena.get_decl(did),
        Decl::Definition {
            safety: DefinitionSafety::Safe,
            ..
        }
    ) {
        return false;
    }

    let mut target = env.arena.get_decl_meta(did).body_head;
    if target == NameId::ANONYMOUS {
        let mark = expr_buf.len();
        if unwrap_app_spine_into(pool, se, expr_buf).is_ok() {
            let end = expr_buf.len();
            if let Some(tc_target) = unwrap_typeclass_proj_fields_from_slice(
                env,
                pool,
                cutoff,
                did,
                expr_buf,
                mark,
                end,
            ) {
                target = tc_target;
            }
        }
        expr_buf.truncate(mark);
    }
    for hop in 0..=4 {
        if target == NameId::ANONYMOUS {
            break;
        }
        if env
            .get_ctor(cutoff, target)
            .is_some_and(|c| c.indep_ind == struct_name)
        {
            return true;
        }
        if hop == 4 {
            break;
        }
        let Some(hop_did) = env.get_registered(cutoff, target) else {
            break;
        };
        if let Decl::Definition {
            hints: ReducibilityHints::Abbrev | ReducibilityHints::Regular(_),
            safety: DefinitionSafety::Safe,
            val,
            ..
        } = env.arena.get_decl(hop_did)
        {
            let next_target = env.arena.get_decl_meta(hop_did).body_head;
            if next_target == NameId::ANONYMOUS {
                let mut iv = pool.strip_mdata(*val);
                while let Some(ih) = pool.get_expr(iv) {
                    if ih.tag == ExprTag::Lam {
                        iv = pool.strip_mdata(ExprId(ih.b));
                    } else {
                        break;
                    }
                }
                let mark = expr_buf.len();
                if let Ok(ih) = unwrap_app_spine_into(pool, iv, expr_buf) {
                    let end = expr_buf.len();
                    if let Some(ihh) = pool.get_expr(ih) {
                        if ihh.tag == ExprTag::Const {
                            if let Some(hdid) = env.get_registered(cutoff, NameId(ihh.a)) {
                                if let Some(t) = unwrap_typeclass_proj_fields_from_slice(
                                    env,
                                    pool,
                                    cutoff,
                                    hdid,
                                    expr_buf,
                                    mark,
                                    end,
                                ) {
                                    expr_buf.truncate(mark);
                                    target = t;
                                    continue;
                                }
                            }
                        }
                    }
                }
                expr_buf.truncate(mark);
                break;
            }
            target = next_target;
        } else {
            break;
        }
    }
    false
}

#[inline]
fn unwrap_typeclass_proj_fields_from_slice(
    env: &KernelEnv<'_>,
    pool: &ExprPool<'_>,
    cutoff: u32,
    did: crate::types::DeclId,
    expr_buf: &mut Vec<ExprId>,
    start: usize,
    end: usize,
) -> Option<NameId> {
    let args_len = end - start;
    if args_len == 0 {
        return unwrap_typeclass_proj_field(env, pool, cutoff, did, &[], expr_buf);
    }
    if args_len <= 16 {
        let mut arr = [ExprId::INVALID; 16];
        arr[..args_len].copy_from_slice(&expr_buf[start..end]);
        unwrap_typeclass_proj_field(env, pool, cutoff, did, &arr[..args_len], expr_buf)
    } else {
        let tmp = expr_buf[start..end].to_vec();
        unwrap_typeclass_proj_field(env, pool, cutoff, did, &tmp, expr_buf)
    }
}

#[inline]
fn unwrap_val_head_const(tc: &TcState<'_>, v: ValId) -> Option<NameId> {
    match *tc.nbe.get_val(v) {
        NbeVal::ConstLazy { name, .. } | NbeVal::MemoConst { name, .. } => Some(name),
        NbeVal::Thunk { expr, .. } => unwrap_spine_head_const(&tc.pool, expr),
        _ => None,
    }
}

#[inline]
fn proj_val_may_reduce_to_struct_ctor(
    env: &KernelEnv<'_>,
    tc: &mut TcState<'_>,
    mut struct_name: NameId,
    mut sv: ValId,
) -> bool {
    for _ in 0..4 {
        match *tc.nbe.get_val(sv) {
            NbeVal::NeutralProj {
                struct_name: s,
                struct_val,
                spine,
                ..
            } if spine == EMPTY_SPINE => {
                struct_name = s;
                sv = struct_val;
            }
            _ => break,
        }
    }
    match *tc.nbe.get_val(sv) {
        NbeVal::Thunk { expr, .. } => proj_se_may_reduce_to_struct_ctor(
            env,
            &tc.pool,
            tc.decl_cutoff,
            struct_name,
            expr,
            &mut tc.scratch.expr_buf,
        ),
        NbeVal::ConstLazy {
            name: cname, spine, ..
        } => {
            if env.has_ctor(tc.decl_cutoff, cname) {
                return true;
            }
            let Some(did) = env.get_registered(tc.decl_cutoff, cname) else {
                return false;
            };
            let Decl::Definition {
                val: def_val,
                safety: DefinitionSafety::Safe,
                ..
            } = env.arena.get_decl(did)
            else {
                return false;
            };
            let mut target = env.arena.get_decl_meta(did).body_head;
            if target == NameId::ANONYMOUS {
                // Check if `did` is a typeclass projection on a concrete instance argument in `spine`.
                let mut body = tc.pool.strip_mdata(*def_val);
                let mut peeled = 0usize;
                let sp_len = whnf::compute_spine_len(tc, spine) as usize;
                while peeled < sp_len.min(16) {
                    let Some(h) = tc.pool.get_expr(body) else {
                        break;
                    };
                    if h.tag == ExprTag::Lam {
                        body = tc.pool.strip_mdata(ExprId(h.b));
                        peeled += 1;
                    } else {
                        break;
                    }
                }
                let mut head = body;
                for _ in 0..8 {
                    let Some(h) = tc.pool.get_expr(head) else {
                        break;
                    };
                    if h.tag == ExprTag::App {
                        head = tc.pool.strip_mdata(ExprId(h.a));
                    } else {
                        break;
                    }
                }
                if let Some(ph) = tc.pool.get_expr(head) {
                    if ph.tag == ExprTag::Proj {
                        let field_idx = ph.b as usize;
                        if let Some(bh) = tc.pool.get_expr(tc.pool.strip_mdata(ExprId(ph.c))) {
                            if bh.tag == ExprTag::BVar && (bh.a as usize) < peeled {
                                let arg_pos = peeled - 1 - (bh.a as usize);
                                let mut cur_sp = spine;
                                let mut inst_val = None;
                                for i in 0..=arg_pos {
                                    if cur_sp == EMPTY_SPINE {
                                        break;
                                    }
                                    let node = *tc.nbe.get_spine(cur_sp);
                                    if i == arg_pos {
                                        inst_val = Some(node.arg);
                                    }
                                    cur_sp = node.prev;
                                }
                                if let Some(iv) = inst_val {
                                    if let Some(mut inst_name) = unwrap_val_head_const(tc, iv) {
                                        for _ in 0..=4 {
                                            let Some(inst_did) =
                                                env.get_registered(tc.decl_cutoff, inst_name)
                                            else {
                                                break;
                                            };
                                            let Decl::Definition {
                                                val: inst_v,
                                                safety: DefinitionSafety::Safe,
                                                ..
                                            } = env.arena.get_decl(inst_did)
                                            else {
                                                break;
                                            };
                                            let mut iv_e = tc.pool.strip_mdata(*inst_v);
                                            while let Some(ih) = tc.pool.get_expr(iv_e) {
                                                if ih.tag == ExprTag::Lam {
                                                    iv_e = tc.pool.strip_mdata(ExprId(ih.b));
                                                } else {
                                                    break;
                                                }
                                            }
                                            let mark = tc.scratch.expr_buf.len();
                                            let Ok(ctor_h) = unwrap_app_spine_into(
                                                &tc.pool,
                                                iv_e,
                                                &mut tc.scratch.expr_buf,
                                            ) else {
                                                break;
                                            };
                                            let end = tc.scratch.expr_buf.len();
                                            let ch_name = tc
                                                .pool
                                                .get_expr(ctor_h)
                                                .filter(|c| c.tag == ExprTag::Const)
                                                .map(|c| NameId(c.a));
                                            if let Some(cn) = ch_name {
                                                if let Some(ctor) =
                                                    env.get_ctor(tc.decl_cutoff, cn)
                                                {
                                                    let f_slot =
                                                        ctor.num_params as usize + field_idx;
                                                    let ctor_len = end - mark;
                                                    if ctor_len
                                                        == (ctor.num_params + ctor.num_fields)
                                                            as usize
                                                        && f_slot < ctor_len
                                                    {
                                                        let mut f_expr = tc.pool.strip_mdata(
                                                            tc.scratch.expr_buf[mark + f_slot],
                                                        );
                                                        while let Some(fh) =
                                                            tc.pool.get_expr(f_expr)
                                                        {
                                                            if fh.tag == ExprTag::Lam {
                                                                f_expr = tc
                                                                    .pool
                                                                    .strip_mdata(ExprId(fh.b));
                                                            } else {
                                                                break;
                                                            }
                                                        }
                                                        if let Some(t) = unwrap_spine_head_const(
                                                            &tc.pool, f_expr,
                                                        ) {
                                                            target = t;
                                                        }
                                                    }
                                                    tc.scratch.expr_buf.truncate(mark);
                                                    break;
                                                }
                                            }
                                            tc.scratch.expr_buf.truncate(mark);
                                            let Some(next_inst) =
                                                unwrap_spine_head_const(&tc.pool, iv_e)
                                            else {
                                                break;
                                            };
                                            inst_name = next_inst;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for hop in 0..=4 {
                if target == NameId::ANONYMOUS {
                    break;
                }
                if env
                    .get_ctor(tc.decl_cutoff, target)
                    .is_some_and(|c| c.indep_ind == struct_name)
                {
                    return true;
                }
                if hop == 4 {
                    break;
                }
                let Some(hop_did) = env.get_registered(tc.decl_cutoff, target) else {
                    break;
                };
                if let Decl::Definition {
                    hints: ReducibilityHints::Abbrev | ReducibilityHints::Regular(_),
                    safety: DefinitionSafety::Safe,
                    val,
                    ..
                } = env.arena.get_decl(hop_did)
                {
                    let next_target = env.arena.get_decl_meta(hop_did).body_head;
                    if next_target == NameId::ANONYMOUS {
                        let mut iv = tc.pool.strip_mdata(*val);
                        while let Some(ih) = tc.pool.get_expr(iv) {
                            if ih.tag == ExprTag::Lam {
                                iv = tc.pool.strip_mdata(ExprId(ih.b));
                            } else {
                                break;
                            }
                        }
                        let mark = tc.scratch.expr_buf.len();
                        if let Ok(ih) =
                            unwrap_app_spine_into(&tc.pool, iv, &mut tc.scratch.expr_buf)
                        {
                            let end = tc.scratch.expr_buf.len();
                            if let Some(ihh) = tc.pool.get_expr(ih) {
                                if ihh.tag == ExprTag::Const {
                                    if let Some(hdid) =
                                        env.get_registered(tc.decl_cutoff, NameId(ihh.a))
                                    {
                                        if let Some(t) = unwrap_typeclass_proj_fields_from_slice(
                                            env,
                                            &tc.pool,
                                            tc.decl_cutoff,
                                            hdid,
                                            &mut tc.scratch.expr_buf,
                                            mark,
                                            end,
                                        ) {
                                            tc.scratch.expr_buf.truncate(mark);
                                            target = t;
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                        tc.scratch.expr_buf.truncate(mark);
                        break;
                    }
                    target = next_target;
                } else {
                    break;
                }
            }
            false
        }
        _ => false,
    }
}

#[inline]
fn proj_val_head_should_reduce_before_delta(
    env: &KernelEnv<'_>,
    tc: &mut TcState<'_>,
    proj_val: ValId,
    other_val: ValId,
) -> bool {
    let NbeVal::NeutralProj {
        struct_name,
        struct_val,
        ..
    } = *tc.nbe.get_val(proj_val)
    else {
        return false;
    };
    if let Some(other_head) = unwrap_val_head_const(tc, other_val) {
        if Some(other_head) == env.well_known.nat_succ
            || env.well_known.nat_bin_op(other_head).is_some()
        {
            return true;
        }
    }
    proj_val_may_reduce_to_struct_ctor(env, tc, struct_name, struct_val)
}

#[inline]
fn is_irreducible_const(env: &KernelEnv<'_>, cutoff: u32, cname: NameId) -> bool {
    if env.has_ctor(cutoff, cname) {
        return true;
    }
    let Some(did) = env.get_registered(cutoff, cname) else {
        return false;
    };
    matches!(
        env.arena.get_decl(did),
        Decl::Axiom { .. } | Decl::Opaque { .. } | Decl::Inductive(_) | Decl::Quot { .. }
    )
}

#[inline]
fn is_irreducible_app_head_const(env: &KernelEnv<'_>, cutoff: u32, cname: NameId) -> bool {
    if let Some(ctor) = env.get_ctor(cutoff, cname) {
        return env
            .get_ind_meta(cutoff, ctor.indep_ind)
            .is_some_and(|m| !m.structure_eta.eligible);
    }
    let Some(did) = env.get_registered(cutoff, cname) else {
        return false;
    };
    matches!(
        env.arena.get_decl(did),
        Decl::Axiom { .. } | Decl::Opaque { .. } | Decl::Inductive(_)
    )
}

#[inline]
fn is_ground_value(
    env: &KernelEnv<'_>,
    pool: &ExprPool<'_>,
    local_ctx: &LocalCtx,
    cutoff: u32,
    e: ExprId,
) -> bool {
    let clean = pool.strip_mdata(e);
    let Some(hot) = pool.get_expr(clean) else {
        return false;
    };
    match hot.tag {
        ExprTag::Sort | ExprTag::LitNat | ExprTag::LitStr => true,
        ExprTag::Const => env.has_ctor(cutoff, NameId(hot.a)),
        ExprTag::App => {
            let mut stack = [ExprId::INVALID; 64];
            let mut sp = 0usize;
            let mut cur = ExprId(hot.a);
            stack[sp] = ExprId(hot.b);
            sp += 1;
            let mut budget = 64usize;
            loop {
                if budget == 0 {
                    return false;
                }
                budget -= 1;
                cur = pool.strip_mdata(cur);
                let Some(h) = pool.get_expr(cur) else {
                    return false;
                };
                match h.tag {
                    ExprTag::App => {
                        if sp >= budget || sp >= stack.len() {
                            return false;
                        }
                        stack[sp] = ExprId(h.b);
                        sp += 1;
                        cur = ExprId(h.a);
                    }
                    ExprTag::Const => {
                        let Some(ctor) = env.get_ctor(cutoff, NameId(h.a)) else {
                            return false;
                        };
                        if !env
                            .get_ind_meta(cutoff, ctor.indep_ind)
                            .is_some_and(|m| !m.structure_eta.eligible)
                        {
                            return false;
                        }
                        break;
                    }
                    _ => return false,
                }
            }

            while sp > 0 {
                sp -= 1;
                let node = stack[sp];
                if budget == 0 {
                    return false;
                }
                budget -= 1;
                let c = pool.strip_mdata(node);
                let Some(nh) = pool.get_expr(c) else {
                    return false;
                };
                match nh.tag {
                    ExprTag::Sort | ExprTag::LitNat | ExprTag::LitStr => {}
                    ExprTag::FVar => {
                        if !local_ctx.get(FVarId(nh.a)).is_none_or(|d| d.val.is_none()) {
                            return false;
                        }
                    }
                    ExprTag::Const => {
                        if !is_irreducible_const(env, cutoff, NameId(nh.a)) {
                            return false;
                        }
                    }
                    ExprTag::App => {
                        if sp >= budget || sp >= stack.len() {
                            return false;
                        }
                        stack[sp] = ExprId(nh.b);
                        sp += 1;
                        let mut spine_cur = ExprId(nh.a);
                        loop {
                            if budget == 0 {
                                return false;
                            }
                            budget -= 1;
                            spine_cur = pool.strip_mdata(spine_cur);
                            let Some(sh) = pool.get_expr(spine_cur) else {
                                return false;
                            };
                            match sh.tag {
                                ExprTag::App => {
                                    if sp >= budget || sp >= stack.len() {
                                        return false;
                                    }
                                    stack[sp] = ExprId(sh.b);
                                    sp += 1;
                                    spine_cur = ExprId(sh.a);
                                }
                                ExprTag::FVar => {
                                    if !local_ctx.get(FVarId(sh.a)).is_none_or(|d| d.val.is_none())
                                    {
                                        return false;
                                    }
                                    break;
                                }
                                ExprTag::Const => {
                                    if !is_irreducible_app_head_const(env, cutoff, NameId(sh.a)) {
                                        return false;
                                    }
                                    break;
                                }
                                _ => return false,
                            }
                        }
                    }
                    ExprTag::Lam
                    | ExprTag::ForallE
                    | ExprTag::LetE
                    | ExprTag::Proj
                    | ExprTag::BVar
                    | ExprTag::MData => return false,
                }
            }
            true
        }
        _ => false,
    }
}

/// Strictly cheap expressions for pre-unfold arg shortcuts, OR constructor-reducible struct
/// projection roundtrips (`(Int64.ofBitVec x).toBitVec`) on cheap inner terms.
fn is_cheap_or_ctor_proj(
    env: &KernelEnv<'_>,
    pool: &ExprPool<'_>,
    cutoff: u32,
    root: ExprId,
    expr_buf: &mut Vec<ExprId>,
) -> bool {
    let clean = pool.strip_mdata(root);
    if is_truly_cheap_expr(pool, env, cutoff, clean) {
        return true;
    }
    let Some(hot) = pool.get_expr(clean) else {
        return false;
    };
    if hot.tag == ExprTag::Proj
        && proj_se_may_reduce_to_struct_ctor(
            env,
            pool,
            cutoff,
            NameId(hot.a),
            ExprId(hot.c),
            expr_buf,
        )
    {
        let mut inner = clean;
        for _ in 0..4 {
            inner = pool.strip_mdata(inner);
            let Some(ih) = pool.get_expr(inner) else {
                return false;
            };
            if ih.tag == ExprTag::Proj {
                inner = ExprId(ih.c);
            } else {
                break;
            }
        }
        let mark = expr_buf.len();
        let res = if unwrap_app_spine_into(pool, inner, expr_buf).is_ok() {
            let end = expr_buf.len();
            expr_buf[mark..end]
                .iter()
                .all(|&a| is_truly_cheap_expr(pool, env, cutoff, a))
        } else {
            false
        };
        expr_buf.truncate(mark);
        return res;
    }
    false
}

/// Returns `true` if `cname` resolves within a few hops to a recursive inductive `Recursor`
/// (e.g. `Nat.rec` / `List.rec`), excluding pure numeric/typeclass ops.
fn def_reaches_rec_ind(
    env: &KernelEnv<'_>,
    pool: &ExprPool<'_>,
    cutoff: u32,
    mut name: NameId,
    args_buf: &mut Vec<ExprId>,
    args_start: usize,
    args_end: usize,
) -> bool {
    let mut use_args = args_end > args_start;
    for hop in 0..=4 {
        if Some(name) == env.well_known.nat_succ || env.well_known.nat_bin_op(name).is_some() {
            return false;
        }
        if env.has_ctor(cutoff, name) {
            return false;
        }
        let Some(did) = env.get_registered(cutoff, name) else {
            return false;
        };
        match env.arena.get_decl(did) {
            Decl::Recursor(rec) => {
                return rec
                    .all
                    .iter()
                    .any(|&ind| env.get_ind_meta(cutoff, ind).is_some_and(|m| m.is_rec));
            }
            Decl::Definition {
                safety: DefinitionSafety::Safe,
                ..
            } => {
                if hop == 4 {
                    return false;
                }
                let mut next = env.arena.get_decl_meta(did).body_head;
                if next == NameId::ANONYMOUS {
                    if let Some(tc_target) = if use_args {
                        unwrap_typeclass_proj_fields_from_slice(
                            env,
                            pool,
                            cutoff,
                            did,
                            args_buf,
                            args_start,
                            args_end,
                        )
                    } else {
                        unwrap_typeclass_proj_field(env, pool, cutoff, did, &[], args_buf)
                    } {
                        next = tc_target;
                    } else {
                        return false;
                    }
                }
                name = next;
                use_args = false;
            }
            _ => return false,
        }
    }
    false
}

/// Returns `true` for closed numeric/struct literal expressions (`LitNat`, `OfNat`, `HPow`/`Nat.pow`,
/// `Int32.size`, `Int32.minValue`, `BitVec.toNat`, `1 + 0`, etc.) without free variables or
/// recursive function applications (`g 19 0`), allowing DAG-shared terms and `Theorem` proof fields.
fn is_pure_nat_lit_expr(
    env: &KernelEnv<'_>,
    pool: &ExprPool<'_>,
    cutoff: u32,
    root: ExprId,
    expr_buf: &mut Vec<ExprId>,
) -> bool {
    let clean_root = pool.strip_mdata(root);
    let Some(rhot) = pool.get_expr(clean_root) else {
        return false;
    };
    if matches!(rhot.tag, ExprTag::LitNat | ExprTag::Sort) {
        return true;
    }
    if matches!(
        rhot.tag,
        ExprTag::FVar
            | ExprTag::BVar
            | ExprTag::Lam
            | ExprTag::ForallE
            | ExprTag::LetE
            | ExprTag::LitStr
            | ExprTag::MData
    ) {
        return false;
    }

    let expr_mark = expr_buf.len();
    let res = is_pure_nat_lit_expr_inner(env, pool, cutoff, clean_root, expr_buf);
    expr_buf.truncate(expr_mark);
    res
}

fn is_pure_nat_lit_expr_inner(
    env: &KernelEnv<'_>,
    pool: &ExprPool<'_>,
    cutoff: u32,
    clean_root: ExprId,
    expr_buf: &mut Vec<ExprId>,
) -> bool {
    let mut stack = [ExprId::INVALID; 64];
    let mut sp = 1usize;
    stack[0] = clean_root;
    let mut spill: Option<Vec<ExprId>> = None;
    let mut visited_small = [ExprId::INVALID; 16];
    let mut visited_small_len = 0usize;
    let mut visited_set: Option<rustc_hash::FxHashSet<ExprId>> = None;
    let mut budget = 256usize;
    let mut def_hops = 0usize;

    loop {
        let id = if let Some(ref mut v) = spill {
            match v.pop() {
                Some(x) => x,
                None => break,
            }
        } else if sp > 0 {
            sp -= 1;
            stack[sp]
        } else {
            break;
        };

        let clean = pool.strip_mdata(id);
        if let Some(ref mut vs) = visited_set {
            if !vs.insert(clean) {
                continue;
            }
        } else if visited_small[..visited_small_len].contains(&clean) {
            continue;
        } else if visited_small_len < visited_small.len() {
            visited_small[visited_small_len] = clean;
            visited_small_len += 1;
        } else {
            let mut vs = rustc_hash::FxHashSet::default();
            vs.reserve(32);
            for &prev in &visited_small {
                vs.insert(prev);
            }
            vs.insert(clean);
            visited_set = Some(vs);
        }

        if budget == 0 {
            return false;
        }
        budget -= 1;
        let Some(hot) = pool.get_expr(clean) else {
            return false;
        };
        match hot.tag {
            ExprTag::LitNat | ExprTag::Sort => {}
            ExprTag::Proj => {
                let child = ExprId(hot.c);
                if let Some(ref mut v) = spill {
                    v.push(child);
                } else if sp < stack.len() {
                    stack[sp] = child;
                    sp += 1;
                } else {
                    let mut v = stack.to_vec();
                    v.push(child);
                    spill = Some(v);
                }
            }
            ExprTag::Const => {
                let cname = NameId(hot.a);
                if env.has_ctor(cutoff, cname)
                    || Some(cname) == env.well_known.nat_succ
                    || env.well_known.nat_bin_op(cname).is_some()
                {
                    continue;
                }
                let Some(did) = env.get_registered(cutoff, cname) else {
                    return false;
                };
                match env.arena.get_decl(did) {
                    Decl::Inductive(_)
                    | Decl::Axiom { .. }
                    | Decl::Theorem { .. }
                    | Decl::Opaque { .. } => {}
                    Decl::Definition {
                        val,
                        safety: DefinitionSafety::Safe,
                        ..
                    } => {
                        if def_reaches_rec_ind(env, pool, cutoff, cname, expr_buf, 0, 0) {
                            return false;
                        }
                        if env.arena.get_decl_meta(did).lam_arity == 0 {
                            if def_hops >= 16 {
                                return false;
                            }
                            def_hops += 1;
                            let v = *val;
                            if let Some(ref mut s) = spill {
                                s.push(v);
                            } else if sp < stack.len() {
                                stack[sp] = v;
                                sp += 1;
                            } else {
                                let mut s = stack.to_vec();
                                s.push(v);
                                spill = Some(s);
                            }
                        }
                    }
                    _ => return false,
                }
            }
            ExprTag::App => {
                let mark = expr_buf.len();
                let Ok(head) = unwrap_app_spine_into(pool, clean, expr_buf) else {
                    return false;
                };
                let end = expr_buf.len();
                let Some(hh) = pool.get_expr(head) else {
                    expr_buf.truncate(mark);
                    return false;
                };
                if hh.tag != ExprTag::Const {
                    expr_buf.truncate(mark);
                    return false;
                }
                let cname = NameId(hh.a);
                let is_native_nat = Some(cname) == env.well_known.nat_succ
                    || env.well_known.nat_bin_op(cname).is_some();
                if !is_native_nat && !env.has_ctor(cutoff, cname) {
                    let Some(did) = env.get_registered(cutoff, cname) else {
                        expr_buf.truncate(mark);
                        return false;
                    };
                    match env.arena.get_decl(did) {
                        Decl::Inductive(_) | Decl::Axiom { .. } | Decl::Opaque { .. } => {}
                        Decl::Theorem { .. } => {
                            expr_buf.truncate(mark);
                            continue;
                        }
                        Decl::Definition {
                            safety: DefinitionSafety::Safe,
                            ..
                        } => {
                            if def_reaches_rec_ind(env, pool, cutoff, cname, expr_buf, mark, end) {
                                expr_buf.truncate(mark);
                                return false;
                            }
                        }
                        _ => {
                            expr_buf.truncate(mark);
                            return false;
                        }
                    }
                }
                for i in (mark..end).rev() {
                    let a = expr_buf[i];
                    if let Some(ref mut s) = spill {
                        s.push(a);
                    } else if sp < stack.len() {
                        stack[sp] = a;
                        sp += 1;
                    } else {
                        let mut s = stack.to_vec();
                        s.push(a);
                        spill = Some(s);
                    }
                }
                expr_buf.truncate(mark);
            }
            ExprTag::FVar
            | ExprTag::BVar
            | ExprTag::Lam
            | ExprTag::ForallE
            | ExprTag::LetE
            | ExprTag::LitStr
            | ExprTag::MData => return false,
        }
    }
    true
}

/// Strictly cheap expressions for pre-unfold arg shortcuts:
/// contains NO `Definition` (not even `Abbrev` or native `Nat` ops), NO `Theorem`,
/// NO `Lam`/`ForallE`/`LetE`, and at most 16 AST nodes.
#[inline]
fn is_truly_cheap_expr(
    pool: &ExprPool<'_>,
    env: &KernelEnv<'_>,
    cutoff: u32,
    root: ExprId,
) -> bool {
    let mut stack = [ExprId::INVALID; 32];
    let mut sp = 1usize;
    stack[0] = root;
    let mut budget = 16usize;
    while sp > 0 {
        if budget == 0 {
            return false;
        }
        budget -= 1;
        sp -= 1;
        let id = stack[sp];
        let clean = pool.strip_mdata(id);
        let Some(hot) = pool.get_expr(clean) else {
            return false;
        };
        match hot.tag {
            ExprTag::LitNat | ExprTag::LitStr | ExprTag::Sort | ExprTag::FVar
            | ExprTag::BVar => {}
            ExprTag::Const => {
                if is_unfoldable_def(env, cutoff, NameId(hot.a)) {
                    return false;
                }
            }
            ExprTag::App => {
                if sp + 2 > stack.len() {
                    return false;
                }
                stack[sp] = ExprId(hot.b);
                stack[sp + 1] = ExprId(hot.a);
                sp += 2;
            }
            ExprTag::Proj => {
                if sp >= stack.len() {
                    return false;
                }
                stack[sp] = ExprId(hot.c);
                sp += 1;
            }
            ExprTag::Lam | ExprTag::ForallE | ExprTag::LetE | ExprTag::MData => return false,
        }
    }
    true
}

/// Core reducibility priority computation for a `Const(name)` applied to `spine_len` args:
/// `Abbrev` > saturated non-recursive eliminator-wrapper `Regular` > `Regular(h)` descending `h`
/// > `Definition(Opaque)` > `Theorem`.
#[inline]
fn delta_priority_for_const(
    env: &KernelEnv<'_>,
    cutoff: u32,
    name: NameId,
    spine_len: usize,
) -> Option<(u8, u32, u8)> {
    let non_nat_op = if Some(name) == env.well_known.nat_succ
        || env.well_known.nat_bin_op(name).is_some()
    {
        0
    } else {
        1
    };
    let did = env.get_registered(cutoff, name)?;
    match env.arena.get_decl(did) {
        Decl::Definition {
            hints,
            safety: DefinitionSafety::Safe,
            ..
        } => match hints {
            ReducibilityHints::Abbrev => Some((3, u32::MAX, non_nat_op)),
            ReducibilityHints::Regular(h) => {
                let meta = env.arena.get_decl_meta(did);
                if spine_len >= meta.lam_arity as usize {
                    let mut target = meta.body_head;
                    for hop in 0..=4 {
                        if target == NameId::ANONYMOUS {
                            break;
                        }
                        if let Some(rec) = env.get_rec(cutoff, target) {
                            if rec.all.iter().all(|&ind| {
                                env.get_ind_meta(cutoff, ind)
                                    .is_some_and(|m| !m.is_rec)
                            }) {
                                return Some((3, u32::MAX - 1, non_nat_op));
                            }
                            break;
                        }
                        if hop == 4 {
                            break;
                        }
                        let Some(hop_did) = env.get_registered(cutoff, target) else {
                            break;
                        };
                        if let Decl::Definition {
                            hints: ReducibilityHints::Abbrev,
                            safety: DefinitionSafety::Safe,
                            ..
                        } = env.arena.get_decl(hop_did)
                        {
                            target = env.arena.get_decl_meta(hop_did).body_head;
                        } else {
                            break;
                        }
                    }
                }
                Some((2, *h, non_nat_op))
            }
            ReducibilityHints::Opaque => Some((1, 0, non_nat_op)),
        },
        Decl::Theorem { .. } => Some((0, 0, non_nat_op)),
        _ => None,
    }
}

#[inline]
fn delta_priority_val(env: &KernelEnv<'_>, tc: &TcState<'_>, val: ValId) -> Option<(u8, u32, u8)> {
    let NbeVal::ConstLazy { name, spine, .. } = *tc.nbe.get_val(val) else {
        return None;
    };
    let spine_len = whnf::compute_spine_len(tc, spine) as usize;
    delta_priority_for_const(env, tc.decl_cutoff, name, spine_len)
}

#[derive(Clone, Copy)]
struct WrapperAbsVal {
    used: u64,
    ctor: Option<NameId>,
}

const WRAPPER_ABS_UNKNOWN: WrapperAbsVal = WrapperAbsVal {
    used: u64::MAX,
    ctor: None,
};
const WRAPPER_ABS_LOCAL: WrapperAbsVal = WrapperAbsVal {
    used: 0,
    ctor: None,
};

fn wrapper_abs_eval_def(
    env: &KernelEnv<'_>,
    pool: &ExprPool<'_>,
    cutoff: u32,
    did: crate::types::DeclId,
    actual: &[WrapperAbsVal],
    budget: &mut usize,
    depth: usize,
) -> WrapperAbsVal {
    if depth == 0 {
        return WRAPPER_ABS_UNKNOWN;
    }
    let Decl::Definition {
        val,
        safety: DefinitionSafety::Safe,
        ..
    } = env.arena.get_decl(did)
    else {
        return WRAPPER_ABS_UNKNOWN;
    };
    let mut expr = *val;
    let mut bindings = [WRAPPER_ABS_LOCAL; 64];
    let mut len = 0;
    loop {
        if *budget == 0 {
            return WRAPPER_ABS_UNKNOWN;
        }
        *budget -= 1;
        let hot = env.arena.get_expr(expr);
        match hot.tag {
            ExprTag::MData => expr = ExprId(hot.a),
            ExprTag::Lam if len < bindings.len() => {
                bindings[len] = actual.get(len).copied().unwrap_or(WRAPPER_ABS_UNKNOWN);
                len += 1;
                expr = ExprId(hot.b);
            }
            ExprTag::Lam => return WRAPPER_ABS_UNKNOWN,
            _ => break,
        }
    }
    wrapper_abs_eval_expr(env, pool, cutoff, expr, &bindings[..len], budget, depth - 1)
}

fn wrapper_abs_eval_expr(
    env: &KernelEnv<'_>,
    pool: &ExprPool<'_>,
    cutoff: u32,
    mut expr: ExprId,
    bindings: &[WrapperAbsVal],
    budget: &mut usize,
    depth: usize,
) -> WrapperAbsVal {
    if depth == 0 || *budget == 0 {
        return WRAPPER_ABS_UNKNOWN;
    }
    *budget -= 1;
    let Some(hot) = pool.get_expr(expr) else {
        return WRAPPER_ABS_UNKNOWN;
    };
    match hot.tag {
        ExprTag::BVar => bindings
            .len()
            .checked_sub(hot.a as usize + 1)
            .map_or(WRAPPER_ABS_UNKNOWN, |i| bindings[i]),
        ExprTag::Const => {
            let name = NameId(hot.a);
            if env
                .get_ctor(cutoff, name)
                .is_some_and(|c| c.num_params == 0 && c.num_fields == 0)
            {
                WrapperAbsVal {
                    used: 0,
                    ctor: Some(name),
                }
            } else {
                WRAPPER_ABS_UNKNOWN
            }
        }
        ExprTag::MData => {
            wrapper_abs_eval_expr(env, pool, cutoff, ExprId(hot.a), bindings, budget, depth - 1)
        }
        ExprTag::Lam => {
            let mut extended = [WRAPPER_ABS_LOCAL; 64];
            extended[..bindings.len()].copy_from_slice(bindings);
            let mut len = bindings.len();
            loop {
                if *budget == 0 || len == extended.len() {
                    return WRAPPER_ABS_UNKNOWN;
                }
                *budget -= 1;
                let Some(h) = pool.get_expr(expr) else {
                    return WRAPPER_ABS_UNKNOWN;
                };
                match h.tag {
                    ExprTag::Lam => {
                        len += 1;
                        expr = ExprId(h.b);
                    }
                    ExprTag::MData => expr = ExprId(h.a),
                    _ => break,
                }
            }
            wrapper_abs_eval_expr(env, pool, cutoff, expr, &extended[..len], budget, depth - 1)
        }
        ExprTag::App => {
            let mut args = [ExprId(0); 64];
            let mut len = 0;
            loop {
                if *budget == 0 {
                    return WRAPPER_ABS_UNKNOWN;
                }
                *budget -= 1;
                let Some(h) = pool.get_expr(expr) else {
                    return WRAPPER_ABS_UNKNOWN;
                };
                match h.tag {
                    ExprTag::App if len < args.len() => {
                        args[len] = ExprId(h.b);
                        len += 1;
                        expr = ExprId(h.a);
                    }
                    ExprTag::MData => expr = ExprId(h.a),
                    ExprTag::App => return WRAPPER_ABS_UNKNOWN,
                    _ => break,
                }
            }
            args[..len].reverse();
            let Some(head) = pool.get_expr(expr) else {
                return WRAPPER_ABS_UNKNOWN;
            };
            if head.tag != ExprTag::Const {
                return wrapper_abs_eval_expr(env, pool, cutoff, expr, bindings, budget, depth - 1);
            }
            let name = NameId(head.a);
            if let Some(rec) = env.get_rec(cutoff, name) {
                let minors = (rec.num_params as usize) + (rec.num_motives as usize);
                let end = minors + rec.num_minors as usize;
                let major = end + rec.num_indices as usize;
                if major >= len
                    || rec.all.len() != 1
                    || rec.num_motives != 1
                    || !env.get_ind_meta(cutoff, rec.all[0]).is_some_and(|m| !m.is_rec)
                {
                    return WRAPPER_ABS_UNKNOWN;
                }
                let scrut =
                    wrapper_abs_eval_expr(env, pool, cutoff, args[major], bindings, budget, depth - 1);
                if let Some(ctor) = scrut.ctor.and_then(|n| env.get_ctor(cutoff, n)) {
                    if ctor.indep_ind == rec.all[0] && ctor.cidx < rec.num_minors {
                        let mut selected = wrapper_abs_eval_expr(
                            env,
                            pool,
                            cutoff,
                            args[minors + ctor.cidx as usize],
                            bindings,
                            budget,
                            depth - 1,
                        );
                        selected.used |= scrut.used;
                        return selected;
                    }
                }
                let mut result = WrapperAbsVal {
                    used: scrut.used,
                    ctor: None,
                };
                for (i, &minor) in args[minors..end].iter().enumerate() {
                    let branch =
                        wrapper_abs_eval_expr(env, pool, cutoff, minor, bindings, budget, depth - 1);
                    result.used |= branch.used;
                    if i == 0 {
                        result.ctor = branch.ctor;
                    } else if result.ctor != branch.ctor {
                        result.ctor = None;
                    }
                }
                result
            } else {
                let Some(did) = env.get_registered(cutoff, name) else {
                    return WRAPPER_ABS_UNKNOWN;
                };
                let expandable = match env.arena.get_decl(did) {
                    Decl::Definition {
                        hints: ReducibilityHints::Abbrev,
                        ..
                    } => true,
                    Decl::Definition {
                        hints: ReducibilityHints::Regular(_),
                        ..
                    } => matches!(delta_priority_for_const(env, cutoff, name, len), Some((3, _, _))),
                    _ => false,
                };
                if !expandable {
                    return WRAPPER_ABS_UNKNOWN;
                }
                let mut actual = [WRAPPER_ABS_LOCAL; 64];
                for (i, &arg) in args[..len].iter().enumerate() {
                    actual[i] =
                        wrapper_abs_eval_expr(env, pool, cutoff, arg, bindings, budget, depth - 1);
                }
                wrapper_abs_eval_def(env, pool, cutoff, did, &actual[..len], budget, depth - 1)
            }
        }
        _ => WRAPPER_ABS_UNKNOWN,
    }
}

/// Bounded branch-aware abstract interpretation for positive congruence ordering directly on
/// `NbeVal` arguments (PR #206). Known enum cases discard dead branches; unknown cases union all
/// branches so `false && expensive` unfolds immediately without forcing symbolic arguments.
fn elim_wrapper_used_mask_val(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    did: crate::types::DeclId,
    args: &[ValId],
) -> u64 {
    let mut actual = [WRAPPER_ABS_LOCAL; 64];
    if args.len() > actual.len() {
        return u64::MAX;
    }
    let cutoff = tc.decl_cutoff;
    for (i, &arg) in args.iter().enumerate() {
        let ctor = match *tc.nbe.get_val(arg) {
            NbeVal::ConstLazy {
                name,
                spine: EMPTY_SPINE,
                ..
            } => {
                if env
                    .get_ctor(cutoff, name)
                    .is_some_and(|c| c.num_params == 0 && c.num_fields == 0)
                {
                    Some(name)
                } else {
                    None
                }
            }
            NbeVal::Thunk {
                expr,
                env: EMPTY_ENV,
                ..
            } => wrapper_abs_eval_expr(env, &tc.pool, cutoff, expr, &[], &mut 64, 16).ctor,
            _ => None,
        };
        actual[i] = WrapperAbsVal {
            used: 1u64 << i,
            ctor,
        };
    }
    let tracked = if args.len() == 64 {
        u64::MAX
    } else {
        (1u64 << args.len()) - 1
    };
    if actual[..args.len()].iter().all(|v| v.ctor.is_none()) {
        return tracked;
    }
    wrapper_abs_eval_def(env, &tc.pool, cutoff, did, &actual[..args.len()], &mut 512, 24).used
        & tracked
}

#[cfg(test)]
fn elim_wrapper_used_mask(
    env: &KernelEnv<'_>,
    pool: &ExprPool<'_>,
    cutoff: u32,
    did: crate::types::DeclId,
    args: &[ExprId],
) -> u64 {
    let mut actual = [WRAPPER_ABS_LOCAL; 64];
    if args.len() > actual.len() {
        return u64::MAX;
    }
    for (i, &arg) in args.iter().enumerate() {
        let ctor = wrapper_abs_eval_expr(env, pool, cutoff, arg, &[], &mut 64, 16).ctor;
        actual[i] = WrapperAbsVal {
            used: 1u64 << i,
            ctor,
        };
    }
    let tracked = if args.len() == 64 {
        u64::MAX
    } else {
        (1u64 << args.len()) - 1
    };
    if actual[..args.len()].iter().all(|v| v.ctor.is_none()) {
        return tracked;
    }
    wrapper_abs_eval_def(env, pool, cutoff, did, &actual[..args.len()], &mut 512, 24).used
        & tracked
}

#[cfg(test)]
#[inline]
fn delta_priority(
    env: &KernelEnv<'_>,
    pool: &ExprPool<'_>,
    cutoff: u32,
    term: ExprId,
) -> Option<(u8, u32, u8)> {
    let mut cur = pool.strip_mdata(term);
    let mut spine_len = 0usize;
    let max_steps = pool.arena().expr_hot.len() + pool.scratch_len() + 4;
    let mut head_hot = None;
    for _ in 0..max_steps {
        let hot = pool.get_expr(cur)?;
        match hot.tag {
            ExprTag::App => {
                spine_len += 1;
                cur = pool.strip_mdata(ExprId(hot.a));
            }
            _ => {
                head_hot = Some(hot);
                break;
            }
        }
    }
    let hot = head_hot?;
    if hot.tag != ExprTag::Const {
        return None;
    }
    delta_priority_for_const(env, cutoff, NameId(hot.a), spine_len)
}

#[inline]
fn is_val_ground_value(env: &KernelEnv<'_>, tc: &TcState<'_>, root: ValId) -> bool {
    match *tc.nbe.get_val(root) {
        NbeVal::Sort(_) | NbeVal::LitNatSmall(_) | NbeVal::LitNatBig(_) | NbeVal::LitStr(_) => {
            true
        }
        NbeVal::ConstLazy { name, spine, .. } => {
            if spine == EMPTY_SPINE {
                return env.has_ctor(tc.decl_cutoff, name);
            }
            let Some(ctor) = env.get_ctor(tc.decl_cutoff, name) else {
                return false;
            };
            if !env
                .get_ind_meta(tc.decl_cutoff, ctor.indep_ind)
                .is_some_and(|m| !m.structure_eta.eligible)
            {
                return false;
            }
            let mut stack = [ValId(0); 64];
            let mut sp = 0usize;
            let mut budget = 64usize;
            let mut cur_sp = spine;
            while cur_sp != EMPTY_SPINE {
                if budget == 0 || sp >= stack.len() {
                    return false;
                }
                budget -= 1;
                let node = *tc.nbe.get_spine(cur_sp);
                stack[sp] = node.arg;
                sp += 1;
                cur_sp = node.prev;
            }
            while sp > 0 {
                sp -= 1;
                if budget == 0 {
                    return false;
                }
                budget -= 1;
                match *tc.nbe.get_val(stack[sp]) {
                    NbeVal::Sort(_)
                    | NbeVal::LitNatSmall(_)
                    | NbeVal::LitNatBig(_)
                    | NbeVal::LitStr(_) => {}
                    NbeVal::NeutralFVar { fvar, spine: fsp } => {
                        if !tc.local_ctx.get(fvar).is_none_or(|d| d.val.is_none()) {
                            return false;
                        }
                        let mut c = fsp;
                        while c != EMPTY_SPINE {
                            if budget == 0 || sp >= stack.len() {
                                return false;
                            }
                            budget -= 1;
                            let n = *tc.nbe.get_spine(c);
                            stack[sp] = n.arg;
                            sp += 1;
                            c = n.prev;
                        }
                    }
                    NbeVal::ConstLazy {
                        name: cn,
                        spine: csp,
                        ..
                    } => {
                        if csp == EMPTY_SPINE {
                            if !is_irreducible_const(env, tc.decl_cutoff, cn) {
                                return false;
                            }
                        } else {
                            if !is_irreducible_app_head_const(env, tc.decl_cutoff, cn) {
                                return false;
                            }
                            let mut c = csp;
                            while c != EMPTY_SPINE {
                                if budget == 0 || sp >= stack.len() {
                                    return false;
                                }
                                budget -= 1;
                                let n = *tc.nbe.get_spine(c);
                                stack[sp] = n.arg;
                                sp += 1;
                                c = n.prev;
                            }
                        }
                    }
                    NbeVal::Thunk {
                        expr,
                        env: EMPTY_ENV,
                        lsubst: EMPTY_LEVEL_SUBST,
                    } => {
                        if !is_ground_value(env, &tc.pool, &tc.local_ctx, tc.decl_cutoff, expr) {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            true
        }
        _ => false,
    }
}

#[inline]
fn is_val_truly_cheap(env: &KernelEnv<'_>, tc: &TcState<'_>, root: ValId) -> bool {
    let mut stack = [ValId(0); 32];
    let mut sp = 1usize;
    stack[0] = root;
    let mut budget = 16usize;
    while sp > 0 {
        if budget == 0 {
            return false;
        }
        budget -= 1;
        sp -= 1;
        match *tc.nbe.get_val(stack[sp]) {
            NbeVal::LitNatSmall(_)
            | NbeVal::LitNatBig(_)
            | NbeVal::LitStr(_)
            | NbeVal::Sort(_) => {}
            NbeVal::NeutralFVar { spine, .. } | NbeVal::NeutralBVar { spine, .. } => {
                let mut c = spine;
                while c != EMPTY_SPINE {
                    if budget == 0 || sp >= stack.len() {
                        return false;
                    }
                    budget -= 1;
                    let n = *tc.nbe.get_spine(c);
                    stack[sp] = n.arg;
                    sp += 1;
                    c = n.prev;
                }
            }
            NbeVal::ConstLazy { name, spine, .. } => {
                if is_unfoldable_def(env, tc.decl_cutoff, name) {
                    return false;
                }
                let mut c = spine;
                while c != EMPTY_SPINE {
                    if budget == 0 || sp >= stack.len() {
                        return false;
                    }
                    budget -= 1;
                    let n = *tc.nbe.get_spine(c);
                    stack[sp] = n.arg;
                    sp += 1;
                    c = n.prev;
                }
            }
            NbeVal::NeutralProj {
                struct_val, spine, ..
            } => {
                if sp >= stack.len() {
                    return false;
                }
                stack[sp] = struct_val;
                sp += 1;
                let mut c = spine;
                while c != EMPTY_SPINE {
                    if budget == 0 || sp >= stack.len() {
                        return false;
                    }
                    budget -= 1;
                    let n = *tc.nbe.get_spine(c);
                    stack[sp] = n.arg;
                    sp += 1;
                    c = n.prev;
                }
            }
            NbeVal::Thunk {
                expr,
                env: EMPTY_ENV,
                ..
            } => {
                if !is_truly_cheap_expr(&tc.pool, env, tc.decl_cutoff, expr) {
                    return false;
                }
            }
            NbeVal::Thunk { .. }
            | NbeVal::MemoConst { .. }
            | NbeVal::Lam { .. }
            | NbeVal::Pi { .. } => return false,
        }
    }
    true
}

#[inline]
fn is_val_cheap_or_ctor_proj(env: &KernelEnv<'_>, tc: &mut TcState<'_>, root: ValId) -> bool {
    if is_val_truly_cheap(env, tc, root) {
        return true;
    }
    let root_val = *tc.nbe.get_val(root);
    match root_val {
        NbeVal::Thunk {
            expr,
            env: EMPTY_ENV,
            ..
        } => is_cheap_or_ctor_proj(env, &tc.pool, tc.decl_cutoff, expr, &mut tc.scratch.expr_buf),
        NbeVal::NeutralProj {
            struct_name,
            struct_val,
            spine,
            ..
        } if spine == EMPTY_SPINE
            && proj_val_may_reduce_to_struct_ctor(env, tc, struct_name, struct_val) =>
        {
            let mut inner = struct_val;
            for _ in 0..4 {
                match *tc.nbe.get_val(inner) {
                    NbeVal::NeutralProj {
                        struct_val: sv,
                        spine: sp,
                        ..
                    } if sp == EMPTY_SPINE => inner = sv,
                    _ => break,
                }
            }
            match *tc.nbe.get_val(inner) {
                NbeVal::ConstLazy { mut spine, .. } => {
                    while spine != EMPTY_SPINE {
                        let node = *tc.nbe.get_spine(spine);
                        if !is_val_truly_cheap(env, tc, node.arg) {
                            return false;
                        }
                        spine = node.prev;
                    }
                    true
                }
                NbeVal::Thunk {
                    expr,
                    env: EMPTY_ENV,
                    ..
                } => {
                    let mark = tc.scratch.expr_buf.len();
                    let res = if unwrap_app_spine_into(&tc.pool, expr, &mut tc.scratch.expr_buf)
                        .is_ok()
                    {
                        let end = tc.scratch.expr_buf.len();
                        tc.scratch.expr_buf[mark..end]
                            .iter()
                            .all(|&a| is_truly_cheap_expr(&tc.pool, env, tc.decl_cutoff, a))
                    } else {
                        false
                    };
                    tc.scratch.expr_buf.truncate(mark);
                    res
                }
                _ => false,
            }
        }
        _ => false,
    }
}

/// Value-level analog of `is_pure_nat_lit_expr`: returns `true` for closed numeric/struct literal
/// values without free variables or recursive function applications.
fn is_val_pure_nat_lit(env: &KernelEnv<'_>, tc: &mut TcState<'_>, root: ValId) -> bool {
    match *tc.nbe.get_val(root) {
        NbeVal::LitNatSmall(_) | NbeVal::LitNatBig(_) | NbeVal::Sort(_) => return true,
        NbeVal::Thunk {
            expr,
            env: EMPTY_ENV,
            lsubst: EMPTY_LEVEL_SUBST,
        } => {
            return is_pure_nat_lit_expr(
                env,
                &tc.pool,
                tc.decl_cutoff,
                expr,
                &mut tc.scratch.expr_buf,
            );
        }
        NbeVal::NeutralFVar { .. }
        | NbeVal::NeutralBVar { .. }
        | NbeVal::Lam { .. }
        | NbeVal::Pi { .. }
        | NbeVal::LitStr(_)
        | NbeVal::Thunk { .. }
        | NbeVal::MemoConst { .. } => return false,
        NbeVal::ConstLazy { .. } | NbeVal::NeutralProj { .. } => {}
    }

    let mut stack = [ValId(0); 64];
    let mut sp = 1usize;
    stack[0] = root;
    let mut budget = 128usize;
    let mut def_hops = 0usize;

    while sp > 0 {
        if budget == 0 {
            return false;
        }
        budget -= 1;
        sp -= 1;
        let vid = stack[sp];
        match *tc.nbe.get_val(vid) {
            NbeVal::LitNatSmall(_) | NbeVal::LitNatBig(_) | NbeVal::Sort(_) => {}
            NbeVal::NeutralProj {
                struct_val, spine, ..
            } => {
                if sp >= stack.len() {
                    return false;
                }
                stack[sp] = struct_val;
                sp += 1;
                let mut c = spine;
                while c != EMPTY_SPINE {
                    if sp >= stack.len() {
                        return false;
                    }
                    let n = *tc.nbe.get_spine(c);
                    stack[sp] = n.arg;
                    sp += 1;
                    c = n.prev;
                }
            }
            NbeVal::Thunk {
                expr,
                env: EMPTY_ENV,
                lsubst: EMPTY_LEVEL_SUBST,
            } => {
                if !is_pure_nat_lit_expr(
                    env,
                    &tc.pool,
                    tc.decl_cutoff,
                    expr,
                    &mut tc.scratch.expr_buf,
                ) {
                    return false;
                }
            }
            NbeVal::ConstLazy { name, spine, .. } => {
                let is_native_nat = Some(name) == env.well_known.nat_succ
                    || env.well_known.nat_bin_op(name).is_some();
                if !is_native_nat && !env.has_ctor(tc.decl_cutoff, name) {
                    let Some(did) = env.get_registered(tc.decl_cutoff, name) else {
                        return false;
                    };
                    match env.arena.get_decl(did) {
                        Decl::Inductive(_) | Decl::Axiom { .. } | Decl::Opaque { .. } => {}
                        Decl::Theorem { .. } => {
                            if spine != EMPTY_SPINE {
                                continue;
                            }
                        }
                        Decl::Definition {
                            val,
                            safety: DefinitionSafety::Safe,
                            ..
                        } => {
                            if def_reaches_rec_ind(
                                env,
                                &tc.pool,
                                tc.decl_cutoff,
                                name,
                                &mut tc.scratch.expr_buf,
                                0,
                                0,
                            ) {
                                return false;
                            }
                            if spine == EMPTY_SPINE && env.arena.get_decl_meta(did).lam_arity == 0 {
                                if def_hops >= 16 {
                                    return false;
                                }
                                def_hops += 1;
                                if !is_pure_nat_lit_expr(
                                    env,
                                    &tc.pool,
                                    tc.decl_cutoff,
                                    *val,
                                    &mut tc.scratch.expr_buf,
                                ) {
                                    return false;
                                }
                            }
                        }
                        _ => return false,
                    }
                }
                let mut c = spine;
                while c != EMPTY_SPINE {
                    if sp >= stack.len() {
                        return false;
                    }
                    let n = *tc.nbe.get_spine(c);
                    stack[sp] = n.arg;
                    sp += 1;
                    c = n.prev;
                }
            }
            _ => return false,
        }
    }
    true
}

/// Cheapness weight for comparing `(a1, a2)` pairs in Constructor / Neutral spines (Defense #5).
fn expr_cheapness(pool: &ExprPool<'_>, env: &KernelEnv<'_>, cutoff: u32, e: ExprId) -> u8 {
    let clean = pool.strip_mdata(e);
    let Some(hot) = pool.get_expr(clean) else {
        return 5;
    };
    match hot.tag {
        ExprTag::LitNat | ExprTag::LitStr | ExprTag::Sort | ExprTag::FVar | ExprTag::BVar => 1,
        ExprTag::Const => {
            if is_unfoldable_def(env, cutoff, NameId(hot.a)) {
                5
            } else {
                1
            }
        }
        ExprTag::Lam | ExprTag::ForallE | ExprTag::LetE | ExprTag::Proj => 4,
        ExprTag::App => {
            let mut cur = ExprId(hot.a);
            for _ in 0..32 {
                cur = pool.strip_mdata(cur);
                let Some(ch) = pool.get_expr(cur) else {
                    return 5;
                };
                match ch.tag {
                    ExprTag::App => cur = ExprId(ch.a),
                    ExprTag::FVar | ExprTag::BVar => return 3,
                    ExprTag::Const => {
                        let name = NameId(ch.a);
                        if env.has_ctor(cutoff, name) {
                            return 3;
                        }
                        return 5;
                    }
                    _ => return 4,
                }
            }
            5
        }
        ExprTag::MData => 4,
    }
}

#[inline]
fn val_cheapness(tc: &TcState<'_>, env: &KernelEnv<'_>, v: ValId) -> u8 {
    match *tc.nbe.get_val(v) {
        NbeVal::LitNatSmall(_)
        | NbeVal::LitNatBig(_)
        | NbeVal::LitStr(_)
        | NbeVal::Sort(_) => 1,
        NbeVal::NeutralFVar { spine, .. } | NbeVal::NeutralBVar { spine, .. } => {
            if spine == EMPTY_SPINE {
                1
            } else {
                3
            }
        }
        NbeVal::ConstLazy { name, spine, .. } => {
            if spine == EMPTY_SPINE {
                if is_unfoldable_def(env, tc.decl_cutoff, name) {
                    5
                } else {
                    1
                }
            } else if env.has_ctor(tc.decl_cutoff, name) {
                3
            } else {
                5
            }
        }
        NbeVal::Lam { .. } | NbeVal::Pi { .. } | NbeVal::NeutralProj { .. } => 4,
        NbeVal::Thunk { expr, .. } => expr_cheapness(&tc.pool, env, tc.decl_cutoff, expr),
        NbeVal::MemoConst { .. } => 5,
    }
}

#[inline(always)]
fn val_pair_cheap_weight(tc: &TcState<'_>, env: &KernelEnv<'_>, v1: ValId, v2: ValId) -> u8 {
    let w1 = val_cheapness(tc, env, v1);
    let w2 = val_cheapness(tc, env, v2);
    if w1 == 1 && w2 == 1 {
        1
    } else if w1 == 1 || w2 == 1 {
        2
    } else {
        w1.max(w2)
    }
}

#[allow(clippy::too_many_arguments)]
fn build_val_pairs_with_prefix_cheap_first_into(
    tc: &mut TcState<'_>,
    env: &KernelEnv<'_>,
    prefix: Option<(ValId, ValId)>,
    a1_start: usize,
    a1_end: usize,
    a2_start: usize,
    a2_end: usize,
) -> PairSliceRef {
    let n = a1_end - a1_start;
    debug_assert_eq!(n, a2_end - a2_start);
    let total = n + usize::from(prefix.is_some());
    if total == 0 {
        return EMPTY_PAIR_SLICE;
    }
    if total == 1 && prefix.is_none() {
        let v1 = tc.scratch.val_buf[a1_start];
        let v2 = tc.scratch.val_buf[a2_start];
        if v1 == v2 {
            return EMPTY_PAIR_SLICE;
        }
        let start =
            u32::try_from(tc.scratch.defeq_val_pair_buf.len()).expect("defeq_val_pair_buf overflow");
        tc.scratch.defeq_val_pair_buf.push((v1, v2));
        return PairSliceRef { start, len: 1 };
    }

    let get_pair = |buf: &[ValId], idx: usize| -> (ValId, ValId) {
        if let Some(p) = prefix {
            if idx == 0 {
                p
            } else {
                (buf[a1_start + idx - 1], buf[a2_start + idx - 1])
            }
        } else {
            (buf[a1_start + idx], buf[a2_start + idx])
        }
    };

    if total <= 64 {
        let mut weighted = [(0u8, 0usize); 64];
        let mut w_len = 0usize;
        for idx in 0..total {
            let (v1, v2) = get_pair(&tc.scratch.val_buf, idx);
            if v1 == v2 {
                continue;
            }
            let w = val_pair_cheap_weight(tc, env, v1, v2);
            weighted[w_len] = (w, idx);
            w_len += 1;
        }
        if w_len == 0 {
            return EMPTY_PAIR_SLICE;
        }
        weighted[..w_len].sort_unstable_by_key(|&(w, i)| (w, i));
        let start =
            u32::try_from(tc.scratch.defeq_val_pair_buf.len()).expect("defeq_val_pair_buf overflow");
        for &(_, idx) in &weighted[..w_len] {
            let pair = get_pair(&tc.scratch.val_buf, idx);
            tc.scratch.defeq_val_pair_buf.push(pair);
        }
        PairSliceRef {
            start,
            len: w_len as u32,
        }
    } else {
        let mut weighted = Vec::with_capacity(total);
        for idx in 0..total {
            let (v1, v2) = get_pair(&tc.scratch.val_buf, idx);
            if v1 == v2 {
                continue;
            }
            let w = val_pair_cheap_weight(tc, env, v1, v2);
            weighted.push((w, idx));
        }
        if weighted.is_empty() {
            return EMPTY_PAIR_SLICE;
        }
        weighted.sort_unstable_by_key(|&(w, i)| (w, i));
        let start =
            u32::try_from(tc.scratch.defeq_val_pair_buf.len()).expect("defeq_val_pair_buf overflow");
        let len = u32::try_from(weighted.len()).expect("PairSliceRef length overflow");
        for (_, idx) in weighted {
            let pair = get_pair(&tc.scratch.val_buf, idx);
            tc.scratch.defeq_val_pair_buf.push(pair);
        }
        PairSliceRef { start, len }
    }
}

fn build_val_interleaved_pairs_cheap_first_into(
    tc: &mut TcState<'_>,
    env: &KernelEnv<'_>,
    first_fixed: Option<(ValId, ValId)>,
    inter_start: usize,
    inter_end: usize,
) -> PairSliceRef {
    debug_assert_eq!((inter_end - inter_start) % 2, 0);
    let n_rest = (inter_end - inter_start) / 2;
    if first_fixed.is_none() && n_rest == 0 {
        return EMPTY_PAIR_SLICE;
    }
    let start =
        u32::try_from(tc.scratch.defeq_val_pair_buf.len()).expect("defeq_val_pair_buf overflow");
    if let Some(p) = first_fixed {
        tc.scratch.defeq_val_pair_buf.push(p);
    }
    if n_rest == 1 {
        let v1 = tc.scratch.val_buf[inter_start];
        let v2 = tc.scratch.val_buf[inter_start + 1];
        if v1 != v2 {
            tc.scratch.defeq_val_pair_buf.push((v1, v2));
        }
    } else if n_rest <= 64 {
        let mut weighted = [(0u8, 0usize); 64];
        let mut w_len = 0usize;
        for idx in 0..n_rest {
            let v1 = tc.scratch.val_buf[inter_start + idx * 2];
            let v2 = tc.scratch.val_buf[inter_start + idx * 2 + 1];
            if v1 == v2 {
                continue;
            }
            weighted[w_len] = (val_pair_cheap_weight(tc, env, v1, v2), idx);
            w_len += 1;
        }
        weighted[..w_len].sort_unstable_by_key(|&(w, i)| (w, i));
        for &(_, idx) in &weighted[..w_len] {
            let v1 = tc.scratch.val_buf[inter_start + idx * 2];
            let v2 = tc.scratch.val_buf[inter_start + idx * 2 + 1];
            tc.scratch.defeq_val_pair_buf.push((v1, v2));
        }
    } else {
        let mut weighted = Vec::with_capacity(n_rest);
        for idx in 0..n_rest {
            let v1 = tc.scratch.val_buf[inter_start + idx * 2];
            let v2 = tc.scratch.val_buf[inter_start + idx * 2 + 1];
            if v1 == v2 {
                continue;
            }
            weighted.push((val_pair_cheap_weight(tc, env, v1, v2), idx));
        }
        weighted.sort_unstable_by_key(|&(w, i)| (w, i));
        for (_, idx) in weighted {
            let v1 = tc.scratch.val_buf[inter_start + idx * 2];
            let v2 = tc.scratch.val_buf[inter_start + idx * 2 + 1];
            tc.scratch.defeq_val_pair_buf.push((v1, v2));
        }
    }
    let len = u32::try_from(tc.scratch.defeq_val_pair_buf.len() - start as usize)
        .expect("PairSliceRef length overflow");
    if len == 0 {
        EMPTY_PAIR_SLICE
    } else {
        PairSliceRef { start, len }
    }
}

fn try_lit_nat_val_vs_val(
    env: &KernelEnv<'_>,
    tc: &mut TcState<'_>,
    nat_val: NbeVal,
    mut other: ValId,
) -> Option<DefEqValState> {
    let mut small: Option<u64> = None;
    let mut big: Option<BigUint> = None;
    match nat_val {
        NbeVal::LitNatSmall(n) => small = Some(n),
        NbeVal::LitNatBig(idx) => big = Some(tc.scratch.big_nats[idx as usize].clone()),
        _ => return None,
    }
    let mut peeled = false;
    while let NbeVal::ConstLazy { name, spine, .. } = *tc.nbe.get_val(other) {
        if spine == EMPTY_SPINE && Some(name) == env.well_known.nat_zero {
            let is_zero = match small {
                Some(n) => n == 0,
                None => false,
            };
            return Some(DefEqValState::Return(is_zero));
        }
        if spine != EMPTY_SPINE && Some(name) == env.well_known.nat_succ {
            let sp0 = *tc.nbe.get_spine(spine);
            if sp0.prev == EMPTY_SPINE {
                if let Some(n) = small {
                    if n == 0 {
                        return Some(DefEqValState::Return(false));
                    }
                    small = Some(n - 1);
                } else if let Some(b) = big.take() {
                    let dec = b - 1u64;
                    if let Some(s) = dec.to_u64() {
                        small = Some(s);
                    } else {
                        big = Some(dec);
                    }
                }
                other = sp0.arg;
                peeled = true;
                continue;
            }
        }
        break;
    }
    if peeled {
        let pred_val = if let Some(n) = small {
            whnf::intern_val(tc, NbeVal::LitNatSmall(n))
        } else {
            let b = big.unwrap();
            let idx = tc.scratch.alloc_big_nat(b);
            tc.nbe.alloc_val(NbeVal::LitNatBig(idx))
        };
        Some(DefEqValState::CheckPair {
            v1: pred_val,
            v2: other,
        })
    } else {
        None
    }
}

fn enter_lam_eta_val<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    lam_copy: NbeVal,
    other_val: ValId,
    stack: &mut Vec<DefEqValFrame>,
) -> Result<DefEqValState, KernelError> {
    let NbeVal::Lam {
        expr: lam_expr,
        body: body1,
        env: env1,
        lsubst: ls1,
    } = lam_copy
    else {
        return Ok(DefEqValState::Return(false));
    };
    let Some(lhot) = tc.pool.get_expr(lam_expr) else {
        return Ok(DefEqValState::Return(false));
    };
    let dom1_raw = ExprId(lhot.a);
    let info1 = tc
        .pool
        .get_binder(lam_expr)
        .unwrap_or(ColdBinder {
            name: NameId::ANONYMOUS,
            info: BinderInfo::Default,
        })
        .info;
    let env1_len = whnf::compute_env_len(tc, env1);

    // Always `whnf(infer_type(other)?)` before Eta (`eta-ctor-alias`!).
    let other_expr = whnf::readback_val_public(env, tc, other_val)?;
    let other_ty = infer::infer_type_only(env, tc, other_expr)?;
    let other_ty_w = whnf::whnf(env, tc, other_ty)?;
    let other_ty_whnf = tc.pool.strip_mdata(other_ty_w);
    let Some(ohot) = tc.pool.get_expr(other_ty_whnf) else {
        return Ok(DefEqValState::Return(false));
    };
    if ohot.tag != ExprTag::ForallE {
        return Ok(DefEqValState::Return(false));
    }
    let dom2_expr = ExprId(ohot.a);
    let dom1_val = whnf::intern_thunk_with_env(env, tc, dom1_raw, env1, env1_len, ls1);
    let dom2_val = whnf::intern_expr_to_val(env, tc, dom2_expr);

    if dom1_val == dom2_val {
        let d1_expr = materialize_dom_expr(env, tc, dom1_raw, env1, ls1, dom1_val)?;
        let saved_len = tc.local_ctx.len();
        let fv = tc.local_ctx.push_local(d1_expr, info1);
        let fv_val = whnf::intern_val(
            tc,
            NbeVal::NeutralFVar {
                fvar: fv,
                spine: EMPTY_SPINE,
            },
        );
        let next_env = whnf::intern_env(tc, fv_val, env1, env1_len + 1);
        let lhs = whnf::intern_thunk_with_env(env, tc, body1, next_env, env1_len + 1, ls1);
        let rhs = match whnf::apply_val_to_arg_intern(tc, other_val, fv_val) {
            Some(v) => v,
            None => {
                let fv_e = tc.pool.mk_fvar(fv);
                let app = tc.pool.mk_app(other_expr, fv_e);
                whnf::intern_expr_to_val(env, tc, app)
            }
        };
        stack.push(DefEqValFrame::RestoreCtx { saved_len });
        Ok(DefEqValState::CheckPair { v1: lhs, v2: rhs })
    } else {
        stack.push(DefEqValFrame::LamEtaDomVal {
            dom1_raw,
            dom1_val,
            body1,
            env1,
            env1_len,
            ls1,
            info1,
            other_val,
        });
        Ok(DefEqValState::CheckPair {
            v1: dom1_val,
            v2: dom2_val,
        })
    }
}

#[inline]
fn check_struct_ctor_val(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    val: ValId,
) -> Option<(NameId, SpineId)> {
    let NbeVal::ConstLazy { name, spine, .. } = *tc.nbe.get_val(val) else {
        return None;
    };
    let ctor = env.get_ctor(tc.decl_cutoff, name)?;
    let ind_meta = env.get_ind_meta(tc.decl_cutoff, ctor.indep_ind)?;
    if !ind_meta.structure_eta.eligible
        || ind_meta.structure_eta.is_unit_like
        || ind_meta.structure_eta.ctor_name != Some(name)
    {
        return None;
    }
    if whnf::compute_spine_len(tc, spine)
        != ind_meta.structure_eta.num_params + ind_meta.structure_eta.num_fields
    {
        return None;
    }
    Some((ctor.indep_ind, spine))
}

fn enter_structure_eta_val<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    cur1: ValId,
    cur2: ValId,
    stack: &mut Vec<DefEqValFrame>,
) -> Result<Option<DefEqValState>, KernelError> {
    // Fast-path: check constructor shape directly on `NbeVal` before calling `readback` / `infer_type`!
    let c1 = check_struct_ctor_val(env, tc, cur1);
    let c2 = check_struct_ctor_val(env, tc, cur2);

    if let Some((ind_name, ctor_spine, non_ctor)) = match (c1, c2) {
        (Some((i1, sp1)), None) => Some((i1, sp1, cur2)),
        (None, Some((i2, sp2))) => Some((i2, sp2, cur1)),
        (Some(_), Some(_)) => return Ok(None),
        (None, None) => None,
    } {
        let cur1_e = whnf::readback_val_public(env, tc, cur1)?;
        let ty1 = infer::infer_type_only(env, tc, cur1_e)?;
        let ty1_w = whnf::whnf(env, tc, ty1)?;
        let ty1_whnf = tc.pool.strip_mdata(ty1_w);
        let t_mark = tc.scratch.expr_buf.len();
        let th1 = unwrap_app_spine_into(&tc.pool, ty1_whnf, &mut tc.scratch.expr_buf)?;
        let targs_len = tc.scratch.expr_buf.len() - t_mark;
        tc.scratch.expr_buf.truncate(t_mark);
        let Some(thot1) = tc.pool.get_expr(th1) else {
            return Ok(None);
        };
        if thot1.tag != ExprTag::Const || NameId(thot1.a) != ind_name {
            return Ok(None);
        }
        let Some(ind_meta) = env.get_ind_meta(tc.decl_cutoff, ind_name) else {
            return Ok(None);
        };
        if targs_len != ind_meta.num_params as usize {
            return Ok(None);
        }
        let inst_is_prop = infer::is_prop_only(env, tc, ty1_whnf)?;
        if !ind_meta.structure_eta.can_apply_at_runtime(inst_is_prop) {
            return Ok(None);
        }

        let np = ind_meta.structure_eta.num_params as usize;
        let nf = ind_meta.structure_eta.num_fields as usize;
        let v_mark = tc.scratch.val_buf.len();
        let _ = unwrap_val_spine_into(tc, ctor_spine);
        let rhs_mark = tc.scratch.val_buf.len();
        for i in 0..nf {
            let p_val = whnf::intern_val(
                tc,
                NbeVal::NeutralProj {
                    struct_name: ind_name,
                    field_idx: i as u32,
                    struct_val: non_ctor,
                    spine: EMPTY_SPINE,
                },
            );
            tc.scratch.val_buf.push(p_val);
        }
        let pairs = build_val_pairs_with_prefix_cheap_first_into(
            tc,
            env,
            None,
            v_mark + np,
            v_mark + np + nf,
            rhs_mark,
            rhs_mark + nf,
        );
        tc.scratch.val_buf.truncate(v_mark);

        let cur2_e = whnf::readback_val_public(env, tc, cur2)?;
        let ty2 = infer::infer_type_only(env, tc, cur2_e)?;
        let ty2_w = whnf::whnf(env, tc, ty2)?;
        let ty2_whnf = tc.pool.strip_mdata(ty2_w);
        if ty1_whnf == ty2_whnf {
            return Ok(Some(enter_val_and_list_buf(
                pairs,
                &mut tc.scratch.defeq_val_pair_buf,
                stack,
            )));
        } else {
            let ty1_v = whnf::intern_expr_to_val(env, tc, ty1_whnf);
            let ty2_v = whnf::intern_expr_to_val(env, tc, ty2_whnf);
            stack.push(DefEqValFrame::StructEtaType { pairs });
            return Ok(Some(DefEqValState::CheckPair {
                v1: ty1_v,
                v2: ty2_v,
            }));
        }
    }

    // Unit-like (`is_unit_like == true`) 0-field structures:
    // Fast skip before `readback_val_public` + `infer_type` for manifestly non-unit-like values.
    match *tc.nbe.get_val(cur1) {
        NbeVal::Sort(_)
        | NbeVal::Lam { .. }
        | NbeVal::Pi { .. }
        | NbeVal::LitNatSmall(_)
        | NbeVal::LitNatBig(_)
        | NbeVal::LitStr(_) => return Ok(None),
        NbeVal::ConstLazy { name, spine, .. } => {
            if let Some(ctor) = env.get_ctor(tc.decl_cutoff, name) {
                if whnf::compute_spine_len(tc, spine) == ctor.num_params + ctor.num_fields
                    && env
                        .get_ind_meta(tc.decl_cutoff, ctor.indep_ind)
                        .is_some_and(|m| !m.structure_eta.is_unit_like)
                {
                    return Ok(None);
                }
            } else if let Some(ind_meta) = env.get_ind_meta(tc.decl_cutoff, name) {
                if whnf::compute_spine_len(tc, spine) == ind_meta.num_params + ind_meta.num_indices
                {
                    return Ok(None);
                }
            }
        }
        _ => {}
    }

    let cur1_e = whnf::readback_val_public(env, tc, cur1)?;
    let ty1 = infer::infer_type_only(env, tc, cur1_e)?;
    let ty1_clean = tc.pool.strip_mdata(ty1);
    let r_mark = tc.scratch.expr_buf.len();
    let raw_th = unwrap_app_spine_into(&tc.pool, ty1_clean, &mut tc.scratch.expr_buf)?;
    tc.scratch.expr_buf.truncate(r_mark);
    if let Some(rhot) = tc.pool.get_expr(raw_th) {
        match rhot.tag {
            ExprTag::Sort | ExprTag::ForallE => return Ok(None),
            ExprTag::Const => {
                let n = NameId(rhot.a);
                if let Some(m) = env.get_ind_meta(tc.decl_cutoff, n) {
                    if !m.structure_eta.is_unit_like {
                        return Ok(None);
                    }
                } else {
                    let Some(did) = env.get_registered(tc.decl_cutoff, n) else {
                        return Ok(None);
                    };
                    match env.arena.get_decl(did) {
                        Decl::Axiom { .. }
                        | Decl::Opaque { .. }
                        | Decl::Inductive(_)
                        | Decl::Constructor(_)
                        | Decl::Quot {
                            kind: QuotKind::Type | QuotKind::Ctor,
                            ..
                        } => return Ok(None),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    let ty1_w = whnf::whnf(env, tc, ty1)?;
    let ty1_whnf = tc.pool.strip_mdata(ty1_w);
    let t_mark = tc.scratch.expr_buf.len();
    let th1 = unwrap_app_spine_into(&tc.pool, ty1_whnf, &mut tc.scratch.expr_buf)?;
    let targs_len = tc.scratch.expr_buf.len() - t_mark;
    tc.scratch.expr_buf.truncate(t_mark);
    let Some(thot1) = tc.pool.get_expr(th1) else {
        return Ok(None);
    };
    if thot1.tag != ExprTag::Const {
        return Ok(None);
    }
    let ind_name = NameId(thot1.a);
    let Some(ind_meta) = env.get_ind_meta(tc.decl_cutoff, ind_name) else {
        return Ok(None);
    };
    if !ind_meta.structure_eta.is_unit_like
        || !ind_meta.structure_eta.eligible
        || targs_len != ind_meta.num_params as usize
    {
        return Ok(None);
    }
    let inst_is_prop = infer::is_prop_only(env, tc, ty1_whnf)?;
    if !ind_meta.structure_eta.can_apply_at_runtime(inst_is_prop) {
        return Ok(None);
    }
    let cur2_e = whnf::readback_val_public(env, tc, cur2)?;
    let ty2 = infer::infer_type_only(env, tc, cur2_e)?;
    let ty2_w = whnf::whnf(env, tc, ty2)?;
    let ty2_whnf = tc.pool.strip_mdata(ty2_w);
    let ty1_v = whnf::intern_expr_to_val(env, tc, ty1_whnf);
    let ty2_v = whnf::intern_expr_to_val(env, tc, ty2_whnf);
    Ok(Some(DefEqValState::CheckPair {
        v1: ty1_v,
        v2: ty2_v,
    }))
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::intern::GlobalArena;
    use crate::kernel::inductive::{InductiveMetadata, StructureEtaInfo};
    use crate::types::{ConstructorInfo, InductiveInfo, LevelNode, RecursorInfo, RecursorRule};

    fn finalize_arena(mut arena: GlobalArena, decls: Vec<Decl>) -> GlobalArena {
        for d in decls {
            arena.push_decl(d);
        }
        arena
    }

    fn setup_env<'a>(arena: &'a GlobalArena) -> (KernelEnv<'a>, TcState<'a>) {
        let mut env = KernelEnv::new(arena);
        for (i, d) in arena.decls.iter().enumerate() {
            env.registered
                .insert(d.name(), crate::types::DeclId(i as u32));
            match d {
                Decl::Constructor(c) => {
                    env.ctors.insert(c.name, c.clone());
                }
                Decl::Recursor(r) => {
                    env.recs.insert(r.name, r.clone());
                }
                _ => {}
            }
        }
        let tc = TcState::new(arena);
        (env, tc)
    }

    #[test]
    fn defeq_no_union_find_and_proof_irrelevance_prop_only() {
        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);

        let n_p = arena.intern_name_str(NameId::ANONYMOUS, "P");
        let n_h1 = arena.intern_name_str(NameId::ANONYMOUS, "h1");
        let n_h2 = arena.intern_name_str(NameId::ANONYMOUS, "h2");
        let n_t = arena.intern_name_str(NameId::ANONYMOUS, "T");
        let n_x1 = arena.intern_name_str(NameId::ANONYMOUS, "x1");
        let n_x2 = arena.intern_name_str(NameId::ANONYMOUS, "x2");

        let p_c = arena.intern_const(n_p, &[]);
        let t_c = arena.intern_const(n_t, &[]);

        let arena = finalize_arena(
            arena,
            vec![
                Decl::Axiom { name: n_p, level_params: Box::new([]), ty: prop, is_unsafe: false },
                Decl::Axiom { name: n_h1, level_params: Box::new([]), ty: p_c, is_unsafe: false },
                Decl::Axiom { name: n_h2, level_params: Box::new([]), ty: p_c, is_unsafe: false },
                Decl::Axiom { name: n_t, level_params: Box::new([]), ty: sort1, is_unsafe: false },
                Decl::Axiom { name: n_x1, level_params: Box::new([]), ty: t_c, is_unsafe: false },
                Decl::Axiom { name: n_x2, level_params: Box::new([]), ty: t_c, is_unsafe: false },
            ],
        );
        let (env, mut tc) = setup_env(&arena);

        let h1 = tc.pool.mk_const(n_h1, &[]);
        let h2 = tc.pool.mk_const(n_h2, &[]);
        let x1 = tc.pool.mk_const(n_x1, &[]);
        let x2 = tc.pool.mk_const(n_x2, &[]);

        // `P : Prop` => `h1 ≡ h2` (proof irrelevance)
        assert!(is_def_eq(&env, &mut tc, h1, h2).unwrap());
        // Order-independent exact pair cache hit for `(h2, h1)`
        assert!(is_def_eq(&env, &mut tc, h2, h1).unwrap());

        // `T : Type 0` (`105_proofIrrelevanceBad`) => `x1 ≢ x2`
        assert!(!is_def_eq(&env, &mut tc, x1, x2).unwrap());
    }

    #[test]
    fn defeq_cheap_first_ctor_refutes_without_evaluating_expensive_arg() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_bool = arena.intern_name_str(NameId::ANONYMOUS, "Bool");
        let n_true = arena.intern_name_str(n_bool, "true");
        let n_false = arena.intern_name_str(n_bool, "false");
        let n_pair = arena.intern_name_str(NameId::ANONYMOUS, "Pair");
        let n_pair_mk = arena.intern_name_str(n_pair, "mk");
        let n_slow = arena.intern_name_str(NameId::ANONYMOUS, "slowFn");
        let n_a = arena.intern_name_str(NameId::ANONYMOUS, "a");
        let n_b = arena.intern_name_str(NameId::ANONYMOUS, "b");

        let bool_c = arena.intern_const(n_bool, &[]);
        let pair_c = arena.intern_const(n_pair, &[]);
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let pair_mk_inner = arena.intern_forall(nx, bool_c, pair_c, BinderInfo::Default);
        let pair_mk_ty = arena.intern_forall(nx, bool_c, pair_mk_inner, BinderInfo::Default);
        let slow_ty = arena.intern_forall(nx, bool_c, bool_c, BinderInfo::Default);
        let b0 = arena.intern_bvar(0);
        let slow_val = arena.intern_lam(nx, bool_c, b0, BinderInfo::Default);

        let decls = vec![
            Decl::Axiom { name: n_bool, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Constructor(ConstructorInfo {
                name: n_true,
                level_params: Box::new([]),
                ty: bool_c,
                indep_ind: n_bool,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_false,
                level_params: Box::new([]),
                ty: bool_c,
                indep_ind: n_bool,
                cidx: 1,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Axiom { name: n_pair, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Constructor(ConstructorInfo {
                name: n_pair_mk,
                level_params: Box::new([]),
                ty: pair_mk_ty,
                indep_ind: n_pair,
                cidx: 0,
                num_params: 0,
                num_fields: 2,
                is_unsafe: false,
            }),
            Decl::Definition {
                name: n_slow,
                level_params: Box::new([]),
                ty: slow_ty,
                val: slow_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_slow]),
            },
            Decl::Axiom { name: n_a, level_params: Box::new([]), ty: bool_c, is_unsafe: false },
            Decl::Axiom { name: n_b, level_params: Box::new([]), ty: bool_c, is_unsafe: false },
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        let pair_mk = tc.pool.mk_const(n_pair_mk, &[]);
        let t_c = tc.pool.mk_const(n_true, &[]);
        let f_c = tc.pool.mk_const(n_false, &[]);
        let slow_c = tc.pool.mk_const(n_slow, &[]);
        let a_c = tc.pool.mk_const(n_a, &[]);
        let b_c = tc.pool.mk_const(n_b, &[]);

        let slow_a = tc.pool.mk_app(slow_c, a_c);
        let slow_b = tc.pool.mk_app(slow_c, b_c);

        // Expensive arg `slow_a` vs `slow_b` is FIRST, cheap arg `false` vs `true` is LAST!
        let p1_a = tc.pool.mk_app(pair_mk, slow_a);
        let p1 = tc.pool.mk_app(p1_a, f_c);
        let p2_b = tc.pool.mk_app(pair_mk, slow_b);
        let p2 = tc.pool.mk_app(p2_b, t_c);
        assert!(!is_def_eq(&env, &mut tc, p1, p2).unwrap());

        // Verify `(slow_a, slow_b)` was NEVER even checked or cached in `defeq_cache`!
        let slow_key = if slow_a.0 <= slow_b.0 {
            (slow_a.0, slow_b.0)
        } else {
            (slow_b.0, slow_a.0)
        };
        assert!(tc.scratch.defeq_cache.get(&slow_key).is_none());
    }

    #[test]
    fn defeq_k_like_checks_indices_strictly_defense_5() {
        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);

        let n_bool = arena.intern_name_str(NameId::ANONYMOUS, "Bool");
        let n_true = arena.intern_name_str(n_bool, "true");
        let n_false = arena.intern_name_str(n_bool, "false");
        let n_eq = arena.intern_name_str(NameId::ANONYMOUS, "Eq");
        let n_refl = arena.intern_name_str(n_eq, "refl");
        let n_rec = arena.intern_name_str(n_eq, "rec");
        let n_h_bad = arena.intern_name_str(NameId::ANONYMOUS, "hBad");
        let n_h_good = arena.intern_name_str(NameId::ANONYMOUS, "hGood");

        let bool_c = arena.intern_const(n_bool, &[]);
        let true_c = arena.intern_const(n_true, &[]);
        let false_c = arena.intern_const(n_false, &[]);
        let eq_c = arena.intern_const(n_eq, &[]);

        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let eq_ty_inner = arena.intern_forall(nx, bool_c, prop, BinderInfo::Default);
        let eq_ty = arena.intern_forall(nx, bool_c, eq_ty_inner, BinderInfo::Default);
        let b0 = arena.intern_bvar(0);
        let eq_a_tmp = arena.intern_app(eq_c, b0);
        let eq_a_a = arena.intern_app(eq_a_tmp, b0);
        let refl_ty = arena.intern_forall(nx, bool_c, eq_a_a, BinderInfo::Default);

        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort_u = arena.intern_sort(lu);
        let b1 = arena.intern_bvar(1);
        let b3 = arena.intern_bvar(3);
        let eq_b1 = arena.intern_app(eq_c, b1);
        let eq_a_b = arena.intern_app(eq_b1, b0);
        let motive_inner = arena.intern_forall(nx, eq_a_b, sort_u, BinderInfo::Default);
        let motive_ty = arena.intern_forall(nx, bool_c, motive_inner, BinderInfo::Default);
        let refl_c = arena.intern_const(n_refl, &[]);
        let refl_a = arena.intern_app(refl_c, b1);
        let m_refl_0 = arena.intern_app(b0, b1);
        let m_refl_ty = arena.intern_app(m_refl_0, refl_a);
        let eq_b3 = arena.intern_app(eq_c, b3);
        let eq_a_b3 = arena.intern_app(eq_b3, b0);
        let res_0 = arena.intern_app(b3, b1);
        let res_ty = arena.intern_app(res_0, b0);
        let rec_t4 = arena.intern_forall(nx, eq_a_b3, res_ty, BinderInfo::Default);
        let rec_t3 = arena.intern_forall(nx, bool_c, rec_t4, BinderInfo::Default);
        let rec_t2 = arena.intern_forall(nx, m_refl_ty, rec_t3, BinderInfo::Default);
        let rec_t1 = arena.intern_forall(nx, motive_ty, rec_t2, BinderInfo::Default);
        let rec_ty = arena.intern_forall(nx, bool_c, rec_t1, BinderInfo::Default);
        let rule_l2 = arena.intern_lam(nx, m_refl_ty, b0, BinderInfo::Default);
        let rule_l1 = arena.intern_lam(nx, motive_ty, rule_l2, BinderInfo::Default);
        let rule_rhs = arena.intern_lam(nx, bool_c, rule_l1, BinderInfo::Default);

        let eq_t = arena.intern_app(eq_c, true_c);
        let eq_t_f = arena.intern_app(eq_t, false_c);
        let eq_t_t = arena.intern_app(eq_t, true_c);

        let decls = vec![
            Decl::Axiom { name: n_bool, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Constructor(ConstructorInfo {
                name: n_true,
                level_params: Box::new([]),
                ty: bool_c,
                indep_ind: n_bool,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_false,
                level_params: Box::new([]),
                ty: bool_c,
                indep_ind: n_bool,
                cidx: 1,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Axiom { name: n_eq, level_params: Box::new([]), ty: eq_ty, is_unsafe: false },
            Decl::Constructor(ConstructorInfo {
                name: n_refl,
                level_params: Box::new([]),
                ty: refl_ty,
                indep_ind: n_eq,
                cidx: 0,
                num_params: 1,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Recursor(RecursorInfo {
                name: n_rec,
                level_params: Box::new([nu]),
                ty: rec_ty,
                all: Box::new([n_eq]),
                num_params: 1,
                num_indices: 1,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: n_refl,
                    nfields: 0,
                    rhs: rule_rhs,
                }]),
                k: true,
                is_unsafe: false,
            }),
            Decl::Axiom { name: n_h_bad, level_params: Box::new([]), ty: eq_t_f, is_unsafe: false },
            Decl::Axiom { name: n_h_good, level_params: Box::new([]), ty: eq_t_t, is_unsafe: false },
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        let rec_c = tc.pool.mk_const(n_rec, &[l1]);
        let eq_tc = tc.pool.mk_app(eq_c, true_c);
        let eq_tc_b0 = tc.pool.mk_app(eq_tc, b0);
        let motive_inner = tc.pool.mk_lam(nx, eq_tc_b0, bool_c, BinderInfo::Default);
        let motive = tc.pool.mk_lam(nx, bool_c, motive_inner, BinderInfo::Default);

        let rb1 = tc.pool.mk_app(rec_c, true_c);
        let rb2 = tc.pool.mk_app(rb1, motive);
        let rb3 = tc.pool.mk_app(rb2, true_c);
        let rb4 = tc.pool.mk_app(rb3, false_c);
        let h_bad_c = tc.pool.mk_const(n_h_bad, &[]);
        let rec_bad = tc.pool.mk_app(rb4, h_bad_c);
        assert!(!is_def_eq(&env, &mut tc, rec_bad, true_c).unwrap());

        let rg4 = tc.pool.mk_app(rb3, true_c);
        let h_good_c = tc.pool.mk_const(n_h_good, &[]);
        let rec_good = tc.pool.mk_app(rg4, h_good_c);
        assert!(is_def_eq(&env, &mut tc, rec_good, true_c).unwrap());
    }

    #[test]
    fn defeq_structure_eta_and_lam_eta_and_positive_only_def_shortcut() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_unit = arena.intern_name_str(NameId::ANONYMOUS, "MyUnit");
        let n_unit_mk = arena.intern_name_str(n_unit, "mk");
        let n_u1 = arena.intern_name_str(NameId::ANONYMOUS, "u1");
        let n_u2 = arena.intern_name_str(NameId::ANONYMOUS, "u2");

        let n_fn = arena.intern_name_str(NameId::ANONYMOUS, "constTrue");
        let n_bool = arena.intern_name_str(NameId::ANONYMOUS, "Bool");
        let n_true = arena.intern_name_str(n_bool, "true");
        let n_false = arena.intern_name_str(n_bool, "false");
        let n_f = arena.intern_name_str(NameId::ANONYMOUS, "f");

        let unit_c = arena.intern_const(n_unit, &[]);
        let bool_c = arena.intern_const(n_bool, &[]);
        let true_c = arena.intern_const(n_true, &[]);
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let bool_to_bool = arena.intern_forall(nx, bool_c, bool_c, BinderInfo::Default);
        let const_true_val = arena.intern_lam(nx, bool_c, true_c, BinderInfo::Default);

        let decls = vec![
            Decl::Axiom { name: n_unit, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Constructor(ConstructorInfo {
                name: n_unit_mk,
                level_params: Box::new([]),
                ty: unit_c,
                indep_ind: n_unit,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Axiom { name: n_u1, level_params: Box::new([]), ty: unit_c, is_unsafe: false },
            Decl::Axiom { name: n_u2, level_params: Box::new([]), ty: unit_c, is_unsafe: false },
            Decl::Axiom { name: n_bool, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_true, level_params: Box::new([]), ty: bool_c, is_unsafe: false },
            Decl::Axiom { name: n_false, level_params: Box::new([]), ty: bool_c, is_unsafe: false },
            Decl::Definition {
                name: n_fn,
                level_params: Box::new([]),
                ty: bool_to_bool,
                val: const_true_val,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: Box::new([n_fn]),
            },
            Decl::Axiom { name: n_f, level_params: Box::new([]), ty: bool_to_bool, is_unsafe: false },
        ];
        let arena = finalize_arena(arena, decls);
        let (mut env, mut tc) = setup_env(&arena);

        env.ind_metas.insert(
            n_unit,
            InductiveMetadata {
                name: n_unit,
                level_params: Box::new([]),
                all: Box::new([n_unit]),
                ctors: Box::new([n_unit_mk]),
                num_params: 0,
                num_indices: 0,
                num_nested: 0,
                result_level: l1,
                is_rec: false,
                is_reflexive: false,
                is_prop: false,
                can_elim_to_type: true,
                is_k: false,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: true,
                    ctor_name: Some(n_unit_mk),
                    num_params: 0,
                    num_fields: 0,
                    is_unit_like: true,
                },
            },
        );

        let u1 = tc.pool.mk_const(n_u1, &[]);
        let u2 = tc.pool.mk_const(n_u2, &[]);
        assert!(is_def_eq(&env, &mut tc, u1, u2).unwrap());

        let f_c = tc.pool.mk_const(n_f, &[]);
        let b0 = tc.pool.mk_bvar(0);
        let f_b0 = tc.pool.mk_app(f_c, b0);
        let eta_f = tc.pool.mk_lam(nx, bool_c, f_b0, BinderInfo::Default);
        assert!(is_def_eq(&env, &mut tc, eta_f, f_c).unwrap());

        let fn_c = tc.pool.mk_const(n_fn, &[]);
        let false_c = tc.pool.mk_const(n_false, &[]);
        let f_true = tc.pool.mk_app(f_c, true_c);
        let f_false = tc.pool.mk_app(f_c, false_c);
        let lhs = tc.pool.mk_app(fn_c, f_true);
        let rhs = tc.pool.mk_app(fn_c, f_false);
        assert!(is_def_eq(&env, &mut tc, lhs, rhs).unwrap());
    }

    #[test]
    fn defeq_deep_church_chain_no_stack_overflow() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_t = arena.intern_name_str(NameId::ANONYMOUS, "T");
        let n_f = arena.intern_name_str(NameId::ANONYMOUS, "f");
        let n_x = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let n_id = arena.intern_name_str(NameId::ANONYMOUS, "idT");

        let t_c = arena.intern_const(n_t, &[]);
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "v");
        let t_to_t = arena.intern_forall(nx, t_c, t_c, BinderInfo::Default);
        let b0 = arena.intern_bvar(0);
        let id_val = arena.intern_lam(nx, t_c, b0, BinderInfo::Default);

        let decls = vec![
            Decl::Axiom { name: n_t, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_f, level_params: Box::new([]), ty: t_to_t, is_unsafe: false },
            Decl::Axiom { name: n_x, level_params: Box::new([]), ty: t_c, is_unsafe: false },
            Decl::Definition {
                name: n_id,
                level_params: Box::new([]),
                ty: t_to_t,
                val: id_val,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: Box::new([n_id]),
            },
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        let f_c = tc.pool.mk_const(n_f, &[]);
        let x_c = tc.pool.mk_const(n_x, &[]);
        let id_c = tc.pool.mk_const(n_id, &[]);

        // Build two 10,000-deep right-nested Church chains differing only at the bottom (`x` vs `idT x`).
        let mut lhs = x_c;
        let mut rhs = tc.pool.mk_app(id_c, x_c);
        for _ in 0..10_000 {
            lhs = tc.pool.mk_app(f_c, lhs);
            rhs = tc.pool.mk_app(f_c, rhs);
        }
        assert!(is_def_eq(&env, &mut tc, lhs, rhs).unwrap());
    }

    #[test]
    fn defeq_type_and_prop_singleton_rec_reduction() {
        // Test both:
        // 1. A `Prop` subsingleton with 1 `Prop` field (`can_elim_to_type = true`, `is_k = false`)
        //    eliminating into `Type` (`Sort 1`) on `Sub.mk p`.
        // 2. A `Type` singleton (`Sort 1`, 1 ctor, 0 fields, `is_k = false`) eliminating into `Type`
        //    on `Unit.mk`.
        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort_u = arena.intern_sort(lu);

        let n_p = arena.intern_name_str(NameId::ANONYMOUS, "P");
        let n_hp = arena.intern_name_str(NameId::ANONYMOUS, "hp");
        let n_sub = arena.intern_name_str(NameId::ANONYMOUS, "PropSub");
        let n_sub_mk = arena.intern_name_str(n_sub, "mk");
        let n_sub_rec = arena.intern_name_str(n_sub, "rec");
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_x = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "a");

        let p_c = arena.intern_const(n_p, &[]);
        let hp_c = arena.intern_const(n_hp, &[]);
        let sub_c = arena.intern_const(n_sub, &[]);
        let sub_mk_c = arena.intern_const(n_sub_mk, &[]);
        let nat_c = arena.intern_const(n_nat, &[]);
        let x_c = arena.intern_const(n_x, &[]);
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);

        let sub_mk_ty = arena.intern_forall(nx, p_c, sub_c, BinderInfo::Default);
        let motive_ty = arena.intern_forall(nx, sub_c, sort_u, BinderInfo::Default);
        let mk_b0 = arena.intern_app(sub_mk_c, b0);
        let m_mk_b0 = arena.intern_app(b1, mk_b0);
        let minor_ty = arena.intern_forall(nx, p_c, m_mk_b0, BinderInfo::Default);
        let m_b0 = arena.intern_app(b1, b0);
        let rec_t3 = arena.intern_forall(nx, sub_c, m_b0, BinderInfo::Default);
        let rec_t2 = arena.intern_forall(nx, minor_ty, rec_t3, BinderInfo::Default);
        let sub_rec_ty = arena.intern_forall(nx, motive_ty, rec_t2, BinderInfo::Default);

        // rule_rhs: fun motive minor (h : P) => minor h
        let app_mh = arena.intern_app(b1, b0);
        let r_l3 = arena.intern_lam(nx, p_c, app_mh, BinderInfo::Default);
        let r_l2 = arena.intern_lam(nx, minor_ty, r_l3, BinderInfo::Default);
        let sub_rule_rhs = arena.intern_lam(nx, motive_ty, r_l2, BinderInfo::Default);

        let decls = vec![
            Decl::Axiom { name: n_p, level_params: Box::new([]), ty: prop, is_unsafe: false },
            Decl::Axiom { name: n_hp, level_params: Box::new([]), ty: p_c, is_unsafe: false },
            Decl::Axiom { name: n_nat, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_x, level_params: Box::new([]), ty: nat_c, is_unsafe: false },
            Decl::Axiom { name: n_sub, level_params: Box::new([]), ty: prop, is_unsafe: false },
            Decl::Constructor(ConstructorInfo {
                name: n_sub_mk,
                level_params: Box::new([]),
                ty: sub_mk_ty,
                indep_ind: n_sub,
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }),
            Decl::Recursor(RecursorInfo {
                name: n_sub_rec,
                level_params: Box::new([nu]),
                ty: sub_rec_ty,
                all: Box::new([n_sub]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: n_sub_mk,
                    nfields: 1,
                    rhs: sub_rule_rhs,
                }]),
                k: false,
                is_unsafe: false,
            }),
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        let rec_c = tc.pool.mk_const(n_sub_rec, &[l1]);
        let motive = tc.pool.mk_lam(nx, sub_c, nat_c, BinderInfo::Default);
        let minor = tc.pool.mk_lam(nx, p_c, x_c, BinderInfo::Default);
        let major = tc.pool.mk_app(sub_mk_c, hp_c);
        let r1 = tc.pool.mk_app(rec_c, motive);
        let r2 = tc.pool.mk_app(r1, minor);
        let rec_app = tc.pool.mk_app(r2, major);
        assert!(is_def_eq(&env, &mut tc, rec_app, x_c).unwrap());
    }

    #[test]
    fn defeq_rec_shortcut_congruence_and_fallback() {
        // Test:
        // 1. Positive `RecShortcutArgs` on `Nat.rec` with `LitNat(10_000_000)` and defeq args
        //    (`idN 0` vs `0`) succeeds in O(1) without unrolling 10M recursor steps.
        // 2. Fallback to `whnf_core` when `RecShortcutArgs` fails: `Nat.rec motive 0 step 2`
        //    vs `Nat.succ (Nat.succ 0)` when `step = fun _ ih => Nat.succ ih` reduces via fallback.
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort_u = arena.intern_sort(lu);

        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_zero = arena.intern_name_str(n_nat, "zero");
        let n_succ = arena.intern_name_str(n_nat, "succ");
        let n_rec = arena.intern_name_str(n_nat, "rec");
        let n_id = arena.intern_name_str(NameId::ANONYMOUS, "idNat");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let ny = arena.intern_name_str(NameId::ANONYMOUS, "y");

        let nat_c = arena.intern_const(n_nat, &[]);
        let zero_c = arena.intern_const(n_zero, &[]);
        let succ_c = arena.intern_const(n_succ, &[]);
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);
        let b2 = arena.intern_bvar(2);
        let b3 = arena.intern_bvar(3);

        let succ_ty = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);
        let motive_ty = arena.intern_forall(nx, nat_c, sort_u, BinderInfo::Default);
        let z_ty = arena.intern_app(b0, zero_c);
        let succ_b0 = arena.intern_app(succ_c, b0);
        let m_succ_b0 = arena.intern_app(b2, succ_b0);
        let m_b1 = arena.intern_app(b1, b0);
        let s_inner = arena.intern_forall(ny, m_b1, m_succ_b0, BinderInfo::Default);
        let s_ty = arena.intern_forall(nx, nat_c, s_inner, BinderInfo::Default);
        let m_b0 = arena.intern_app(b2, b0);
        let rec_t4 = arena.intern_forall(nx, nat_c, m_b0, BinderInfo::Default);
        let rec_t3 = arena.intern_forall(nx, s_ty, rec_t4, BinderInfo::Default);
        let rec_t2 = arena.intern_forall(nx, z_ty, rec_t3, BinderInfo::Default);
        let rec_ty = arena.intern_forall(nx, motive_ty, rec_t2, BinderInfo::Default);

        // zero rhs: fun motive z s => z
        let z_r3 = arena.intern_lam(nx, s_ty, b1, BinderInfo::Default);
        let z_r2 = arena.intern_lam(nx, z_ty, z_r3, BinderInfo::Default);
        let zero_rhs = arena.intern_lam(nx, motive_ty, z_r2, BinderInfo::Default);

        // succ rhs: fun motive z s k => s k (Nat.rec motive z s k)
        let rec_u = arena.intern_const(n_rec, &[lu]);
        let r_a1 = arena.intern_app(rec_u, b3);
        let r_a2 = arena.intern_app(r_a1, b2);
        let r_a3 = arena.intern_app(r_a2, b1);
        let r_a4 = arena.intern_app(r_a3, b0);
        let s_k = arena.intern_app(b1, b0);
        let s_app = arena.intern_app(s_k, r_a4);
        let s_r4 = arena.intern_lam(nx, nat_c, s_app, BinderInfo::Default);
        let s_r3 = arena.intern_lam(nx, s_ty, s_r4, BinderInfo::Default);
        let s_r2 = arena.intern_lam(nx, z_ty, s_r3, BinderInfo::Default);
        let succ_rhs = arena.intern_lam(nx, motive_ty, s_r2, BinderInfo::Default);

        let id_ty = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);
        let id_val = arena.intern_lam(nx, nat_c, b0, BinderInfo::Default);

        let decls = vec![
            Decl::Inductive(InductiveInfo {
                name: n_nat,
                level_params: Box::new([]),
                ty: sort1,
                num_params: 0,
                num_indices: 0,
                all: Box::new([n_nat]),
                ctors: Box::new([n_zero, n_succ]),
                num_nested: 0,
                is_rec: true,
                is_unsafe: false,
                is_reflexive: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_zero,
                level_params: Box::new([]),
                ty: nat_c,
                indep_ind: n_nat,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_succ,
                level_params: Box::new([]),
                ty: succ_ty,
                indep_ind: n_nat,
                cidx: 1,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }),
            Decl::Recursor(RecursorInfo {
                name: n_rec,
                level_params: Box::new([nu]),
                ty: rec_ty,
                all: Box::new([n_nat]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 2,
                rules: Box::new([
                    RecursorRule {
                        ctor: n_zero,
                        nfields: 0,
                        rhs: zero_rhs,
                    },
                    RecursorRule {
                        ctor: n_succ,
                        nfields: 1,
                        rhs: succ_rhs,
                    },
                ]),
                k: false,
                is_unsafe: false,
            }),
            Decl::Definition {
                name: n_id,
                level_params: Box::new([]),
                ty: id_ty,
                val: id_val,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_id]),
            },
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        let rec_1 = tc.pool.mk_const(n_rec, &[l1]);
        let motive = tc.pool.mk_lam(nx, nat_c, nat_c, BinderInfo::Default);
        let succ_b0_pool = tc.pool.mk_app(succ_c, b0);
        let step_inner = tc.pool.mk_lam(ny, nat_c, succ_b0_pool, BinderInfo::Default);
        let step = tc.pool.mk_lam(nx, nat_c, step_inner, BinderInfo::Default);
        let id_c = tc.pool.mk_const(n_id, &[]);
        let lit_zero = tc.pool.mk_nat_u64(0);
        let id_zero = tc.pool.mk_app(id_c, lit_zero);
        let big_n = tc.pool.mk_nat_u64(10_000_000);

        let lhs1 = tc.pool.mk_app(rec_1, motive);
        let lhs2 = tc.pool.mk_app(lhs1, lit_zero);
        let lhs3 = tc.pool.mk_app(lhs2, step);
        let lhs = tc.pool.mk_app(lhs3, big_n);

        let rhs1 = tc.pool.mk_app(rec_1, motive);
        let rhs2 = tc.pool.mk_app(rhs1, id_zero);
        let rhs3 = tc.pool.mk_app(rhs2, step);
        let rhs = tc.pool.mk_app(rhs3, big_n);

        // Positive `RecShortcutArgs` O(1) congruence on `10_000_000`
        assert!(is_def_eq(&env, &mut tc, lhs, rhs).unwrap());

        // Fallback to `whnf_core` when `RecShortcutArgs` fails: `Nat.rec ... 0 step 2 =?= 2`
        let lit2 = tc.pool.mk_nat_u64(2);
        let f1 = tc.pool.mk_app(rec_1, motive);
        let f2 = tc.pool.mk_app(f1, lit_zero);
        let f3 = tc.pool.mk_app(f2, step);
        let rec_two = tc.pool.mk_app(f3, lit2);
        assert!(is_def_eq(&env, &mut tc, rec_two, lit2).unwrap());
    }

    #[test]
    fn defeq_unit_like_eta_symmetric_under_recursor_type() {
        // Gate 2 regression test:
        // If `x : Bool.rec.{1} (fun _ => Type 0) MyUnit Nat Bool.true` and `y : MyUnit` (or `MyUnit.mk`),
        // `is_def_eq(x, y)` MUST NOT bail out before `whnf(ty1)` on `Decl::Recursor`, and both
        // `is_def_eq(x, MyUnit.mk)` / `is_def_eq(MyUnit.mk, x)` and `is_def_eq(x, y)` / `is_def_eq(y, x)`
        // must return `Ok(true)` symmetrically on the same `TcState` (no cache poisoning).
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let l2 = arena.intern_level(LevelNode::Succ(l1));
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort_u = arena.intern_sort(lu);

        let n_bool = arena.intern_name_str(NameId::ANONYMOUS, "Bool");
        let n_true = arena.intern_name_str(n_bool, "true");
        let n_false = arena.intern_name_str(n_bool, "false");
        let n_brec = arena.intern_name_str(n_bool, "rec");
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_unit = arena.intern_name_str(NameId::ANONYMOUS, "MyUnit");
        let n_unit_mk = arena.intern_name_str(n_unit, "mk");
        let n_x = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let n_y = arena.intern_name_str(NameId::ANONYMOUS, "y");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "b");

        let bool_c = arena.intern_const(n_bool, &[]);
        let true_c = arena.intern_const(n_true, &[]);
        let nat_c = arena.intern_const(n_nat, &[]);
        let unit_c = arena.intern_const(n_unit, &[]);
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);
        let b3 = arena.intern_bvar(3);

        // Build `Bool.rec`
        let motive_ty = arena.intern_forall(nx, bool_c, sort_u, BinderInfo::Default);
        let t_ty = arena.intern_app(b0, true_c);
        let false_c = arena.intern_const(n_false, &[]);
        let f_ty = arena.intern_app(b1, false_c);
        let m_b0 = arena.intern_app(b3, b0);
        let rec_t4 = arena.intern_forall(nx, bool_c, m_b0, BinderInfo::Default);
        let rec_t3 = arena.intern_forall(nx, f_ty, rec_t4, BinderInfo::Default);
        let rec_t2 = arena.intern_forall(nx, t_ty, rec_t3, BinderInfo::Default);
        let brec_ty = arena.intern_forall(nx, motive_ty, rec_t2, BinderInfo::Default);

        // rhs_true: fun motive t f => t
        let rt_l3 = arena.intern_lam(nx, f_ty, b1, BinderInfo::Default);
        let rt_l2 = arena.intern_lam(nx, t_ty, rt_l3, BinderInfo::Default);
        let rhs_true = arena.intern_lam(nx, motive_ty, rt_l2, BinderInfo::Default);
        // rhs_false: fun motive t f => f
        let rf_l3 = arena.intern_lam(nx, f_ty, b0, BinderInfo::Default);
        let rf_l2 = arena.intern_lam(nx, t_ty, rf_l3, BinderInfo::Default);
        let rhs_false = arena.intern_lam(nx, motive_ty, rf_l2, BinderInfo::Default);

        // `x : Bool.rec.{2} (fun _ => Type 0) MyUnit Nat Bool.true`
        let brec_2 = arena.intern_const(n_brec, &[l2]);
        let rec_motive = arena.intern_lam(nx, bool_c, sort1, BinderInfo::Default);
        let r_a1 = arena.intern_app(brec_2, rec_motive);
        let r_a2 = arena.intern_app(r_a1, unit_c);
        let r_a3 = arena.intern_app(r_a2, nat_c);
        let x_ty = arena.intern_app(r_a3, true_c);

        let decls = vec![
            Decl::Inductive(InductiveInfo {
                name: n_bool,
                level_params: Box::new([]),
                ty: sort1,
                num_params: 0,
                num_indices: 0,
                all: Box::new([n_bool]),
                ctors: Box::new([n_true, n_false]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_true,
                level_params: Box::new([]),
                ty: bool_c,
                indep_ind: n_bool,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_false,
                level_params: Box::new([]),
                ty: bool_c,
                indep_ind: n_bool,
                cidx: 1,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Recursor(RecursorInfo {
                name: n_brec,
                level_params: Box::new([nu]),
                ty: brec_ty,
                all: Box::new([n_bool]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 2,
                rules: Box::new([
                    RecursorRule { ctor: n_true, nfields: 0, rhs: rhs_true },
                    RecursorRule { ctor: n_false, nfields: 0, rhs: rhs_false },
                ]),
                k: false,
                is_unsafe: false,
            }),
            Decl::Axiom { name: n_nat, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Inductive(InductiveInfo {
                name: n_unit,
                level_params: Box::new([]),
                ty: sort1,
                num_params: 0,
                num_indices: 0,
                all: Box::new([n_unit]),
                ctors: Box::new([n_unit_mk]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_unit_mk,
                level_params: Box::new([]),
                ty: unit_c,
                indep_ind: n_unit,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Axiom { name: n_x, level_params: Box::new([]), ty: x_ty, is_unsafe: false },
            Decl::Axiom { name: n_y, level_params: Box::new([]), ty: unit_c, is_unsafe: false },
        ];
        let arena = finalize_arena(arena, decls);
        let (mut env, mut tc) = setup_env(&arena);

        env.ind_metas.insert(
            n_unit,
            InductiveMetadata {
                name: n_unit,
                level_params: Box::new([]),
                all: Box::new([n_unit]),
                ctors: Box::new([n_unit_mk]),
                num_params: 0,
                num_indices: 0,
                num_nested: 0,
                result_level: l1,
                is_rec: false,
                is_reflexive: false,
                is_prop: false,
                can_elim_to_type: true,
                is_k: false,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: true,
                    ctor_name: Some(n_unit_mk),
                    num_params: 0,
                    num_fields: 0,
                    is_unit_like: true,
                },
            },
        );

        let x = tc.pool.mk_const(n_x, &[]);
        let y = tc.pool.mk_const(n_y, &[]);
        let unit_mk = tc.pool.mk_const(n_unit_mk, &[]);

        // Run `x` on the LEFT first so any premature bailout would poison `defeq_cache`!
        assert!(is_def_eq(&env, &mut tc, x, unit_mk).unwrap());
        assert!(is_def_eq(&env, &mut tc, unit_mk, x).unwrap());
        assert!(is_def_eq(&env, &mut tc, x, y).unwrap());
        assert!(is_def_eq(&env, &mut tc, y, x).unwrap());
    }

    #[test]
    fn defeq_p4b_proj_shortcut_positive_and_fallback_to_reduction() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);

        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_pair = arena.intern_name_str(NameId::ANONYMOUS, "Pair");
        let n_pair_mk = arena.intern_name_str(n_pair, "mk");
        let n_pair_fn = arena.intern_name_str(NameId::ANONYMOUS, "PairFn");
        let n_pair_fn_mk = arena.intern_name_str(n_pair_fn, "mk");
        let n_id_nat = arena.intern_name_str(NameId::ANONYMOUS, "idNat");
        let n_id_pair = arena.intern_name_str(NameId::ANONYMOUS, "idPair");
        let n_id_pair_fn = arena.intern_name_str(NameId::ANONYMOUS, "idPairFn");
        let n_pair_a = arena.intern_name_str(NameId::ANONYMOUS, "pairA");
        let n_pair_b = arena.intern_name_str(NameId::ANONYMOUS, "pairB");
        let n_pair_fn_a = arena.intern_name_str(NameId::ANONYMOUS, "pairFnA");
        let n_pair_fn_b = arena.intern_name_str(NameId::ANONYMOUS, "pairFnB");
        let n_ax_pair = arena.intern_name_str(NameId::ANONYMOUS, "axPair");
        let n_ax_pair_fn = arena.intern_name_str(NameId::ANONYMOUS, "axPairFn");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");

        let nat_c = arena.intern_const(n_nat, &[]);
        let pair_c = arena.intern_const(n_pair, &[]);
        let pair_mk_c = arena.intern_const(n_pair_mk, &[]);
        let pair_fn_c = arena.intern_const(n_pair_fn, &[]);
        let pair_fn_mk_c = arena.intern_const(n_pair_fn_mk, &[]);
        let b0 = arena.intern_bvar(0);

        let nat_to_nat = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);
        let pair_mk_inner = arena.intern_forall(nx, nat_c, pair_c, BinderInfo::Default);
        let pair_mk_ty = arena.intern_forall(nx, nat_c, pair_mk_inner, BinderInfo::Default);
        let pair_fn_mk_inner = arena.intern_forall(nx, nat_c, pair_fn_c, BinderInfo::Default);
        let pair_fn_mk_ty =
            arena.intern_forall(nx, nat_to_nat, pair_fn_mk_inner, BinderInfo::Default);

        let pair_to_pair = arena.intern_forall(nx, pair_c, pair_c, BinderInfo::Default);
        let pair_fn_to_pair_fn =
            arena.intern_forall(nx, pair_fn_c, pair_fn_c, BinderInfo::Default);
        let id_nat_val = arena.intern_lam(nx, nat_c, b0, BinderInfo::Default);
        let id_pair_val = arena.intern_lam(nx, pair_c, b0, BinderInfo::Default);
        let id_pair_fn_val = arena.intern_lam(nx, pair_fn_c, b0, BinderInfo::Default);

        let lit7 = arena.intern_nat_u64(7);
        let lit1 = arena.intern_nat_u64(1);
        let lit2 = arena.intern_nat_u64(2);
        let id_nat_c_arena = arena.intern_const(n_id_nat, &[]);
        let id_nat_1 = arena.intern_app(id_nat_c_arena, lit1);
        let id_nat_2 = arena.intern_app(id_nat_c_arena, lit2);

        let pair_7 = arena.intern_app(pair_mk_c, lit7);
        let pair_7_1 = arena.intern_app(pair_7, id_nat_1);
        let pair_7_2 = arena.intern_app(pair_7, id_nat_2);
        let nat_id_lam = arena.intern_lam(nx, nat_c, b0, BinderInfo::Default);
        let pair_fn_lam = arena.intern_app(pair_fn_mk_c, nat_id_lam);
        let pair_fn_1 = arena.intern_app(pair_fn_lam, lit1);
        let pair_fn_2 = arena.intern_app(pair_fn_lam, lit2);

        let decls = vec![
            Decl::Axiom { name: n_nat, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Inductive(InductiveInfo {
                name: n_pair,
                level_params: Box::new([]),
                ty: sort1,
                num_params: 0,
                num_indices: 0,
                all: Box::new([n_pair]),
                ctors: Box::new([n_pair_mk]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_pair_mk,
                level_params: Box::new([]),
                ty: pair_mk_ty,
                indep_ind: n_pair,
                cidx: 0,
                num_params: 0,
                num_fields: 2,
                is_unsafe: false,
            }),
            Decl::Inductive(InductiveInfo {
                name: n_pair_fn,
                level_params: Box::new([]),
                ty: sort1,
                num_params: 0,
                num_indices: 0,
                all: Box::new([n_pair_fn]),
                ctors: Box::new([n_pair_fn_mk]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_pair_fn_mk,
                level_params: Box::new([]),
                ty: pair_fn_mk_ty,
                indep_ind: n_pair_fn,
                cidx: 0,
                num_params: 0,
                num_fields: 2,
                is_unsafe: false,
            }),
            Decl::Definition {
                name: n_id_nat,
                level_params: Box::new([]),
                ty: nat_to_nat,
                val: id_nat_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_id_nat]),
            },
            Decl::Definition {
                name: n_id_pair,
                level_params: Box::new([]),
                ty: pair_to_pair,
                val: id_pair_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_id_pair]),
            },
            Decl::Definition {
                name: n_id_pair_fn,
                level_params: Box::new([]),
                ty: pair_fn_to_pair_fn,
                val: id_pair_fn_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_id_pair_fn]),
            },
            Decl::Definition {
                name: n_pair_a,
                level_params: Box::new([]),
                ty: pair_c,
                val: pair_7_1,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_pair_a]),
            },
            Decl::Definition {
                name: n_pair_b,
                level_params: Box::new([]),
                ty: pair_c,
                val: pair_7_2,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_pair_b]),
            },
            Decl::Definition {
                name: n_pair_fn_a,
                level_params: Box::new([]),
                ty: pair_fn_c,
                val: pair_fn_1,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_pair_fn_a]),
            },
            Decl::Definition {
                name: n_pair_fn_b,
                level_params: Box::new([]),
                ty: pair_fn_c,
                val: pair_fn_2,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_pair_fn_b]),
            },
            Decl::Axiom { name: n_ax_pair, level_params: Box::new([]), ty: pair_c, is_unsafe: false },
            Decl::Axiom { name: n_ax_pair_fn, level_params: Box::new([]), ty: pair_fn_c, is_unsafe: false },
        ];
        let arena = finalize_arena(arena, decls);
        let (mut env, mut tc) = setup_env(&arena);

        env.ind_metas.insert(
            n_pair,
            InductiveMetadata {
                name: n_pair,
                level_params: Box::new([]),
                all: Box::new([n_pair]),
                ctors: Box::new([n_pair_mk]),
                num_params: 0,
                num_indices: 0,
                num_nested: 0,
                result_level: l1,
                is_rec: false,
                is_reflexive: false,
                is_prop: false,
                can_elim_to_type: true,
                is_k: false,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: true,
                    ctor_name: Some(n_pair_mk),
                    num_params: 0,
                    num_fields: 2,
                    is_unit_like: false,
                },
            },
        );
        env.ind_metas.insert(
            n_pair_fn,
            InductiveMetadata {
                name: n_pair_fn,
                level_params: Box::new([]),
                all: Box::new([n_pair_fn]),
                ctors: Box::new([n_pair_fn_mk]),
                num_params: 0,
                num_indices: 0,
                num_nested: 0,
                result_level: l1,
                is_rec: false,
                is_reflexive: false,
                is_prop: false,
                can_elim_to_type: true,
                is_k: false,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: true,
                    ctor_name: Some(n_pair_fn_mk),
                    num_params: 0,
                    num_fields: 2,
                    is_unit_like: false,
                },
            },
        );

        let id_nat_c = tc.pool.mk_const(n_id_nat, &[]);
        let id_pair_c = tc.pool.mk_const(n_id_pair, &[]);
        let id_pair_fn_c = tc.pool.mk_const(n_id_pair_fn, &[]);
        let pair_a_c = tc.pool.mk_const(n_pair_a, &[]);
        let pair_b_c = tc.pool.mk_const(n_pair_b, &[]);
        let pair_fn_a_c = tc.pool.mk_const(n_pair_fn_a, &[]);
        let pair_fn_b_c = tc.pool.mk_const(n_pair_fn_b, &[]);
        let ax_pair_c = tc.pool.mk_const(n_ax_pair, &[]);
        let ax_pair_fn_c = tc.pool.mk_const(n_ax_pair_fn, &[]);

        // 1. Positive `ProjShortcutArgs` on `(idPair axPair).0 =?= axPair.0`:
        //    proves equality in value space without calling `whnf` on either `Proj`
        //    and without reading back the intermediate sub-pair `(s1, axPair)`.
        let s1 = tc.pool.mk_app(id_pair_c, ax_pair_c);
        let p1 = tc.pool.mk_proj(n_pair, 0, s1);
        let p2 = tc.pool.mk_proj(n_pair, 0, ax_pair_c);
        assert!(is_def_eq(&env, &mut tc, p1, p2).unwrap());
        let p_key = if p1.0 <= p2.0 {
            (p1.0, p2.0)
        } else {
            (p2.0, p1.0)
        };
        let s_key = if s1.0 <= ax_pair_c.0 {
            (s1.0, ax_pair_c.0)
        } else {
            (ax_pair_c.0, s1.0)
        };
        assert_eq!(tc.scratch.defeq_cache.get(&p_key), Some(&true));
        assert!(tc.scratch.defeq_cache.get(&s_key).is_none());
        assert!(tc.scratch.whnf_cache.get(&p1.0).is_none());
        assert!(tc.scratch.whnf_cache.get(&p2.0).is_none());
        assert!(tc.scratch.whnf_cache.get(&s1.0).is_none());

        // 2. Positive `ProjShortcutArgs` with outer `args`:
        //    `((idPairFn axPairFn).0 (idNat 42)) =?= (axPairFn.0 42)`.
        let lit42 = tc.pool.mk_nat_u64(42);
        let id_42 = tc.pool.mk_app(id_nat_c, lit42);
        let id_pair_fn_a = tc.pool.mk_app(id_pair_fn_c, ax_pair_fn_c);
        let pf_head1 = tc.pool.mk_proj(n_pair_fn, 0, id_pair_fn_a);
        let pf_head2 = tc.pool.mk_proj(n_pair_fn, 0, ax_pair_fn_c);
        let pf_app1 = tc.pool.mk_app(pf_head1, id_42);
        let pf_app2 = tc.pool.mk_app(pf_head2, lit42);
        assert!(is_def_eq(&env, &mut tc, pf_app1, pf_app2).unwrap());
        assert!(tc.scratch.whnf_cache.get(&pf_head1.0).is_none());
        assert!(tc.scratch.whnf_cache.get(&pf_head2.0).is_none());

        // 3. Multi-field ctor-head skip (`proj-lazy-struct`): `pairA.0 =?= pairB.0` where
        //    `pairA = Pair.mk 7 (idNat 1)` and `pairB = Pair.mk 7 (idNat 2)` skips `ProjShortcutArgs`,
        //    reduces both `Proj`s to `7` (`true`), and NEVER compares `(idNat 1, idNat 2)`.
        let fb1 = tc.pool.mk_proj(n_pair, 0, pair_a_c);
        let fb2 = tc.pool.mk_proj(n_pair, 0, pair_b_c);
        assert!(is_def_eq(&env, &mut tc, fb1, fb2).unwrap());
        let discarded_key = if id_nat_1.0 <= id_nat_2.0 {
            (id_nat_1.0, id_nat_2.0)
        } else {
            (id_nat_2.0, id_nat_1.0)
        };
        assert!(tc.scratch.defeq_cache.get(&discarded_key).is_none());

        // 4. Multi-field ctor-head skip with outer `args`: `(pairFnA.0 42) =?= (pairFnB.0 42)`.
        let fa1_proj = tc.pool.mk_proj(n_pair_fn, 0, pair_fn_a_c);
        let fa2_proj = tc.pool.mk_proj(n_pair_fn, 0, pair_fn_b_c);
        let fa1 = tc.pool.mk_app(fa1_proj, lit42);
        let fa2 = tc.pool.mk_app(fa2_proj, lit42);
        assert!(is_def_eq(&env, &mut tc, fa1, fa2).unwrap());

        // 5. True `ProjShortcutArgs` false-fallback-to-reduction:
        //    `(idPair pairA).0 =?= (idPair pairB).0`: neither head reduces directly to `Pair.mk`,
        //    so `ProjShortcutArgs` runs, gets `false` on `idPair pairA =?= idPair pairB`,
        //    falls back to `ContinueLazyDelta`, reduces both `Proj`s to `7`, and returns `true`.
        let w1 = tc.pool.mk_app(id_pair_c, pair_a_c);
        let w2 = tc.pool.mk_app(id_pair_c, pair_b_c);
        let wb1 = tc.pool.mk_proj(n_pair, 0, w1);
        let wb2 = tc.pool.mk_proj(n_pair, 0, w2);
        assert!(is_def_eq(&env, &mut tc, wb1, wb2).unwrap());

        // 6. Truly unequal projection fields: `pairA.1 =?= pairB.1` (`1 ≢ 2`) returns `false`.
        let neq1 = tc.pool.mk_proj(n_pair, 1, pair_a_c);
        let neq2 = tc.pool.mk_proj(n_pair, 1, pair_b_c);
        assert!(!is_def_eq(&env, &mut tc, neq1, neq2).unwrap());
    }

    #[test]
    fn defeq_p3b_is_ground_value_non_eta_ctor_app_and_nat_shortcut() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);

        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_zero = arena.intern_name_str(n_nat, "zero");
        let n_succ = arena.intern_name_str(n_nat, "succ");
        let n_add = arena.intern_name_str(n_nat, "add");
        let n_add_impl = arena.intern_name_str(NameId::ANONYMOUS, "addImpl");
        let n_id_nat = arena.intern_name_str(NameId::ANONYMOUS, "idNat");
        let n_x = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let n_pair = arena.intern_name_str(NameId::ANONYMOUS, "MyPair");
        let n_pair_mk = arena.intern_name_str(n_pair, "mk");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "a");

        let nat_c = arena.intern_const(n_nat, &[]);
        let add_impl_c = arena.intern_const(n_add_impl, &[]);
        let pair_c = arena.intern_const(n_pair, &[]);
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);

        let nat_to_nat = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);
        let nat2_to_nat = arena.intern_forall(nx, nat_c, nat_to_nat, BinderInfo::Default);
        let pair_mk_inner = arena.intern_forall(nx, nat_c, pair_c, BinderInfo::Default);
        let pair_mk_ty = arena.intern_forall(nx, nat_c, pair_mk_inner, BinderInfo::Default);
        let add_body_0 = arena.intern_app(add_impl_c, b1);
        let add_body = arena.intern_app(add_body_0, b0);
        let add_val_inner = arena.intern_lam(nx, nat_c, add_body, BinderInfo::Default);
        let add_val = arena.intern_lam(nx, nat_c, add_val_inner, BinderInfo::Default);
        let id_val = arena.intern_lam(nx, nat_c, b0, BinderInfo::Default);

        let decls = vec![
            Decl::Inductive(InductiveInfo {
                name: n_nat,
                level_params: Box::new([]),
                ty: sort1,
                num_params: 0,
                num_indices: 0,
                all: Box::new([n_nat]),
                ctors: Box::new([n_zero, n_succ]),
                num_nested: 0,
                is_rec: true,
                is_unsafe: false,
                is_reflexive: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_zero,
                level_params: Box::new([]),
                ty: nat_c,
                indep_ind: n_nat,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_succ,
                level_params: Box::new([]),
                ty: nat_to_nat,
                indep_ind: n_nat,
                cidx: 1,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }),
            Decl::Axiom { name: n_add_impl, level_params: Box::new([]), ty: nat2_to_nat, is_unsafe: false },
            Decl::Definition {
                name: n_add,
                level_params: Box::new([]),
                ty: nat2_to_nat,
                val: add_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_add]),
            },
            Decl::Definition {
                name: n_id_nat,
                level_params: Box::new([]),
                ty: nat_to_nat,
                val: id_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_id_nat]),
            },
            Decl::Axiom { name: n_x, level_params: Box::new([]), ty: nat_c, is_unsafe: false },
            Decl::Inductive(InductiveInfo {
                name: n_pair,
                level_params: Box::new([]),
                ty: sort1,
                num_params: 0,
                num_indices: 0,
                all: Box::new([n_pair]),
                ctors: Box::new([n_pair_mk]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_pair_mk,
                level_params: Box::new([]),
                ty: pair_mk_ty,
                indep_ind: n_pair,
                cidx: 0,
                num_params: 0,
                num_fields: 2,
                is_unsafe: false,
            }),
        ];
        let arena = finalize_arena(arena, decls);
        let (mut env, mut tc) = setup_env(&arena);

        env.ind_metas.insert(
            n_nat,
            InductiveMetadata {
                name: n_nat,
                level_params: Box::new([]),
                all: Box::new([n_nat]),
                ctors: Box::new([n_zero, n_succ]),
                num_params: 0,
                num_indices: 0,
                num_nested: 0,
                result_level: l1,
                is_rec: true,
                is_reflexive: false,
                is_prop: false,
                can_elim_to_type: true,
                is_k: false,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: false,
                    ctor_name: None,
                    num_params: 0,
                    num_fields: 0,
                    is_unit_like: false,
                },
            },
        );
        env.ind_metas.insert(
            n_pair,
            InductiveMetadata {
                name: n_pair,
                level_params: Box::new([]),
                all: Box::new([n_pair]),
                ctors: Box::new([n_pair_mk]),
                num_params: 0,
                num_indices: 0,
                num_nested: 0,
                result_level: l1,
                is_rec: false,
                is_reflexive: false,
                is_prop: false,
                can_elim_to_type: true,
                is_k: false,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: true,
                    ctor_name: Some(n_pair_mk),
                    num_params: 0,
                    num_fields: 2,
                    is_unit_like: false,
                },
            },
        );

        let succ_c = tc.pool.mk_const(n_succ, &[]);
        let zero_c = tc.pool.mk_const(n_zero, &[]);
        let x_c = tc.pool.mk_const(n_x, &[]);
        let succ_x = tc.pool.mk_app(succ_c, x_c);
        assert!(is_ground_value(
            &env,
            &tc.pool,
            &tc.local_ctx,
            tc.decl_cutoff,
            zero_c
        ));
        assert!(is_ground_value(
            &env,
            &tc.pool,
            &tc.local_ctx,
            tc.decl_cutoff,
            succ_x
        ));

        // Structure-eta constructor application (`eligible == true`) is NOT a ground value.
        let pair_mk_c = tc.pool.mk_const(n_pair_mk, &[]);
        let pair_app_0 = tc.pool.mk_app(pair_mk_c, zero_c);
        let pair_app = tc.pool.mk_app(pair_app_0, x_c);
        assert!(!is_ground_value(
            &env,
            &tc.pool,
            &tc.local_ctx,
            tc.decl_cutoff,
            pair_app
        ));

        // `allow_shortcut` covers all 14 `nat_bin_op`s (e.g. `Nat.add` with non-cheap `idNat 1`).
        let add_c = tc.pool.mk_const(n_add, &[]);
        let id_nat_c = tc.pool.mk_const(n_id_nat, &[]);
        let lit1 = tc.pool.mk_nat_u64(1);
        let id_1 = tc.pool.mk_app(id_nat_c, lit1);

        // Non-eta constructor application with unfoldable `Definition` argument (`Nat.succ (idNat 1)`)
        // MUST NOT be treated as a ground value.
        let succ_def = tc.pool.mk_app(succ_c, id_1);
        assert!(!is_ground_value(
            &env,
            &tc.pool,
            &tc.local_ctx,
            tc.decl_cutoff,
            succ_def
        ));
        let lhs_0 = tc.pool.mk_app(add_c, id_1);
        let lhs = tc.pool.mk_app(lhs_0, x_c);
        let rhs_0 = tc.pool.mk_app(add_c, lit1);
        let rhs = tc.pool.mk_app(rhs_0, x_c);
        assert!(is_def_eq(&env, &mut tc, lhs, rhs).unwrap());
    }

    #[test]
    fn defeq_p5b_delta_priority_non_rec_elim_wrapper() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort_u = arena.intern_sort(lu);

        let n_bool = arena.intern_name_str(NameId::ANONYMOUS, "Bool");
        let n_true = arena.intern_name_str(n_bool, "true");
        let n_false = arena.intern_name_str(n_bool, "false");
        let n_brec = arena.intern_name_str(n_bool, "rec");
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_zero = arena.intern_name_str(n_nat, "zero");
        let n_succ = arena.intern_name_str(n_nat, "succ");
        let n_nrec = arena.intern_name_str(n_nat, "rec");
        let n_bool_cases_abbrev = arena.intern_name_str(NameId::ANONYMOUS, "boolCasesAbbrev");
        let n_ite_direct = arena.intern_name_str(NameId::ANONYMOUS, "myIteDirect");
        let n_ite_hop = arena.intern_name_str(NameId::ANONYMOUS, "myIteHop");
        let n_nat_wrap = arena.intern_name_str(NameId::ANONYMOUS, "myNatWrap");
        let n_plain_reg = arena.intern_name_str(NameId::ANONYMOUS, "plainReg");
        let n_plain_abbrev = arena.intern_name_str(NameId::ANONYMOUS, "plainAbbrev");
        let n_lazy_and = arena.intern_name_str(NameId::ANONYMOUS, "lazyAnd");
        let n_strict_both = arena.intern_name_str(NameId::ANONYMOUS, "strictBoth");
        let n_nested_strict = arena.intern_name_str(NameId::ANONYMOUS, "nestedStrict");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");

        let bool_c = arena.intern_const(n_bool, &[]);
        let true_c = arena.intern_const(n_true, &[]);
        let nat_c = arena.intern_const(n_nat, &[]);
        let brec_1 = arena.intern_const(n_brec, &[l1]);
        let nrec_1 = arena.intern_const(n_nrec, &[l1]);
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);
        let b2 = arena.intern_bvar(2);
        let b3 = arena.intern_bvar(3);

        let bool_motive_ty = arena.intern_forall(nx, bool_c, sort1, BinderInfo::Default);
        let nat_motive_ty = arena.intern_forall(nx, nat_c, sort1, BinderInfo::Default);

        let mk_4lam = |arena: &mut GlobalArena, motive_ty: ExprId, scrut_ty: ExprId, head: ExprId| {
            let a1 = arena.intern_app(head, b3);
            let a2 = arena.intern_app(a1, b2);
            let a3 = arena.intern_app(a2, b1);
            let app = arena.intern_app(a3, b0);
            let l4 = arena.intern_lam(nx, scrut_ty, app, BinderInfo::Default);
            let l3 = arena.intern_lam(nx, nat_c, l4, BinderInfo::Default);
            let l2 = arena.intern_lam(nx, nat_c, l3, BinderInfo::Default);
            arena.intern_lam(nx, motive_ty, l2, BinderInfo::Default)
        };

        let wrap_t3 = arena.intern_forall(nx, bool_c, nat_c, BinderInfo::Default);
        let wrap_t2 = arena.intern_forall(nx, nat_c, wrap_t3, BinderInfo::Default);
        let wrap_t1 = arena.intern_forall(nx, nat_c, wrap_t2, BinderInfo::Default);
        let wrap_ty = arena.intern_forall(nx, bool_motive_ty, wrap_t1, BinderInfo::Default);

        let nat_wrap_t3 = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);
        let nat_wrap_t2 = arena.intern_forall(nx, nat_c, nat_wrap_t3, BinderInfo::Default);
        let nat_wrap_t1 = arena.intern_forall(nx, nat_c, nat_wrap_t2, BinderInfo::Default);
        let nat_wrap_ty = arena.intern_forall(nx, nat_motive_ty, nat_wrap_t1, BinderInfo::Default);

        let abbrev_cases_val = mk_4lam(&mut arena, bool_motive_ty, bool_c, brec_1);
        let abbrev_cases_c = arena.intern_const(n_bool_cases_abbrev, &[]);
        let ite_direct_val = mk_4lam(&mut arena, bool_motive_ty, bool_c, brec_1);
        let ite_hop_val = mk_4lam(&mut arena, bool_motive_ty, bool_c, abbrev_cases_c);
        let nat_wrap_val = mk_4lam(&mut arena, nat_motive_ty, nat_c, nrec_1);

        let false_c = arena.intern_const(n_false, &[]);
        let motive = arena.intern_lam(nx, bool_c, bool_c, BinderInfo::Default);
        let mut make_binary = |head, left_branch, right_branch, major| {
            let e = arena.intern_app(head, motive);
            let e = arena.intern_app(e, left_branch);
            let e = arena.intern_app(e, right_branch);
            arena.intern_app(e, major)
        };
        let lazy_body = make_binary(brec_1, false_c, b0, b1);
        let strict_body = make_binary(brec_1, b0, b0, b1);
        let nested_branch = make_binary(brec_1, false_c, true_c, b0);
        let nested_body = make_binary(abbrev_cases_c, nested_branch, nested_branch, b1);
        let binary_ty_1 = arena.intern_forall(nx, bool_c, bool_c, BinderInfo::Default);
        let binary_ty = arena.intern_forall(nx, bool_c, binary_ty_1, BinderInfo::Default);
        let mut binary_defs = Vec::new();
        for (name, body) in [
            (n_lazy_and, lazy_body),
            (n_strict_both, strict_body),
            (n_nested_strict, nested_body),
        ] {
            let inner = arena.intern_lam(nx, bool_c, body, BinderInfo::Default);
            let val = arena.intern_lam(nx, bool_c, inner, BinderInfo::Default);
            binary_defs.push(Decl::Definition {
                name,
                level_params: Box::new([]),
                ty: binary_ty,
                val,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: Box::new([name]),
            });
        }

        let mut decls = vec![
            Decl::Inductive(InductiveInfo {
                name: n_bool,
                level_params: Box::new([]),
                ty: sort1,
                num_params: 0,
                num_indices: 0,
                all: Box::new([n_bool]),
                ctors: Box::new([n_false, n_true]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_true,
                level_params: Box::new([]),
                ty: bool_c,
                indep_ind: n_bool,
                cidx: 1,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_false,
                level_params: Box::new([]),
                ty: bool_c,
                indep_ind: n_bool,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Recursor(RecursorInfo {
                name: n_brec,
                level_params: Box::new([nu]),
                ty: sort_u,
                all: Box::new([n_bool]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 2,
                rules: Box::new([]),
                k: false,
                is_unsafe: false,
            }),
            Decl::Inductive(InductiveInfo {
                name: n_nat,
                level_params: Box::new([]),
                ty: sort1,
                num_params: 0,
                num_indices: 0,
                all: Box::new([n_nat]),
                ctors: Box::new([n_zero, n_succ]),
                num_nested: 0,
                is_rec: true,
                is_unsafe: false,
                is_reflexive: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_zero,
                level_params: Box::new([]),
                ty: nat_c,
                indep_ind: n_nat,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_succ,
                level_params: Box::new([]),
                ty: nat_c,
                indep_ind: n_nat,
                cidx: 1,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }),
            Decl::Recursor(RecursorInfo {
                name: n_nrec,
                level_params: Box::new([nu]),
                ty: sort_u,
                all: Box::new([n_nat]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 2,
                rules: Box::new([]),
                k: false,
                is_unsafe: false,
            }),
            Decl::Definition {
                name: n_bool_cases_abbrev,
                level_params: Box::new([]),
                ty: wrap_ty,
                val: abbrev_cases_val,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: Box::new([n_bool_cases_abbrev]),
            },
            Decl::Definition {
                name: n_ite_direct,
                level_params: Box::new([]),
                ty: wrap_ty,
                val: ite_direct_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_ite_direct]),
            },
            Decl::Definition {
                name: n_ite_hop,
                level_params: Box::new([]),
                ty: wrap_ty,
                val: ite_hop_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_ite_hop]),
            },
            Decl::Definition {
                name: n_nat_wrap,
                level_params: Box::new([]),
                ty: nat_wrap_ty,
                val: nat_wrap_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_nat_wrap]),
            },
            Decl::Definition {
                name: n_plain_reg,
                level_params: Box::new([]),
                ty: bool_c,
                val: true_c,
                hints: ReducibilityHints::Regular(100),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_plain_reg]),
            },
            Decl::Definition {
                name: n_plain_abbrev,
                level_params: Box::new([]),
                ty: bool_c,
                val: true_c,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: Box::new([n_plain_abbrev]),
            },
        ];
        decls.extend(binary_defs);
        let arena = finalize_arena(arena, decls);
        let (mut env, mut tc) = setup_env(&arena);

        env.ind_metas.insert(
            n_bool,
            InductiveMetadata {
                name: n_bool,
                level_params: Box::new([]),
                all: Box::new([n_bool]),
                ctors: Box::new([n_false, n_true]),
                num_params: 0,
                num_indices: 0,
                num_nested: 0,
                result_level: l1,
                is_rec: false,
                is_reflexive: false,
                is_prop: false,
                can_elim_to_type: true,
                is_k: false,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: false,
                    ctor_name: None,
                    num_params: 0,
                    num_fields: 0,
                    is_unit_like: false,
                },
            },
        );
        env.ind_metas.insert(
            n_nat,
            InductiveMetadata {
                name: n_nat,
                level_params: Box::new([]),
                all: Box::new([n_nat]),
                ctors: Box::new([n_zero, n_succ]),
                num_params: 0,
                num_indices: 0,
                num_nested: 0,
                result_level: l1,
                is_rec: true,
                is_reflexive: false,
                is_prop: false,
                can_elim_to_type: true,
                is_k: false,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: false,
                    ctor_name: None,
                    num_params: 0,
                    num_fields: 0,
                    is_unit_like: false,
                },
            },
        );

        let arg = tc.pool.mk_nat_u64(0);
        let mk_4app = |pool: &mut ExprPool<'_>, name: NameId| {
            let c = pool.mk_const(name, &[]);
            let a1 = pool.mk_app(c, arg);
            let a2 = pool.mk_app(a1, arg);
            let a3 = pool.mk_app(a2, arg);
            pool.mk_app(a3, arg)
        };

        let sat_direct = mk_4app(&mut tc.pool, n_ite_direct);
        let sat_hop = mk_4app(&mut tc.pool, n_ite_hop);
        let ite_direct_c = tc.pool.mk_const(n_ite_direct, &[]);
        let unsat_1 = tc.pool.mk_app(ite_direct_c, arg);
        let unsat_direct = tc.pool.mk_app(unsat_1, arg);
        let sat_nat = mk_4app(&mut tc.pool, n_nat_wrap);
        let plain_reg = tc.pool.mk_const(n_plain_reg, &[]);
        let plain_abbrev = tc.pool.mk_const(n_plain_abbrev, &[]);

        let p_abbrev = delta_priority(&env, &tc.pool, tc.decl_cutoff, plain_abbrev);
        let p_direct = delta_priority(&env, &tc.pool, tc.decl_cutoff, sat_direct);
        let p_hop = delta_priority(&env, &tc.pool, tc.decl_cutoff, sat_hop);
        let p_unsat = delta_priority(&env, &tc.pool, tc.decl_cutoff, unsat_direct);
        let p_nat = delta_priority(&env, &tc.pool, tc.decl_cutoff, sat_nat);
        let p_reg = delta_priority(&env, &tc.pool, tc.decl_cutoff, plain_reg);

        assert_eq!(p_abbrev, Some((3, u32::MAX, 1)));
        assert_eq!(p_direct, Some((3, u32::MAX - 1, 1)));
        assert_eq!(p_hop, Some((3, u32::MAX - 1, 1)));
        assert_eq!(p_unsat, Some((2, 0, 1)));
        assert_eq!(p_nat, Some((2, 0, 1)));
        assert_eq!(p_reg, Some((2, 100, 1)));
        let false_arg = tc.pool.mk_const(n_false, &[]);
        let true_arg = tc.pool.mk_const(n_true, &[]);
        let unknown_arg = tc.pool.mk_fvar(FVarId(777));
        for (name, args, expected) in [
            (n_lazy_and, [false_arg, unknown_arg], 1),
            (n_lazy_and, [true_arg, unknown_arg], 3),
            (n_lazy_and, [unknown_arg, unknown_arg], 3),
            (n_strict_both, [false_arg, unknown_arg], 3),
            (n_nested_strict, [false_arg, unknown_arg], 3),
        ] {
            let did = env.get_registered(tc.decl_cutoff, name).unwrap();
            assert_eq!(
                elim_wrapper_used_mask(&env, &tc.pool, tc.decl_cutoff, did, &args),
                expected
            );
        }
        let and_c = tc.pool.mk_const(n_lazy_and, &[]);
        let nested_0 = tc.pool.mk_app(and_c, false_arg);
        let nested_false = tc.pool.mk_app(nested_0, unknown_arg);
        let did = env.get_registered(tc.decl_cutoff, n_lazy_and).unwrap();
        assert_eq!(
            elim_wrapper_used_mask(
                &env,
                &tc.pool,
                tc.decl_cutoff,
                did,
                &[nested_false, unknown_arg]
            ),
            1
        );
        assert!(p_abbrev > p_direct);
        assert!(p_direct > p_reg);
        assert!(p_hop > p_reg);
    }

    #[test]
    fn defeq_proj_hadd_reduces_before_nat_add_delta() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let l2 = arena.intern_level(LevelNode::Succ(l1));
        let sort2 = arena.intern_sort(l2);

        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_zero = arena.intern_name_str(n_nat, "zero");
        let n_succ = arena.intern_name_str(n_nat, "succ");
        let n_add = arena.intern_name_str(n_nat, "add");
        let n_add_trap = arena.intern_name_str(NameId::ANONYMOUS, "addTrap");
        let n_add_impl = arena.intern_name_str(NameId::ANONYMOUS, "addImpl");
        let n_id_nat = arena.intern_name_str(NameId::ANONYMOUS, "idNat");
        let n_x = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let n_cls_add = arena.intern_name_str(NameId::ANONYMOUS, "Add");
        let n_cls_add_mk = arena.intern_name_str(n_cls_add, "mk");
        let n_hadd = arena.intern_name_str(NameId::ANONYMOUS, "HAdd");
        let n_hadd_mk = arena.intern_name_str(n_hadd, "mk");
        let n_inst_add_nat = arena.intern_name_str(NameId::ANONYMOUS, "instAddNat");
        let n_inst_hadd = arena.intern_name_str(NameId::ANONYMOUS, "instHAdd");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "a");

        let nat_c = arena.intern_const(n_nat, &[]);
        let zero_c = arena.intern_const(n_zero, &[]);
        let succ_c = arena.intern_const(n_succ, &[]);
        let add_c = arena.intern_const(n_add, &[]);
        let add_trap_c = arena.intern_const(n_add_trap, &[]);
        let add_impl_c = arena.intern_const(n_add_impl, &[]);
        let cls_add_c = arena.intern_const(n_cls_add, &[]);
        let cls_add_mk_c = arena.intern_const(n_cls_add_mk, &[]);
        let hadd_c = arena.intern_const(n_hadd, &[]);
        let hadd_mk_c = arena.intern_const(n_hadd_mk, &[]);
        let inst_add_nat_c = arena.intern_const(n_inst_add_nat, &[]);

        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);
        let b2 = arena.intern_bvar(2);
        let b3 = arena.intern_bvar(3);

        let nat_to_nat = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);
        let nat2_to_nat = arena.intern_forall(nx, nat_c, nat_to_nat, BinderInfo::Default);

        // `addImpl : Nat -> Nat -> Nat` (Axiom), `addTrap := fun a b => addImpl a b`,
        // `Nat.add := fun a b => addTrap a b` (`Regular(1)`).
        let impl_app0 = arena.intern_app(add_impl_c, b1);
        let impl_app = arena.intern_app(impl_app0, b0);
        let trap_val0 = arena.intern_lam(nx, nat_c, impl_app, BinderInfo::Default);
        let trap_val = arena.intern_lam(nx, nat_c, trap_val0, BinderInfo::Default);

        let trap_app0 = arena.intern_app(add_trap_c, b1);
        let trap_app = arena.intern_app(trap_app0, b0);
        let add_val0 = arena.intern_lam(nx, nat_c, trap_app, BinderInfo::Default);
        let add_val = arena.intern_lam(nx, nat_c, add_val0, BinderInfo::Default);

        let id_val = arena.intern_lam(nx, nat_c, b0, BinderInfo::Default);
        let x_val = arena.intern_app(succ_c, zero_c);

        // `Add : Type -> Type`, `Add.mk : (α : Type) -> (α -> α -> α) -> Add α`
        let add_cls_ty = arena.intern_forall(nx, sort1, sort1, BinderInfo::Default);
        let b0_to_b0 = arena.intern_forall(nx, b1, b2, BinderInfo::Default);
        let b0_2_to_b0 = arena.intern_forall(nx, b0, b0_to_b0, BinderInfo::Default);
        let add_b1 = arena.intern_app(cls_add_c, b1);
        let cls_add_mk_inner = arena.intern_forall(nx, b0_2_to_b0, add_b1, BinderInfo::Default);
        let cls_add_mk_ty = arena.intern_forall(nx, sort1, cls_add_mk_inner, BinderInfo::Default);

        // `HAdd : Type -> Type -> Type -> Type`
        let hadd_t2 = arena.intern_forall(nx, sort1, sort1, BinderInfo::Default);
        let hadd_t1 = arena.intern_forall(nx, sort1, hadd_t2, BinderInfo::Default);
        let hadd_ty = arena.intern_forall(nx, sort1, hadd_t1, BinderInfo::Default);

        // `HAdd.mk : (α β γ : Type) -> (α -> β -> γ) -> HAdd α β γ`
        let b3_b2_b1 = arena.intern_forall(nx, b2, b2, BinderInfo::Default);
        let hfn_ty = arena.intern_forall(nx, b2, b3_b2_b1, BinderInfo::Default);
        let hadd_a0 = arena.intern_app(hadd_c, b3);
        let hadd_a1 = arena.intern_app(hadd_a0, b2);
        let hadd_a2 = arena.intern_app(hadd_a1, b1);
        let hadd_mk_t3 = arena.intern_forall(nx, hfn_ty, hadd_a2, BinderInfo::Default);
        let hadd_mk_t2 = arena.intern_forall(nx, sort1, hadd_mk_t3, BinderInfo::Default);
        let hadd_mk_t1 = arena.intern_forall(nx, sort1, hadd_mk_t2, BinderInfo::Default);
        let hadd_mk_ty = arena.intern_forall(nx, sort1, hadd_mk_t1, BinderInfo::Default);

        // `instAddNat : Add Nat := Add.mk Nat Nat.add`
        let add_nat_ty = arena.intern_app(cls_add_c, nat_c);
        let inst_add_nat_0 = arena.intern_app(cls_add_mk_c, nat_c);
        let inst_add_nat_val = arena.intern_app(inst_add_nat_0, add_c);

        // `instHAdd : (α : Type) -> Add α -> HAdd α α α := fun α inst => HAdd.mk α α α (Proj(Add, 0, inst))`
        let add_b0 = arena.intern_app(cls_add_c, b0);
        let hadd_b1_0 = arena.intern_app(hadd_c, b1);
        let hadd_b1_1 = arena.intern_app(hadd_b1_0, b1);
        let hadd_b1_2 = arena.intern_app(hadd_b1_1, b1);
        let inst_hadd_inner = arena.intern_forall(nx, add_b0, hadd_b1_2, BinderInfo::Default);
        let inst_hadd_ty = arena.intern_forall(nx, sort1, inst_hadd_inner, BinderInfo::Default);

        let proj_inst = arena.intern_proj(n_cls_add, 0, b0);
        let hm0 = arena.intern_app(hadd_mk_c, b1);
        let hm1 = arena.intern_app(hm0, b1);
        let hm2 = arena.intern_app(hm1, b1);
        let hm3 = arena.intern_app(hm2, proj_inst);
        let inst_hadd_lam0 = arena.intern_lam(nx, add_b0, hm3, BinderInfo::Default);
        let inst_hadd_val = arena.intern_lam(nx, sort1, inst_hadd_lam0, BinderInfo::Default);

        let decls = vec![
            Decl::Inductive(InductiveInfo {
                name: n_nat,
                level_params: Box::new([]),
                ty: sort1,
                num_params: 0,
                num_indices: 0,
                all: Box::new([n_nat]),
                ctors: Box::new([n_zero, n_succ]),
                num_nested: 0,
                is_rec: true,
                is_unsafe: false,
                is_reflexive: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_zero,
                level_params: Box::new([]),
                ty: nat_c,
                indep_ind: n_nat,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_succ,
                level_params: Box::new([]),
                ty: nat_to_nat,
                indep_ind: n_nat,
                cidx: 1,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }),
            Decl::Axiom { name: n_add_impl, level_params: Box::new([]), ty: nat2_to_nat, is_unsafe: false },
            Decl::Definition {
                name: n_add_trap,
                level_params: Box::new([]),
                ty: nat2_to_nat,
                val: trap_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_add_trap]),
            },
            Decl::Definition {
                name: n_add,
                level_params: Box::new([]),
                ty: nat2_to_nat,
                val: add_val,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_add]),
            },
            Decl::Definition {
                name: n_id_nat,
                level_params: Box::new([]),
                ty: nat_to_nat,
                val: id_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_id_nat]),
            },
            Decl::Definition {
                name: n_x,
                level_params: Box::new([]),
                ty: nat_c,
                val: x_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_x]),
            },
            Decl::Inductive(InductiveInfo {
                name: n_cls_add,
                level_params: Box::new([]),
                ty: add_cls_ty,
                num_params: 1,
                num_indices: 0,
                all: Box::new([n_cls_add]),
                ctors: Box::new([n_cls_add_mk]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_cls_add_mk,
                level_params: Box::new([]),
                ty: cls_add_mk_ty,
                indep_ind: n_cls_add,
                cidx: 0,
                num_params: 1,
                num_fields: 1,
                is_unsafe: false,
            }),
            Decl::Inductive(InductiveInfo {
                name: n_hadd,
                level_params: Box::new([]),
                ty: hadd_ty,
                num_params: 3,
                num_indices: 0,
                all: Box::new([n_hadd]),
                ctors: Box::new([n_hadd_mk]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }),
            Decl::Constructor(ConstructorInfo {
                name: n_hadd_mk,
                level_params: Box::new([]),
                ty: hadd_mk_ty,
                indep_ind: n_hadd,
                cidx: 0,
                num_params: 3,
                num_fields: 1,
                is_unsafe: false,
            }),
            Decl::Definition {
                name: n_inst_add_nat,
                level_params: Box::new([]),
                ty: add_nat_ty,
                val: inst_add_nat_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_inst_add_nat]),
            },
            Decl::Definition {
                name: n_inst_hadd,
                level_params: Box::new([]),
                ty: inst_hadd_ty,
                val: inst_hadd_val,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_inst_hadd]),
            },
        ];
        let arena = finalize_arena(arena, decls);
        let (mut env, mut tc) = setup_env(&arena);

        env.ind_metas.insert(
            n_cls_add,
            InductiveMetadata {
                name: n_cls_add,
                level_params: Box::new([]),
                all: Box::new([n_cls_add]),
                ctors: Box::new([n_cls_add_mk]),
                num_params: 1,
                num_indices: 0,
                num_nested: 0,
                result_level: l1,
                is_rec: false,
                is_reflexive: false,
                is_prop: false,
                can_elim_to_type: true,
                is_k: false,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: true,
                    ctor_name: Some(n_cls_add_mk),
                    num_params: 1,
                    num_fields: 1,
                    is_unit_like: false,
                },
            },
        );
        env.ind_metas.insert(
            n_hadd,
            InductiveMetadata {
                name: n_hadd,
                level_params: Box::new([]),
                all: Box::new([n_hadd]),
                ctors: Box::new([n_hadd_mk]),
                num_params: 3,
                num_indices: 0,
                num_nested: 0,
                result_level: l1,
                is_rec: false,
                is_reflexive: false,
                is_prop: false,
                can_elim_to_type: true,
                is_k: false,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: true,
                    ctor_name: Some(n_hadd_mk),
                    num_params: 3,
                    num_fields: 1,
                    is_unit_like: false,
                },
            },
        );
        let _ = sort2;

        let inst_hadd_c = tc.pool.mk_const(n_inst_hadd, &[]);
        let inst_hadd_nat_0 = tc.pool.mk_app(inst_hadd_c, nat_c);
        let inst_hadd_nat = tc.pool.mk_app(inst_hadd_nat_0, inst_add_nat_c);
        let proj_hadd = tc.pool.mk_proj(n_hadd, 0, inst_hadd_nat);
        let x_c = tc.pool.mk_const(n_x, &[]);
        let lit0 = tc.pool.mk_nat_u64(0);
        let id_nat_c = tc.pool.mk_const(n_id_nat, &[]);
        let id_x = tc.pool.mk_app(id_nat_c, x_c);

        // 1. `Proj(HAdd, 0, instHAdd Nat instAddNat) x 0 =?= Nat.add x 0`
        //    reduces `Proj` first -> `Nat.add x 0 == Nat.add x 0` without unfolding `x` or `Nat.add`.
        let lhs0 = tc.pool.mk_app(proj_hadd, x_c);
        let lhs = tc.pool.mk_app(lhs0, lit0);
        let rhs0 = tc.pool.mk_app(add_c, x_c);
        let rhs = tc.pool.mk_app(rhs0, lit0);
        assert!(is_def_eq(&env, &mut tc, lhs, rhs).unwrap());
        assert!(is_def_eq(&env, &mut tc, rhs, lhs).unwrap());
        assert!(tc.scratch.whnf_cache.get(&x_c.0).is_none());

        // 2. With `(idNat x)` on the `Nat.add` side: `Proj` reduces first to `Nat.add`, then
        //    `Nat.add`'s `DefShortcutArgs` proves `x =?= idNat x` WITHOUT unfolding `Nat.add` to `addTrap`/`addImpl`!
        let rhs_id0 = tc.pool.mk_app(add_c, id_x);
        let rhs_id = tc.pool.mk_app(rhs_id0, lit0);
        assert!(is_def_eq(&env, &mut tc, lhs, rhs_id).unwrap());
        assert!(is_def_eq(&env, &mut tc, rhs_id, lhs).unwrap());

        // 3. `Proj(Add, 0, instAddNat) x 0 =?= Nat.add (idNat x) 0` (direct `Regular` field `Nat.add`
        //    extracted via `whnf_proj_one_step` without unfolding `Nat.add` into `addTrap`/`addImpl`).
        let proj_add = tc.pool.mk_proj(n_cls_add, 0, inst_add_nat_c);
        let add_lhs0 = tc.pool.mk_app(proj_add, x_c);
        let add_lhs = tc.pool.mk_app(add_lhs0, lit0);
        assert!(is_def_eq(&env, &mut tc, add_lhs, rhs_id).unwrap());
        assert!(is_def_eq(&env, &mut tc, rhs_id, add_lhs).unwrap());

        let impl_l0 = tc.pool.mk_app(add_impl_c, x_c);
        let impl_l = tc.pool.mk_app(impl_l0, lit0);
        let impl_r0 = tc.pool.mk_app(add_impl_c, id_x);
        let impl_r = tc.pool.mk_app(impl_r0, lit0);
        let impl_key = if impl_l.0 <= impl_r.0 {
            (impl_l.0, impl_r.0)
        } else {
            (impl_r.0, impl_l.0)
        };
        assert!(tc.scratch.defeq_cache.get(&impl_key).is_none());
    }

    #[test]
    fn defeq_val_closure_env_congruence_lparam_and_positive_fallback() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let l2 = arena.intern_level(LevelNode::Succ(l1));
        let sort1 = arena.intern_sort(l1);
        let sort2 = arena.intern_sort(l2);
        let n_u = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(n_u));
        let lu1 = arena.intern_level(LevelNode::Succ(lu));
        let sort_u = arena.intern_sort(lu);
        let sort_u1 = arena.intern_sort(lu1);
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let ny = arena.intern_name_str(NameId::ANONYMOUS, "y");

        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_add = arena.intern_name_str(n_nat, "add");
        let n_mk_poly_lam = arena.intern_name_str(NameId::ANONYMOUS, "mkPolyLam");
        let n_mk_const_lam = arena.intern_name_str(NameId::ANONYMOUS, "mkConstLam");
        let n_mk_add_lam = arena.intern_name_str(NameId::ANONYMOUS, "mkAddLam");

        let nat_c = arena.intern_const(n_nat, &[]);
        let add_c = arena.intern_const(n_add, &[]);
        let nat_to_nat = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);
        let nat_bin_ty = arena.intern_forall(nx, nat_c, nat_to_nat, BinderInfo::Default);
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);

        // `mkPolyLam.{u} (x : Nat) := λ (y : Sort u) => y` (inner Lam has `HAS_LEVEL_PARAM`)
        let poly_inner = arena.intern_lam(ny, sort_u, b0, BinderInfo::Default);
        let poly_val = arena.intern_lam(nx, nat_c, poly_inner, BinderInfo::Default);
        let poly_inner_ty = arena.intern_forall(ny, sort_u, sort_u, BinderInfo::Default);
        let poly_ty = arena.intern_forall(nx, nat_c, poly_inner_ty, BinderInfo::Default);

        // `mkConstLam (x : Nat) := λ (y : Nat) => 42` (ignores `x`; env mismatch must fall back to `true`)
        let lit42 = arena.intern_nat_u64(42);
        let const_inner = arena.intern_lam(ny, nat_c, lit42, BinderInfo::Default);
        let const_val = arena.intern_lam(nx, nat_c, const_inner, BinderInfo::Default);
        let const_ty = arena.intern_forall(nx, nat_c, nat_to_nat, BinderInfo::Default);

        // `mkAddLam (x : Nat) := λ (y : Nat) => Nat.add x y`
        let add_x = arena.intern_app(add_c, b1);
        let add_xy = arena.intern_app(add_x, b0);
        let add_inner = arena.intern_lam(ny, nat_c, add_xy, BinderInfo::Default);
        let add_lam_val = arena.intern_lam(nx, nat_c, add_inner, BinderInfo::Default);

        let _ = (sort2, sort_u1);
        let arena = finalize_arena(
            arena,
            vec![
                Decl::Axiom {
                    name: n_nat,
                    level_params: Box::new([]),
                    ty: sort1,
                    is_unsafe: false,
                },
                Decl::Axiom {
                    name: n_add,
                    level_params: Box::new([]),
                    ty: nat_bin_ty,
                    is_unsafe: false,
                },
                Decl::Definition {
                    name: n_mk_poly_lam,
                    level_params: Box::new([n_u]),
                    ty: poly_ty,
                    val: poly_val,
                    hints: ReducibilityHints::Regular(1),
                    safety: DefinitionSafety::Safe,
                    all: Box::new([n_mk_poly_lam]),
                },
                Decl::Definition {
                    name: n_mk_const_lam,
                    level_params: Box::new([]),
                    ty: const_ty,
                    val: const_val,
                    hints: ReducibilityHints::Regular(1),
                    safety: DefinitionSafety::Safe,
                    all: Box::new([n_mk_const_lam]),
                },
                Decl::Definition {
                    name: n_mk_add_lam,
                    level_params: Box::new([]),
                    ty: const_ty,
                    val: add_lam_val,
                    hints: ReducibilityHints::Regular(1),
                    safety: DefinitionSafety::Safe,
                    all: Box::new([n_mk_add_lam]),
                },
            ],
        );
        let (env, mut tc) = setup_env(&arena);

        let lit0 = tc.pool.mk_nat_u64(0);
        let lit1 = tc.pool.mk_nat_u64(1);
        let lit2 = tc.pool.mk_nat_u64(2);
        let lit3 = tc.pool.mk_nat_u64(3);
        let lit5 = tc.pool.mk_nat_u64(5);

        // 1. Defense #3: same closure `ExprId` + same env `[1]` but distinct `lsubst` (`u↦0` vs `u↦1`)
        //    MUST NOT false-positive!
        let poly_c0 = tc.pool.mk_const(n_mk_poly_lam, &[LevelId::ZERO]);
        let poly_c1 = tc.pool.mk_const(n_mk_poly_lam, &[l1]);
        let poly_0 = tc.pool.mk_app(poly_c0, lit1);
        let poly_1 = tc.pool.mk_app(poly_c1, lit1);
        assert!(!is_def_eq(&env, &mut tc, poly_0, poly_1).unwrap());
        assert!(is_def_eq(&env, &mut tc, poly_0, poly_0).unwrap());

        // 2. Positive-only fallback: `mkConstLam 0` vs `mkConstLam 1` fail env congruence (`0 ≢ 1`)
        //    but MUST fall back to opening the lambda body (`42 == 42`) and return `true`!
        let cl_c = tc.pool.mk_const(n_mk_const_lam, &[]);
        let cl_0 = tc.pool.mk_app(cl_c, lit0);
        let cl_1 = tc.pool.mk_app(cl_c, lit1);
        assert!(is_def_eq(&env, &mut tc, cl_0, cl_1).unwrap());

        // 3. Closure-env congruence shortcut: `mkAddLam (Nat.add 2 3) ≡ mkAddLam 5`,
        //    and `mkAddLam (Nat.add 2 3) ≢ mkAddLam 1`.
        let add_e = tc.pool.mk_const(n_add, &[]);
        let add_2 = tc.pool.mk_app(add_e, lit2);
        let add_2_3 = tc.pool.mk_app(add_2, lit3);
        let al_c = tc.pool.mk_const(n_mk_add_lam, &[]);
        let al_lhs = tc.pool.mk_app(al_c, add_2_3);
        let al_rhs = tc.pool.mk_app(al_c, lit5);
        let al_bad = tc.pool.mk_app(al_c, lit1);
        assert!(is_def_eq(&env, &mut tc, al_lhs, al_rhs).unwrap());
        assert!(!is_def_eq(&env, &mut tc, al_lhs, al_bad).unwrap());
    }

    #[test]
    fn defeq_val_mid_comparison_gc_and_deep_10000_stack() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_add = arena.intern_name_str(n_nat, "add");
        let n_pair = arena.intern_name_str(NameId::ANONYMOUS, "NatPair");
        let n_pair_mk = arena.intern_name_str(n_pair, "mk");

        let nat_c = arena.intern_const(n_nat, &[]);
        let pair_c = arena.intern_const(n_pair, &[]);
        let nat_to_nat = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);
        let nat_bin_ty = arena.intern_forall(nx, nat_c, nat_to_nat, BinderInfo::Default);
        let pair_mk_inner = arena.intern_forall(nx, nat_c, pair_c, BinderInfo::Default);
        let pair_mk_ty = arena.intern_forall(nx, nat_c, pair_mk_inner, BinderInfo::Default);

        let arena = finalize_arena(
            arena,
            vec![
                Decl::Axiom {
                    name: n_nat,
                    level_params: Box::new([]),
                    ty: sort1,
                    is_unsafe: false,
                },
                Decl::Axiom {
                    name: n_add,
                    level_params: Box::new([]),
                    ty: nat_bin_ty,
                    is_unsafe: false,
                },
                Decl::Inductive(InductiveInfo {
                    name: n_pair,
                    level_params: Box::new([]),
                    ty: sort1,
                    num_params: 0,
                    num_indices: 0,
                    all: Box::new([n_pair]),
                    ctors: Box::new([n_pair_mk]),
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                Decl::Constructor(ConstructorInfo {
                    name: n_pair_mk,
                    level_params: Box::new([]),
                    ty: pair_mk_ty,
                    indep_ind: n_pair,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 2,
                    is_unsafe: false,
                }),
            ],
        );
        let (env, mut tc) = setup_env(&arena);

        // 1. Trigger nbe_gc mid-`is_def_eq_val` while `defeq_val_pair_buf` and stacks hold live
        //    pending sibling pairs: left field is a 20,000-node `Nat.add 1 (... + 0)` chain (>65K
        //    NbE allocations), right field is `Nat.add 2 3` vs `5` (and vs `6`).
        let add_c = tc.pool.mk_const(n_add, &[]);
        let pair_mk_c = tc.pool.mk_const(n_pair_mk, &[]);
        let lit1 = tc.pool.mk_nat_u64(1);
        let add1 = tc.pool.mk_app(add_c, lit1);
        let mut chain = tc.pool.mk_nat_u64(0);
        for _ in 0..20_000 {
            chain = tc.pool.mk_app(add1, chain);
        }
        let lit20k = tc.pool.mk_nat_u64(20_000);
        let lit2 = tc.pool.mk_nat_u64(2);
        let lit3 = tc.pool.mk_nat_u64(3);
        let lit5 = tc.pool.mk_nat_u64(5);
        let lit6 = tc.pool.mk_nat_u64(6);
        let add_2 = tc.pool.mk_app(add_c, lit2);
        let add_2_3 = tc.pool.mk_app(add_2, lit3);

        let lhs_0 = tc.pool.mk_app(pair_mk_c, chain);
        let lhs = tc.pool.mk_app(lhs_0, add_2_3);
        let rhs_0 = tc.pool.mk_app(pair_mk_c, lit20k);
        let rhs_ok = tc.pool.mk_app(rhs_0, lit5);
        let rhs_bad = tc.pool.mk_app(rhs_0, lit6);

        assert!(is_def_eq(&env, &mut tc, lhs, rhs_ok).unwrap());
        assert!(!is_def_eq(&env, &mut tc, lhs, rhs_bad).unwrap());

        // 2. Deep 10,000-layer nested Lambda comparison without OS stack overflow.
        let nat_e = tc.pool.mk_const(n_nat, &[]);
        let mut deep_a = tc.pool.mk_bvar(0);
        let mut deep_b = tc.pool.mk_bvar(0);
        let mut deep_diff = tc.pool.mk_bvar(1);
        for _ in 0..10_000 {
            deep_a = tc.pool.mk_lam(nx, nat_e, deep_a, BinderInfo::Default);
            deep_b = tc.pool.mk_lam(nx, nat_e, deep_b, BinderInfo::Default);
            deep_diff = tc.pool.mk_lam(nx, nat_e, deep_diff, BinderInfo::Default);
        }
        assert!(is_def_eq(&env, &mut tc, deep_a, deep_b).unwrap());
        assert!(!is_def_eq(&env, &mut tc, deep_a, deep_diff).unwrap());
    }

    #[test]
    fn defeq_val_dependent_prop_lambda_closure_debruijn_soundness() {
        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);

        let nk = arena.intern_name_str(NameId::ANONYMOUS, "k");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let ny = arena.intern_name_str(NameId::ANONYMOUS, "y");
        let nh = arena.intern_name_str(NameId::ANONYMOUS, "h");

        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_true = arena.intern_name_str(NameId::ANONYMOUS, "True");
        let n_true_intro = arena.intern_name_str(n_true, "intro");
        let n_p = arena.intern_name_str(NameId::ANONYMOUS, "P");
        let n_r = arena.intern_name_str(NameId::ANONYMOUS, "R");
        let n_mkr = arena.intern_name_str(NameId::ANONYMOUS, "mkR");

        let nat_c = arena.intern_const(n_nat, &[]);
        let true_c = arena.intern_const(n_true, &[]);
        let p_c = arena.intern_const(n_p, &[]);
        let r_c = arena.intern_const(n_r, &[]);

        // P : Nat → Nat → Prop
        let nat_to_prop = arena.intern_forall(ny, nat_c, prop, BinderInfo::Default);
        let p_ty = arena.intern_forall(nx, nat_c, nat_to_prop, BinderInfo::Default);
        // R : Nat → Nat → Nat → Prop
        let r_ty = arena.intern_forall(nk, nat_c, p_ty, BinderInfo::Default);
        // mkR : ∀ (a b c : Nat), P a b → R a b c
        let bv1 = arena.intern_bvar(1);
        let bv2 = arena.intern_bvar(2);
        let bv3 = arena.intern_bvar(3);
        let p_b2_b1 = {
            let p_b2 = arena.intern_app(p_c, bv2);
            arena.intern_app(p_b2, bv1)
        };
        let r_b3_b2_b1 = {
            let r1 = arena.intern_app(r_c, bv3);
            let r2 = arena.intern_app(r1, bv2);
            arena.intern_app(r2, bv1)
        };
        let mkr_ty = {
            let t3 = arena.intern_forall(nh, p_b2_b1, r_b3_b2_b1, BinderInfo::Default);
            let t2 = arena.intern_forall(nk, nat_c, t3, BinderInfo::Default);
            let t1 = arena.intern_forall(ny, nat_c, t2, BinderInfo::Default);
            arena.intern_forall(nx, nat_c, t1, BinderInfo::Default)
        };

        let arena = finalize_arena(
            arena,
            vec![
                Decl::Axiom {
                    name: n_nat,
                    level_params: Box::new([]),
                    ty: sort1,
                    is_unsafe: false,
                },
                Decl::Inductive(InductiveInfo {
                    name: n_true,
                    level_params: Box::new([]),
                    ty: prop,
                    num_params: 0,
                    num_indices: 0,
                    all: Box::new([n_true]),
                    ctors: Box::new([n_true_intro]),
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                Decl::Constructor(ConstructorInfo {
                    name: n_true_intro,
                    level_params: Box::new([]),
                    ty: true_c,
                    indep_ind: n_true,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                }),
                Decl::Axiom {
                    name: n_p,
                    level_params: Box::new([]),
                    ty: p_ty,
                    is_unsafe: false,
                },
                Decl::Axiom {
                    name: n_r,
                    level_params: Box::new([]),
                    ty: r_ty,
                    is_unsafe: false,
                },
                Decl::Axiom {
                    name: n_mkr,
                    level_params: Box::new([]),
                    ty: mkr_ty,
                    is_unsafe: false,
                },
            ],
        );
        let (mut env, mut tc) = setup_env(&arena);
        env.ind_metas.insert(
            n_true,
            InductiveMetadata {
                name: n_true,
                level_params: Box::new([]),
                all: Box::new([n_true]),
                ctors: Box::new([n_true_intro]),
                num_params: 0,
                num_indices: 0,
                num_nested: 0,
                result_level: LevelId::ZERO,
                is_rec: false,
                is_reflexive: false,
                is_prop: true,
                can_elim_to_type: true,
                is_k: true,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: false,
                    ctor_name: Some(n_true_intro),
                    num_params: 0,
                    num_fields: 0,
                    is_unit_like: true,
                },
            },
        );

        let nat_e = tc.pool.mk_const(n_nat, &[]);
        let p_e = tc.pool.mk_const(n_p, &[]);
        let ti_e = tc.pool.mk_const(n_true_intro, &[]);
        let mkr_e = tc.pool.mk_const(n_mkr, &[]);
        let lit0 = tc.pool.mk_nat_u64(0);
        let b0 = tc.pool.mk_bvar(0);
        let b1 = tc.pool.mk_bvar(1);
        let b2 = tc.pool.mk_bvar(2);
        let b3 = tc.pool.mk_bvar(3);

        // `f_xk = fun (k x y : Nat) (h : P x k) => True.intro`
        // `f_yk = fun (k x y : Nat) (h : P y k) => True.intro`
        // Applying `0` produces a `NbeVal::Lam` closure with `lam_env = [0]` and 3 dependent
        // binders, hitting `check_lam_val_is_prop_fast`.
        let p_b1_b2 = {
            let t = tc.pool.mk_app(p_e, b1);
            tc.pool.mk_app(t, b2)
        };
        let p_b0_b2 = {
            let t = tc.pool.mk_app(p_e, b0);
            tc.pool.mk_app(t, b2)
        };
        let mk_3lam = |tc: &mut TcState<'_>, h_dom: ExprId, body: ExprId| {
            let l3 = tc.pool.mk_lam(nh, h_dom, body, BinderInfo::Default);
            let l2 = tc.pool.mk_lam(ny, nat_e, l3, BinderInfo::Default);
            tc.pool.mk_lam(nx, nat_e, l2, BinderInfo::Default)
        };
        let f_xk = {
            let inner = mk_3lam(&mut tc, p_b1_b2, ti_e);
            tc.pool.mk_lam(nk, nat_e, inner, BinderInfo::Default)
        };
        let f_yk = {
            let inner = mk_3lam(&mut tc, p_b0_b2, ti_e);
            tc.pool.mk_lam(nk, nat_e, inner, BinderInfo::Default)
        };
        let app_xk = tc.pool.mk_app(f_xk, lit0);
        let app_yk = tc.pool.mk_app(f_yk, lit0);

        // Soundness: distinct Prop types `∀ x y, P x 0 → True` vs `∀ x y, P y 0 → True`
        // MUST NOT be equated by proof irrelevance.
        assert!(!is_def_eq(&env, &mut tc, app_xk, app_yk).unwrap());

        // Completeness / β-equivalence against directly written open lambdas.
        let p_b1_0 = {
            let t = tc.pool.mk_app(p_e, b1);
            tc.pool.mk_app(t, lit0)
        };
        let p_b0_0 = {
            let t = tc.pool.mk_app(p_e, b0);
            tc.pool.mk_app(t, lit0)
        };
        let open_x0 = mk_3lam(&mut tc, p_b1_0, ti_e);
        let open_y0 = mk_3lam(&mut tc, p_b0_0, ti_e);
        assert!(is_def_eq(&env, &mut tc, app_xk, open_x0).unwrap());
        assert!(is_def_eq(&env, &mut tc, app_yk, open_y0).unwrap());
        assert!(!is_def_eq(&env, &mut tc, app_xk, open_y0).unwrap());

        // Multi-dependency check: `h : P x y` depends on BOTH `x` and `y`, while body
        // `mkR x y k h : R x y k` depends on `x`, `y`, `k` (keeping `lam_env = [0]` live).
        let p_b1_b0 = {
            let t = tc.pool.mk_app(p_e, b1);
            tc.pool.mk_app(t, b0)
        };
        let p_b0_b0 = {
            let t = tc.pool.mk_app(p_e, b0);
            tc.pool.mk_app(t, b0)
        };
        let body_xyk = {
            let t1 = tc.pool.mk_app(mkr_e, b2);
            let t2 = tc.pool.mk_app(t1, b1);
            let t3 = tc.pool.mk_app(t2, b3);
            tc.pool.mk_app(t3, b0)
        };
        let body_yyk = {
            let t1 = tc.pool.mk_app(mkr_e, b1);
            let t2 = tc.pool.mk_app(t1, b1);
            let t3 = tc.pool.mk_app(t2, b3);
            tc.pool.mk_app(t3, b0)
        };
        let body_xy0 = {
            let t1 = tc.pool.mk_app(mkr_e, b2);
            let t2 = tc.pool.mk_app(t1, b1);
            let t3 = tc.pool.mk_app(t2, lit0);
            tc.pool.mk_app(t3, b0)
        };
        let g_xy = {
            let inner = mk_3lam(&mut tc, p_b1_b0, body_xyk);
            tc.pool.mk_lam(nk, nat_e, inner, BinderInfo::Default)
        };
        let g_yy = {
            let inner = mk_3lam(&mut tc, p_b0_b0, body_yyk);
            tc.pool.mk_lam(nk, nat_e, inner, BinderInfo::Default)
        };
        let app_g_xy = tc.pool.mk_app(g_xy, lit0);
        let app_g_yy = tc.pool.mk_app(g_yy, lit0);
        let open_g_xy = mk_3lam(&mut tc, p_b1_b0, body_xy0);
        assert!(is_def_eq(&env, &mut tc, app_g_xy, open_g_xy).unwrap());
        assert!(!is_def_eq(&env, &mut tc, app_g_xy, app_g_yy).unwrap());
    }

    #[test]
    fn defeq_val_proj_prop_and_indexed_safety_fallback() {
        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort_u = arena.intern_sort(lu);

        let np = arena.intern_name_str(NameId::ANONYMOUS, "p");
        let nw = arena.intern_name_str(NameId::ANONYMOUS, "w");
        let nh = arena.intern_name_str(NameId::ANONYMOUS, "h");
        let nn = arena.intern_name_str(NameId::ANONYMOUS, "n");

        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_true = arena.intern_name_str(NameId::ANONYMOUS, "True");
        let n_true_intro = arena.intern_name_str(n_true, "intro");
        let n_ex = arena.intern_name_str(NameId::ANONYMOUS, "Ex");
        let n_ex_intro = arena.intern_name_str(n_ex, "intro");
        let n_poly_ex = arena.intern_name_str(NameId::ANONYMOUS, "PolyEx");
        let n_poly_ex_mk = arena.intern_name_str(n_poly_ex, "mk");
        let n_idx = arena.intern_name_str(NameId::ANONYMOUS, "IdxType");
        let n_idx_mk = arena.intern_name_str(n_idx, "mk");

        let nat_c = arena.intern_const(n_nat, &[]);
        let true_c = arena.intern_const(n_true, &[]);
        let ex_c = arena.intern_const(n_ex, &[]);
        let poly_ex_u = arena.intern_const(n_poly_ex, &[lu]);
        let idx_c = arena.intern_const(n_idx, &[]);

        let bv0 = arena.intern_bvar(0);
        let bv1 = arena.intern_bvar(1);
        let bv2 = arena.intern_bvar(2);

        // Ex : (Nat → Prop) → Prop
        let nat_to_prop = arena.intern_forall(nw, nat_c, prop, BinderInfo::Default);
        let ex_ty = arena.intern_forall(np, nat_to_prop, prop, BinderInfo::Default);
        // Ex.intro : ∀ (p : Nat → Prop) (w : Nat), p w → Ex p
        let ex_intro_ty = {
            let p_w = arena.intern_app(bv1, bv0);
            let ex_p = arena.intern_app(ex_c, bv2);
            let t2 = arena.intern_forall(nh, p_w, ex_p, BinderInfo::Default);
            let t1 = arena.intern_forall(nw, nat_c, t2, BinderInfo::Default);
            arena.intern_forall(np, nat_to_prop, t1, BinderInfo::Default)
        };

        // PolyEx.{u} : (Nat → Sort u) → Sort u
        let nat_to_sort_u = arena.intern_forall(nw, nat_c, sort_u, BinderInfo::Default);
        let poly_ex_ty = arena.intern_forall(np, nat_to_sort_u, sort_u, BinderInfo::Default);
        // PolyEx.mk.{u} : ∀ (p : Nat → Sort u) (w : Nat), p w → PolyEx.{u} p
        let poly_ex_mk_ty = {
            let p_w = arena.intern_app(bv1, bv0);
            let pex_p = arena.intern_app(poly_ex_u, bv2);
            let t2 = arena.intern_forall(nh, p_w, pex_p, BinderInfo::Default);
            let t1 = arena.intern_forall(nw, nat_c, t2, BinderInfo::Default);
            arena.intern_forall(np, nat_to_sort_u, t1, BinderInfo::Default)
        };

        // IdxType : Nat → Type
        let idx_ty = arena.intern_forall(nn, nat_c, sort1, BinderInfo::Default);
        // IdxType.mk : ∀ (n : Nat), True → IdxType n
        let idx_mk_ty = {
            let idx_n = arena.intern_app(idx_c, bv1);
            let t1 = arena.intern_forall(nh, true_c, idx_n, BinderInfo::Default);
            arena.intern_forall(nn, nat_c, t1, BinderInfo::Default)
        };

        let arena = finalize_arena(
            arena,
            vec![
                Decl::Axiom {
                    name: n_nat,
                    level_params: Box::new([]),
                    ty: sort1,
                    is_unsafe: false,
                },
                Decl::Inductive(InductiveInfo {
                    name: n_true,
                    level_params: Box::new([]),
                    ty: prop,
                    num_params: 0,
                    num_indices: 0,
                    all: Box::new([n_true]),
                    ctors: Box::new([n_true_intro]),
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                Decl::Constructor(ConstructorInfo {
                    name: n_true_intro,
                    level_params: Box::new([]),
                    ty: true_c,
                    indep_ind: n_true,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                }),
                Decl::Inductive(InductiveInfo {
                    name: n_ex,
                    level_params: Box::new([]),
                    ty: ex_ty,
                    num_params: 1,
                    num_indices: 0,
                    all: Box::new([n_ex]),
                    ctors: Box::new([n_ex_intro]),
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                Decl::Constructor(ConstructorInfo {
                    name: n_ex_intro,
                    level_params: Box::new([]),
                    ty: ex_intro_ty,
                    indep_ind: n_ex,
                    cidx: 0,
                    num_params: 1,
                    num_fields: 2,
                    is_unsafe: false,
                }),
                Decl::Inductive(InductiveInfo {
                    name: n_poly_ex,
                    level_params: Box::new([nu]),
                    ty: poly_ex_ty,
                    num_params: 1,
                    num_indices: 0,
                    all: Box::new([n_poly_ex]),
                    ctors: Box::new([n_poly_ex_mk]),
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                Decl::Constructor(ConstructorInfo {
                    name: n_poly_ex_mk,
                    level_params: Box::new([nu]),
                    ty: poly_ex_mk_ty,
                    indep_ind: n_poly_ex,
                    cidx: 0,
                    num_params: 1,
                    num_fields: 2,
                    is_unsafe: false,
                }),
                Decl::Inductive(InductiveInfo {
                    name: n_idx,
                    level_params: Box::new([]),
                    ty: idx_ty,
                    num_params: 0,
                    num_indices: 1,
                    all: Box::new([n_idx]),
                    ctors: Box::new([n_idx_mk]),
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                Decl::Constructor(ConstructorInfo {
                    name: n_idx_mk,
                    level_params: Box::new([]),
                    ty: idx_mk_ty,
                    indep_ind: n_idx,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 2,
                    is_unsafe: false,
                }),
            ],
        );
        let (mut env, mut tc) = setup_env(&arena);
        env.ind_metas.insert(
            n_true,
            InductiveMetadata {
                name: n_true,
                level_params: Box::new([]),
                all: Box::new([n_true]),
                ctors: Box::new([n_true_intro]),
                num_params: 0,
                num_indices: 0,
                num_nested: 0,
                result_level: LevelId::ZERO,
                is_rec: false,
                is_reflexive: false,
                is_prop: true,
                can_elim_to_type: true,
                is_k: true,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: false,
                    ctor_name: Some(n_true_intro),
                    num_params: 0,
                    num_fields: 0,
                    is_unit_like: true,
                },
            },
        );
        env.ind_metas.insert(
            n_ex,
            InductiveMetadata {
                name: n_ex,
                level_params: Box::new([]),
                all: Box::new([n_ex]),
                ctors: Box::new([n_ex_intro]),
                num_params: 1,
                num_indices: 0,
                num_nested: 0,
                result_level: LevelId::ZERO,
                is_rec: false,
                is_reflexive: false,
                is_prop: true,
                can_elim_to_type: false,
                is_k: false,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: false,
                    ctor_name: Some(n_ex_intro),
                    num_params: 1,
                    num_fields: 2,
                    is_unit_like: false,
                },
            },
        );
        env.ind_metas.insert(
            n_poly_ex,
            InductiveMetadata {
                name: n_poly_ex,
                level_params: Box::new([nu]),
                all: Box::new([n_poly_ex]),
                ctors: Box::new([n_poly_ex_mk]),
                num_params: 1,
                num_indices: 0,
                num_nested: 0,
                result_level: lu,
                is_rec: false,
                is_reflexive: false,
                is_prop: false,
                can_elim_to_type: true,
                is_k: false,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: true,
                    ctor_name: Some(n_poly_ex_mk),
                    num_params: 1,
                    num_fields: 2,
                    is_unit_like: false,
                },
            },
        );
        env.ind_metas.insert(
            n_idx,
            InductiveMetadata {
                name: n_idx,
                level_params: Box::new([]),
                all: Box::new([n_idx]),
                ctors: Box::new([n_idx_mk]),
                num_params: 0,
                num_indices: 1,
                num_nested: 0,
                result_level: l1,
                is_rec: false,
                is_reflexive: false,
                is_prop: false,
                can_elim_to_type: true,
                is_k: false,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: false,
                    ctor_name: Some(n_idx_mk),
                    num_params: 0,
                    num_fields: 2,
                    is_unit_like: false,
                },
            },
        );

        let p_fv = tc.local_ctx.push_local(nat_to_prop, BinderInfo::Default);
        let p_e = tc.pool.mk_fvar(p_fv);

        // 1. Static Prop structure `Ex`: `Ex.2 e1` depends on non-Prop field `w : Nat`;
        //    `infer_val_type_fast` must fall back to `validate_proj_safety` and reject it.
        let ex_p = tc.pool.mk_app(ex_c, p_e);
        let e1_fv = tc.local_ctx.push_local(ex_p, BinderInfo::Default);
        let e2_fv = tc.local_ctx.push_local(ex_p, BinderInfo::Default);
        let e1 = tc.pool.mk_fvar(e1_fv);
        let e2 = tc.pool.mk_fvar(e2_fv);
        let ex_proj1 = tc.pool.mk_proj(n_ex, 1, e1);
        let ex_proj2 = tc.pool.mk_proj(n_ex, 1, e2);
        let err_ex = is_def_eq(&env, &mut tc, ex_proj1, ex_proj2).unwrap_err();
        assert_eq!(err_ex.code, "PROJ_PROP_FORBIDDEN");

        // 2. Universe-polymorphic structure `PolyEx.{0}` instantiated into `Prop`:
        //    must also fall back to `validate_proj_safety` and reject `PolyEx.2`.
        let pex0_c = tc.pool.mk_const(n_poly_ex, &[LevelId::ZERO]);
        let pex0_p = tc.pool.mk_app(pex0_c, p_e);
        let pe1_fv = tc.local_ctx.push_local(pex0_p, BinderInfo::Default);
        let pe2_fv = tc.local_ctx.push_local(pex0_p, BinderInfo::Default);
        let pe1 = tc.pool.mk_fvar(pe1_fv);
        let pe2 = tc.pool.mk_fvar(pe2_fv);
        let pex0_proj1 = tc.pool.mk_proj(n_poly_ex, 1, pe1);
        let pex0_proj2 = tc.pool.mk_proj(n_poly_ex, 1, pe2);
        let err_pex0 = is_def_eq(&env, &mut tc, pex0_proj1, pex0_proj2).unwrap_err();
        assert_eq!(err_pex0.code, "PROJ_PROP_FORBIDDEN");

        // 3. Same `PolyEx.{1}` instantiated into `Type`: valid non-Prop projection.
        let nat_to_type = tc.pool.mk_forall(nw, nat_c, sort1, BinderInfo::Default);
        let q_fv = tc.local_ctx.push_local(nat_to_type, BinderInfo::Default);
        let q_e = tc.pool.mk_fvar(q_fv);
        let pex1_c = tc.pool.mk_const(n_poly_ex, &[l1]);
        let pex1_q = tc.pool.mk_app(pex1_c, q_e);
        let t1_fv = tc.local_ctx.push_local(pex1_q, BinderInfo::Default);
        let t2_fv = tc.local_ctx.push_local(pex1_q, BinderInfo::Default);
        let t1 = tc.pool.mk_fvar(t1_fv);
        let t2 = tc.pool.mk_fvar(t2_fv);
        let pex1_proj1 = tc.pool.mk_proj(n_poly_ex, 1, t1);
        let pex1_proj2 = tc.pool.mk_proj(n_poly_ex, 1, t2);
        assert!(is_def_eq(&env, &mut tc, pex1_proj1, pex1_proj1).unwrap());
        assert!(!is_def_eq(&env, &mut tc, pex1_proj1, pex1_proj2).unwrap());

        // 4. Indexed single-ctor inductive `IdxType : Nat → Type`: must reject projection.
        let lit0 = tc.pool.mk_nat_u64(0);
        let idx_0 = tc.pool.mk_app(idx_c, lit0);
        let ix1_fv = tc.local_ctx.push_local(idx_0, BinderInfo::Default);
        let ix2_fv = tc.local_ctx.push_local(idx_0, BinderInfo::Default);
        let ix1 = tc.pool.mk_fvar(ix1_fv);
        let ix2 = tc.pool.mk_fvar(ix2_fv);
        let idx_proj1 = tc.pool.mk_proj(n_idx, 1, ix1);
        let idx_proj2 = tc.pool.mk_proj(n_idx, 1, ix2);
        let err_idx = is_def_eq(&env, &mut tc, idx_proj1, idx_proj2).unwrap_err();
        assert_eq!(err_idx.code, "PROJ_NOT_STRUCTURE");
    }

    #[test]
    fn defeq_val_pi_codomain_level_arity_fallback() {
        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_pp = arena.intern_name_str(NameId::ANONYMOUS, "PolyProp");
        let n_pp_mk = arena.intern_name_str(n_pp, "mk");

        let nat_c = arena.intern_const(n_nat, &[]);
        let pp_u = arena.intern_const(n_pp, &[lu]);
        let bv0 = arena.intern_bvar(0);
        let pp_ty = arena.intern_forall(nx, nat_c, prop, BinderInfo::Default);
        let pp_mk_ty = {
            let ret = arena.intern_app(pp_u, bv0);
            arena.intern_forall(nx, nat_c, ret, BinderInfo::Default)
        };

        let arena = finalize_arena(
            arena,
            vec![
                Decl::Axiom {
                    name: n_nat,
                    level_params: Box::new([]),
                    ty: sort1,
                    is_unsafe: false,
                },
                Decl::Inductive(InductiveInfo {
                    name: n_pp,
                    level_params: Box::new([nu]),
                    ty: pp_ty,
                    num_params: 1,
                    num_indices: 0,
                    all: Box::new([n_pp]),
                    ctors: Box::new([n_pp_mk]),
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                Decl::Constructor(ConstructorInfo {
                    name: n_pp_mk,
                    level_params: Box::new([nu]),
                    ty: pp_mk_ty,
                    indep_ind: n_pp,
                    cidx: 0,
                    num_params: 1,
                    num_fields: 0,
                    is_unsafe: false,
                }),
            ],
        );
        let (mut env, mut tc) = setup_env(&arena);
        env.ind_metas.insert(
            n_pp,
            InductiveMetadata {
                name: n_pp,
                level_params: Box::new([nu]),
                all: Box::new([n_pp]),
                ctors: Box::new([n_pp_mk]),
                num_params: 1,
                num_indices: 0,
                num_nested: 0,
                result_level: LevelId::ZERO,
                is_rec: false,
                is_reflexive: false,
                is_prop: true,
                can_elim_to_type: true,
                is_k: true,
                is_unsafe: false,
                structure_eta: StructureEtaInfo {
                    eligible: false,
                    ctor_name: Some(n_pp_mk),
                    num_params: 1,
                    num_fields: 0,
                    is_unit_like: true,
                },
            },
        );

        // Malformed Pi type missing the universe argument for `PolyProp.{u}` (`[]` instead of `[u]`).
        // `val_type_is_prop` must check universe arity before returning `Ok(true)` and fall back
        // to `infer_type_only`, reporting `CONST_LEVEL_ARITY`.
        let bad_pp = tc.pool.mk_const(n_pp, &[]);
        let b0 = tc.pool.mk_bvar(0);
        let bad_cod = tc.pool.mk_app(bad_pp, b0);
        let bad_pi = tc.pool.mk_forall(nx, nat_c, bad_cod, BinderInfo::Default);
        let f1_fv = tc.local_ctx.push_local(bad_pi, BinderInfo::Default);
        let f2_fv = tc.local_ctx.push_local(bad_pi, BinderInfo::Default);
        let f1 = tc.pool.mk_fvar(f1_fv);
        let f2 = tc.pool.mk_fvar(f2_fv);
        let err = is_def_eq(&env, &mut tc, f1, f2).unwrap_err();
        assert_eq!(err.code, "CONST_LEVEL_ARITY");
    }
}
