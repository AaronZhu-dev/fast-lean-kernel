//! Definitional Equality Engine (`is_def_eq`):
//! Proof Irrelevance / Cheap-First Spine / Lazy Delta / Lam-Eta / Structure-Eta / Nat & Str Literals.
//! 100% iterative explicit-stack engine (zero `is_def_eq` OS stack recursion).
//! OWNER: Role 2 (`nbe-defeq`).

use rustc_hash::FxHashMap;

use crate::arena::intern::NativeNatBinOp;
use crate::kernel::expr_pool::ExprPool;
use crate::kernel::{infer, whnf, ExprStore, KernelEnv, TcState};
use crate::sched::ClosedExprId;
use crate::types::{
    BinderInfo, ColdBinder, Decl, DefinitionSafety, ExprId, ExprTag, KernelError, LevelId,
    NameId, QuotKind, ReducibilityHints,
};

pub fn is_def_eq_with_levels<'a>(
    _env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    l1: LevelId,
    l2: LevelId,
) -> bool {
    tc.pool.levels.is_equiv(l1, l2)
}

/// Definitional equality check following the exact 8-step order from `SPEC.md §2.4`:
/// 1. Strip `MData`, syntactic `==`
/// 2. Order-independent exact pair cache `(min(a,b), max(a,b))` (Defense #1: NO Union-Find!)
/// 3. `whnf_core` on both sides
/// 4. Structural fast-paths (`==`, `Sort`, `LitNat`, `LitStr`, `ForallE` telescope)
/// 5. Proof Irrelevance BEFORE comparing `Prop` ctor args or `Lam` bodies (Defense #2)
/// 6. Lazy Delta + Same-Head Spine loop (`Lam`, cheap-first `Constructor`, positive-only `Definition`/`Theorem`)
/// 7. Post-delta normal-form checks (`LitNat`, `LitStr`, `Lam`-Eta, Structure-Eta, stuck neutrals)
/// 8. Store final `bool` in `tc.scratch.defeq_cache`
pub fn is_def_eq<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    t1: ExprId,
    t2: ExprId,
) -> Result<bool, KernelError> {
    let entry_ctx_len = tc.local_ctx.len();
    let res = is_def_eq_iter(env, tc, t1, t2);
    if res.is_err() {
        tc.local_ctx.pop_to(entry_ctx_len);
    }
    res
}

enum DefEqFrame {
    CacheResult {
        cache_key: (u32, u32),
    },
    RestoreCtx {
        saved_len: usize,
    },
    AndList {
        pairs: Vec<(ExprId, ExprId)>,
        idx: usize,
    },
    DefShortcutArgs {
        cur1: ExprId,
        cur2: ExprId,
        h1: ExprId,
        h2: ExprId,
        pairs: Vec<(ExprId, ExprId)>,
        idx: usize,
    },
    RecShortcutArgs {
        t1: ExprId,
        t2: ExprId,
        pairs: Vec<(ExprId, ExprId)>,
        idx: usize,
    },
    ForallDom {
        b1: ExprId,
        b2: ExprId,
        info: BinderInfo,
        inst_d1: ExprId,
        fvars_fwd: Vec<ExprId>,
        saved_len: usize,
    },
    LamDom {
        b1: ExprId,
        b2: ExprId,
        info: BinderInfo,
        inst_d1: ExprId,
        fvars_fwd: Vec<ExprId>,
        saved_len: usize,
    },
    LamEtaDom {
        dom1: ExprId,
        body1: ExprId,
        info1: BinderInfo,
        other: ExprId,
    },
    StructEtaType {
        pairs: Vec<(ExprId, ExprId)>,
    },
    ProjArgsThen {
        pairs: Vec<(ExprId, ExprId)>,
    },
}

enum DefEqState {
    CheckPair {
        t1: ExprId,
        t2: ExprId,
    },
    CheckPairWhnfCore {
        t1: ExprId,
        t2: ExprId,
    },
    Step6Loop {
        cur1: ExprId,
        cur2: ExprId,
        first_iter: bool,
    },
    ContinueLazyDelta {
        cur1: ExprId,
        cur2: ExprId,
        h1: ExprId,
        h2: ExprId,
    },
    ForallLoop {
        e1: ExprId,
        e2: ExprId,
        fvars_fwd: Vec<ExprId>,
        saved_len: usize,
    },
    LamLoop {
        e1: ExprId,
        e2: ExprId,
        fvars_fwd: Vec<ExprId>,
        saved_len: usize,
    },
    PostDelta {
        cur1: ExprId,
        cur2: ExprId,
    },
    Return(bool),
}

#[inline]
fn enter_and_list(pairs: Vec<(ExprId, ExprId)>, stack: &mut Vec<DefEqFrame>) -> DefEqState {
    if pairs.is_empty() {
        return DefEqState::Return(true);
    }
    if pairs.len() == 1 {
        return DefEqState::CheckPair {
            t1: pairs[0].0,
            t2: pairs[0].1,
        };
    }
    let first = pairs[0];
    stack.push(DefEqFrame::AndList { pairs, idx: 1 });
    DefEqState::CheckPair {
        t1: first.0,
        t2: first.1,
    }
}

fn is_def_eq_iter<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    root1: ExprId,
    root2: ExprId,
) -> Result<bool, KernelError> {
    let mut stack: Vec<DefEqFrame> = Vec::new();
    let mut whnf_core_cache: FxHashMap<ExprId, ExprId> = FxHashMap::default();
    let mut prop_cache: FxHashMap<ExprId, bool> = FxHashMap::default();
    let mut state = DefEqState::CheckPair {
        t1: root1,
        t2: root2,
    };

    loop {
        match state {
            DefEqState::CheckPair { t1, t2 } => {
                // Step 1: Strip MData, syntactic equality fast-path.
                let t1 = tc.pool.strip_mdata(t1);
                let t2 = tc.pool.strip_mdata(t2);
                if t1 == t2 {
                    state = DefEqState::Return(true);
                    continue;
                }

                // Step 2: Order-independent exact pair cache (Defense #1: ZERO Union-Find).
                let cache_key = if t1.0 <= t2.0 {
                    (t1.0, t2.0)
                } else {
                    (t2.0, t1.0)
                };
                if let Some(&cached) = tc.scratch.defeq_cache.get(&cache_key) {
                    state = DefEqState::Return(cached);
                    continue;
                }
                if let Some(sc) = env.session_cache {
                    if let (Some(c1), Some(c2)) = (
                        ClosedExprId::try_from_arena(env.arena, t1),
                        ClosedExprId::try_from_arena(env.arena, t2),
                    ) {
                        if sc.get_defeq_true(c1, c2, tc.current_decl_id) {
                            tc.scratch.defeq_cache.insert(cache_key, true);
                            state = DefEqState::Return(true);
                            continue;
                        }
                    }
                }
                stack.push(DefEqFrame::CacheResult { cache_key });

                // Step 2.5: Positive-only pre-`whnf_core` structural congruence for same-head `Recursor`
                // applications (`Nat.rec` on huge `LitNat` / symbolic `major` avoids `O(2^K)` unrolling).
                if let Some(pairs) = try_rec_shortcut(env, tc, t1, t2)? {
                    if pairs.is_empty() {
                        state = DefEqState::Return(true);
                    } else {
                        let first = pairs[0];
                        stack.push(DefEqFrame::RecShortcutArgs {
                            t1,
                            t2,
                            pairs,
                            idx: 1,
                        });
                        state = DefEqState::CheckPair {
                            t1: first.0,
                            t2: first.1,
                        };
                    }
                    continue;
                }

                state = DefEqState::CheckPairWhnfCore { t1, t2 };
            }

            DefEqState::CheckPairWhnfCore { t1, t2 } => {
                // Step 3: `whnf_core` on both sides (NO head delta).
                let w1_raw = whnf::whnf_core_cached(env, tc, t1, &mut whnf_core_cache)?;
                let w1 = tc.pool.strip_mdata(w1_raw);
                let w2_raw = whnf::whnf_core_cached(env, tc, t2, &mut whnf_core_cache)?;
                let w2 = tc.pool.strip_mdata(w2_raw);

                // Step 4: Safe structural fast-paths (before `infer_type`).
                if let Some(next_state) = try_structural_fast_paths(tc, w1, w2)? {
                    state = next_state;
                    continue;
                }

                // Step 5: Proof Irrelevance (Defense #2 — BEFORE comparing `Prop` ctor args or `Lam` bodies!).
                // Reuse cached `infer_type(t1)` / `infer_type(t2)` when available to avoid re-inferring scratch readbacks.
                let ty1 = if let Some(&c) = tc.scratch.infer_cache.get(&t1.0) {
                    ExprId(c)
                } else {
                    infer::infer_type(env, tc, w1)?
                };
                let ty2 = if let Some(&c) = tc.scratch.infer_cache.get(&t2.0) {
                    ExprId(c)
                } else {
                    infer::infer_type(env, tc, w2)?
                };
                let p1 = is_prop_cached(env, tc, ty1, &mut prop_cache)?;
                let p2 = is_prop_cached(env, tc, ty2, &mut prop_cache)?;
                if p1 && p2 {
                    state = DefEqState::CheckPair { t1: ty1, t2: ty2 };
                    continue;
                }

                // Step 6: Lazy Delta + Same-Head Spine Loop.
                state = DefEqState::Step6Loop {
                    cur1: w1,
                    cur2: w2,
                    first_iter: true,
                };
            }

            DefEqState::Step6Loop {
                cur1,
                cur2,
                first_iter,
            } => {
                let cur1 = tc.pool.strip_mdata(cur1);
                let cur2 = tc.pool.strip_mdata(cur2);

                if !first_iter {
                    if let Some(next_state) = try_structural_fast_paths(tc, cur1, cur2)? {
                        state = next_state;
                        continue;
                    }
                }

                // `Lam` vs `Lam` telescope.
                if let (Some(h1), Some(h2)) = (tc.pool.get_expr(cur1), tc.pool.get_expr(cur2)) {
                    if h1.tag == ExprTag::Lam && h2.tag == ExprTag::Lam {
                        state = DefEqState::LamLoop {
                            e1: cur1,
                            e2: cur2,
                            fvars_fwd: Vec::new(),
                            saved_len: tc.local_ctx.len(),
                        };
                        continue;
                    }
                }

                // Same-head spine check.
                let (h1, args1) = whnf::unwrap_app_spine(&tc.pool, cur1)?;
                let (h2, args2) = whnf::unwrap_app_spine(&tc.pool, cur2)?;

                if let (Some(hot1), Some(hot2)) = (tc.pool.get_expr(h1), tc.pool.get_expr(h2)) {
                    if hot1.tag == ExprTag::Const
                        && hot2.tag == ExprTag::Const
                        && NameId(hot1.a) == NameId(hot2.a)
                        && args1.len() == args2.len()
                    {
                        let cname = NameId(hot1.a);
                        let ls1 = tc
                            .pool
                            .get_const_levels(h1)
                            .ok_or_else(|| KernelError::new("INVALID_EXPR", "invalid Const levels"))?
                            .to_vec();
                        let ls2 = tc
                            .pool
                            .get_const_levels(h2)
                            .ok_or_else(|| KernelError::new("INVALID_EXPR", "invalid Const levels"))?
                            .to_vec();

                        if env.has_ctor(tc.decl_cutoff, cname) {
                            // Constructor: injective, strictly cheap-first comparison (Defense #5).
                            if !tc.pool.levels.is_equiv_slice(&ls1, &ls2) {
                                state = DefEqState::Return(false);
                                continue;
                            }
                            let pairs =
                                build_pairs_cheap_first(&tc.pool, env, tc.decl_cutoff, &args1, &args2);
                            state = enter_and_list(pairs, &mut stack);
                            continue;
                        }

                        if is_unfoldable_def(env, tc.decl_cutoff, cname) {
                            // Positive-only shortcut (skipping dead args via `DeclMeta::used_args`):
                            // 1. O(arity) syntactic/cached check for ALL definitions & theorems.
                            // 2. Pre-unfold arg comparison for:
                            //    - `Theorem` / `Definition(Opaque)` (rarely unfold in Lean 4 unless args differ)
                            //    - `Nat.pow` / `Nat.mul` (avoid expensive BigUint evaluation when args are defeq)
                            //    - Any other definition whose differing used args are all strictly cheap.
                            if tc.pool.levels.is_equiv_slice(&ls1, &ls2) {
                                let did = env
                                    .get_registered(tc.decl_cutoff, cname)
                                    .expect("unfoldable def must be registered");
                                let meta = env.arena.get_decl_meta(did);
                                let tracked = (meta.lam_arity as usize).min(64);
                                let use_used_mask = tracked > 0 && args1.len() >= tracked;

                                let mut all_quick_eq = true;
                                let mut all_truly_cheap = true;
                                let mut diff_a1: Vec<ExprId> = Vec::new();
                                let mut diff_a2: Vec<ExprId> = Vec::new();

                                for (i, (&a1, &a2)) in args1.iter().zip(args2.iter()).enumerate() {
                                    if use_used_mask && i < tracked && ((meta.used_args >> i) & 1) == 0 {
                                        continue;
                                    }
                                    let s1 = tc.pool.strip_mdata(a1);
                                    let s2 = tc.pool.strip_mdata(a2);
                                    if s1 == s2 {
                                        continue;
                                    }
                                    let key = if s1.0 <= s2.0 {
                                        (s1.0, s2.0)
                                    } else {
                                        (s2.0, s1.0)
                                    };
                                    if tc.scratch.defeq_cache.get(&key) == Some(&true) {
                                        continue;
                                    }
                                    all_quick_eq = false;
                                    diff_a1.push(a1);
                                    diff_a2.push(a2);
                                    if all_truly_cheap
                                        && !(is_truly_cheap_expr(&tc.pool, env, tc.decl_cutoff, s1)
                                            && is_truly_cheap_expr(
                                                &tc.pool,
                                                env,
                                                tc.decl_cutoff,
                                                s2,
                                            ))
                                    {
                                        all_truly_cheap = false;
                                    }
                                }

                                if all_quick_eq {
                                    state = DefEqState::Return(true);
                                    continue;
                                }
                                let allow_shortcut = all_truly_cheap
                                    || should_try_args_before_unfold(env, tc.decl_cutoff, cname)
                                    || matches!(
                                        env.well_known.nat_bin_op(cname),
                                        Some(NativeNatBinOp::Pow | NativeNatBinOp::Mul)
                                    )
                                    || (is_abbrev_def(env, tc.decl_cutoff, cname)
                                        && diff_a1.iter().zip(diff_a2.iter()).any(|(&a1, &a2)| {
                                            is_nat_rec_app(&tc.pool, env, tc.decl_cutoff, a1)
                                                && is_nat_rec_app(
                                                    &tc.pool,
                                                    env,
                                                    tc.decl_cutoff,
                                                    a2,
                                                )
                                        }));
                                if allow_shortcut && !diff_a1.is_empty() {
                                    let pairs = build_pairs_cheap_first(
                                        &tc.pool,
                                        env,
                                        tc.decl_cutoff,
                                        &diff_a1,
                                        &diff_a2,
                                    );
                                    let first = pairs[0];
                                    stack.push(DefEqFrame::DefShortcutArgs {
                                        cur1,
                                        cur2,
                                        h1,
                                        h2,
                                        pairs,
                                        idx: 1,
                                    });
                                    state = DefEqState::CheckPair {
                                        t1: first.0,
                                        t2: first.1,
                                    };
                                    continue;
                                }
                            }
                        }
                    }
                }

                state = DefEqState::ContinueLazyDelta { cur1, cur2, h1, h2 };
            }

            DefEqState::ContinueLazyDelta { cur1, cur2, h1, h2 } => {
                let p1 = delta_priority(env, &tc.pool, tc.decl_cutoff, h1);
                let p2 = delta_priority(env, &tc.pool, tc.decl_cutoff, h2);
                match (p1, p2) {
                    (None, None) => {
                        state = DefEqState::PostDelta { cur1, cur2 };
                    }
                    (Some(_), None) => {
                        if is_ground_value(env, &tc.pool, tc.decl_cutoff, cur2) {
                            let w1_raw = whnf::whnf(env, tc, cur1)?;
                            let w1 = tc.pool.strip_mdata(w1_raw);
                            if w1 == cur1 {
                                state = DefEqState::PostDelta { cur1, cur2 };
                            } else {
                                state = DefEqState::Step6Loop {
                                    cur1: w1,
                                    cur2,
                                    first_iter: false,
                                };
                            }
                        } else {
                            let Some(next1) = whnf::unfold_definition_step(env, tc, cur1)? else {
                                state = DefEqState::PostDelta { cur1, cur2 };
                                continue;
                            };
                            let n1_w = whnf::whnf_core_cached(env, tc, next1, &mut whnf_core_cache)?;
                            state = DefEqState::Step6Loop {
                                cur1: tc.pool.strip_mdata(n1_w),
                                cur2,
                                first_iter: false,
                            };
                        }
                    }
                    (None, Some(_)) => {
                        if is_ground_value(env, &tc.pool, tc.decl_cutoff, cur1) {
                            let w2_raw = whnf::whnf(env, tc, cur2)?;
                            let w2 = tc.pool.strip_mdata(w2_raw);
                            if w2 == cur2 {
                                state = DefEqState::PostDelta { cur1, cur2 };
                            } else {
                                state = DefEqState::Step6Loop {
                                    cur1,
                                    cur2: w2,
                                    first_iter: false,
                                };
                            }
                        } else {
                            let Some(next2) = whnf::unfold_definition_step(env, tc, cur2)? else {
                                state = DefEqState::PostDelta { cur1, cur2 };
                                continue;
                            };
                            let n2_w = whnf::whnf_core_cached(env, tc, next2, &mut whnf_core_cache)?;
                            state = DefEqState::Step6Loop {
                                cur1,
                                cur2: tc.pool.strip_mdata(n2_w),
                                first_iter: false,
                            };
                        }
                    }
                    (Some(prio1), Some(prio2)) => {
                        if prio1 > prio2 {
                            let Some(next1) = whnf::unfold_definition_step(env, tc, cur1)? else {
                                state = DefEqState::PostDelta { cur1, cur2 };
                                continue;
                            };
                            let n1_w =
                                whnf::whnf_core_cached(env, tc, next1, &mut whnf_core_cache)?;
                            state = DefEqState::Step6Loop {
                                cur1: tc.pool.strip_mdata(n1_w),
                                cur2,
                                first_iter: false,
                            };
                        } else if prio2 > prio1 {
                            let Some(next2) = whnf::unfold_definition_step(env, tc, cur2)? else {
                                state = DefEqState::PostDelta { cur1, cur2 };
                                continue;
                            };
                            let n2_w =
                                whnf::whnf_core_cached(env, tc, next2, &mut whnf_core_cache)?;
                            state = DefEqState::Step6Loop {
                                cur1,
                                cur2: tc.pool.strip_mdata(n2_w),
                                first_iter: false,
                            };
                        } else {
                            let same_const = match (tc.pool.get_expr(h1), tc.pool.get_expr(h2)) {
                                (Some(a), Some(b))
                                    if a.tag == ExprTag::Const
                                        && b.tag == ExprTag::Const
                                        && a.a == b.a =>
                                {
                                    true
                                }
                                _ => false,
                            };
                            let Some(next1) = whnf::unfold_definition_step(env, tc, cur1)? else {
                                state = DefEqState::PostDelta { cur1, cur2 };
                                continue;
                            };
                            let n1_w =
                                whnf::whnf_core_cached(env, tc, next1, &mut whnf_core_cache)?;
                            let mut next_cur2 = cur2;
                            if same_const {
                                if let Some(next2) = whnf::unfold_definition_step(env, tc, cur2)? {
                                    let n2_w = whnf::whnf_core_cached(
                                        env,
                                        tc,
                                        next2,
                                        &mut whnf_core_cache,
                                    )?;
                                    next_cur2 = tc.pool.strip_mdata(n2_w);
                                }
                            }
                            state = DefEqState::Step6Loop {
                                cur1: tc.pool.strip_mdata(n1_w),
                                cur2: next_cur2,
                                first_iter: false,
                            };
                        }
                    }
                }
            }

            DefEqState::ForallLoop {
                mut e1,
                mut e2,
                mut fvars_fwd,
                saved_len,
            } => {
                loop {
                    e1 = tc.pool.strip_mdata(e1);
                    e2 = tc.pool.strip_mdata(e2);
                    if e1 == e2 {
                        tc.local_ctx.pop_to(saved_len);
                        state = DefEqState::Return(true);
                        break;
                    }
                    let (Some(h1), Some(h2)) = (tc.pool.get_expr(e1), tc.pool.get_expr(e2)) else {
                        return Err(KernelError::new("INVALID_EXPR", "ForallE out of bounds"));
                    };
                    if h1.tag != ExprTag::ForallE || h2.tag != ExprTag::ForallE {
                        let b1 = instantiate_with_fwd_fvars(&mut tc.pool, e1, &fvars_fwd);
                        let b2 = instantiate_with_fwd_fvars(&mut tc.pool, e2, &fvars_fwd);
                        stack.push(DefEqFrame::RestoreCtx { saved_len });
                        state = DefEqState::CheckPair { t1: b1, t2: b2 };
                        break;
                    }
                    let d1 = instantiate_with_fwd_fvars(&mut tc.pool, ExprId(h1.a), &fvars_fwd);
                    let d2 = instantiate_with_fwd_fvars(&mut tc.pool, ExprId(h2.a), &fvars_fwd);
                    let info = tc
                        .pool
                        .get_binder(e1)
                        .unwrap_or(ColdBinder {
                            name: NameId::ANONYMOUS,
                            info: BinderInfo::Default,
                        })
                        .info;
                    if d1 == d2 {
                        let fv = tc.local_ctx.push_local(d1, info);
                        fvars_fwd.push(tc.pool.mk_fvar(fv));
                        e1 = ExprId(h1.b);
                        e2 = ExprId(h2.b);
                    } else {
                        stack.push(DefEqFrame::ForallDom {
                            b1: ExprId(h1.b),
                            b2: ExprId(h2.b),
                            info,
                            inst_d1: d1,
                            fvars_fwd,
                            saved_len,
                        });
                        state = DefEqState::CheckPair { t1: d1, t2: d2 };
                        break;
                    }
                }
            }

            DefEqState::LamLoop {
                mut e1,
                mut e2,
                mut fvars_fwd,
                saved_len,
            } => {
                loop {
                    e1 = tc.pool.strip_mdata(e1);
                    e2 = tc.pool.strip_mdata(e2);
                    if e1 == e2 {
                        tc.local_ctx.pop_to(saved_len);
                        state = DefEqState::Return(true);
                        break;
                    }
                    let (Some(h1), Some(h2)) = (tc.pool.get_expr(e1), tc.pool.get_expr(e2)) else {
                        return Err(KernelError::new("INVALID_EXPR", "Lam out of bounds"));
                    };
                    if h1.tag != ExprTag::Lam || h2.tag != ExprTag::Lam {
                        let b1 = instantiate_with_fwd_fvars(&mut tc.pool, e1, &fvars_fwd);
                        let b2 = instantiate_with_fwd_fvars(&mut tc.pool, e2, &fvars_fwd);
                        stack.push(DefEqFrame::RestoreCtx { saved_len });
                        state = DefEqState::CheckPair { t1: b1, t2: b2 };
                        break;
                    }
                    let d1 = instantiate_with_fwd_fvars(&mut tc.pool, ExprId(h1.a), &fvars_fwd);
                    let d2 = instantiate_with_fwd_fvars(&mut tc.pool, ExprId(h2.a), &fvars_fwd);
                    let info = tc
                        .pool
                        .get_binder(e1)
                        .unwrap_or(ColdBinder {
                            name: NameId::ANONYMOUS,
                            info: BinderInfo::Default,
                        })
                        .info;
                    if d1 == d2 {
                        let fv = tc.local_ctx.push_local(d1, info);
                        fvars_fwd.push(tc.pool.mk_fvar(fv));
                        e1 = ExprId(h1.b);
                        e2 = ExprId(h2.b);
                    } else {
                        stack.push(DefEqFrame::LamDom {
                            b1: ExprId(h1.b),
                            b2: ExprId(h2.b),
                            info,
                            inst_d1: d1,
                            fvars_fwd,
                            saved_len,
                        });
                        state = DefEqState::CheckPair { t1: d1, t2: d2 };
                        break;
                    }
                }
            }

            DefEqState::PostDelta { cur1, cur2 } => {
                let cur1 = tc.pool.strip_mdata(cur1);
                let cur2 = tc.pool.strip_mdata(cur2);

                if let Some(next_state) = try_structural_fast_paths(tc, cur1, cur2)? {
                    state = next_state;
                    continue;
                }

                let (Some(h1), Some(h2)) = (tc.pool.get_expr(cur1), tc.pool.get_expr(cur2)) else {
                    return Err(KernelError::new("INVALID_EXPR", "ExprId out of bounds"));
                };

                if h1.tag == ExprTag::Lam && h2.tag == ExprTag::Lam {
                    state = DefEqState::LamLoop {
                        e1: cur1,
                        e2: cur2,
                        fvars_fwd: Vec::new(),
                        saved_len: tc.local_ctx.len(),
                    };
                    continue;
                }

                // `LitNat` vs `Nat.zero` / `Nat.succ _`.
                if h1.tag == ExprTag::LitNat && h2.tag != ExprTag::LitNat {
                    if let Some(next_state) = try_lit_nat_vs_expr(env, tc, cur1, cur2)? {
                        state = next_state;
                        continue;
                    }
                } else if h2.tag == ExprTag::LitNat && h1.tag != ExprTag::LitNat {
                    if let Some(next_state) = try_lit_nat_vs_expr(env, tc, cur2, cur1)? {
                        state = next_state;
                        continue;
                    }
                }

                // `LitStr` vs non-`LitStr`.
                if h1.tag == ExprTag::LitStr && h2.tag != ExprTag::LitStr {
                    if let Some(exp1) = whnf::expand_lit_str(env, tc, cur1) {
                        state = DefEqState::CheckPair { t1: exp1, t2: cur2 };
                        continue;
                    }
                } else if h2.tag == ExprTag::LitStr && h1.tag != ExprTag::LitStr {
                    if let Some(exp2) = whnf::expand_lit_str(env, tc, cur2) {
                        state = DefEqState::CheckPair { t1: cur1, t2: exp2 };
                        continue;
                    }
                }

                // `Lam`-Eta (always `whnf(infer_type(other)?)` before Eta!).
                if h1.tag == ExprTag::Lam && h2.tag != ExprTag::Lam {
                    state = enter_lam_eta(env, tc, cur1, cur2, &mut stack)?;
                    continue;
                }
                if h2.tag == ExprTag::Lam && h1.tag != ExprTag::Lam {
                    state = enter_lam_eta(env, tc, cur2, cur1, &mut stack)?;
                    continue;
                }

                // Structure-Eta (gated on `ind_meta.structure_eta.can_apply_at_runtime(is_prop(whnf_ty)?)`).
                if let Some(next_state) = enter_structure_eta(env, tc, cur1, cur2, &mut stack)? {
                    state = next_state;
                    continue;
                }

                // Stuck neutral heads (`FVar`, `BVar`, `Proj`, `Const`).
                let (head1, args1) = whnf::unwrap_app_spine(&tc.pool, cur1)?;
                let (head2, args2) = whnf::unwrap_app_spine(&tc.pool, cur2)?;
                if args1.len() != args2.len() {
                    state = DefEqState::Return(false);
                    continue;
                }

                let (Some(nh1), Some(nh2)) = (tc.pool.get_expr(head1), tc.pool.get_expr(head2))
                else {
                    state = DefEqState::Return(false);
                    continue;
                };

                match (nh1.tag, nh2.tag) {
                    (ExprTag::FVar, ExprTag::FVar) | (ExprTag::BVar, ExprTag::BVar)
                        if nh1.a == nh2.a =>
                    {
                        let pairs =
                            build_pairs_cheap_first(&tc.pool, env, tc.decl_cutoff, &args1, &args2);
                        state = enter_and_list(pairs, &mut stack);
                    }
                    (ExprTag::Proj, ExprTag::Proj) if nh1.a == nh2.a && nh1.b == nh2.b => {
                        let e1 = ExprId(nh1.c);
                        let e2 = ExprId(nh2.c);
                        let pairs =
                            build_pairs_cheap_first(&tc.pool, env, tc.decl_cutoff, &args1, &args2);
                        if e1 == e2 {
                            state = enter_and_list(pairs, &mut stack);
                        } else if pairs.is_empty() {
                            state = DefEqState::CheckPair { t1: e1, t2: e2 };
                        } else {
                            stack.push(DefEqFrame::ProjArgsThen { pairs });
                            state = DefEqState::CheckPair { t1: e1, t2: e2 };
                        }
                    }
                    (ExprTag::Const, ExprTag::Const) if nh1.a == nh2.a => {
                        let ls1 = tc
                            .pool
                            .get_const_levels(head1)
                            .ok_or_else(|| KernelError::new("INVALID_EXPR", "invalid Const levels"))?
                            .to_vec();
                        let ls2 = tc
                            .pool
                            .get_const_levels(head2)
                            .ok_or_else(|| KernelError::new("INVALID_EXPR", "invalid Const levels"))?
                            .to_vec();
                        if !tc.pool.levels.is_equiv_slice(&ls1, &ls2) {
                            state = DefEqState::Return(false);
                        } else {
                            let pairs = build_pairs_cheap_first(
                                &tc.pool,
                                env,
                                tc.decl_cutoff,
                                &args1,
                                &args2,
                            );
                            state = enter_and_list(pairs, &mut stack);
                        }
                    }
                    _ => {
                        state = DefEqState::Return(false);
                    }
                }
            }

            DefEqState::Return(res) => {
                let Some(frame) = stack.pop() else {
                    return Ok(res);
                };
                match frame {
                    DefEqFrame::CacheResult { cache_key } => {
                        tc.scratch.defeq_cache.insert(cache_key, res);
                        if res {
                            if let Some(sc) = env.session_cache {
                                if let (Some(c1), Some(c2)) = (
                                    ClosedExprId::try_from_arena(env.arena, ExprId(cache_key.0)),
                                    ClosedExprId::try_from_arena(env.arena, ExprId(cache_key.1)),
                                ) {
                                    sc.insert_defeq_true(c1, c2, tc.current_decl_id);
                                }
                            }
                        }
                        state = DefEqState::Return(res);
                    }
                    DefEqFrame::RestoreCtx { saved_len } => {
                        tc.local_ctx.pop_to(saved_len);
                        state = DefEqState::Return(res);
                    }
                    DefEqFrame::AndList { pairs, idx } => {
                        if !res {
                            state = DefEqState::Return(false);
                        } else if idx + 1 >= pairs.len() {
                            state = DefEqState::CheckPair {
                                t1: pairs[idx].0,
                                t2: pairs[idx].1,
                            };
                        } else {
                            let next = pairs[idx];
                            stack.push(DefEqFrame::AndList {
                                pairs,
                                idx: idx + 1,
                            });
                            state = DefEqState::CheckPair {
                                t1: next.0,
                                t2: next.1,
                            };
                        }
                    }
                    DefEqFrame::DefShortcutArgs {
                        cur1,
                        cur2,
                        h1,
                        h2,
                        pairs,
                        idx,
                    } => {
                        if !res {
                            // Positive-only shortcut missed: fall through to Lazy Delta!
                            state = DefEqState::ContinueLazyDelta { cur1, cur2, h1, h2 };
                        } else if idx >= pairs.len() {
                            state = DefEqState::Return(true);
                        } else {
                            let next = pairs[idx];
                            stack.push(DefEqFrame::DefShortcutArgs {
                                cur1,
                                cur2,
                                h1,
                                h2,
                                pairs,
                                idx: idx + 1,
                            });
                            state = DefEqState::CheckPair {
                                t1: next.0,
                                t2: next.1,
                            };
                        }
                    }
                    DefEqFrame::RecShortcutArgs {
                        t1,
                        t2,
                        pairs,
                        idx,
                    } => {
                        if !res {
                            // Positive-only shortcut missed: fall through to Step 3 (`whnf_core`).
                            state = DefEqState::CheckPairWhnfCore { t1, t2 };
                        } else if idx >= pairs.len() {
                            state = DefEqState::Return(true);
                        } else {
                            let next = pairs[idx];
                            stack.push(DefEqFrame::RecShortcutArgs {
                                t1,
                                t2,
                                pairs,
                                idx: idx + 1,
                            });
                            state = DefEqState::CheckPair {
                                t1: next.0,
                                t2: next.1,
                            };
                        }
                    }
                    DefEqFrame::ForallDom {
                        b1,
                        b2,
                        info,
                        inst_d1,
                        mut fvars_fwd,
                        saved_len,
                    } => {
                        if !res {
                            tc.local_ctx.pop_to(saved_len);
                            state = DefEqState::Return(false);
                        } else {
                            let fv = tc.local_ctx.push_local(inst_d1, info);
                            fvars_fwd.push(tc.pool.mk_fvar(fv));
                            state = DefEqState::ForallLoop {
                                e1: b1,
                                e2: b2,
                                fvars_fwd,
                                saved_len,
                            };
                        }
                    }
                    DefEqFrame::LamDom {
                        b1,
                        b2,
                        info,
                        inst_d1,
                        mut fvars_fwd,
                        saved_len,
                    } => {
                        if !res {
                            tc.local_ctx.pop_to(saved_len);
                            state = DefEqState::Return(false);
                        } else {
                            let fv = tc.local_ctx.push_local(inst_d1, info);
                            fvars_fwd.push(tc.pool.mk_fvar(fv));
                            state = DefEqState::LamLoop {
                                e1: b1,
                                e2: b2,
                                fvars_fwd,
                                saved_len,
                            };
                        }
                    }
                    DefEqFrame::LamEtaDom {
                        dom1,
                        body1,
                        info1,
                        other,
                    } => {
                        if !res {
                            state = DefEqState::Return(false);
                        } else {
                            let saved_len = tc.local_ctx.len();
                            let fv = tc.local_ctx.push_local(dom1, info1);
                            let fv_e = tc.pool.mk_fvar(fv);
                            let lhs = tc.pool.instantiate_bvar0(body1, fv_e);
                            let rhs = tc.pool.mk_app(other, fv_e);
                            stack.push(DefEqFrame::RestoreCtx { saved_len });
                            state = DefEqState::CheckPair { t1: lhs, t2: rhs };
                        }
                    }
                    DefEqFrame::StructEtaType { pairs } => {
                        if !res {
                            state = DefEqState::Return(false);
                        } else {
                            state = enter_and_list(pairs, &mut stack);
                        }
                    }
                    DefEqFrame::ProjArgsThen { pairs } => {
                        if !res {
                            state = DefEqState::Return(false);
                        } else {
                            state = enter_and_list(pairs, &mut stack);
                        }
                    }
                }
            }
        }
    }
}

/// Step 4 structural fast-paths (`==`, `Sort`, `LitNat`, `LitStr`, `ForallE` telescope).
fn try_structural_fast_paths<'a>(
    tc: &mut TcState<'a>,
    e1: ExprId,
    e2: ExprId,
) -> Result<Option<DefEqState>, KernelError> {
    if e1 == e2 {
        return Ok(Some(DefEqState::Return(true)));
    }
    let (Some(h1), Some(h2)) = (tc.pool.get_expr(e1), tc.pool.get_expr(e2)) else {
        return Err(KernelError::new(
            "INVALID_EXPR",
            "ExprId out of bounds in is_def_eq",
        ));
    };
    match (h1.tag, h2.tag) {
        (ExprTag::Sort, ExprTag::Sort) => Ok(Some(DefEqState::Return(
            tc.pool.levels.is_equiv(LevelId(h1.a), LevelId(h2.a)),
        ))),
        (ExprTag::LitNat, ExprTag::LitNat) => Ok(Some(DefEqState::Return(
            tc.pool.get_nat_val(e1) == tc.pool.get_nat_val(e2),
        ))),
        (ExprTag::LitStr, ExprTag::LitStr) => Ok(Some(DefEqState::Return(
            tc.pool.get_str(e1) == tc.pool.get_str(e2),
        ))),
        (ExprTag::ForallE, ExprTag::ForallE) => Ok(Some(DefEqState::ForallLoop {
            e1,
            e2,
            fvars_fwd: Vec::new(),
            saved_len: tc.local_ctx.len(),
        })),
        _ => Ok(None),
    }
}

#[inline]
fn is_prop_cached<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    ty: ExprId,
    prop_cache: &mut FxHashMap<ExprId, bool>,
) -> Result<bool, KernelError> {
    if let Some(&cached) = prop_cache.get(&ty) {
        return Ok(cached);
    }
    let clean = tc.pool.strip_mdata(ty);
    if let Some(hot) = tc.pool.get_expr(clean) {
        if hot.tag == ExprTag::Sort {
            prop_cache.insert(ty, false);
            return Ok(false);
        }
    }
    let res = infer::is_prop(env, tc, ty)?;
    prop_cache.insert(ty, res);
    Ok(res)
}

#[inline]
fn instantiate_with_fwd_fvars(
    pool: &mut ExprPool<'_>,
    expr: ExprId,
    fvars_fwd: &[ExprId],
) -> ExprId {
    if fvars_fwd.is_empty() {
        return expr;
    }
    let Some(hot) = pool.get_expr(expr) else {
        let rev: Vec<ExprId> = fvars_fwd.iter().copied().rev().collect();
        return pool.instantiate_bvars(expr, &rev);
    };
    if hot.loose_bvar_range == 0 {
        return expr;
    }
    if hot.loose_bvar_range == 1 {
        return pool.instantiate_bvar0(expr, *fvars_fwd.last().unwrap());
    }
    let take_n = if hot.loose_bvar_range == u16::MAX {
        fvars_fwd.len()
    } else {
        (hot.loose_bvar_range as usize).min(fvars_fwd.len())
    };
    let rev: Vec<ExprId> = fvars_fwd[fvars_fwd.len() - take_n..]
        .iter()
        .copied()
        .rev()
        .collect();
    pool.instantiate_bvars(expr, &rev)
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

/// Positive-only pre-`whnf_core` structural congruence for same-head `Nat.rec` applications
/// on large numeric majors (`LitNat >= 16`), avoiding `O(2^K)` unrolling into `PProd` / `Nat.below`.
/// Returns `Some(pairs)` to check before reducing `whnf_core`, or `None` to proceed to `whnf_core`.
fn try_rec_shortcut<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    t1: ExprId,
    t2: ExprId,
) -> Result<Option<Vec<(ExprId, ExprId)>>, KernelError> {
    let Some(h1_hot) = tc.pool.get_expr(t1) else {
        return Ok(None);
    };
    let Some(h2_hot) = tc.pool.get_expr(t2) else {
        return Ok(None);
    };
    if h1_hot.tag != ExprTag::App || h2_hot.tag != ExprTag::App {
        return Ok(None);
    }

    let (head1, args1) = whnf::unwrap_app_spine(&tc.pool, t1)?;
    let (head2, args2) = whnf::unwrap_app_spine(&tc.pool, t2)?;
    if args1.len() != args2.len() {
        return Ok(None);
    }

    let (Some(nh1), Some(nh2)) = (tc.pool.get_expr(head1), tc.pool.get_expr(head2)) else {
        return Ok(None);
    };
    if nh1.tag != ExprTag::Const || nh2.tag != ExprTag::Const || nh1.a != nh2.a {
        return Ok(None);
    }

    let rname = NameId(nh1.a);
    let Some(rec) = env.get_rec(tc.decl_cutoff, rname) else {
        return Ok(None);
    };
    if rec.k || rec.all.first().copied() != env.well_known.nat {
        return Ok(None);
    }
    let major_idx =
        (rec.num_params + rec.num_motives + rec.num_minors + rec.num_indices) as usize;
    if major_idx >= args1.len() {
        return Ok(None);
    }
    if !(is_large_lit_nat(&tc.pool, args1[major_idx])
        && is_large_lit_nat(&tc.pool, args2[major_idx]))
    {
        return Ok(None);
    }

    let ls1 = tc
        .pool
        .get_const_levels(head1)
        .ok_or_else(|| KernelError::new("INVALID_EXPR", "invalid Const levels"))?
        .to_vec();
    let ls2 = tc
        .pool
        .get_const_levels(head2)
        .ok_or_else(|| KernelError::new("INVALID_EXPR", "invalid Const levels"))?
        .to_vec();
    if !tc.pool.levels.is_equiv_slice(&ls1, &ls2) {
        return Ok(None);
    }

    let mut major_pair: Option<(ExprId, ExprId)> = None;
    let mut rest_a1: Vec<ExprId> = Vec::new();
    let mut rest_a2: Vec<ExprId> = Vec::new();

    for (i, (&a1, &a2)) in args1.iter().zip(args2.iter()).enumerate() {
        let s1 = tc.pool.strip_mdata(a1);
        let s2 = tc.pool.strip_mdata(a2);
        if s1 == s2 {
            continue;
        }
        let key = if s1.0 <= s2.0 {
            (s1.0, s2.0)
        } else {
            (s2.0, s1.0)
        };
        if tc.scratch.defeq_cache.get(&key) == Some(&true) {
            continue;
        }
        if i == major_idx {
            major_pair = Some((a1, a2));
        } else {
            rest_a1.push(a1);
            rest_a2.push(a2);
        }
    }

    let mut pairs = Vec::with_capacity(1 + rest_a1.len());
    if let Some(mp) = major_pair {
        pairs.push(mp);
    }
    if !rest_a1.is_empty() {
        pairs.extend(build_pairs_cheap_first(
            &tc.pool,
            env,
            tc.decl_cutoff,
            &rest_a1,
            &rest_a2,
        ));
    }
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
fn is_ground_value(env: &KernelEnv<'_>, pool: &ExprPool<'_>, cutoff: u32, e: ExprId) -> bool {
    let clean = pool.strip_mdata(e);
    let Some(hot) = pool.get_expr(clean) else {
        return false;
    };
    match hot.tag {
        ExprTag::Sort | ExprTag::LitNat | ExprTag::LitStr => true,
        ExprTag::Const => env.has_ctor(cutoff, NameId(hot.a)),
        _ => false,
    }
}

/// Strictly cheap expressions for pre-unfold arg shortcuts:
/// contains NO `Definition` (not even `Abbrev` or native `Nat` ops), NO `Theorem`,
/// NO `Lam`/`ForallE`/`LetE`, and at most 16 AST nodes.
fn is_truly_cheap_expr(
    pool: &ExprPool<'_>,
    env: &KernelEnv<'_>,
    cutoff: u32,
    root: ExprId,
) -> bool {
    let mut stack = vec![root];
    let mut budget = 16usize;
    while let Some(id) = stack.pop() {
        if budget == 0 {
            return false;
        }
        budget -= 1;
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
                stack.push(ExprId(hot.b));
                stack.push(ExprId(hot.a));
            }
            ExprTag::Proj => {
                stack.push(ExprId(hot.c));
            }
            ExprTag::Lam | ExprTag::ForallE | ExprTag::LetE | ExprTag::MData => return false,
        }
    }
    true
}

/// Reducibility priority for Lazy Delta:
/// `Abbrev` > `Regular(h)` descending `h` > `Definition(Opaque)` > `Theorem`.
/// Returns `None` for `Decl::Opaque`, `Decl::Axiom`, `Inductive`, `Constructor`, `Recursor`, `Quot`, non-`Const`.
#[inline]
fn delta_priority(
    env: &KernelEnv<'_>,
    pool: &ExprPool<'_>,
    cutoff: u32,
    head: ExprId,
) -> Option<(u8, u32)> {
    let hot = pool.get_expr(head)?;
    if hot.tag != ExprTag::Const {
        return None;
    }
    let name = NameId(hot.a);
    let did = env.get_registered(cutoff, name)?;
    match env.arena.get_decl(did) {
        Decl::Definition {
            hints,
            safety: DefinitionSafety::Safe,
            ..
        } => match hints {
            ReducibilityHints::Abbrev => Some((3, u32::MAX)),
            ReducibilityHints::Regular(h) => Some((2, *h)),
            ReducibilityHints::Opaque => Some((1, 0)),
        },
        Decl::Theorem { .. } => Some((0, 0)),
        _ => None,
    }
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

fn build_pairs_cheap_first(
    pool: &ExprPool<'_>,
    env: &KernelEnv<'_>,
    cutoff: u32,
    args1: &[ExprId],
    args2: &[ExprId],
) -> Vec<(ExprId, ExprId)> {
    debug_assert_eq!(args1.len(), args2.len());
    if args1.is_empty() {
        return Vec::new();
    }
    if args1.len() == 1 {
        let s1 = pool.strip_mdata(args1[0]);
        let s2 = pool.strip_mdata(args2[0]);
        return if s1 == s2 {
            Vec::new()
        } else {
            vec![(args1[0], args2[0])]
        };
    }

    let mut weighted: Vec<(u8, usize)> = Vec::with_capacity(args1.len());
    for (i, (&a1, &a2)) in args1.iter().zip(args2.iter()).enumerate() {
        let s1 = pool.strip_mdata(a1);
        let s2 = pool.strip_mdata(a2);
        if s1 == s2 {
            continue;
        }
        let w1 = expr_cheapness(pool, env, cutoff, s1);
        let w2 = expr_cheapness(pool, env, cutoff, s2);
        let weight = if w1 == 1 && w2 == 1 {
            1
        } else if w1 == 1 || w2 == 1 {
            2
        } else {
            w1.max(w2)
        };
        weighted.push((weight, i));
    }
    weighted.sort_unstable_by_key(|&(w, i)| (w, i));
    weighted
        .into_iter()
        .map(|(_, i)| (args1[i], args2[i]))
        .collect()
}

fn try_lit_nat_vs_expr<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    lit_expr: ExprId,
    mut other: ExprId,
) -> Result<Option<DefEqState>, KernelError> {
    let Some(mut n) = tc.pool.get_nat_val(lit_expr) else {
        return Ok(None);
    };
    let mut peeled = false;
    loop {
        let (head, args) = whnf::unwrap_app_spine(&tc.pool, other)?;
        let Some(hhot) = tc.pool.get_expr(head) else {
            break;
        };
        if hhot.tag != ExprTag::Const {
            break;
        }
        let cname = NameId(hhot.a);
        if Some(cname) == env.well_known.nat_zero && args.is_empty() {
            return Ok(Some(DefEqState::Return(n.is_zero())));
        }
        if Some(cname) == env.well_known.nat_succ && args.len() == 1 {
            if n.is_zero() {
                return Ok(Some(DefEqState::Return(false)));
            }
            n = n.pred();
            other = args[0];
            peeled = true;
            continue;
        }
        break;
    }
    if peeled {
        let pred = tc.pool.mk_nat(n);
        Ok(Some(DefEqState::CheckPair {
            t1: pred,
            t2: other,
        }))
    } else {
        Ok(None)
    }
}

fn enter_lam_eta<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    lam_expr: ExprId,
    other: ExprId,
    stack: &mut Vec<DefEqFrame>,
) -> Result<DefEqState, KernelError> {
    let Some(lhot) = tc.pool.get_expr(lam_expr) else {
        return Ok(DefEqState::Return(false));
    };
    let dom1 = ExprId(lhot.a);
    let body1 = ExprId(lhot.b);
    let info1 = tc
        .pool
        .get_binder(lam_expr)
        .unwrap_or(ColdBinder {
            name: NameId::ANONYMOUS,
            info: BinderInfo::Default,
        })
        .info;

    // Always `whnf(infer_type(other)?)` before Eta (`eta-ctor-alias`!).
    let other_ty = infer::infer_type(env, tc, other)?;
    let other_ty_w = whnf::whnf(env, tc, other_ty)?;
    let other_ty_whnf = tc.pool.strip_mdata(other_ty_w);
    let Some(ohot) = tc.pool.get_expr(other_ty_whnf) else {
        return Ok(DefEqState::Return(false));
    };
    if ohot.tag != ExprTag::ForallE {
        return Ok(DefEqState::Return(false));
    }
    let dom2 = ExprId(ohot.a);

    if tc.pool.strip_mdata(dom1) == tc.pool.strip_mdata(dom2) {
        let saved_len = tc.local_ctx.len();
        let fv = tc.local_ctx.push_local(dom1, info1);
        let fv_e = tc.pool.mk_fvar(fv);
        let lhs = tc.pool.instantiate_bvar0(body1, fv_e);
        let rhs = tc.pool.mk_app(other, fv_e);
        stack.push(DefEqFrame::RestoreCtx { saved_len });
        Ok(DefEqState::CheckPair { t1: lhs, t2: rhs })
    } else {
        stack.push(DefEqFrame::LamEtaDom {
            dom1,
            body1,
            info1,
            other,
        });
        Ok(DefEqState::CheckPair { t1: dom1, t2: dom2 })
    }
}

fn try_struct_ctor_app(
    pool: &ExprPool<'_>,
    env: &KernelEnv<'_>,
    cutoff: u32,
    e: ExprId,
) -> Result<Option<(NameId, Vec<ExprId>)>, KernelError> {
    let (h, args) = whnf::unwrap_app_spine(pool, e)?;
    let Some(hh) = pool.get_expr(h) else {
        return Ok(None);
    };
    if hh.tag != ExprTag::Const {
        return Ok(None);
    }
    let cname = NameId(hh.a);
    let Some(ctor) = env.get_ctor(cutoff, cname) else {
        return Ok(None);
    };
    let Some(ind_meta) = env.get_ind_meta(cutoff, ctor.indep_ind) else {
        return Ok(None);
    };
    if !ind_meta.structure_eta.eligible
        || ind_meta.structure_eta.is_unit_like
        || ind_meta.structure_eta.ctor_name != Some(cname)
        || args.len() != (ind_meta.structure_eta.num_params + ind_meta.structure_eta.num_fields) as usize
    {
        return Ok(None);
    }
    Ok(Some((ctor.indep_ind, args)))
}

fn enter_structure_eta<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    cur1: ExprId,
    cur2: ExprId,
    stack: &mut Vec<DefEqFrame>,
) -> Result<Option<DefEqState>, KernelError> {
    // Fast-path: check constructor shape before calling `infer_type` / `whnf` / `is_prop`!
    let c1 = try_struct_ctor_app(&tc.pool, env, tc.decl_cutoff, cur1)?;
    let c2 = try_struct_ctor_app(&tc.pool, env, tc.decl_cutoff, cur2)?;

    if let Some((ind_name, ctor_args, non_ctor)) = match (c1, c2) {
        (Some((i1, args1)), None) => Some((i1, args1, cur2)),
        (None, Some((i2, args2))) => Some((i2, args2, cur1)),
        (Some(_), Some(_)) => return Ok(None),
        (None, None) => None,
    } {
        let ty1 = infer::infer_type(env, tc, cur1)?;
        let ty1_w = whnf::whnf(env, tc, ty1)?;
        let ty1_whnf = tc.pool.strip_mdata(ty1_w);
        let (th1, targs1) = whnf::unwrap_app_spine(&tc.pool, ty1_whnf)?;
        let Some(thot1) = tc.pool.get_expr(th1) else {
            return Ok(None);
        };
        if thot1.tag != ExprTag::Const || NameId(thot1.a) != ind_name {
            return Ok(None);
        }
        let Some(ind_meta) = env.get_ind_meta(tc.decl_cutoff, ind_name) else {
            return Ok(None);
        };
        if targs1.len() != ind_meta.num_params as usize {
            return Ok(None);
        }
        let inst_is_prop = infer::is_prop(env, tc, ty1_whnf)?;
        if !ind_meta.structure_eta.can_apply_at_runtime(inst_is_prop) {
            return Ok(None);
        }

        let np = ind_meta.structure_eta.num_params as usize;
        let nf = ind_meta.structure_eta.num_fields as usize;
        let mut rhs_projs = Vec::with_capacity(nf);
        for i in 0..nf {
            rhs_projs.push(tc.pool.mk_proj(ind_name, i as u32, non_ctor));
        }
        let pairs = build_pairs_cheap_first(
            &tc.pool,
            env,
            tc.decl_cutoff,
            &ctor_args[np..np + nf],
            &rhs_projs,
        );

        let ty2 = infer::infer_type(env, tc, cur2)?;
        let ty2_w = whnf::whnf(env, tc, ty2)?;
        let ty2_whnf = tc.pool.strip_mdata(ty2_w);
        if ty1_whnf == ty2_whnf {
            return Ok(Some(enter_and_list(pairs, stack)));
        } else {
            stack.push(DefEqFrame::StructEtaType { pairs });
            return Ok(Some(DefEqState::CheckPair {
                t1: ty1_whnf,
                t2: ty2_whnf,
            }));
        }
    }

    // Unit-like (`is_unit_like == true`) 0-field structures:
    // Skip `infer_type` immediately for `Sort`/`Lam`/`ForallE`/`LitNat`/`LitStr`.
    if let Some(h1) = tc.pool.get_expr(cur1) {
        if matches!(
            h1.tag,
            ExprTag::Sort | ExprTag::Lam | ExprTag::ForallE | ExprTag::LitNat | ExprTag::LitStr
        ) {
            return Ok(None);
        }
    }
    let ty1 = infer::infer_type(env, tc, cur1)?;
    let ty1_clean = tc.pool.strip_mdata(ty1);
    // Avoid `whnf` when `ty1` is already visibly a non-unit-like inductive / Sort / ForallE / Axiom.
    let (raw_th, _) = whnf::unwrap_app_spine(&tc.pool, ty1_clean)?;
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
    let (th1, targs1) = whnf::unwrap_app_spine(&tc.pool, ty1_whnf)?;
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
        || targs1.len() != ind_meta.num_params as usize
    {
        return Ok(None);
    }
    let inst_is_prop = infer::is_prop(env, tc, ty1_whnf)?;
    if !ind_meta.structure_eta.can_apply_at_runtime(inst_is_prop) {
        return Ok(None);
    }
    let ty2 = infer::infer_type(env, tc, cur2)?;
    let ty2_w = whnf::whnf(env, tc, ty2)?;
    let ty2_whnf = tc.pool.strip_mdata(ty2_w);
    Ok(Some(DefEqState::CheckPair {
        t1: ty1_whnf,
        t2: ty2_whnf,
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
}
