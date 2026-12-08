//! Lazy NbE Evaluator & Explicit-Stack WHNF (zero OS stack overflow).
//! OWNER: Role 2 (`nbe-defeq`).

use rustc_hash::FxHashMap;

use crate::arena::intern::NativeNatBinOp;
use crate::kernel::expr_pool::ExprPool;
use crate::kernel::nat_fast::NatVal;
use crate::kernel::{defeq, infer, ExprStore, KernelEnv, TcState};
use crate::sched::ClosedExprId;
use crate::types::{
    expr_flags, BinderInfo, ColdBinder, Decl, DefinitionSafety, EnvId, ExprId, ExprTag, FVarId,
    KernelError, LevelId, NameId, RecursorInfo, ReducibilityHints, SpineId, ValId,
};

const EMPTY_ENV: EnvId = EnvId(u32::MAX);
const EMPTY_SPINE: SpineId = SpineId(u32::MAX);
const EMPTY_LEVEL_SLICE: LevelSliceRef = LevelSliceRef { start: 0, len: 0 };

/// Reference to a slice of `LevelId`s stored in `ScratchArena::level_buf`.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub struct LevelSliceRef {
    pub start: u32,
    pub len: u32,
}

#[derive(Clone, Debug)]
pub enum NbeVal {
    Sort(LevelId),
    Lam {
        binder_name: NameId,
        binder_info: BinderInfo,
        domain_ty: ExprId,
        body: ExprId,
        env: EnvId,
        level_params: LevelSliceRef,
        level_args: LevelSliceRef,
    },
    Pi {
        binder_name: NameId,
        binder_info: BinderInfo,
        domain_ty: ExprId,
        body: ExprId,
        env: EnvId,
        level_params: LevelSliceRef,
        level_args: LevelSliceRef,
    },
    ConstLazy {
        name: NameId,
        levels: LevelSliceRef,
        spine: SpineId,
    },
    NeutralFVar {
        fvar: FVarId,
        spine: SpineId,
    },
    /// Loose BVar relative to NbE closure env (`idx >= env.len()`), needed when `oracle.whnf`
    /// reduces open constructor field types inside `check_arg_positivity`.
    NeutralBVar {
        idx: u32,
        spine: SpineId,
    },
    NeutralProj {
        struct_name: NameId,
        field_idx: u32,
        struct_val: ValId,
        spine: SpineId,
    },
    LitNat(NatVal),
    LitStr(ExprId),
    Thunk {
        expr: ExprId,
        env: EnvId,
        level_params: LevelSliceRef,
        level_args: LevelSliceRef,
    },
}

#[derive(Clone, Debug, Default)]
pub struct NbeEnvFrame {
    pub val: ValId,
    pub prev: EnvId,
    pub len: u32,
}

#[derive(Clone, Debug, Default)]
pub struct NbeSpine {
    pub arg: ValId,
    pub prev: SpineId,
}

#[inline]
fn eval_and_readback_with_rollback<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    mode: DeltaMode,
    e: ExprId,
) -> Result<ExprId, KernelError> {
    eval_and_readback_with_rollback_impl(env, tc, mode, e, false)
}

#[inline]
fn eval_and_readback_with_rollback_impl<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    mode: DeltaMode,
    e: ExprId,
    force_root_proj: bool,
) -> Result<ExprId, KernelError> {
    let nbe_mark = tc.nbe.mark();
    let level_mark = tc.scratch.level_buf.len();
    let res = match eval_to_val(env, tc, mode, e, force_root_proj) {
        Ok(val_id) => readback_val(env, tc, val_id),
        Err(err) => Err(err),
    };
    tc.nbe.rollback(nbe_mark);
    tc.scratch.level_buf.truncate(level_mark);
    res
}

/// Zero-allocation fast-path check: returns `Some(strip_mdata(e))` ONLY when `e` is
/// guaranteed to be returned unchanged by `eval_to_val` + `readback_val` under `mode`.
#[inline]
fn is_already_whnf_fast<'a>(
    env: &KernelEnv<'a>,
    tc: &TcState<'a>,
    mode: DeltaMode,
    e: ExprId,
) -> Option<ExprId> {
    let clean = tc.pool.strip_mdata(e);
    let mut cur = clean;
    let mut spine_len: u32 = 0;
    let max_steps = tc.pool.arena.expr_hot.len() + tc.pool.scratch_len() + 4;
    for _ in 0..max_steps {
        let hot = tc.pool.get_expr(cur)?;
        match hot.tag {
            ExprTag::Sort | ExprTag::Lam | ExprTag::ForallE | ExprTag::LitStr => {
                return if spine_len == 0 { Some(clean) } else { None };
            }
            ExprTag::LitNat => {
                if spine_len == 0 && (hot.c == 0 || tc.pool.get_bignat(cur).is_some()) {
                    return Some(clean);
                }
                return None;
            }
            ExprTag::BVar => return Some(clean),
            ExprTag::FVar => {
                return if tc
                    .local_ctx
                    .get(FVarId(hot.a))
                    .is_none_or(|d| d.val.is_none())
                {
                    Some(clean)
                } else {
                    None
                };
            }
            ExprTag::App => {
                cur = ExprId(hot.a);
                spine_len += 1;
            }
            ExprTag::Const => {
                tc.pool.get_const_levels(cur)?;
                let name = NameId(hot.a);
                if Some(name) == env.well_known.nat_succ
                    && spine_len >= 1
                    && env.is_registered(tc.decl_cutoff, name)
                {
                    return None;
                }
                if env.well_known.nat_bin_op(name).is_some()
                    && spine_len >= 2
                    && env.is_registered(tc.decl_cutoff, name)
                {
                    return None;
                }
                if env.quot_ctor(tc.decl_cutoff).is_some()
                    && ((env.quot_lift(tc.decl_cutoff) == Some(name) && spine_len >= 6)
                        || (env.quot_ind(tc.decl_cutoff) == Some(name) && spine_len >= 5))
                {
                    return None;
                }
                if let Some(rec) = env.get_rec(tc.decl_cutoff, name) {
                    let major_idx = (rec.num_params as usize)
                        + (rec.num_motives as usize)
                        + (rec.num_minors as usize)
                        + (rec.num_indices as usize);
                    if (spine_len as usize) > major_idx {
                        return None;
                    }
                }
                if mode != DeltaMode::Off {
                    if let Some(decl_id) = env.get_registered(tc.decl_cutoff, name) {
                        match env.arena.get_decl(decl_id) {
                            Decl::Definition {
                                hints,
                                safety: DefinitionSafety::Safe,
                                ..
                            } if mode == DeltaMode::Full
                                || matches!(hints, ReducibilityHints::Abbrev) =>
                            {
                                return None;
                            }
                            Decl::Theorem { .. } if mode == DeltaMode::Full => {
                                return None;
                            }
                            _ => {}
                        }
                    }
                }
                return Some(clean);
            }
            ExprTag::LetE | ExprTag::Proj | ExprTag::MData => return None,
        }
    }
    None
}

/// Fast direct head-beta / zeta reduction when the peeled body head is already in WHNF under `mode`,
/// avoiding `NbeVal` closure, `readback_val`, `FxHashMap`, and `subst_levels` allocations for common
/// `(fun _ => PProd ... ) arg` / `(fun _ => Sort _) arg` redexes.
fn try_fast_beta_whnf<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    mode: DeltaMode,
    mut cur: ExprId,
) -> Option<ExprId> {
    let mut did_step = false;
    for _ in 0..8 {
        let clean = tc.pool.strip_mdata(cur);
        let hot = tc.pool.get_expr(clean)?;
        if hot.tag == ExprTag::App {
            let Ok((head, args)) = unwrap_app_spine(&tc.pool, clean) else {
                return if did_step { Some(cur) } else { None };
            };
            let hhot = tc.pool.get_expr(head)?;
            if hhot.tag != ExprTag::Lam {
                return if did_step {
                    is_already_whnf_fast(env, tc, mode, cur)
                } else {
                    None
                };
            }
            let mut body = head;
            let mut peeled = 0usize;
            while peeled < args.len() {
                let bh = tc.pool.get_expr(tc.pool.strip_mdata(body))?;
                if bh.tag == ExprTag::Lam {
                    body = ExprId(bh.b);
                    peeled += 1;
                } else {
                    break;
                }
            }
            let rem = &args[peeled..];
            if !is_body_head_guaranteed_whnf(env, tc, mode, body, rem.len()) {
                return if did_step {
                    is_already_whnf_fast(env, tc, mode, cur)
                } else {
                    None
                };
            }
            let inst = if peeled == 1 {
                tc.pool.instantiate_bvar0(body, args[0])
            } else {
                let rev: Vec<ExprId> = args[..peeled].iter().copied().rev().collect();
                tc.pool.instantiate_bvars(body, &rev)
            };
            let mut next = inst;
            for &a in rem {
                next = tc.pool.mk_app(next, a);
            }
            cur = next;
            did_step = true;
        } else if hot.tag == ExprTag::LetE {
            let val = ExprId(hot.b);
            let body = ExprId(hot.c);
            if !is_body_head_guaranteed_whnf(env, tc, mode, body, 0) {
                return if did_step {
                    is_already_whnf_fast(env, tc, mode, cur)
                } else {
                    None
                };
            }
            cur = tc.pool.instantiate_bvar0(body, val);
            did_step = true;
        } else {
            return if did_step {
                is_already_whnf_fast(env, tc, mode, cur)
            } else {
                None
            };
        }
    }
    if did_step {
        is_already_whnf_fast(env, tc, mode, cur)
    } else {
        None
    }
}

/// Checks if `e` applied to `extra_spine_len` trailing arguments is guaranteed in WHNF WITHOUT
/// ever forcing a substituted `BVar` at its spine head (so NbE sharing via `MemoThunk` is preserved).
#[inline]
fn is_body_head_guaranteed_whnf(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    mode: DeltaMode,
    e: ExprId,
    extra_spine_len: usize,
) -> bool {
    let mut cur = tc.pool.strip_mdata(e);
    let mut spine_len = extra_spine_len;
    let max_steps = 64usize;
    for _ in 0..max_steps {
        let Some(hot) = tc.pool.get_expr(cur) else {
            return false;
        };
        match hot.tag {
            ExprTag::Sort | ExprTag::Lam | ExprTag::ForallE | ExprTag::LitStr => {
                return spine_len == 0;
            }
            ExprTag::LitNat => {
                return spine_len == 0 && (hot.c == 0 || tc.pool.get_bignat(cur).is_some());
            }
            ExprTag::BVar | ExprTag::LetE | ExprTag::Proj | ExprTag::MData => return false,
            ExprTag::FVar => {
                return tc
                    .local_ctx
                    .get(FVarId(hot.a))
                    .is_none_or(|d| d.val.is_none());
            }
            ExprTag::App => {
                cur = tc.pool.strip_mdata(ExprId(hot.a));
                spine_len += 1;
            }
            ExprTag::Const => {
                if tc.pool.get_const_levels(cur).is_none() {
                    return false;
                }
                let name = NameId(hot.a);
                if Some(name) == env.well_known.nat_succ
                    && spine_len >= 1
                    && env.is_registered(tc.decl_cutoff, name)
                {
                    return false;
                }
                if env.well_known.nat_bin_op(name).is_some()
                    && spine_len >= 2
                    && env.is_registered(tc.decl_cutoff, name)
                {
                    return false;
                }
                if env.quot_ctor(tc.decl_cutoff).is_some()
                    && ((env.quot_lift(tc.decl_cutoff) == Some(name) && spine_len >= 6)
                        || (env.quot_ind(tc.decl_cutoff) == Some(name) && spine_len >= 5))
                {
                    return false;
                }
                if let Some(rec) = env.get_rec(tc.decl_cutoff, name) {
                    let major_idx = (rec.num_params as usize)
                        + (rec.num_motives as usize)
                        + (rec.num_minors as usize)
                        + (rec.num_indices as usize);
                    if spine_len > major_idx {
                        return false;
                    }
                }
                if mode != DeltaMode::Off {
                    if let Some(decl_id) = env.get_registered(tc.decl_cutoff, name) {
                        match env.arena.get_decl(decl_id) {
                            Decl::Definition {
                                hints,
                                safety: DefinitionSafety::Safe,
                                ..
                            } if mode == DeltaMode::Full
                                || matches!(hints, ReducibilityHints::Abbrev) =>
                            {
                                return false;
                            }
                            Decl::Theorem { .. } if mode == DeltaMode::Full => {
                                return false;
                            }
                            _ => {}
                        }
                    }
                }
                return true;
            }
        }
    }
    false
}

/// Full Weak Head Normal Form reduction:
/// beta, zeta (including let-`FVar`s), delta (`Definition`/`Theorem` with dead-arg skipping),
/// iota (including K-like), `Quot`, `Proj` (including `LitStr`), 1+14 native `Nat`, `Nat.succ(LitNat)`.
///
/// Results are memoized in `tc.scratch.whnf_cache` (which MUST ONLY hold full `whnf` results).
pub fn whnf<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    e: ExprId,
) -> Result<ExprId, KernelError> {
    if let Some(fast) = is_already_whnf_fast(env, tc, DeltaMode::Full, e) {
        return Ok(fast);
    }
    if let Some(&cached) = tc.scratch.whnf_cache.get(&e.0) {
        return Ok(ExprId(cached));
    }
    let session_key = env.session_cache.and_then(|sc| {
        let ce = ClosedExprId::try_from_arena(env.arena, e)?;
        let hot = env.arena.get_expr(e);
        if (hot.flags & expr_flags::HAS_LEVEL_PARAM) == 0 && hot.tag != ExprTag::LitStr {
            Some((sc, ce))
        } else {
            None
        }
    });
    if let Some((sc, ce)) = session_key {
        if let Some(hit) = sc.get_whnf(ce, tc.current_decl_id) {
            let hit_id = hit.expr_id();
            tc.scratch.whnf_cache.insert(e.0, hit_id.0);
            return Ok(hit_id);
        }
    }
    if let Some(beta_fast) = try_fast_beta_whnf(env, tc, DeltaMode::Full, e) {
        tc.scratch.whnf_cache.insert(e.0, beta_fast.0);
        return Ok(beta_fast);
    }
    let res = eval_and_readback_with_rollback(env, tc, DeltaMode::Full, e)?;
    tc.scratch.whnf_cache.insert(e.0, res.0);
    if let Some((sc, ce)) = session_key {
        if res != e {
            if let Some(cres) = ClosedExprId::try_from_arena(env.arena, res) {
                sc.insert_whnf(ce, cres, tc.current_decl_id);
            }
        }
    }
    Ok(res)
}

/// Core Weak Head Normal Form reduction (NO head delta unfolding of `Definition`/`Theorem`):
/// performs beta, zeta (including let-`FVar`s), iota (including K-like), `Quot`, `Proj`,
/// 1+14 native `Nat`, and `Nat.succ(LitNat)`.
///
/// NEVER reads or writes `tc.scratch.whnf_cache`.
pub fn whnf_core<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    e: ExprId,
) -> Result<ExprId, KernelError> {
    if let Some(fast) = is_already_whnf_fast(env, tc, DeltaMode::Off, e) {
        return Ok(fast);
    }
    if let Some(beta_fast) = try_fast_beta_whnf(env, tc, DeltaMode::Off, e) {
        return Ok(beta_fast);
    }
    eval_and_readback_with_rollback(env, tc, DeltaMode::Off, e)
}

/// Abbrev-only Weak Head Normal Form reduction:
/// unfolds ONLY `ReducibilityHints::Abbrev` definitions (plus beta/zeta/iota/Quot/Proj/Nat),
/// keeping `Regular`/`Opaque` definitions and `Theorem`s un-unfolded.
///
/// NEVER reads or writes `tc.scratch.whnf_cache`.
pub fn whnf_abbrev<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    e: ExprId,
) -> Result<ExprId, KernelError> {
    if let Some(fast) = is_already_whnf_fast(env, tc, DeltaMode::AbbrevStrict, e) {
        return Ok(fast);
    }
    eval_and_readback_with_rollback(env, tc, DeltaMode::AbbrevStrict, e)
}

/// Core WHNF reduction with a caller-scoped local cache (separate from `whnf_cache`).
pub(crate) fn whnf_core_cached<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    e: ExprId,
    core_cache: &mut FxHashMap<ExprId, ExprId>,
) -> Result<ExprId, KernelError> {
    if let Some(fast) = is_already_whnf_fast(env, tc, DeltaMode::Off, e) {
        return Ok(fast);
    }
    if let Some(&cached) = core_cache.get(&e) {
        return Ok(cached);
    }
    if let Some(beta_fast) = try_fast_beta_whnf(env, tc, DeltaMode::Off, e) {
        core_cache.insert(e, beta_fast);
        return Ok(beta_fast);
    }
    let res = eval_and_readback_with_rollback(env, tc, DeltaMode::Off, e)?;
    core_cache.insert(e, res);
    Ok(res)
}

/// Reduce a root `Proj` head one projection step: evaluates the projected struct
/// expression under `DeltaMode::Full` so `Proj` extracts its field, then resumes
/// in `DeltaMode::Off` so the extracted field (e.g. `Nat.add`) is NOT unfolded.
pub(crate) fn whnf_proj_one_step<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    e: ExprId,
) -> Result<ExprId, KernelError> {
    if let Some(fast) = is_already_whnf_fast(env, tc, DeltaMode::Off, e) {
        return Ok(fast);
    }
    eval_and_readback_with_rollback_impl(env, tc, DeltaMode::Off, e, true)
}

/// Single delta-unfolding step for `Decl::Definition` or `Decl::Theorem` heads.
/// Never unfolds `Decl::Opaque`, `Decl::Axiom`, `Constructor`, `Inductive`, `Recursor`, or `Quot`.
/// Uses `DeclMeta::used_args` / `lam_arity` to peel leading lambdas and skip dead arguments.
pub fn unfold_definition_step<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    e: ExprId,
) -> Result<Option<ExprId>, KernelError> {
    let (head, args) = unwrap_app_spine(&tc.pool, e)?;
    let Some(hot) = tc.pool.get_expr(head) else {
        return Err(KernelError::new(
            "INVALID_EXPR",
            format!("ExprId({}) out of bounds", head.0),
        ));
    };
    if hot.tag != ExprTag::Const {
        return Ok(None);
    }

    let name = NameId(hot.a);
    let Some(decl_id) = env.get_registered(tc.decl_cutoff, name) else {
        return Ok(None);
    };

    let (level_params, val) = match env.arena.get_decl(decl_id) {
        Decl::Definition {
            level_params,
            val,
            safety: DefinitionSafety::Safe,
            ..
        } => (level_params.as_ref(), *val),
        Decl::Theorem {
            level_params, val, ..
        } => (level_params.as_ref(), *val),
        _ => return Ok(None),
    };

    let ls = tc
        .pool
        .get_const_levels(head)
        .ok_or_else(|| KernelError::new("INVALID_EXPR", "invalid Const level slice"))?
        .to_vec();
    if ls.len() != level_params.len() {
        return Err(KernelError::new(
            "CONST_LEVEL_ARITY",
            format!(
                "constant {} expects {} universe args, got {}",
                env.arena.format_name(name),
                level_params.len(),
                ls.len()
            ),
        ));
    }

    if args.is_empty() {
        return Ok(Some(tc.pool.subst_levels(val, level_params, &ls)));
    }

    let meta = env.arena.get_decl_meta(decl_id);
    let tracked = (meta.lam_arity as usize).min(64);

    if tracked > 0 && args.len() >= tracked {
        let mut body = tc.pool.strip_mdata(val);
        let mut peeled = 0usize;
        while peeled < tracked {
            let bhot = tc.pool.get_expr(body).ok_or_else(|| {
                KernelError::new("INVALID_EXPR", "invalid ExprId in definition body")
            })?;
            if bhot.tag == ExprTag::Lam {
                body = tc.pool.strip_mdata(ExprId(bhot.b));
                peeled += 1;
            } else {
                break;
            }
        }
        if peeled == tracked {
            let inst_body = tc.pool.subst_levels(body, level_params, &ls);
            // `#0` corresponds to `args[tracked - 1]`, `#(tracked - 1)` to `args[0]`.
            let mut rev_args: Vec<ExprId> = Vec::with_capacity(tracked);
            let dummy_unused = tc.pool.mk_sort(LevelId::ZERO);
            for i in (0..tracked).rev() {
                if ((meta.used_args >> i) & 1) == 0 {
                    rev_args.push(dummy_unused);
                } else {
                    rev_args.push(args[i]);
                }
            }
            let mut res = tc.pool.instantiate_bvars(inst_body, &rev_args);
            for &extra in &args[tracked..] {
                res = tc.pool.mk_app(res, extra);
            }
            return Ok(Some(res));
        }
    }

    let mut res = tc.pool.subst_levels(val, level_params, &ls);
    for &arg in &args {
        res = tc.pool.mk_app(res, arg);
    }
    Ok(Some(res))
}

// ============================================================================
// Level Slice Helpers on `ScratchArena::level_buf`
// ============================================================================

#[inline]
fn push_level_slice(buf: &mut Vec<LevelId>, levels: &[LevelId]) -> LevelSliceRef {
    if levels.is_empty() {
        return EMPTY_LEVEL_SLICE;
    }
    let start = u32::try_from(buf.len()).expect("ScratchArena::level_buf overflow");
    let len = u32::try_from(levels.len()).expect("LevelSliceRef length overflow");
    buf.extend_from_slice(levels);
    LevelSliceRef { start, len }
}

#[inline]
fn push_name_slice_as_levels(buf: &mut Vec<LevelId>, names: &[NameId]) -> LevelSliceRef {
    if names.is_empty() {
        return EMPTY_LEVEL_SLICE;
    }
    let start = u32::try_from(buf.len()).expect("ScratchArena::level_buf overflow");
    let len = u32::try_from(names.len()).expect("LevelSliceRef length overflow");
    for &n in names {
        buf.push(LevelId(n.0));
    }
    LevelSliceRef { start, len }
}

#[inline]
fn get_level_slice(buf: &[LevelId], slice: LevelSliceRef) -> &[LevelId] {
    if slice.len == 0 {
        return &[];
    }
    let s = slice.start as usize;
    &buf[s..s + slice.len as usize]
}

fn subst_level_with_ref(
    pool: &mut ExprPool<'_>,
    level_buf: &[LevelId],
    lvl: LevelId,
    lp: LevelSliceRef,
    la: LevelSliceRef,
) -> LevelId {
    if lp.len == 0 || la.len == 0 {
        return lvl;
    }
    let p_slice = get_level_slice(level_buf, lp);
    let a_slice = get_level_slice(level_buf, la);
    let mut params: Vec<NameId> = Vec::with_capacity(p_slice.len());
    for &l in p_slice {
        params.push(NameId(l.0));
    }
    let args = a_slice.to_vec();
    pool.levels.instantiate_level_params(lvl, &params, &args)
}

// ============================================================================
// Iterative Explicit-Stack NbE Evaluator
// ============================================================================

#[derive(Copy, Clone)]
enum QuotRedKind {
    Lift,
    Ind,
}

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
enum DeltaMode {
    Off,
    AbbrevNat,
    AbbrevStrict,
    Full,
}

enum WhnfFrame {
    MemoThunk {
        thunk_val: ValId,
        spine: SpineId,
        spine_len: u32,
        prev_delta: DeltaMode,
    },
    MemoFVar {
        fvar: FVarId,
        delta_used: DeltaMode,
        spine: SpineId,
        spine_len: u32,
    },
    MemoClosedExpr {
        expr: ExprId,
        delta_used: DeltaMode,
        spine: SpineId,
        spine_len: u32,
    },
    ReduceProj {
        struct_name: NameId,
        field_idx: u32,
        spine: SpineId,
        spine_len: u32,
        prev_delta: DeltaMode,
    },
    NatSucc {
        const_ls: LevelSliceRef,
        trailing: Vec<ValId>,
        prev_delta: DeltaMode,
    },
    NatBinOp1 {
        op: NativeNatBinOp,
        name: NameId,
        const_ls: LevelSliceRef,
        other_arg: ValId,
        arg1_first: bool,
        trailing: Vec<ValId>,
        prev_delta: DeltaMode,
    },
    NatBinOp2 {
        op: NativeNatBinOp,
        name: NameId,
        const_ls: LevelSliceRef,
        first_n: NatVal,
        first_val: ValId,
        arg1_first: bool,
        trailing: Vec<ValId>,
        prev_delta: DeltaMode,
    },
    QuotReduce {
        kind: QuotRedKind,
        name: NameId,
        const_ls: LevelSliceRef,
        args: Vec<ValId>,
        prev_delta: DeltaMode,
    },
    RecursorMajor {
        name: NameId,
        const_ls: LevelSliceRef,
        args: Vec<ValId>,
        major_idx: usize,
        prev_delta: DeltaMode,
    },
    StringExpandRec {
        rec_name: NameId,
        const_ls: LevelSliceRef,
        args: Vec<ValId>,
        major_idx: usize,
        prev_delta: DeltaMode,
    },
    StringExpandProj {
        struct_name: NameId,
        field_idx: u32,
        spine: SpineId,
        spine_len: u32,
        prev_delta: DeltaMode,
    },
}

enum EvalState {
    EvalExpr {
        expr: ExprId,
        env: EnvId,
        env_len: u32,
        lp: LevelSliceRef,
        la: LevelSliceRef,
        spine: SpineId,
        spine_len: u32,
    },
    ApplySpine {
        val: ValId,
        spine: SpineId,
        spine_len: u32,
    },
    ApplyConst {
        name: NameId,
        const_ls: LevelSliceRef,
        spine: SpineId,
        spine_len: u32,
    },
    DeltaUnfold {
        name: NameId,
        const_ls: LevelSliceRef,
        spine: SpineId,
        spine_len: u32,
    },
    ReturnVal(ValId),
}

#[inline]
fn env_lookup(tc: &TcState<'_>, mut env: EnvId, mut idx: u32) -> ValId {
    while idx > 0 {
        env = tc.nbe.get_env(env).prev;
        idx -= 1;
    }
    tc.nbe.get_env(env).val
}

#[inline]
fn push_spine_vec(tc: &mut TcState<'_>, base: SpineId, base_len: u32, prefix: &[ValId]) -> (SpineId, u32) {
    let mut spine = base;
    for &v in prefix.iter().rev() {
        spine = tc.nbe.alloc_spine(NbeSpine { arg: v, prev: spine });
    }
    (spine, base_len + prefix.len() as u32)
}

#[inline]
fn spine_to_vec(tc: &TcState<'_>, mut spine: SpineId, len: u32) -> Vec<ValId> {
    let mut out = Vec::with_capacity(len as usize);
    while spine != EMPTY_SPINE {
        let node = tc.nbe.get_spine(spine);
        out.push(node.arg);
        spine = node.prev;
    }
    out
}

#[inline]
fn concat_spines(
    tc: &mut TcState<'_>,
    first: SpineId,
    second: SpineId,
    second_len: u32,
) -> (SpineId, u32) {
    if first == EMPTY_SPINE {
        return (second, second_len);
    }
    let mut prefix = Vec::new();
    let mut cur = first;
    while cur != EMPTY_SPINE {
        let node = tc.nbe.get_spine(cur);
        prefix.push(node.arg);
        cur = node.prev;
    }
    push_spine_vec(tc, second, second_len, &prefix)
}

#[inline]
fn val_as_nat(tc: &TcState<'_>, env: &KernelEnv<'_>, val: ValId) -> Option<NatVal> {
    match tc.nbe.get_val(val) {
        NbeVal::LitNat(n) => Some(n.clone()),
        NbeVal::ConstLazy { name, spine, .. }
            if *spine == EMPTY_SPINE && Some(*name) == env.well_known.nat_zero =>
        {
            Some(NatVal::ZERO)
        }
        _ => None,
    }
}

#[inline]
fn is_manifestly_stuck_fvar(tc: &TcState<'_>, val: ValId) -> bool {
    match tc.nbe.get_val(val) {
        NbeVal::NeutralFVar { .. } => true,
        NbeVal::Thunk { expr, .. } => {
            let clean = tc.pool.strip_mdata(*expr);
            matches!(
                tc.pool.get_expr(clean),
                Some(h) if h.tag == ExprTag::FVar
                    && tc.local_ctx.get(FVarId(h.a)).is_none_or(|d| d.val.is_none())
            )
        }
        _ => false,
    }
}

#[inline]
fn pending_spine_args(stack: &[WhnfFrame]) -> u32 {
    let mut total: u32 = 0;
    for frame in stack.iter().rev() {
        match frame {
            WhnfFrame::MemoThunk { spine_len, .. }
            | WhnfFrame::MemoFVar { spine_len, .. }
            | WhnfFrame::MemoClosedExpr { spine_len, .. } => {
                total = total.saturating_add(*spine_len);
                if total >= 2 {
                    return total;
                }
            }
            _ => break,
        }
    }
    total
}

#[inline]
fn is_partial_nat_binop(env: &KernelEnv<'_>, tc: &TcState<'_>, val: ValId) -> bool {
    if let NbeVal::ConstLazy { name, spine, .. } = tc.nbe.get_val(val) {
        if env.well_known.nat_bin_op(*name).is_some() {
            let mut len = 0u32;
            let mut cur = *spine;
            while cur != EMPTY_SPINE && len < 2 {
                len += 1;
                cur = tc.nbe.get_spine(cur).prev;
            }
            return len < 2;
        }
    }
    false
}

#[inline]
fn is_already_lit_nat(tc: &TcState<'_>, val: ValId) -> bool {
    match tc.nbe.get_val(val) {
        NbeVal::LitNat(_) => true,
        NbeVal::Thunk { expr, .. } => {
            let clean = tc.pool.strip_mdata(*expr);
            matches!(tc.pool.get_expr(clean), Some(h) if h.tag == ExprTag::LitNat)
        }
        _ => false,
    }
}

fn eval_to_val<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    initial_delta: DeltaMode,
    root_expr: ExprId,
    force_root_proj: bool,
) -> Result<ValId, KernelError> {
    let mut delta = initial_delta;
    let mut allow_root_proj = force_root_proj;
    let mut stack: Vec<WhnfFrame> = Vec::new();
    let mut fvar_memo: FxHashMap<(FVarId, DeltaMode), ValId> = FxHashMap::default();
    let mut closed_memo: FxHashMap<(ExprId, DeltaMode), ValId> = FxHashMap::default();
    let mut state = EvalState::EvalExpr {
        expr: root_expr,
        env: EMPTY_ENV,
        env_len: 0,
        lp: EMPTY_LEVEL_SLICE,
        la: EMPTY_LEVEL_SLICE,
        spine: EMPTY_SPINE,
        spine_len: 0,
    };

    loop {
        match state {
            EvalState::EvalExpr {
                mut expr,
                env: mut env_id,
                mut env_len,
                lp,
                la,
                mut spine,
                mut spine_len,
            } => {
                expr = tc.pool.strip_mdata(expr);
                let mut hot = tc.pool.get_expr(expr).ok_or_else(|| {
                    KernelError::new("INVALID_EXPR", format!("ExprId({}) out of bounds", expr.0))
                })?;

                if delta == DeltaMode::Full
                    && spine_len == 0
                    && hot.loose_bvar_range == 0
                    && (hot.flags & (expr_flags::HAS_LEVEL_PARAM | expr_flags::HAS_FVAR)) == 0
                {
                    if let Some(&w) = tc.scratch.whnf_cache.get(&expr.0) {
                        if w != expr.0 {
                            expr = tc.pool.strip_mdata(ExprId(w));
                            hot = tc.pool.get_expr(expr).ok_or_else(|| {
                                KernelError::new(
                                    "INVALID_EXPR",
                                    format!("ExprId({}) out of bounds", expr.0),
                                )
                            })?;
                        }
                    }
                }

                if hot.loose_bvar_range == 0
                    && (hot.flags & expr_flags::HAS_LEVEL_PARAM) == 0
                    && matches!(
                        hot.tag,
                        ExprTag::App | ExprTag::LetE | ExprTag::Const | ExprTag::Proj
                    )
                {
                    if let Some(&cached_val) = closed_memo.get(&(expr, delta)) {
                        if spine_len == 0 && !is_partial_nat_binop(env, tc, cached_val) {
                            state = EvalState::ReturnVal(cached_val);
                        } else {
                            state = EvalState::ApplySpine {
                                val: cached_val,
                                spine,
                                spine_len,
                            };
                        }
                        continue;
                    }
                    if spine_len == 0 {
                        stack.push(WhnfFrame::MemoClosedExpr {
                            expr,
                            delta_used: delta,
                            spine: EMPTY_SPINE,
                            spine_len: 0,
                        });
                    } else if matches!(hot.tag, ExprTag::LetE | ExprTag::Proj)
                        || (hot.tag == ExprTag::App
                            && tc
                                .pool
                                .get_expr(tc.pool.strip_mdata(ExprId(hot.a)))
                                .is_some_and(|ah| {
                                    matches!(
                                        ah.tag,
                                        ExprTag::App | ExprTag::LetE | ExprTag::Lam | ExprTag::Proj
                                    )
                                }))
                    {
                        stack.push(WhnfFrame::MemoClosedExpr {
                            expr,
                            delta_used: delta,
                            spine,
                            spine_len,
                        });
                        spine = EMPTY_SPINE;
                        spine_len = 0;
                    }
                }

                match hot.tag {
                    ExprTag::MData => unreachable!("strip_mdata stripped MData"),
                    ExprTag::App => {
                        let fn_id = ExprId(hot.a);
                        let arg_id = ExprId(hot.b);
                        let (arg_env, arg_lp, arg_la) = match tc.pool.get_expr(arg_id) {
                            Some(ah)
                                if ah.loose_bvar_range == 0
                                    && (ah.flags & expr_flags::HAS_LEVEL_PARAM) == 0 =>
                            {
                                (EMPTY_ENV, EMPTY_LEVEL_SLICE, EMPTY_LEVEL_SLICE)
                            }
                            Some(ah) if ah.loose_bvar_range == 0 => (EMPTY_ENV, lp, la),
                            Some(ah) if (ah.flags & expr_flags::HAS_LEVEL_PARAM) == 0 => {
                                (env_id, EMPTY_LEVEL_SLICE, EMPTY_LEVEL_SLICE)
                            }
                            _ => (env_id, lp, la),
                        };
                        let arg_val = tc.nbe.alloc_val(NbeVal::Thunk {
                            expr: arg_id,
                            env: arg_env,
                            level_params: arg_lp,
                            level_args: arg_la,
                        });
                        spine = tc.nbe.alloc_spine(NbeSpine {
                            arg: arg_val,
                            prev: spine,
                        });
                        spine_len += 1;
                        state = EvalState::EvalExpr {
                            expr: fn_id,
                            env: env_id,
                            env_len,
                            lp,
                            la,
                            spine,
                            spine_len,
                        };
                    }
                    ExprTag::LetE => {
                        let val_id = ExprId(hot.b);
                        let body_id = ExprId(hot.c);
                        let (val_env, val_lp, val_la) = match tc.pool.get_expr(val_id) {
                            Some(vh)
                                if vh.loose_bvar_range == 0
                                    && (vh.flags & expr_flags::HAS_LEVEL_PARAM) == 0 =>
                            {
                                (EMPTY_ENV, EMPTY_LEVEL_SLICE, EMPTY_LEVEL_SLICE)
                            }
                            Some(vh) if vh.loose_bvar_range == 0 => (EMPTY_ENV, lp, la),
                            Some(vh) if (vh.flags & expr_flags::HAS_LEVEL_PARAM) == 0 => {
                                (env_id, EMPTY_LEVEL_SLICE, EMPTY_LEVEL_SLICE)
                            }
                            _ => (env_id, lp, la),
                        };
                        let let_val = tc.nbe.alloc_val(NbeVal::Thunk {
                            expr: val_id,
                            env: val_env,
                            level_params: val_lp,
                            level_args: val_la,
                        });
                        env_id = tc.nbe.alloc_env(NbeEnvFrame {
                            val: let_val,
                            prev: env_id,
                            len: env_len + 1,
                        });
                        env_len += 1;
                        state = EvalState::EvalExpr {
                            expr: body_id,
                            env: env_id,
                            env_len,
                            lp,
                            la,
                            spine,
                            spine_len,
                        };
                    }
                    ExprTag::BVar => {
                        let idx = hot.a;
                        if idx < env_len {
                            let val = env_lookup(tc, env_id, idx);
                            state = EvalState::ApplySpine {
                                val,
                                spine,
                                spine_len,
                            };
                        } else {
                            let val = tc.nbe.alloc_val(NbeVal::NeutralBVar {
                                idx: idx - env_len,
                                spine,
                            });
                            state = EvalState::ReturnVal(val);
                        }
                    }
                    ExprTag::FVar => {
                        let fvar = FVarId(hot.a);
                        if let Some(decl) = tc.local_ctx.get(fvar) {
                            if let Some(let_expr) = decl.val {
                                // Let-bound FVar zeta-unfolds in BOTH `whnf` and `whnf_core`,
                                // memoized by `(fvar, delta)` to prevent exponential DAG blowup.
                                if let Some(&cached_val) = fvar_memo.get(&(fvar, delta)) {
                                    if spine_len == 0 && !is_partial_nat_binop(env, tc, cached_val) {
                                        state = EvalState::ReturnVal(cached_val);
                                    } else {
                                        state = EvalState::ApplySpine {
                                            val: cached_val,
                                            spine,
                                            spine_len,
                                        };
                                    }
                                    continue;
                                }
                                stack.push(WhnfFrame::MemoFVar {
                                    fvar,
                                    delta_used: delta,
                                    spine,
                                    spine_len,
                                });
                                state = EvalState::EvalExpr {
                                    expr: let_expr,
                                    env: EMPTY_ENV,
                                    env_len: 0,
                                    lp: EMPTY_LEVEL_SLICE,
                                    la: EMPTY_LEVEL_SLICE,
                                    spine: EMPTY_SPINE,
                                    spine_len: 0,
                                };
                                continue;
                            }
                        }
                        let val = tc.nbe.alloc_val(NbeVal::NeutralFVar { fvar, spine });
                        state = EvalState::ReturnVal(val);
                    }
                    ExprTag::Lam => {
                        if spine_len == 0 {
                            let cb = tc.pool.get_binder(expr).unwrap_or(ColdBinder {
                                name: NameId::ANONYMOUS,
                                info: BinderInfo::Default,
                            });
                            let val = tc.nbe.alloc_val(NbeVal::Lam {
                                binder_name: cb.name,
                                binder_info: cb.info,
                                domain_ty: ExprId(hot.a),
                                body: ExprId(hot.b),
                                env: env_id,
                                level_params: lp,
                                level_args: la,
                            });
                            state = EvalState::ReturnVal(val);
                        } else {
                            // Batch spine beta-reduction: peel consecutive Lambdas in a tight loop.
                            let mut cur = expr;
                            let mut cur_hot = hot;
                            while cur_hot.tag == ExprTag::Lam && spine_len > 0 {
                                let sp_node = tc.nbe.get_spine(spine).clone();
                                spine = sp_node.prev;
                                spine_len -= 1;
                                env_id = tc.nbe.alloc_env(NbeEnvFrame {
                                    val: sp_node.arg,
                                    prev: env_id,
                                    len: env_len + 1,
                                });
                                env_len += 1;
                                cur = tc.pool.strip_mdata(ExprId(cur_hot.b));
                                cur_hot = tc.pool.get_expr(cur).ok_or_else(|| {
                                    KernelError::new(
                                        "INVALID_EXPR",
                                        format!("ExprId({}) out of bounds", cur.0),
                                    )
                                })?;
                            }
                            state = EvalState::EvalExpr {
                                expr: cur,
                                env: env_id,
                                env_len,
                                lp,
                                la,
                                spine,
                                spine_len,
                            };
                        }
                    }
                    ExprTag::ForallE => {
                        if spine_len > 0 {
                            return Err(KernelError::new(
                                "APP_NON_FUNCTION",
                                "ForallE applied to arguments",
                            ));
                        }
                        let cb = tc.pool.get_binder(expr).unwrap_or(ColdBinder {
                            name: NameId::ANONYMOUS,
                            info: BinderInfo::Default,
                        });
                        let val = tc.nbe.alloc_val(NbeVal::Pi {
                            binder_name: cb.name,
                            binder_info: cb.info,
                            domain_ty: ExprId(hot.a),
                            body: ExprId(hot.b),
                            env: env_id,
                            level_params: lp,
                            level_args: la,
                        });
                        state = EvalState::ReturnVal(val);
                    }
                    ExprTag::Sort => {
                        if spine_len > 0 {
                            return Err(KernelError::new(
                                "APP_NON_FUNCTION",
                                "Sort applied to arguments",
                            ));
                        }
                        let raw_l = LevelId(hot.a);
                        let inst_l = if lp.len > 0 && la.len > 0 {
                            subst_level_with_ref(
                                &mut tc.pool,
                                &tc.scratch.level_buf,
                                raw_l,
                                lp,
                                la,
                            )
                        } else {
                            raw_l
                        };
                        let val = tc.nbe.alloc_val(NbeVal::Sort(inst_l));
                        state = EvalState::ReturnVal(val);
                    }
                    ExprTag::LitNat => {
                        if spine_len > 0 {
                            return Err(KernelError::new(
                                "APP_NON_FUNCTION",
                                "LitNat applied to arguments",
                            ));
                        }
                        let n = tc.pool.get_nat_val(expr).ok_or_else(|| {
                            KernelError::new("INVALID_EXPR", "invalid LitNat node")
                        })?;
                        let val = tc.nbe.alloc_val(NbeVal::LitNat(n));
                        state = EvalState::ReturnVal(val);
                    }
                    ExprTag::LitStr => {
                        if spine_len > 0 {
                            return Err(KernelError::new(
                                "APP_NON_FUNCTION",
                                "LitStr applied to arguments",
                            ));
                        }
                        let val = tc.nbe.alloc_val(NbeVal::LitStr(expr));
                        state = EvalState::ReturnVal(val);
                    }
                    ExprTag::Proj => {
                        let struct_name = NameId(hot.a);
                        let field_idx = hot.b;
                        let struct_expr = ExprId(hot.c);
                        stack.push(WhnfFrame::ReduceProj {
                            struct_name,
                            field_idx,
                            spine,
                            spine_len,
                            prev_delta: delta,
                        });
                        if delta == DeltaMode::Off && allow_root_proj && spine_len == 0 {
                            allow_root_proj = false;
                            delta = DeltaMode::Full;
                        } else {
                            delta = match delta {
                                DeltaMode::Off => DeltaMode::Off,
                                DeltaMode::AbbrevStrict => DeltaMode::AbbrevStrict,
                                DeltaMode::AbbrevNat | DeltaMode::Full => DeltaMode::Full,
                            };
                        }
                        state = EvalState::EvalExpr {
                            expr: struct_expr,
                            env: env_id,
                            env_len,
                            lp,
                            la,
                            spine: EMPTY_SPINE,
                            spine_len: 0,
                        };
                    }
                    ExprTag::Const => {
                        let name = NameId(hot.a);
                        let raw_ls = tc
                            .pool
                            .get_const_levels(expr)
                            .ok_or_else(|| {
                                KernelError::new("INVALID_EXPR", "invalid Const level slice")
                            })?
                            .to_vec();
                        let const_ls = if raw_ls.is_empty() {
                            EMPTY_LEVEL_SLICE
                        } else if lp.len > 0 && la.len > 0 {
                            let p_slice = get_level_slice(&tc.scratch.level_buf, lp);
                            let params: Vec<NameId> =
                                p_slice.iter().map(|l| NameId(l.0)).collect();
                            let args = get_level_slice(&tc.scratch.level_buf, la).to_vec();
                            let mut inst = Vec::with_capacity(raw_ls.len());
                            for l in raw_ls {
                                inst.push(tc.pool.levels.instantiate_level_params(l, &params, &args));
                            }
                            push_level_slice(&mut tc.scratch.level_buf, &inst)
                        } else {
                            push_level_slice(&mut tc.scratch.level_buf, &raw_ls)
                        };
                        state = EvalState::ApplyConst {
                            name,
                            const_ls,
                            spine,
                            spine_len,
                        };
                    }
                }
            }

            EvalState::ApplySpine {
                val,
                spine,
                spine_len,
            } => {
                let cloned = tc.nbe.get_val(val).clone();
                match cloned {
                    NbeVal::Thunk {
                        expr,
                        env: t_env,
                        level_params,
                        level_args,
                    } => {
                        let t_env_len = compute_env_len(tc, t_env);
                        stack.push(WhnfFrame::MemoThunk {
                            thunk_val: val,
                            spine,
                            spine_len,
                            prev_delta: delta,
                        });
                        state = EvalState::EvalExpr {
                            expr,
                            env: t_env,
                            env_len: t_env_len,
                            lp: level_params,
                            la: level_args,
                            spine: EMPTY_SPINE,
                            spine_len: 0,
                        };
                    }
                    NbeVal::Lam {
                        body,
                        env: c_env,
                        level_params,
                        level_args,
                        ..
                    } => {
                        if spine_len == 0 {
                            state = EvalState::ReturnVal(val);
                        } else {
                            let sp_node = tc.nbe.get_spine(spine).clone();
                            let c_env_len = compute_env_len(tc, c_env);
                            let new_env = tc.nbe.alloc_env(NbeEnvFrame {
                                val: sp_node.arg,
                                prev: c_env,
                                len: c_env_len + 1,
                            });
                            let new_env_len = c_env_len + 1;
                            state = EvalState::EvalExpr {
                                expr: body,
                                env: new_env,
                                env_len: new_env_len,
                                lp: level_params,
                                la: level_args,
                                spine: sp_node.prev,
                                spine_len: spine_len - 1,
                            };
                        }
                    }
                    NbeVal::ConstLazy {
                        name,
                        levels,
                        spine: old_spine,
                    } => {
                        if spine_len == 0 && old_spine == EMPTY_SPINE {
                            state = EvalState::ApplyConst {
                                name,
                                const_ls: levels,
                                spine: EMPTY_SPINE,
                                spine_len: 0,
                            };
                        } else {
                            let (combined, comb_len) = concat_spines(tc, old_spine, spine, spine_len);
                            state = EvalState::ApplyConst {
                                name,
                                const_ls: levels,
                                spine: combined,
                                spine_len: comb_len,
                            };
                        }
                    }
                    NbeVal::NeutralFVar {
                        fvar,
                        spine: old_spine,
                    } => {
                        if spine_len == 0 {
                            state = EvalState::ReturnVal(val);
                        } else {
                            let (combined, _) = concat_spines(tc, old_spine, spine, spine_len);
                            let nv = tc.nbe.alloc_val(NbeVal::NeutralFVar {
                                fvar,
                                spine: combined,
                            });
                            state = EvalState::ReturnVal(nv);
                        }
                    }
                    NbeVal::NeutralBVar {
                        idx,
                        spine: old_spine,
                    } => {
                        if spine_len == 0 {
                            state = EvalState::ReturnVal(val);
                        } else {
                            let (combined, _) = concat_spines(tc, old_spine, spine, spine_len);
                            let nv = tc.nbe.alloc_val(NbeVal::NeutralBVar {
                                idx,
                                spine: combined,
                            });
                            state = EvalState::ReturnVal(nv);
                        }
                    }
                    NbeVal::NeutralProj {
                        struct_name,
                        field_idx,
                        struct_val,
                        spine: old_spine,
                    } => {
                        if spine_len == 0 {
                            state = EvalState::ReturnVal(val);
                        } else {
                            let (combined, _) = concat_spines(tc, old_spine, spine, spine_len);
                            let nv = tc.nbe.alloc_val(NbeVal::NeutralProj {
                                struct_name,
                                field_idx,
                                struct_val,
                                spine: combined,
                            });
                            state = EvalState::ReturnVal(nv);
                        }
                    }
                    NbeVal::Sort(_) | NbeVal::Pi { .. } | NbeVal::LitNat(_) | NbeVal::LitStr(_) => {
                        if spine_len > 0 {
                            return Err(KernelError::new(
                                "APP_NON_FUNCTION",
                                "non-function value applied to arguments",
                            ));
                        }
                        state = EvalState::ReturnVal(val);
                    }
                }
            }

            EvalState::ApplyConst {
                name,
                const_ls,
                spine,
                spine_len,
            } => {
                // 1. Native `Nat.succ` + 14 binary `Nat` ops (strictly excluding `Nat.log2`/`Nat.pred`).
                if Some(name) == env.well_known.nat_succ
                    && spine_len >= 1
                    && env.is_registered(tc.decl_cutoff, name)
                {
                    let args = spine_to_vec(tc, spine, spine_len);
                    let arg0 = args[0];
                    let trailing = args[1..].to_vec();
                    stack.push(WhnfFrame::NatSucc {
                        const_ls,
                        trailing,
                        prev_delta: delta,
                    });
                    delta = match delta {
                        DeltaMode::Full => DeltaMode::Full,
                        DeltaMode::AbbrevStrict => DeltaMode::AbbrevStrict,
                        DeltaMode::Off | DeltaMode::AbbrevNat => DeltaMode::AbbrevNat,
                    };
                    state = EvalState::ApplySpine {
                        val: arg0,
                        spine: EMPTY_SPINE,
                        spine_len: 0,
                    };
                    continue;
                }

                if let Some(op) = env.well_known.nat_bin_op(name) {
                    if env.is_registered(tc.decl_cutoff, name) {
                        if spine_len >= 2 {
                            let sp0 = tc.nbe.get_spine(spine);
                            let arg0 = sp0.arg;
                            let arg1 = tc.nbe.get_spine(sp0.prev).arg;
                            if !is_manifestly_stuck_fvar(tc, arg0)
                                && !is_manifestly_stuck_fvar(tc, arg1)
                            {
                                let args = spine_to_vec(tc, spine, spine_len);
                                let trailing = args[2..].to_vec();
                                let arg1_first = matches!(
                                    op,
                                    NativeNatBinOp::Add
                                        | NativeNatBinOp::Sub
                                        | NativeNatBinOp::Mul
                                        | NativeNatBinOp::Pow
                                ) && !is_already_lit_nat(tc, arg0);
                                let (first_arg, other_arg) = if arg1_first {
                                    (arg1, arg0)
                                } else {
                                    (arg0, arg1)
                                };
                                stack.push(WhnfFrame::NatBinOp1 {
                                    op,
                                    name,
                                    const_ls,
                                    other_arg,
                                    arg1_first,
                                    trailing,
                                    prev_delta: delta,
                                });
                                delta = match delta {
                                    DeltaMode::Full => DeltaMode::Full,
                                    DeltaMode::AbbrevStrict => DeltaMode::AbbrevStrict,
                                    DeltaMode::Off | DeltaMode::AbbrevNat => DeltaMode::AbbrevNat,
                                };
                                state = EvalState::ApplySpine {
                                    val: first_arg,
                                    spine: EMPTY_SPINE,
                                    spine_len: 0,
                                };
                                continue;
                            }
                        } else if spine_len + pending_spine_args(&stack) >= 2 {
                            // Do not delta-unfold a native `Nat` binary operator while pending
                            // caller arguments (`MemoThunk` / `MemoFVar` / `MemoClosedExpr`) are
                            // still waiting on `stack`; return `ConstLazy` so `ApplySpine` combines
                            // the full spine and hits the native evaluator.
                            let val = tc.nbe.alloc_val(NbeVal::ConstLazy {
                                name,
                                levels: const_ls,
                                spine,
                            });
                            state = EvalState::ReturnVal(val);
                            continue;
                        }
                    }
                }

                // 2. Quotient reduction (`Quot.lift` / `Quot.ind`, gated on `env.quot_ctor`).
                if env.quot_ctor(tc.decl_cutoff).is_some() {
                    if env.quot_lift(tc.decl_cutoff) == Some(name) && spine_len >= 6 {
                        let args = spine_to_vec(tc, spine, spine_len);
                        let major = args[5];
                        stack.push(WhnfFrame::QuotReduce {
                            kind: QuotRedKind::Lift,
                            name,
                            const_ls,
                            args,
                            prev_delta: delta,
                        });
                        delta = if delta == DeltaMode::AbbrevStrict {
                            DeltaMode::AbbrevStrict
                        } else {
                            DeltaMode::Full
                        };
                        state = EvalState::ApplySpine {
                            val: major,
                            spine: EMPTY_SPINE,
                            spine_len: 0,
                        };
                        continue;
                    }
                    if env.quot_ind(tc.decl_cutoff) == Some(name) && spine_len >= 5 {
                        let args = spine_to_vec(tc, spine, spine_len);
                        let major = args[4];
                        stack.push(WhnfFrame::QuotReduce {
                            kind: QuotRedKind::Ind,
                            name,
                            const_ls,
                            args,
                            prev_delta: delta,
                        });
                        delta = if delta == DeltaMode::AbbrevStrict {
                            DeltaMode::AbbrevStrict
                        } else {
                            DeltaMode::Full
                        };
                        state = EvalState::ApplySpine {
                            val: major,
                            spine: EMPTY_SPINE,
                            spine_len: 0,
                        };
                        continue;
                    }
                }

                // 3. Recursor iota reduction (major-only evaluation!).
                if let Some(rec) = env.get_rec(tc.decl_cutoff, name) {
                    let major_idx = (rec.num_params
                        + rec.num_motives
                        + rec.num_minors
                        + rec.num_indices) as usize;
                    if (spine_len as usize) > major_idx {
                        if const_ls.len as usize != rec.level_params.len() {
                            return Err(KernelError::new(
                                "CONST_LEVEL_ARITY",
                                format!(
                                    "recursor {} expects {} universe args, got {}",
                                    env.arena.format_name(name),
                                    rec.level_params.len(),
                                    const_ls.len
                                ),
                            ));
                        }
                        let args = spine_to_vec(tc, spine, spine_len);
                        let major = args[major_idx];
                        stack.push(WhnfFrame::RecursorMajor {
                            name,
                            const_ls,
                            args,
                            major_idx,
                            prev_delta: delta,
                        });
                        delta = if delta == DeltaMode::AbbrevStrict {
                            DeltaMode::AbbrevStrict
                        } else {
                            DeltaMode::Full
                        };
                        state = EvalState::ApplySpine {
                            val: major,
                            spine: EMPTY_SPINE,
                            spine_len: 0,
                        };
                        continue;
                    }
                }

                // 4. Delta unfolding (`Definition` / `Theorem` ONLY when `delta != Off`).
                state = EvalState::DeltaUnfold {
                    name,
                    const_ls,
                    spine,
                    spine_len,
                };
            }

            EvalState::DeltaUnfold {
                name,
                const_ls,
                spine,
                spine_len,
            } => {
                if delta != DeltaMode::Off {
                    if let Some(decl_id) = env.get_registered(tc.decl_cutoff, name) {
                        let unfold_info = match env.arena.get_decl(decl_id) {
                            Decl::Definition {
                                level_params,
                                val,
                                hints,
                                safety: DefinitionSafety::Safe,
                                ..
                            } if delta == DeltaMode::Full
                                || matches!(hints, ReducibilityHints::Abbrev) =>
                            {
                                Some((level_params.as_ref(), *val))
                            }
                            Decl::Theorem {
                                level_params, val, ..
                            } if delta == DeltaMode::Full => Some((level_params.as_ref(), *val)),
                            _ => None,
                        };
                        if let Some((level_params, val_expr)) = unfold_info {
                            if const_ls.len as usize != level_params.len() {
                                return Err(KernelError::new(
                                    "CONST_LEVEL_ARITY",
                                    format!(
                                        "constant {} expects {} universe args, got {}",
                                        env.arena.format_name(name),
                                        level_params.len(),
                                        const_ls.len
                                    ),
                                ));
                            }
                            let lp = push_name_slice_as_levels(
                                &mut tc.scratch.level_buf,
                                level_params,
                            );

                            // Dead-arg skipping via `DeclMeta::lam_arity` & `DeclMeta::used_args`.
                            let meta = env.arena.get_decl_meta(decl_id);
                            let tracked = (meta.lam_arity as usize).min(64);
                            if tracked > 0 && (spine_len as usize) >= tracked {
                                let mut body = tc.pool.strip_mdata(val_expr);
                                let mut peeled = 0usize;
                                while peeled < tracked {
                                    let bhot = tc.pool.get_expr(body).ok_or_else(|| {
                                        KernelError::new(
                                            "INVALID_EXPR",
                                            "invalid ExprId in definition body",
                                        )
                                    })?;
                                    if bhot.tag == ExprTag::Lam {
                                        body = tc.pool.strip_mdata(ExprId(bhot.b));
                                        peeled += 1;
                                    } else {
                                        break;
                                    }
                                }
                                if peeled == tracked {
                                    let mut cur_spine = spine;
                                    let mut cur_spine_len = spine_len;
                                    let mut new_env = EMPTY_ENV;
                                    let mut dummy_unused: Option<ValId> = None;
                                    for i in 0..tracked {
                                        let sp_node = tc.nbe.get_spine(cur_spine).clone();
                                        cur_spine = sp_node.prev;
                                        cur_spine_len -= 1;
                                        let arg_val = if ((meta.used_args >> i) & 1) == 0 {
                                            *dummy_unused.get_or_insert_with(|| {
                                                tc.nbe.alloc_val(NbeVal::Sort(LevelId::ZERO))
                                            })
                                        } else {
                                            sp_node.arg
                                        };
                                        new_env = tc.nbe.alloc_env(NbeEnvFrame {
                                            val: arg_val,
                                            prev: new_env,
                                            len: (i as u32) + 1,
                                        });
                                    }
                                    state = EvalState::EvalExpr {
                                        expr: body,
                                        env: new_env,
                                        env_len: tracked as u32,
                                        lp,
                                        la: const_ls,
                                        spine: cur_spine,
                                        spine_len: cur_spine_len,
                                    };
                                    continue;
                                }
                            }

                            state = EvalState::EvalExpr {
                                expr: val_expr,
                                env: EMPTY_ENV,
                                env_len: 0,
                                lp,
                                la: const_ls,
                                spine,
                                spine_len,
                            };
                            continue;
                        }
                    }
                }

                // Stuck constant / constructor / opaque / axiom / unreduced recursor.
                let val = tc.nbe.alloc_val(NbeVal::ConstLazy {
                    name,
                    levels: const_ls,
                    spine,
                });
                state = EvalState::ReturnVal(val);
            }

            EvalState::ReturnVal(ret_val) => {
                let Some(frame) = stack.pop() else {
                    return Ok(ret_val);
                };

                match frame {
                    WhnfFrame::MemoFVar {
                        fvar,
                        delta_used,
                        spine,
                        spine_len,
                    } => {
                        let partial_nat = is_partial_nat_binop(env, tc, ret_val);
                        if !partial_nat {
                            fvar_memo.insert((fvar, delta_used), ret_val);
                        }
                        if spine_len == 0 && (!partial_nat || pending_spine_args(&stack) > 0) {
                            state = EvalState::ReturnVal(ret_val);
                        } else {
                            state = EvalState::ApplySpine {
                                val: ret_val,
                                spine,
                                spine_len,
                            };
                        }
                    }

                    WhnfFrame::MemoClosedExpr {
                        expr,
                        delta_used,
                        spine,
                        spine_len,
                    } => {
                        let partial_nat = is_partial_nat_binop(env, tc, ret_val);
                        if !partial_nat {
                            closed_memo.insert((expr, delta_used), ret_val);
                        }
                        if spine_len == 0 && (!partial_nat || pending_spine_args(&stack) > 0) {
                            state = EvalState::ReturnVal(ret_val);
                        } else {
                            state = EvalState::ApplySpine {
                                val: ret_val,
                                spine,
                                spine_len,
                            };
                        }
                    }

                    WhnfFrame::MemoThunk {
                        thunk_val,
                        spine,
                        spine_len,
                        prev_delta,
                    } => {
                        delta = prev_delta;
                        let partial_nat = is_partial_nat_binop(env, tc, ret_val);
                        if ret_val != thunk_val && !partial_nat {
                            let forced = tc.nbe.get_val(ret_val).clone();
                            *tc.nbe.get_val_mut(thunk_val) = forced;
                        }
                        if spine_len == 0 && (!partial_nat || pending_spine_args(&stack) > 0) {
                            state = EvalState::ReturnVal(ret_val);
                        } else {
                            state = EvalState::ApplySpine {
                                val: ret_val,
                                spine,
                                spine_len,
                            };
                        }
                    }

                    WhnfFrame::ReduceProj {
                        struct_name,
                        field_idx,
                        spine,
                        spine_len,
                        prev_delta,
                    } => {
                        delta = prev_delta;
                        let s_cloned = tc.nbe.get_val(ret_val).clone();
                        match s_cloned {
                            NbeVal::ConstLazy {
                                name: c_name,
                                spine: c_spine,
                                ..
                            } => {
                                if let Some(ctor) = env.get_ctor(tc.decl_cutoff, c_name) {
                                    if ctor.indep_ind == struct_name {
                                        let c_args = collect_spine_vec(tc, c_spine);
                                        if c_args.len()
                                            == (ctor.num_params + ctor.num_fields) as usize
                                            && (field_idx as usize) < ctor.num_fields as usize
                                        {
                                            let field_val = c_args
                                                [ctor.num_params as usize + field_idx as usize];
                                            state = EvalState::ApplySpine {
                                                val: field_val,
                                                spine,
                                                spine_len,
                                            };
                                            continue;
                                        }
                                    }
                                }
                            }
                            NbeVal::LitStr(str_expr)
                                if env.well_known.string == Some(struct_name) =>
                            {
                                if let Some(expanded) = expand_lit_str(env, tc, str_expr) {
                                    stack.push(WhnfFrame::StringExpandProj {
                                        struct_name,
                                        field_idx,
                                        spine,
                                        spine_len,
                                        prev_delta: delta,
                                    });
                                    delta = DeltaMode::Full;
                                    state = EvalState::EvalExpr {
                                        expr: expanded,
                                        env: EMPTY_ENV,
                                        env_len: 0,
                                        lp: EMPTY_LEVEL_SLICE,
                                        la: EMPTY_LEVEL_SLICE,
                                        spine: EMPTY_SPINE,
                                        spine_len: 0,
                                    };
                                    continue;
                                }
                            }
                            _ => {}
                        }
                        let stuck = tc.nbe.alloc_val(NbeVal::NeutralProj {
                            struct_name,
                            field_idx,
                            struct_val: ret_val,
                            spine,
                        });
                        state = EvalState::ReturnVal(stuck);
                    }

                    WhnfFrame::StringExpandProj {
                        struct_name,
                        field_idx,
                        spine,
                        spine_len,
                        prev_delta,
                    } => {
                        delta = prev_delta;
                        if let NbeVal::ConstLazy {
                            name: c_name,
                            spine: c_spine,
                            ..
                        } = tc.nbe.get_val(ret_val).clone()
                        {
                            if let Some(ctor) = env.get_ctor(tc.decl_cutoff, c_name) {
                                if ctor.indep_ind == struct_name {
                                    let c_args = collect_spine_vec(tc, c_spine);
                                    if c_args.len()
                                        == (ctor.num_params + ctor.num_fields) as usize
                                        && (field_idx as usize) < ctor.num_fields as usize
                                    {
                                        let field_val = c_args
                                            [ctor.num_params as usize + field_idx as usize];
                                        state = EvalState::ApplySpine {
                                            val: field_val,
                                            spine,
                                            spine_len,
                                        };
                                        continue;
                                    }
                                }
                            }
                        }
                        let stuck = tc.nbe.alloc_val(NbeVal::NeutralProj {
                            struct_name,
                            field_idx,
                            struct_val: ret_val,
                            spine,
                        });
                        state = EvalState::ReturnVal(stuck);
                    }

                    WhnfFrame::NatSucc {
                        const_ls,
                        trailing,
                        prev_delta,
                    } => {
                        delta = prev_delta;
                        if let Some(n) = val_as_nat(tc, env, ret_val) {
                            let res = tc.nbe.alloc_val(NbeVal::LitNat(n.succ()));
                            if trailing.is_empty() {
                                state = EvalState::ReturnVal(res);
                            } else {
                                let (t_spine, t_len) =
                                    push_spine_vec(tc, EMPTY_SPINE, 0, &trailing);
                                state = EvalState::ApplySpine {
                                    val: res,
                                    spine: t_spine,
                                    spine_len: t_len,
                                };
                            }
                        } else if let Some(succ_name) = env.well_known.nat_succ {
                            let mut all_args = Vec::with_capacity(1 + trailing.len());
                            all_args.push(ret_val);
                            all_args.extend_from_slice(&trailing);
                            let (sp, _) = push_spine_vec(tc, EMPTY_SPINE, 0, &all_args);
                            let stuck = tc.nbe.alloc_val(NbeVal::ConstLazy {
                                name: succ_name,
                                levels: const_ls,
                                spine: sp,
                            });
                            state = EvalState::ReturnVal(stuck);
                        } else {
                            return Err(KernelError::new("INTERNAL_ERROR", "missing Nat.succ"));
                        }
                    }

                    WhnfFrame::NatBinOp1 {
                        op,
                        name,
                        const_ls,
                        other_arg,
                        arg1_first,
                        trailing,
                        prev_delta,
                    } => {
                        delta = prev_delta;
                        if let Some(first_n) = val_as_nat(tc, env, ret_val) {
                            stack.push(WhnfFrame::NatBinOp2 {
                                op,
                                name,
                                const_ls,
                                first_n,
                                first_val: ret_val,
                                arg1_first,
                                trailing,
                                prev_delta: delta,
                            });
                            delta = match delta {
                                DeltaMode::Full => DeltaMode::Full,
                                DeltaMode::AbbrevStrict => DeltaMode::AbbrevStrict,
                                DeltaMode::Off | DeltaMode::AbbrevNat => DeltaMode::AbbrevNat,
                            };
                            state = EvalState::ApplySpine {
                                val: other_arg,
                                spine: EMPTY_SPINE,
                                spine_len: 0,
                            };
                        } else {
                            let (v0, v1) = if arg1_first {
                                (other_arg, ret_val)
                            } else {
                                (ret_val, other_arg)
                            };
                            let mut all_args = Vec::with_capacity(2 + trailing.len());
                            all_args.push(v0);
                            all_args.push(v1);
                            all_args.extend_from_slice(&trailing);
                            let (sp, sp_len) = push_spine_vec(tc, EMPTY_SPINE, 0, &all_args);
                            if delta == DeltaMode::Full {
                                state = EvalState::DeltaUnfold {
                                    name,
                                    const_ls,
                                    spine: sp,
                                    spine_len: sp_len,
                                };
                            } else {
                                let stuck = tc.nbe.alloc_val(NbeVal::ConstLazy {
                                    name,
                                    levels: const_ls,
                                    spine: sp,
                                });
                                state = EvalState::ReturnVal(stuck);
                            }
                        }
                    }

                    WhnfFrame::NatBinOp2 {
                        op,
                        name,
                        const_ls,
                        first_n,
                        first_val,
                        arg1_first,
                        trailing,
                        prev_delta,
                    } => {
                        delta = prev_delta;
                        let second_n_opt = val_as_nat(tc, env, ret_val);
                        let (v0, v1) = if arg1_first {
                            (ret_val, first_val)
                        } else {
                            (first_val, ret_val)
                        };
                        let reduced = if let Some(ref second_n) = second_n_opt {
                            if arg1_first {
                                eval_native_nat_binop(env, tc, op, second_n, &first_n)
                            } else {
                                eval_native_nat_binop(env, tc, op, &first_n, second_n)
                            }
                        } else {
                            None
                        };
                        if let Some(res_val) = reduced {
                            if trailing.is_empty() {
                                state = EvalState::ReturnVal(res_val);
                            } else {
                                let (t_spine, t_len) =
                                    push_spine_vec(tc, EMPTY_SPINE, 0, &trailing);
                                state = EvalState::ApplySpine {
                                    val: res_val,
                                    spine: t_spine,
                                    spine_len: t_len,
                                };
                            }
                        } else {
                            let mut all_args = Vec::with_capacity(2 + trailing.len());
                            all_args.push(v0);
                            all_args.push(v1);
                            all_args.extend_from_slice(&trailing);
                            let (sp, sp_len) = push_spine_vec(tc, EMPTY_SPINE, 0, &all_args);
                            if delta == DeltaMode::Full && second_n_opt.is_none() {
                                state = EvalState::DeltaUnfold {
                                    name,
                                    const_ls,
                                    spine: sp,
                                    spine_len: sp_len,
                                };
                            } else {
                                let stuck = tc.nbe.alloc_val(NbeVal::ConstLazy {
                                    name,
                                    levels: const_ls,
                                    spine: sp,
                                });
                                state = EvalState::ReturnVal(stuck);
                            }
                        }
                    }

                    WhnfFrame::QuotReduce {
                        kind,
                        name,
                        const_ls,
                        mut args,
                        prev_delta,
                    } => {
                        delta = prev_delta;
                        let major_idx = match kind {
                            QuotRedKind::Lift => 5,
                            QuotRedKind::Ind => 4,
                        };
                        args[major_idx] = ret_val;
                        let mut reduced_fn_arg: Option<(ValId, ValId)> = None;
                        if let NbeVal::ConstLazy {
                            name: q_name,
                            spine: q_spine,
                            ..
                        } = tc.nbe.get_val(ret_val).clone()
                        {
                            if Some(q_name) == env.quot_ctor(tc.decl_cutoff) {
                                let q_args = collect_spine_vec(tc, q_spine);
                                if q_args.len() == 3 {
                                    // `Quot.lift α r β f h (Quot.mk α' r' a) => f a`
                                    // `Quot.ind α r β mk (Quot.mk α' r' a) => mk a`
                                    reduced_fn_arg = Some((args[3], q_args[2]));
                                }
                            }
                        }
                        if let Some((fn_val, a_val)) = reduced_fn_arg {
                            let mut new_args = Vec::with_capacity(1 + args.len() - (major_idx + 1));
                            new_args.push(a_val);
                            new_args.extend_from_slice(&args[major_idx + 1..]);
                            let (sp, sp_len) = push_spine_vec(tc, EMPTY_SPINE, 0, &new_args);
                            state = EvalState::ApplySpine {
                                val: fn_val,
                                spine: sp,
                                spine_len: sp_len,
                            };
                        } else {
                            let (sp, _) = push_spine_vec(tc, EMPTY_SPINE, 0, &args);
                            let stuck = tc.nbe.alloc_val(NbeVal::ConstLazy {
                                name,
                                levels: const_ls,
                                spine: sp,
                            });
                            state = EvalState::ReturnVal(stuck);
                        }
                    }

                    WhnfFrame::RecursorMajor {
                        name,
                        const_ls,
                        mut args,
                        major_idx,
                        prev_delta,
                    } => {
                        delta = prev_delta;
                        args[major_idx] = ret_val;
                        let rec = env
                            .get_rec(tc.decl_cutoff, name)
                            .expect("RecursorInfo must exist");

                        let allow_infer_eta = delta != DeltaMode::AbbrevStrict;
                        match try_reduce_recursor_with_major(
                            env,
                            tc,
                            rec,
                            const_ls,
                            &args,
                            major_idx,
                            ret_val,
                            allow_infer_eta,
                        )? {
                            RecStep::Reduced {
                                rule_rhs,
                                lp,
                                la,
                                spine: r_spine,
                                spine_len: r_len,
                            } => {
                                state = EvalState::EvalExpr {
                                    expr: rule_rhs,
                                    env: EMPTY_ENV,
                                    env_len: 0,
                                    lp,
                                    la,
                                    spine: r_spine,
                                    spine_len: r_len,
                                };
                            }
                            RecStep::ExpandLitStr(expanded) => {
                                stack.push(WhnfFrame::StringExpandRec {
                                    rec_name: name,
                                    const_ls,
                                    args,
                                    major_idx,
                                    prev_delta: delta,
                                });
                                delta = DeltaMode::Full;
                                state = EvalState::EvalExpr {
                                    expr: expanded,
                                    env: EMPTY_ENV,
                                    env_len: 0,
                                    lp: EMPTY_LEVEL_SLICE,
                                    la: EMPTY_LEVEL_SLICE,
                                    spine: EMPTY_SPINE,
                                    spine_len: 0,
                                };
                            }
                            RecStep::Stuck => {
                                let (sp, _) = push_spine_vec(tc, EMPTY_SPINE, 0, &args);
                                let stuck = tc.nbe.alloc_val(NbeVal::ConstLazy {
                                    name,
                                    levels: const_ls,
                                    spine: sp,
                                });
                                state = EvalState::ReturnVal(stuck);
                            }
                        }
                    }

                    WhnfFrame::StringExpandRec {
                        rec_name,
                        const_ls,
                        args,
                        major_idx,
                        prev_delta,
                    } => {
                        delta = prev_delta;
                        let rec = env
                            .get_rec(tc.decl_cutoff, rec_name)
                            .expect("RecursorInfo must exist");
                        let allow_infer_eta = delta != DeltaMode::AbbrevStrict;
                        match try_reduce_recursor_with_major(
                            env,
                            tc,
                            rec,
                            const_ls,
                            &args,
                            major_idx,
                            ret_val,
                            allow_infer_eta,
                        )? {
                            RecStep::Reduced {
                                rule_rhs,
                                lp,
                                la,
                                spine: r_spine,
                                spine_len: r_len,
                            } => {
                                state = EvalState::EvalExpr {
                                    expr: rule_rhs,
                                    env: EMPTY_ENV,
                                    env_len: 0,
                                    lp,
                                    la,
                                    spine: r_spine,
                                    spine_len: r_len,
                                };
                            }
                            RecStep::ExpandLitStr(_) | RecStep::Stuck => {
                                let (sp, _) = push_spine_vec(tc, EMPTY_SPINE, 0, &args);
                                let stuck = tc.nbe.alloc_val(NbeVal::ConstLazy {
                                    name: rec_name,
                                    levels: const_ls,
                                    spine: sp,
                                });
                                state = EvalState::ReturnVal(stuck);
                            }
                        }
                    }
                }
            }
        }
    }
}

enum RecStep {
    Reduced {
        rule_rhs: ExprId,
        lp: LevelSliceRef,
        la: LevelSliceRef,
        spine: SpineId,
        spine_len: u32,
    },
    ExpandLitStr(ExprId),
    Stuck,
}

#[allow(clippy::too_many_arguments)]
fn try_reduce_recursor_with_major<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    rec: &RecursorInfo,
    const_ls: LevelSliceRef,
    args: &[ValId],
    major_idx: usize,
    major_val: ValId,
    allow_infer_eta: bool,
) -> Result<RecStep, KernelError> {
    let prefix_count = (rec.num_params + rec.num_motives + rec.num_minors) as usize;
    let major_cloned = tc.nbe.get_val(major_val).clone();

    // Case A: major is a constructor matching a rule in `rec.rules`
    // (note: nested recursors like `Tree.rec_1` have rules for external ctors such as `List.nil`,
    // whose `indep_ind` is `List` rather than `Tree`, so we match `rec.rules` directly).
    if let NbeVal::ConstLazy {
        name: c_name,
        spine: c_spine,
        ..
    } = &major_cloned
    {
        if let Some(ctor) = env.get_ctor(tc.decl_cutoff, *c_name) {
            let c_args = collect_spine_vec(tc, *c_spine);
            if c_args.len() == (ctor.num_params + ctor.num_fields) as usize {
                if let Some(rule) = rec
                    .rules
                    .iter()
                    .find(|r| r.ctor == *c_name && r.nfields == ctor.num_fields)
                {
                    let lp =
                        push_name_slice_as_levels(&mut tc.scratch.level_buf, &rec.level_params);
                    let mut rule_args = Vec::with_capacity(
                        prefix_count + rule.nfields as usize + (args.len() - major_idx - 1),
                    );
                    rule_args.extend_from_slice(&args[..prefix_count]);
                    rule_args.extend_from_slice(&c_args[ctor.num_params as usize..]);
                    rule_args.extend_from_slice(&args[major_idx + 1..]);
                    let (sp, sp_len) = push_spine_vec(tc, EMPTY_SPINE, 0, &rule_args);
                    return Ok(RecStep::Reduced {
                        rule_rhs: rule.rhs,
                        lp,
                        la: const_ls,
                        spine: sp,
                        spine_len: sp_len,
                    });
                }
            }
        }
    }

    // Case B: major is `LitNat` and `Nat` is in `rec.all`.
    if let NbeVal::LitNat(n) = &major_cloned {
        if env
            .well_known
            .nat
            .is_some_and(|nat_n| rec.all.contains(&nat_n))
        {
            if n.is_zero() {
                if let Some(zero_name) = env.well_known.nat_zero {
                    if let Some(rule) = rec
                        .rules
                        .iter()
                        .find(|r| r.ctor == zero_name && r.nfields == 0)
                    {
                        let lp = push_name_slice_as_levels(
                            &mut tc.scratch.level_buf,
                            &rec.level_params,
                        );
                        let mut rule_args =
                            Vec::with_capacity(prefix_count + (args.len() - major_idx - 1));
                        rule_args.extend_from_slice(&args[..prefix_count]);
                        rule_args.extend_from_slice(&args[major_idx + 1..]);
                        let (sp, sp_len) = push_spine_vec(tc, EMPTY_SPINE, 0, &rule_args);
                        return Ok(RecStep::Reduced {
                            rule_rhs: rule.rhs,
                            lp,
                            la: const_ls,
                            spine: sp,
                            spine_len: sp_len,
                        });
                    }
                }
            } else if let Some(succ_name) = env.well_known.nat_succ {
                if let Some(rule) = rec
                    .rules
                    .iter()
                    .find(|r| r.ctor == succ_name && r.nfields == 1)
                {
                    let pred_val = tc.nbe.alloc_val(NbeVal::LitNat(n.pred()));
                    let lp =
                        push_name_slice_as_levels(&mut tc.scratch.level_buf, &rec.level_params);
                    let mut rule_args =
                        Vec::with_capacity(prefix_count + 1 + (args.len() - major_idx - 1));
                    rule_args.extend_from_slice(&args[..prefix_count]);
                    rule_args.push(pred_val);
                    rule_args.extend_from_slice(&args[major_idx + 1..]);
                    let (sp, sp_len) = push_spine_vec(tc, EMPTY_SPINE, 0, &rule_args);
                    return Ok(RecStep::Reduced {
                        rule_rhs: rule.rhs,
                        lp,
                        la: const_ls,
                        spine: sp,
                        spine_len: sp_len,
                    });
                }
            }
        }
    }

    // Case C: major is `LitStr` and `String` is in `rec.all`.
    if let NbeVal::LitStr(str_expr) = &major_cloned {
        if env
            .well_known
            .string
            .is_some_and(|str_n| rec.all.contains(&str_n))
        {
            if let Some(expanded) = expand_lit_str(env, tc, *str_expr) {
                return Ok(RecStep::ExpandLitStr(expanded));
            }
        }
    }

    // Case D: K-like reduction (`rec.k == true`, Defense #5).
    if allow_infer_eta
        && rec.k
        && try_k_like_reduction(
            env,
            tc,
            rec,
            const_ls,
            &args[..rec.num_params as usize],
            major_val,
        )?
    {
        let rule = &rec.rules[0];
        let lp = push_name_slice_as_levels(&mut tc.scratch.level_buf, &rec.level_params);
        let mut rule_args = Vec::with_capacity(prefix_count + (args.len() - major_idx - 1));
        rule_args.extend_from_slice(&args[..prefix_count]);
        rule_args.extend_from_slice(&args[major_idx + 1..]);
        let (sp, sp_len) = push_spine_vec(tc, EMPTY_SPINE, 0, &rule_args);
        return Ok(RecStep::Reduced {
            rule_rhs: rule.rhs,
            lp,
            la: const_ls,
            spine: sp,
            spine_len: sp_len,
        });
    }

    // Case E: Structure-Eta on recursor major premise (`ind_meta.structure_eta.can_apply_at_runtime`).
    // Blocks indexed, recursive, multi-ctor, nested, and Prop-instantiated structures!
    if allow_infer_eta {
        if let Some(field_vals) = try_structure_eta_recursor(env, tc, rec, const_ls, major_val)? {
            let rule = &rec.rules[0];
            let lp = push_name_slice_as_levels(&mut tc.scratch.level_buf, &rec.level_params);
            let mut rule_args = Vec::with_capacity(
                prefix_count + field_vals.len() + (args.len() - major_idx - 1),
            );
            rule_args.extend_from_slice(&args[..prefix_count]);
            rule_args.extend_from_slice(&field_vals);
            rule_args.extend_from_slice(&args[major_idx + 1..]);
            let (sp, sp_len) = push_spine_vec(tc, EMPTY_SPINE, 0, &rule_args);
            return Ok(RecStep::Reduced {
                rule_rhs: rule.rhs,
                lp,
                la: const_ls,
                spine: sp,
                spine_len: sp_len,
            });
        }
    }

    Ok(RecStep::Stuck)
}

/// Structure-Eta reduction for a non-constructor recursor major premise,
/// matching Lean 4 `type_checker.cpp::reduce_recursor`.
///
/// Strictly gated on `ind_meta.structure_eta.eligible` (single non-nested, single ctor,
/// `num_indices == 0`, `!is_rec`, `!level_is_zero(result_level)`) AND runtime
/// `!is_prop(whnf(infer_type(major)?)?)`.
fn try_structure_eta_recursor<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    rec: &RecursorInfo,
    rec_ls: LevelSliceRef,
    major_val: ValId,
) -> Result<Option<Vec<ValId>>, KernelError> {
    if rec.all.len() != 1 || rec.rules.len() != 1 {
        return Ok(None);
    }
    let ind_name = rec.all[0];
    let Some(ind_meta) = env.get_ind_meta(tc.decl_cutoff, ind_name) else {
        return Ok(None);
    };
    if !ind_meta.structure_eta.eligible {
        return Ok(None);
    }
    let Some(ctor_name) = ind_meta.structure_eta.ctor_name else {
        return Ok(None);
    };
    let rule = &rec.rules[0];
    if rule.ctor != ctor_name || rule.nfields != ind_meta.structure_eta.num_fields {
        return Ok(None);
    }

    let major_expr = readback_val(env, tc, major_val)?;
    if tc
        .pool
        .get_expr(major_expr)
        .is_some_and(|h| h.loose_bvar_range != 0)
    {
        return Ok(None);
    }

    let major_ty = infer::infer_type(env, tc, major_expr)?;
    let major_ty_w = whnf(env, tc, major_ty)?;
    let major_ty_whnf = tc.pool.strip_mdata(major_ty_w);
    let (m_head, m_args) = unwrap_app_spine(&tc.pool, major_ty_whnf)?;
    let Some(mh) = tc.pool.get_expr(m_head) else {
        return Ok(None);
    };
    if mh.tag != ExprTag::Const
        || NameId(mh.a) != ind_name
        || m_args.len() != ind_meta.num_params as usize
    {
        return Ok(None);
    }

    let rec_levels = get_level_slice(&tc.scratch.level_buf, rec_ls).to_vec();
    let expected_ind_levels: &[LevelId] =
        if rec_levels.len() == ind_meta.level_params.len() + 1 {
            &rec_levels[1..]
        } else if rec_levels.len() == ind_meta.level_params.len() {
            &rec_levels
        } else {
            return Ok(None);
        };
    let m_ls = tc
        .pool
        .get_const_levels(m_head)
        .ok_or_else(|| KernelError::new("INVALID_EXPR", "invalid Const level slice"))?
        .to_vec();
    if !tc.pool.levels.is_equiv_slice(&m_ls, expected_ind_levels) {
        return Ok(None);
    }

    let inst_is_prop = infer::is_prop(env, tc, major_ty_whnf)?;
    if !ind_meta.structure_eta.can_apply_at_runtime(inst_is_prop) {
        return Ok(None);
    }

    let nf = rule.nfields as usize;
    let mut field_vals = Vec::with_capacity(nf);
    for i in 0..nf {
        field_vals.push(tc.nbe.alloc_val(NbeVal::NeutralProj {
            struct_name: ind_name,
            field_idx: i as u32,
            struct_val: major_val,
            spine: EMPTY_SPINE,
        }));
    }
    Ok(Some(field_vals))
}

/// Strict K-like reduction guard (Defense #5):
/// - `rec.k == true` (1 inductive, 1 zero-field constructor)
/// - Infer `major_ty = whnf(infer_type(major)?)` and `ctor_ty = whnf(infer_type(ctor params)?)`
/// - Both must unwrap to `Const(I, ls)` with `I == rec.all[0]` and equivalent levels
/// - Check `is_def_eq(m_arg, c_arg)?` for EVERY index (and param) argument!
fn try_k_like_reduction<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    rec: &RecursorInfo,
    rec_ls: LevelSliceRef,
    param_vals: &[ValId],
    major_val: ValId,
) -> Result<bool, KernelError> {
    if rec.rules.len() != 1 || rec.rules[0].nfields != 0 || rec.all.len() != 1 {
        return Ok(false);
    }
    let ind_name = rec.all[0];
    let ctor_name = rec.rules[0].ctor;
    let Some(ctor_info) = env.get_ctor(tc.decl_cutoff, ctor_name) else {
        return Ok(false);
    };

    let rec_levels = get_level_slice(&tc.scratch.level_buf, rec_ls).to_vec();
    let ctor_levels: &[LevelId] = if rec_levels.len() == ctor_info.level_params.len() + 1 {
        &rec_levels[1..]
    } else if rec_levels.len() == ctor_info.level_params.len() {
        &rec_levels
    } else {
        return Err(KernelError::new(
            "CONST_LEVEL_ARITY",
            "bad recursor level arity in K-like reduction",
        ));
    };

    let major_expr = readback_val(env, tc, major_val)?;
    if tc
        .pool
        .get_expr(major_expr)
        .is_some_and(|h| h.loose_bvar_range != 0)
    {
        // Open term from positivity check: cannot call `infer_type`.
        return Ok(false);
    }

    let mut ctor_app = tc.pool.mk_const(ctor_name, ctor_levels);
    for &pv in param_vals {
        let pe = readback_val(env, tc, pv)?;
        if tc.pool.get_expr(pe).is_some_and(|h| h.loose_bvar_range != 0) {
            return Ok(false);
        }
        ctor_app = tc.pool.mk_app(ctor_app, pe);
    }

    let major_ty = infer::infer_type(env, tc, major_expr)?;
    let major_ty_w = whnf(env, tc, major_ty)?;
    let major_ty_whnf = tc.pool.strip_mdata(major_ty_w);
    let ctor_ty = infer::infer_type(env, tc, ctor_app)?;
    let ctor_ty_w = whnf(env, tc, ctor_ty)?;
    let ctor_ty_whnf = tc.pool.strip_mdata(ctor_ty_w);

    let (m_head, m_args) = unwrap_app_spine(&tc.pool, major_ty_whnf)?;
    let (c_head, c_args) = unwrap_app_spine(&tc.pool, ctor_ty_whnf)?;

    let (Some(mh), Some(ch)) = (tc.pool.get_expr(m_head), tc.pool.get_expr(c_head)) else {
        return Ok(false);
    };
    if mh.tag != ExprTag::Const
        || ch.tag != ExprTag::Const
        || NameId(mh.a) != ind_name
        || NameId(ch.a) != ind_name
        || m_args.len() != c_args.len()
    {
        return Ok(false);
    }

    let m_ls = tc
        .pool
        .get_const_levels(m_head)
        .ok_or_else(|| KernelError::new("INVALID_EXPR", "invalid Const level slice"))?
        .to_vec();
    let c_ls = tc
        .pool
        .get_const_levels(c_head)
        .ok_or_else(|| KernelError::new("INVALID_EXPR", "invalid Const level slice"))?
        .to_vec();
    if !tc.pool.levels.is_equiv_slice(&m_ls, &c_ls) {
        return Ok(false);
    }

    // Check every index (start from `rec.num_params` first, then params if any).
    let np = (rec.num_params as usize).min(m_args.len());
    for r in np..m_args.len() {
        if !defeq::is_def_eq(env, tc, m_args[r], c_args[r])? {
            return Ok(false);
        }
    }
    for r in 0..np {
        if !defeq::is_def_eq(env, tc, m_args[r], c_args[r])? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn eval_native_nat_binop(
    env: &KernelEnv<'_>,
    tc: &mut TcState<'_>,
    op: NativeNatBinOp,
    n0: &NatVal,
    n1: &NatVal,
) -> Option<ValId> {
    match op {
        NativeNatBinOp::Add => Some(tc.nbe.alloc_val(NbeVal::LitNat(n0.add(n1)))),
        NativeNatBinOp::Sub => Some(tc.nbe.alloc_val(NbeVal::LitNat(n0.sub(n1)))),
        NativeNatBinOp::Mul => Some(tc.nbe.alloc_val(NbeVal::LitNat(n0.mul(n1)))),
        NativeNatBinOp::Pow => n0
            .checked_pow(n1)
            .map(|r| tc.nbe.alloc_val(NbeVal::LitNat(r))),
        NativeNatBinOp::Gcd => Some(tc.nbe.alloc_val(NbeVal::LitNat(n0.gcd(n1)))),
        NativeNatBinOp::Mod => Some(tc.nbe.alloc_val(NbeVal::LitNat(n0.mod_(n1)))),
        NativeNatBinOp::Div => Some(tc.nbe.alloc_val(NbeVal::LitNat(n0.div(n1)))),
        NativeNatBinOp::Land => Some(tc.nbe.alloc_val(NbeVal::LitNat(n0.land(n1)))),
        NativeNatBinOp::Lor => Some(tc.nbe.alloc_val(NbeVal::LitNat(n0.lor(n1)))),
        NativeNatBinOp::Xor => Some(tc.nbe.alloc_val(NbeVal::LitNat(n0.xor(n1)))),
        NativeNatBinOp::ShiftLeft => n0
            .checked_shift_left(n1)
            .map(|r| tc.nbe.alloc_val(NbeVal::LitNat(r))),
        NativeNatBinOp::ShiftRight => Some(tc.nbe.alloc_val(NbeVal::LitNat(n0.shift_right(n1)))),
        NativeNatBinOp::Beq | NativeNatBinOp::Ble => {
            let b = match op {
                NativeNatBinOp::Beq => n0.beq(n1),
                NativeNatBinOp::Ble => n0.ble(n1),
                _ => unreachable!(),
            };
            let b_name = if b {
                env.well_known.bool_true?
            } else {
                env.well_known.bool_false?
            };
            if !env.is_registered(tc.decl_cutoff, b_name) {
                return None;
            }
            Some(tc.nbe.alloc_val(NbeVal::ConstLazy {
                name: b_name,
                levels: EMPTY_LEVEL_SLICE,
                spine: EMPTY_SPINE,
            }))
        }
    }
}

#[inline]
fn compute_env_len(tc: &TcState<'_>, env: EnvId) -> u32 {
    if env == EMPTY_ENV {
        0
    } else {
        tc.nbe.get_env(env).len
    }
}

#[inline]
fn collect_spine_vec(tc: &TcState<'_>, mut spine: SpineId) -> Vec<ValId> {
    let mut out = Vec::new();
    while spine != EMPTY_SPINE {
        let node = tc.nbe.get_spine(spine);
        out.push(node.arg);
        spine = node.prev;
    }
    out
}

#[inline]
fn collect_env_vec_capped(tc: &TcState<'_>, mut env: EnvId, cap: usize) -> Vec<ValId> {
    let mut out = Vec::new();
    while env != EMPTY_ENV && out.len() < cap {
        let node = tc.nbe.get_env(env);
        out.push(node.val);
        env = node.prev;
    }
    out
}

// ============================================================================
// Iterative Readback (`NbeVal` -> `ExprId`, zero OS stack recursion)
// ============================================================================

enum RbHead {
    Fixed(ExprId),
    Proj {
        struct_name: NameId,
        field_idx: u32,
        struct_val: ValId,
    },
}

enum RbTask {
    Enter(ValId),
    FinishApp {
        val_id: ValId,
        head: RbHead,
        spine_vals: Vec<ValId>,
    },
    FinishLamPi {
        val_id: ValId,
        is_lam: bool,
        binder_name: NameId,
        binder_info: BinderInfo,
        dom: ExprId,
        body: ExprId,
        env_vals: Vec<ValId>,
        lp: LevelSliceRef,
        la: LevelSliceRef,
    },
    FinishThunk {
        val_id: ValId,
        expr: ExprId,
        env_vals: Vec<ValId>,
        lp: LevelSliceRef,
        la: LevelSliceRef,
    },
}

fn readback_val<'a>(
    _env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    root_val: ValId,
) -> Result<ExprId, KernelError> {
    let mut memo: FxHashMap<ValId, ExprId> = FxHashMap::default();
    let mut stack: Vec<RbTask> = vec![RbTask::Enter(root_val)];

    while let Some(task) = stack.pop() {
        match task {
            RbTask::Enter(vid) => {
                if memo.contains_key(&vid) {
                    continue;
                }
                let val = tc.nbe.get_val(vid).clone();
                match val {
                    NbeVal::Sort(lvl) => {
                        let e = tc.pool.mk_sort(lvl);
                        memo.insert(vid, e);
                    }
                    NbeVal::LitNat(n) => {
                        let e = tc.pool.mk_nat(n);
                        memo.insert(vid, e);
                    }
                    NbeVal::LitStr(expr) => {
                        memo.insert(vid, expr);
                    }
                    NbeVal::ConstLazy {
                        name,
                        levels,
                        spine,
                    } => {
                        let ls = get_level_slice(&tc.scratch.level_buf, levels).to_vec();
                        let head_e = tc.pool.mk_const(name, &ls);
                        if spine == EMPTY_SPINE {
                            memo.insert(vid, head_e);
                        } else {
                            let spine_vals = collect_spine_vec(tc, spine);
                            stack.push(RbTask::FinishApp {
                                val_id: vid,
                                head: RbHead::Fixed(head_e),
                                spine_vals: spine_vals.clone(),
                            });
                            for &sv in spine_vals.iter().rev() {
                                if !memo.contains_key(&sv) {
                                    stack.push(RbTask::Enter(sv));
                                }
                            }
                        }
                    }
                    NbeVal::NeutralFVar { fvar, spine } => {
                        let head_e = tc.pool.mk_fvar(fvar);
                        if spine == EMPTY_SPINE {
                            memo.insert(vid, head_e);
                        } else {
                            let spine_vals = collect_spine_vec(tc, spine);
                            stack.push(RbTask::FinishApp {
                                val_id: vid,
                                head: RbHead::Fixed(head_e),
                                spine_vals: spine_vals.clone(),
                            });
                            for &sv in spine_vals.iter().rev() {
                                if !memo.contains_key(&sv) {
                                    stack.push(RbTask::Enter(sv));
                                }
                            }
                        }
                    }
                    NbeVal::NeutralBVar { idx, spine } => {
                        let head_e = tc.pool.mk_bvar(idx);
                        if spine == EMPTY_SPINE {
                            memo.insert(vid, head_e);
                        } else {
                            let spine_vals = collect_spine_vec(tc, spine);
                            stack.push(RbTask::FinishApp {
                                val_id: vid,
                                head: RbHead::Fixed(head_e),
                                spine_vals: spine_vals.clone(),
                            });
                            for &sv in spine_vals.iter().rev() {
                                if !memo.contains_key(&sv) {
                                    stack.push(RbTask::Enter(sv));
                                }
                            }
                        }
                    }
                    NbeVal::NeutralProj {
                        struct_name,
                        field_idx,
                        struct_val,
                        spine,
                    } => {
                        let spine_vals = collect_spine_vec(tc, spine);
                        stack.push(RbTask::FinishApp {
                            val_id: vid,
                            head: RbHead::Proj {
                                struct_name,
                                field_idx,
                                struct_val,
                            },
                            spine_vals: spine_vals.clone(),
                        });
                        for &sv in spine_vals.iter().rev() {
                            if !memo.contains_key(&sv) {
                                stack.push(RbTask::Enter(sv));
                            }
                        }
                        if !memo.contains_key(&struct_val) {
                            stack.push(RbTask::Enter(struct_val));
                        }
                    }
                    NbeVal::Lam {
                        binder_name,
                        binder_info,
                        domain_ty,
                        body,
                        env: c_env,
                        level_params,
                        level_args,
                    } => {
                        let env_vals = if c_env == EMPTY_ENV {
                            Vec::new()
                        } else {
                            let dom_lbr = tc
                                .pool
                                .get_expr(domain_ty)
                                .map(|h| h.loose_bvar_range)
                                .unwrap_or(u16::MAX);
                            let bod_lbr = tc
                                .pool
                                .get_expr(body)
                                .map(|h| h.loose_bvar_range)
                                .unwrap_or(u16::MAX);
                            if dom_lbr == 0 && bod_lbr <= 1 {
                                Vec::new()
                            } else if dom_lbr != u16::MAX && bod_lbr != u16::MAX {
                                let needed =
                                    (dom_lbr as usize).max((bod_lbr as usize).saturating_sub(1));
                                collect_env_vec_capped(tc, c_env, needed)
                            } else {
                                collect_env_vec_capped(tc, c_env, usize::MAX)
                            }
                        };
                        if env_vals.is_empty() {
                            let res = finish_lam_pi_readback(
                                tc,
                                true,
                                binder_name,
                                binder_info,
                                domain_ty,
                                body,
                                &[],
                                level_params,
                                level_args,
                            );
                            memo.insert(vid, res);
                        } else {
                            stack.push(RbTask::FinishLamPi {
                                val_id: vid,
                                is_lam: true,
                                binder_name,
                                binder_info,
                                dom: domain_ty,
                                body,
                                env_vals: env_vals.clone(),
                                lp: level_params,
                                la: level_args,
                            });
                            for &ev in env_vals.iter().rev() {
                                if !memo.contains_key(&ev) {
                                    stack.push(RbTask::Enter(ev));
                                }
                            }
                        }
                    }
                    NbeVal::Pi {
                        binder_name,
                        binder_info,
                        domain_ty,
                        body,
                        env: c_env,
                        level_params,
                        level_args,
                    } => {
                        let env_vals = if c_env == EMPTY_ENV {
                            Vec::new()
                        } else {
                            let dom_lbr = tc
                                .pool
                                .get_expr(domain_ty)
                                .map(|h| h.loose_bvar_range)
                                .unwrap_or(u16::MAX);
                            let bod_lbr = tc
                                .pool
                                .get_expr(body)
                                .map(|h| h.loose_bvar_range)
                                .unwrap_or(u16::MAX);
                            if dom_lbr == 0 && bod_lbr <= 1 {
                                Vec::new()
                            } else if dom_lbr != u16::MAX && bod_lbr != u16::MAX {
                                let needed =
                                    (dom_lbr as usize).max((bod_lbr as usize).saturating_sub(1));
                                collect_env_vec_capped(tc, c_env, needed)
                            } else {
                                collect_env_vec_capped(tc, c_env, usize::MAX)
                            }
                        };
                        if env_vals.is_empty() {
                            let res = finish_lam_pi_readback(
                                tc,
                                false,
                                binder_name,
                                binder_info,
                                domain_ty,
                                body,
                                &[],
                                level_params,
                                level_args,
                            );
                            memo.insert(vid, res);
                        } else {
                            stack.push(RbTask::FinishLamPi {
                                val_id: vid,
                                is_lam: false,
                                binder_name,
                                binder_info,
                                dom: domain_ty,
                                body,
                                env_vals: env_vals.clone(),
                                lp: level_params,
                                la: level_args,
                            });
                            for &ev in env_vals.iter().rev() {
                                if !memo.contains_key(&ev) {
                                    stack.push(RbTask::Enter(ev));
                                }
                            }
                        }
                    }
                    NbeVal::Thunk {
                        expr,
                        env: t_env,
                        level_params,
                        level_args,
                    } => {
                        let env_vals = if t_env == EMPTY_ENV {
                            Vec::new()
                        } else {
                            let lbr = tc
                                .pool
                                .get_expr(expr)
                                .map(|h| h.loose_bvar_range)
                                .unwrap_or(u16::MAX);
                            if lbr == 0 {
                                Vec::new()
                            } else if lbr != u16::MAX {
                                collect_env_vec_capped(tc, t_env, lbr as usize)
                            } else {
                                collect_env_vec_capped(tc, t_env, usize::MAX)
                            }
                        };
                        if env_vals.is_empty() {
                            let e1 = subst_expr_with_ref(
                                &mut tc.pool,
                                &tc.scratch.level_buf,
                                expr,
                                level_params,
                                level_args,
                            );
                            memo.insert(vid, e1);
                        } else {
                            stack.push(RbTask::FinishThunk {
                                val_id: vid,
                                expr,
                                env_vals: env_vals.clone(),
                                lp: level_params,
                                la: level_args,
                            });
                            for &ev in env_vals.iter().rev() {
                                if !memo.contains_key(&ev) {
                                    stack.push(RbTask::Enter(ev));
                                }
                            }
                        }
                    }
                }
            }

            RbTask::FinishApp {
                val_id,
                head,
                spine_vals,
            } => {
                let mut acc = match head {
                    RbHead::Fixed(e) => e,
                    RbHead::Proj {
                        struct_name,
                        field_idx,
                        struct_val,
                    } => {
                        let se = memo[&struct_val];
                        tc.pool.mk_proj(struct_name, field_idx, se)
                    }
                };
                for sv in spine_vals {
                    let ae = memo[&sv];
                    acc = tc.pool.mk_app(acc, ae);
                }
                memo.insert(val_id, acc);
            }

            RbTask::FinishLamPi {
                val_id,
                is_lam,
                binder_name,
                binder_info,
                dom,
                body,
                env_vals,
                lp,
                la,
            } => {
                let mut env_exprs = Vec::with_capacity(env_vals.len());
                for ev in env_vals {
                    env_exprs.push(memo[&ev]);
                }
                let res = finish_lam_pi_readback(
                    tc,
                    is_lam,
                    binder_name,
                    binder_info,
                    dom,
                    body,
                    &env_exprs,
                    lp,
                    la,
                );
                memo.insert(val_id, res);
            }

            RbTask::FinishThunk {
                val_id,
                expr,
                env_vals,
                lp,
                la,
            } => {
                let mut env_exprs = Vec::with_capacity(env_vals.len());
                for ev in env_vals {
                    env_exprs.push(memo[&ev]);
                }
                let e1 = subst_expr_with_ref(&mut tc.pool, &tc.scratch.level_buf, expr, lp, la);
                let res = if env_exprs.is_empty() {
                    e1
                } else {
                    tc.pool.instantiate_bvars(e1, &env_exprs)
                };
                memo.insert(val_id, res);
            }
        }
    }

    Ok(memo[&root_val])
}

fn subst_expr_with_ref(
    pool: &mut ExprPool<'_>,
    level_buf: &[LevelId],
    expr: ExprId,
    lp: LevelSliceRef,
    la: LevelSliceRef,
) -> ExprId {
    if lp.len == 0 || la.len == 0 {
        return expr;
    }
    if pool
        .get_expr(expr)
        .is_some_and(|h| (h.flags & expr_flags::HAS_LEVEL_PARAM) == 0)
    {
        return expr;
    }
    let p_slice = get_level_slice(level_buf, lp);
    let params: Vec<NameId> = p_slice.iter().map(|l| NameId(l.0)).collect();
    let args = get_level_slice(level_buf, la).to_vec();
    pool.subst_levels(expr, &params, &args)
}

#[allow(clippy::too_many_arguments)]
fn finish_lam_pi_readback(
    tc: &mut TcState<'_>,
    is_lam: bool,
    binder_name: NameId,
    binder_info: BinderInfo,
    dom: ExprId,
    body: ExprId,
    env_exprs: &[ExprId],
    lp: LevelSliceRef,
    la: LevelSliceRef,
) -> ExprId {
    let dom1 = subst_expr_with_ref(&mut tc.pool, &tc.scratch.level_buf, dom, lp, la);
    let dom2 = if env_exprs.is_empty() {
        dom1
    } else {
        tc.pool.instantiate_bvars(dom1, env_exprs)
    };
    let body1 = subst_expr_with_ref(&mut tc.pool, &tc.scratch.level_buf, body, lp, la);
    let body2 = if env_exprs.is_empty() {
        body1
    } else {
        instantiate_bvars_under_binder(&mut tc.pool, body1, env_exprs, 1)
    };
    if is_lam {
        tc.pool.mk_lam(binder_name, dom2, body2, binder_info)
    } else {
        tc.pool.mk_forall(binder_name, dom2, body2, binder_info)
    }
}

/// Iterative, DAG-memoized substitution of `args[0] .. args[k-1]` starting at binder depth `init_depth`
/// (preserving all `BVar(j)` with `j < init_depth`, substituting `BVar(init_depth + i) -> shift(args[i], init_depth + delta)`,
/// and lowering `BVar(m)` with `m >= init_depth + k` to `BVar(m - k)`).
pub(crate) fn instantiate_bvars_under_binder(
    pool: &mut ExprPool<'_>,
    body: ExprId,
    args: &[ExprId],
    init_depth: u32,
) -> ExprId {
    if args.is_empty() {
        return body;
    }
    if init_depth == 0 {
        return pool.instantiate_bvars(body, args);
    }
    let root_hot = match pool.get_expr(body) {
        Some(h) => h,
        None => return body,
    };
    if root_hot.loose_bvar_range != u16::MAX && (root_hot.loose_bvar_range as u32) <= init_depth {
        return body;
    }
    let n_args = u32::try_from(args.len()).expect("instantiate_bvars_under_binder: args overflow");

    enum Task {
        Enter(ExprId, u32),
        Finish {
            orig: ExprId,
            depth: u32,
            hot: crate::types::ExprHot,
        },
    }

    let mut shifted_arg_cache: FxHashMap<(usize, u32), ExprId> = FxHashMap::default();
    let mut memo: FxHashMap<(ExprId, u32), ExprId> = FxHashMap::default();
    let mut stack = vec![Task::Enter(body, init_depth)];

    while let Some(task) = stack.pop() {
        match task {
            Task::Enter(id, depth) => {
                if memo.contains_key(&(id, depth)) {
                    continue;
                }
                let hot = pool.get_expr(id).expect("ExprId out of bounds");
                if hot.loose_bvar_range != u16::MAX && (hot.loose_bvar_range as u32) <= depth {
                    memo.insert((id, depth), id);
                    continue;
                }
                match hot.tag {
                    ExprTag::BVar => {
                        let res = if hot.a < depth {
                            id
                        } else {
                            let rel = (hot.a - depth) as usize;
                            if rel < args.len() {
                                let arg = args[rel];
                                if depth == 0
                                    || pool
                                        .get_expr(arg)
                                        .is_some_and(|h| h.loose_bvar_range == 0)
                                {
                                    arg
                                } else if let Some(&cached) = shifted_arg_cache.get(&(rel, depth)) {
                                    cached
                                } else {
                                    let s = pool.shift_bvars(arg, depth as i32, 0);
                                    shifted_arg_cache.insert((rel, depth), s);
                                    s
                                }
                            } else {
                                pool.mk_bvar(hot.a - n_args)
                            }
                        };
                        memo.insert((id, depth), res);
                    }
                    ExprTag::Sort | ExprTag::Const | ExprTag::LitNat | ExprTag::LitStr
                    | ExprTag::FVar => {
                        memo.insert((id, depth), id);
                    }
                    ExprTag::App | ExprTag::Lam | ExprTag::ForallE | ExprTag::LetE
                    | ExprTag::Proj | ExprTag::MData => {
                        stack.push(Task::Finish {
                            orig: id,
                            depth,
                            hot,
                        });
                        match hot.tag {
                            ExprTag::App => {
                                let c0 = ExprId(hot.a);
                                let c1 = ExprId(hot.b);
                                if !memo.contains_key(&(c1, depth)) {
                                    stack.push(Task::Enter(c1, depth));
                                }
                                if c0 != c1 && !memo.contains_key(&(c0, depth)) {
                                    stack.push(Task::Enter(c0, depth));
                                }
                            }
                            ExprTag::Lam | ExprTag::ForallE => {
                                let c0 = ExprId(hot.a);
                                let c1 = ExprId(hot.b);
                                let nd = depth + 1;
                                if !memo.contains_key(&(c1, nd)) {
                                    stack.push(Task::Enter(c1, nd));
                                }
                                if !memo.contains_key(&(c0, depth)) {
                                    stack.push(Task::Enter(c0, depth));
                                }
                            }
                            ExprTag::LetE => {
                                let c0 = ExprId(hot.a);
                                let c1 = ExprId(hot.b);
                                let c2 = ExprId(hot.c);
                                let nd = depth + 1;
                                if !memo.contains_key(&(c2, nd)) {
                                    stack.push(Task::Enter(c2, nd));
                                }
                                if !memo.contains_key(&(c1, depth)) {
                                    stack.push(Task::Enter(c1, depth));
                                }
                                if c0 != c1 && !memo.contains_key(&(c0, depth)) {
                                    stack.push(Task::Enter(c0, depth));
                                }
                            }
                            ExprTag::Proj => {
                                let c0 = ExprId(hot.c);
                                if !memo.contains_key(&(c0, depth)) {
                                    stack.push(Task::Enter(c0, depth));
                                }
                            }
                            ExprTag::MData => {
                                let c0 = ExprId(hot.a);
                                if !memo.contains_key(&(c0, depth)) {
                                    stack.push(Task::Enter(c0, depth));
                                }
                            }
                            _ => unreachable!(),
                        }
                    }
                }
            }
            Task::Finish { orig, depth, hot } => {
                let res = match hot.tag {
                    ExprTag::App => {
                        let c0 = memo[&(ExprId(hot.a), depth)];
                        let c1 = memo[&(ExprId(hot.b), depth)];
                        if c0.0 == hot.a && c1.0 == hot.b {
                            orig
                        } else {
                            pool.mk_app(c0, c1)
                        }
                    }
                    ExprTag::Lam => {
                        let c0 = memo[&(ExprId(hot.a), depth)];
                        let c1 = memo[&(ExprId(hot.b), depth + 1)];
                        if c0.0 == hot.a && c1.0 == hot.b {
                            orig
                        } else {
                            let cb = pool.get_binder(orig).unwrap_or(ColdBinder {
                                name: NameId::ANONYMOUS,
                                info: BinderInfo::Default,
                            });
                            pool.mk_lam(cb.name, c0, c1, cb.info)
                        }
                    }
                    ExprTag::ForallE => {
                        let c0 = memo[&(ExprId(hot.a), depth)];
                        let c1 = memo[&(ExprId(hot.b), depth + 1)];
                        if c0.0 == hot.a && c1.0 == hot.b {
                            orig
                        } else {
                            let cb = pool.get_binder(orig).unwrap_or(ColdBinder {
                                name: NameId::ANONYMOUS,
                                info: BinderInfo::Default,
                            });
                            pool.mk_forall(cb.name, c0, c1, cb.info)
                        }
                    }
                    ExprTag::LetE => {
                        let c0 = memo[&(ExprId(hot.a), depth)];
                        let c1 = memo[&(ExprId(hot.b), depth)];
                        let c2 = memo[&(ExprId(hot.c), depth + 1)];
                        if c0.0 == hot.a && c1.0 == hot.b && c2.0 == hot.c {
                            orig
                        } else {
                            let non_dep = (hot.flags & crate::types::expr_flags::NON_DEP_LET) != 0;
                            pool.mk_let(NameId::ANONYMOUS, c0, c1, c2, non_dep)
                        }
                    }
                    ExprTag::Proj => {
                        let c0 = memo[&(ExprId(hot.c), depth)];
                        if c0.0 == hot.c {
                            orig
                        } else {
                            pool.mk_proj(NameId(hot.a), hot.b, c0)
                        }
                    }
                    ExprTag::MData => {
                        let c0 = memo[&(ExprId(hot.a), depth)];
                        if c0.0 == hot.a {
                            orig
                        } else {
                            pool.mk_mdata(c0)
                        }
                    }
                    _ => orig,
                };
                memo.insert((orig, depth), res);
            }
        }
    }

    memo[&(body, init_depth)]
}

// ============================================================================
// Shared Crate-Internal Helpers for `defeq.rs` / `infer.rs`
// ============================================================================

/// Iteratively unwrap an `App` spine (stripping `MData`), returning `(head, [a_0, ..., a_{k-1}])`.
pub(crate) fn unwrap_app_spine(
    pool: &ExprPool<'_>,
    root: ExprId,
) -> Result<(ExprId, Vec<ExprId>), KernelError> {
    let mut cur = pool.strip_mdata(root);
    let mut args = Vec::new();
    let max_steps = pool.arena.expr_hot.len() + pool.scratch_len() + 4;
    for _ in 0..max_steps {
        let hot = pool.get_expr(cur).ok_or_else(|| {
            KernelError::new("INVALID_EXPR", format!("ExprId({}) out of bounds", cur.0))
        })?;
        if hot.tag == ExprTag::App {
            args.push(ExprId(hot.b));
            cur = pool.strip_mdata(ExprId(hot.a));
        } else {
            args.reverse();
            return Ok((cur, args));
        }
    }
    Err(KernelError::new("INVALID_EXPR", "cyclic App spine"))
}

/// Expand a `LitStr` expression by Unicode scalar values (`str::chars()`) into:
/// `String.ofList (List.cons.{0} Char (Char.ofNat (LitNat codepoint)) ... (List.nil.{0} Char))`.
pub(crate) fn expand_lit_str<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    str_expr: ExprId,
) -> Option<ExprId> {
    let s = tc.pool.get_str(str_expr)?;
    let codepoints: Vec<u32> = s.chars().map(|c| c as u32).collect();

    let char_n = env.well_known.char_?;
    let char_of_nat_n = env.well_known.char_of_nat?;
    let list_nil_n = env.well_known.list_nil?;
    let list_cons_n = env.well_known.list_cons?;
    if !env.is_registered(tc.decl_cutoff, char_n)
        || !env.is_registered(tc.decl_cutoff, char_of_nat_n)
        || !env.is_registered(tc.decl_cutoff, list_nil_n)
        || !env.is_registered(tc.decl_cutoff, list_cons_n)
    {
        return None;
    }

    let str_ctor_fn = match env.well_known.string_of_list {
        Some(n) if env.is_registered(tc.decl_cutoff, n) => n,
        _ => match env.well_known.string_mk {
            Some(n) if env.is_registered(tc.decl_cutoff, n) => n,
            _ => return None,
        },
    };

    let char_ty = tc.pool.mk_const(char_n, &[]);
    let list_nil = tc.pool.mk_const(list_nil_n, &[LevelId::ZERO]);
    let mut list_acc = tc.pool.mk_app(list_nil, char_ty);

    let list_cons = tc.pool.mk_const(list_cons_n, &[LevelId::ZERO]);
    let list_cons_char = tc.pool.mk_app(list_cons, char_ty);
    let char_of_nat = tc.pool.mk_const(char_of_nat_n, &[]);

    for &cp in codepoints.iter().rev() {
        let nat_cp = tc.pool.mk_nat_u64(cp as u64);
        let ch = tc.pool.mk_app(char_of_nat, nat_cp);
        let cons_ch = tc.pool.mk_app(list_cons_char, ch);
        list_acc = tc.pool.mk_app(cons_ch, list_acc);
    }

    let wrap = tc.pool.mk_const(str_ctor_fn, &[]);
    Some(tc.pool.mk_app(wrap, list_acc))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::intern::GlobalArena;
    use crate::types::{LevelNode, QuotKind, ReducibilityHints};

    fn finalize_arena(mut arena: GlobalArena, decls: Vec<Decl>) -> GlobalArena {
        for d in decls {
            arena.push_decl(d);
        }
        arena
    }

    fn setup_env<'a>(arena: &'a GlobalArena) -> (KernelEnv<'a>, TcState<'a>) {
        let mut env = KernelEnv::new(arena);
        for (i, d) in arena.decls.iter().enumerate() {
            let did = crate::types::DeclId(i as u32);
            env.registered.insert(d.name(), did);
            match d {
                Decl::Constructor(c) => {
                    env.ctors.insert(c.name, c.clone());
                }
                Decl::Recursor(r) => {
                    env.recs.insert(r.name, r.clone());
                }
                Decl::Quot { name, kind, .. } => match kind {
                    QuotKind::Type => env.quot_state.quot_type = Some(*name),
                    QuotKind::Ctor => env.quot_state.quot_ctor = Some(*name),
                    QuotKind::Lift => env.quot_state.quot_lift = Some(*name),
                    QuotKind::Ind => env.quot_state.quot_ind = Some(*name),
                },
                _ => {}
            }
        }
        let tc = TcState::new(arena);
        (env, tc)
    }

    fn assert_expr_struct_eq(pool: &ExprPool<'_>, a: ExprId, b: ExprId) {
        let mut stack = vec![(a, b)];
        while let Some((x, y)) = stack.pop() {
            let x = pool.strip_mdata(x);
            let y = pool.strip_mdata(y);
            if x == y {
                continue;
            }
            let hx = pool.get_expr(x).expect("valid x");
            let hy = pool.get_expr(y).expect("valid y");
            assert_eq!(hx.tag, hy.tag, "tag mismatch: {:?} vs {:?}", hx.tag, hy.tag);
            match hx.tag {
                ExprTag::BVar | ExprTag::Sort | ExprTag::FVar => assert_eq!(hx.a, hy.a),
                ExprTag::Const => {
                    assert_eq!(hx.a, hy.a);
                    assert_eq!(pool.get_const_levels(x), pool.get_const_levels(y));
                }
                ExprTag::App | ExprTag::Lam | ExprTag::ForallE => {
                    stack.push((ExprId(hx.a), ExprId(hy.a)));
                    stack.push((ExprId(hx.b), ExprId(hy.b)));
                }
                ExprTag::LetE => {
                    stack.push((ExprId(hx.a), ExprId(hy.a)));
                    stack.push((ExprId(hx.b), ExprId(hy.b)));
                    stack.push((ExprId(hx.c), ExprId(hy.c)));
                }
                ExprTag::LitNat => assert_eq!(pool.get_nat_val(x), pool.get_nat_val(y)),
                ExprTag::LitStr => assert_eq!(pool.get_str(x), pool.get_str(y)),
                ExprTag::Proj => {
                    assert_eq!(hx.a, hy.a);
                    assert_eq!(hx.b, hy.b);
                    stack.push((ExprId(hx.c), ExprId(hy.c)));
                }
                ExprTag::MData => unreachable!(),
            }
        }
    }

    #[test]
    fn whnf_vs_whnf_core_and_cache_isolation() {
        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_id = arena.intern_name_str(NameId::ANONYMOUS, "myId");
        let n_x = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let b0 = arena.intern_bvar(0);
        let lam_id = arena.intern_lam(n_x, sort1, b0, BinderInfo::Default);
        let ty_id = arena.intern_forall(n_x, sort1, sort1, BinderInfo::Default);

        let d_id = Decl::Definition {
            name: n_id,
            level_params: Box::new([]),
            ty: ty_id,
            val: lam_id,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: Box::new([n_id]),
        };
        let arena = finalize_arena(arena, vec![d_id]);
        let (env, mut tc) = setup_env(&arena);

        let c_id = tc.pool.mk_const(n_id, &[]);
        let app_e = tc.pool.mk_app(c_id, prop);

        // `whnf_core` must NOT unfold `myId` head, and must NOT pollute `whnf_cache`!
        let core_res = whnf_core(&env, &mut tc, app_e).unwrap();
        assert_eq!(core_res, app_e);
        assert!(tc.scratch.whnf_cache.get(&app_e.0).is_none());

        // `whnf` DOES unfold `myId` head and caches ONLY full `whnf` result.
        let full_res = whnf(&env, &mut tc, app_e).unwrap();
        assert_expr_struct_eq(&tc.pool, full_res, prop);
        assert_eq!(tc.scratch.whnf_cache.get(&app_e.0), Some(&full_res.0));

        // Subsequent `whnf_core` MUST still NOT return the cached `whnf` result!
        let core_res2 = whnf_core(&env, &mut tc, app_e).unwrap();
        assert_eq!(core_res2, app_e);
    }

    #[test]
    fn whnf_let_fvar_and_open_bvar_and_closure_level_subst() {
        let mut arena = GlobalArena::new();
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort_u = arena.intern_sort(lu);
        let sort0 = arena.intern_sort(LevelId::ZERO);
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);

        let n_fam = arena.intern_name_str(NameId::ANONYMOUS, "Family");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        // Family.{u} : Sort u -> Sort (succ u) := fun (_ : Sort u) => Sort u
        let fam_val = arena.intern_lam(nx, sort_u, sort_u, BinderInfo::Default);
        let succ_lu = arena.intern_level(LevelNode::Succ(lu));
        let sort_succ_u = arena.intern_sort(succ_lu);
        let fam_ty = arena.intern_forall(nx, sort_u, sort_succ_u, BinderInfo::Default);
        let d_fam = Decl::Definition {
            name: n_fam,
            level_params: Box::new([nu]),
            ty: fam_ty,
            val: fam_val,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: Box::new([n_fam]),
        };

        let arena = finalize_arena(arena, vec![d_fam]);
        let (env, mut tc) = setup_env(&arena);

        // 1. Closure level_subst (Defense #3): Family.{1} vs Family.{0} must read back with distinct level_subst!
        let f1 = tc.pool.mk_const(n_fam, &[l1]);
        let f0 = tc.pool.mk_const(n_fam, &[LevelId::ZERO]);
        let w1 = whnf(&env, &mut tc, f1).unwrap();
        let w0 = whnf(&env, &mut tc, f0).unwrap();
        assert_ne!(w1, w0);
        let exp1 = tc.pool.mk_lam(nx, sort1, sort1, BinderInfo::Default);
        let exp0 = tc.pool.mk_lam(nx, sort0, sort0, BinderInfo::Default);
        assert_expr_struct_eq(&tc.pool, w1, exp1);
        assert_expr_struct_eq(&tc.pool, w0, exp0);

        // 2. Let-bound FVar zeta-unfolding in `whnf_core`
        let fv = tc.local_ctx.push_let(sort1, sort0, BinderInfo::Default);
        let fv_e = tc.pool.mk_fvar(fv);
        let w_fv = whnf_core(&env, &mut tc, fv_e).unwrap();
        assert_expr_struct_eq(&tc.pool, w_fv, sort0);

        // 3. Open-term `whnf`: `(fun _ : Sort 0 => #1) (Sort 0)` -> `#0` (shifted properly!)
        let b1 = tc.pool.mk_bvar(1);
        let lam_open = tc.pool.mk_lam(nx, sort0, b1, BinderInfo::Default);
        let app_open = tc.pool.mk_app(lam_open, sort0);
        let res_open = whnf(&env, &mut tc, app_open).unwrap();
        assert_eq!(res_open, tc.pool.mk_bvar(0));

        // Open-term under binder: `(fun _ : Sort 0 => fun _ : Sort 0 => #2) (Sort 0)` -> `fun _ => #1`
        let b2 = tc.pool.mk_bvar(2);
        let inner_lam = tc.pool.mk_lam(nx, sort0, b2, BinderInfo::Default);
        let outer_lam = tc.pool.mk_lam(nx, sort0, inner_lam, BinderInfo::Default);
        let app_open2 = tc.pool.mk_app(outer_lam, sort0);
        let res_open2 = whnf(&env, &mut tc, app_open2).unwrap();
        let sb1 = tc.pool.mk_bvar(1);
        let expected_open2 = tc.pool.mk_lam(nx, sort0, sb1, BinderInfo::Default);
        assert_eq!(res_open2, expected_open2);
    }

    #[test]
    fn whnf_nat_1_plus_14_and_excludes_log2_pred() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_zero = arena.intern_name_str(n_nat, "zero");
        let n_succ = arena.intern_name_str(n_nat, "succ");
        let n_add = arena.intern_name_str(n_nat, "add");
        let n_beq = arena.intern_name_str(n_nat, "beq");
        let n_log2 = arena.intern_name_str(n_nat, "log2");
        let n_pred = arena.intern_name_str(n_nat, "pred");
        let n_bool = arena.intern_name_str(NameId::ANONYMOUS, "Bool");
        let n_true = arena.intern_name_str(n_bool, "true");
        let n_false = arena.intern_name_str(n_bool, "false");

        let nat_c = arena.intern_const(n_nat, &[]);
        let bool_c = arena.intern_const(n_bool, &[]);
        let b0 = arena.intern_bvar(0);
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let id_nat = arena.intern_lam(nx, nat_c, b0, BinderInfo::Default);
        let nat_to_nat = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);
        let nat2_to_nat = arena.intern_forall(nx, nat_c, nat_to_nat, BinderInfo::Default);
        let nat_to_bool = arena.intern_forall(nx, nat_c, bool_c, BinderInfo::Default);
        let nat2_to_bool = arena.intern_forall(nx, nat_c, nat_to_bool, BinderInfo::Default);

        let decls = vec![
            Decl::Axiom { name: n_nat, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_zero, level_params: Box::new([]), ty: nat_c, is_unsafe: false },
            Decl::Axiom { name: n_succ, level_params: Box::new([]), ty: nat_to_nat, is_unsafe: false },
            Decl::Axiom { name: n_add, level_params: Box::new([]), ty: nat2_to_nat, is_unsafe: false },
            Decl::Axiom { name: n_beq, level_params: Box::new([]), ty: nat2_to_bool, is_unsafe: false },
            Decl::Axiom { name: n_bool, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_true, level_params: Box::new([]), ty: bool_c, is_unsafe: false },
            Decl::Axiom { name: n_false, level_params: Box::new([]), ty: bool_c, is_unsafe: false },
            // Custom `Nat.log2 := fun n => n` (attack `nat-log2-not-native-bad`)
            Decl::Definition {
                name: n_log2,
                level_params: Box::new([]),
                ty: nat_to_nat,
                val: id_nat,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: Box::new([n_log2]),
            },
            // Custom `Nat.pred := fun n => n`
            Decl::Definition {
                name: n_pred,
                level_params: Box::new([]),
                ty: nat_to_nat,
                val: id_nat,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: Box::new([n_pred]),
            },
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        let lit8 = tc.pool.mk_nat_u64(8);
        let lit3 = tc.pool.mk_nat_u64(3);
        let succ_c = tc.pool.mk_const(n_succ, &[]);
        let add_c = tc.pool.mk_const(n_add, &[]);
        let beq_c = tc.pool.mk_const(n_beq, &[]);
        let log2_c = tc.pool.mk_const(n_log2, &[]);
        let pred_c = tc.pool.mk_const(n_pred, &[]);

        // `Nat.succ 8` -> `9`
        let s8 = tc.pool.mk_app(succ_c, lit8);
        assert_eq!(whnf_core(&env, &mut tc, s8).unwrap(), tc.pool.mk_nat_u64(9));

        // `Nat.add 8 3` -> `11`
        let add_8 = tc.pool.mk_app(add_c, lit8);
        let add_8_3 = tc.pool.mk_app(add_8, lit3);
        assert_eq!(
            whnf_core(&env, &mut tc, add_8_3).unwrap(),
            tc.pool.mk_nat_u64(11)
        );

        // `Nat.beq 8 8` -> `Bool.true`
        let beq_8 = tc.pool.mk_app(beq_c, lit8);
        let beq_8_8 = tc.pool.mk_app(beq_8, lit8);
        assert_eq!(
            whnf_core(&env, &mut tc, beq_8_8).unwrap(),
            tc.pool.mk_const(n_true, &[])
        );

        // `Nat.log2 8` MUST unfold `Nat.log2` -> `8` (NOT natively compute `3`!)
        let log2_8 = tc.pool.mk_app(log2_c, lit8);
        assert_eq!(whnf(&env, &mut tc, log2_8).unwrap(), lit8);

        // `Nat.pred 8` MUST unfold `Nat.pred` -> `8` (NOT natively compute `7`!)
        let pred_8 = tc.pool.mk_app(pred_c, lit8);
        assert_eq!(whnf(&env, &mut tc, pred_8).unwrap(), lit8);
    }

    #[test]
    fn whnf_quot_and_utf8_litstr_expansion() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let prop = arena.intern_sort(LevelId::ZERO);

        let n_quot = arena.intern_name_str(NameId::ANONYMOUS, "Quot");
        let n_qmk = arena.intern_name_str(n_quot, "mk");
        let n_qlift = arena.intern_name_str(n_quot, "lift");
        let n_qind = arena.intern_name_str(n_quot, "ind");

        let n_a = arena.intern_name_str(NameId::ANONYMOUS, "A");
        let n_r = arena.intern_name_str(NameId::ANONYMOUS, "r");
        let n_b = arena.intern_name_str(NameId::ANONYMOUS, "B");
        let n_f = arena.intern_name_str(NameId::ANONYMOUS, "f");
        let n_h = arena.intern_name_str(NameId::ANONYMOUS, "h");
        let n_x = arena.intern_name_str(NameId::ANONYMOUS, "x");

        let n_str = arena.intern_name_str(NameId::ANONYMOUS, "String");
        let n_str_of_list = arena.intern_name_str(n_str, "ofList");
        let n_list = arena.intern_name_str(NameId::ANONYMOUS, "List");
        let n_nil = arena.intern_name_str(n_list, "nil");
        let n_cons = arena.intern_name_str(n_list, "cons");
        let n_char = arena.intern_name_str(NameId::ANONYMOUS, "Char");
        let n_char_of_nat = arena.intern_name_str(n_char, "ofNat");

        let decls = vec![
            Decl::Quot { name: n_quot, level_params: Box::new([]), ty: prop, kind: QuotKind::Type },
            Decl::Quot { name: n_qmk, level_params: Box::new([]), ty: prop, kind: QuotKind::Ctor },
            Decl::Quot { name: n_qlift, level_params: Box::new([]), ty: prop, kind: QuotKind::Lift },
            Decl::Quot { name: n_qind, level_params: Box::new([]), ty: prop, kind: QuotKind::Ind },
            Decl::Axiom { name: n_a, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_r, level_params: Box::new([]), ty: prop, is_unsafe: false },
            Decl::Axiom { name: n_b, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_f, level_params: Box::new([]), ty: prop, is_unsafe: false },
            Decl::Axiom { name: n_h, level_params: Box::new([]), ty: prop, is_unsafe: false },
            Decl::Axiom { name: n_x, level_params: Box::new([]), ty: prop, is_unsafe: false },
            Decl::Axiom { name: n_str, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_str_of_list, level_params: Box::new([]), ty: prop, is_unsafe: false },
            Decl::Axiom { name: n_list, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_nil, level_params: Box::new([]), ty: prop, is_unsafe: false },
            Decl::Axiom { name: n_cons, level_params: Box::new([]), ty: prop, is_unsafe: false },
            Decl::Axiom { name: n_char, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_char_of_nat, level_params: Box::new([]), ty: prop, is_unsafe: false },
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        // `Quot.lift A r B f h (Quot.mk A r x)` -> `f x`
        let a_c = tc.pool.mk_const(n_a, &[]);
        let r_c = tc.pool.mk_const(n_r, &[]);
        let b_c = tc.pool.mk_const(n_b, &[]);
        let f_c = tc.pool.mk_const(n_f, &[]);
        let h_c = tc.pool.mk_const(n_h, &[]);
        let x_c = tc.pool.mk_const(n_x, &[]);
        let qmk_c = tc.pool.mk_const(n_qmk, &[]);
        let qlift_c = tc.pool.mk_const(n_qlift, &[]);

        let q1 = tc.pool.mk_app(qmk_c, a_c);
        let q2 = tc.pool.mk_app(q1, r_c);
        let qmk_app = tc.pool.mk_app(q2, x_c);
        let mut lift_app = tc.pool.mk_app(qlift_c, a_c);
        lift_app = tc.pool.mk_app(lift_app, r_c);
        lift_app = tc.pool.mk_app(lift_app, b_c);
        lift_app = tc.pool.mk_app(lift_app, f_c);
        lift_app = tc.pool.mk_app(lift_app, h_c);
        lift_app = tc.pool.mk_app(lift_app, qmk_app);

        let reduced = whnf_core(&env, &mut tc, lift_app).unwrap();
        assert_eq!(reduced, tc.pool.mk_app(f_c, x_c));

        // UTF-8 Unicode scalar expansion: `"é"` -> `[Char.ofNat 0xE9]` (NOT 0xC3, 0xA9!)
        let lit_e_acute = tc.pool.mk_str("é");
        let expanded = expand_lit_str(&env, &mut tc, lit_e_acute).unwrap();
        let char_ty = tc.pool.mk_const(n_char, &[]);
        let nil_c = tc.pool.mk_const(n_nil, &[LevelId::ZERO]);
        let nil_e = tc.pool.mk_app(nil_c, char_ty);
        let cons_c = tc.pool.mk_const(n_cons, &[LevelId::ZERO]);
        let cons_e = tc.pool.mk_app(cons_c, char_ty);
        let char_of_nat_c = tc.pool.mk_const(n_char_of_nat, &[]);
        let lit_e9 = tc.pool.mk_nat_u64(0xE9);
        let ch_e = tc.pool.mk_app(char_of_nat_c, lit_e9);
        let cons_ch = tc.pool.mk_app(cons_e, ch_e);
        let expected_list = tc.pool.mk_app(cons_ch, nil_e);
        let str_of_list_c = tc.pool.mk_const(n_str_of_list, &[]);
        let expected_str = tc.pool.mk_app(str_of_list_c, expected_list);
        assert_eq!(expanded, expected_str);
    }

    #[test]
    fn whnf_deep_beta_chain_no_stack_overflow() {
        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let b0 = arena.intern_bvar(0);
        let id_lam = arena.intern_lam(NameId::ANONYMOUS, prop, b0, BinderInfo::Default);
        let mut term = prop;
        for _ in 0..12_000 {
            term = arena.intern_app(id_lam, term);
        }
        let env = KernelEnv::new(&arena);
        let mut tc = TcState::new(&arena);
        let res_deep = whnf(&env, &mut tc, term).unwrap();
        assert_expr_struct_eq(&tc.pool, res_deep, prop);
    }

    #[test]
    fn whnf_structure_eta_rec_reduction_type_singleton_and_1_field_struct() {
        use crate::kernel::inductive::{InductiveMetadata, StructureEtaInfo};
        use crate::types::{ConstructorInfo, RecursorRule};

        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort_u = arena.intern_sort(lu);

        // 1. Unit-like Type singleton (`Single : Type`, 0 fields, `is_unit_like = true`)
        let n_single = arena.intern_name_str(NameId::ANONYMOUS, "Single");
        let n_single_mk = arena.intern_name_str(n_single, "mk");
        let n_single_rec = arena.intern_name_str(n_single, "rec");
        let n_s_ax = arena.intern_name_str(NameId::ANONYMOUS, "s");

        // 2. 1-field structure (`Wrap : Type`, ctor `Wrap.mk : Nat -> Wrap`)
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_wrap = arena.intern_name_str(NameId::ANONYMOUS, "Wrap");
        let n_wrap_mk = arena.intern_name_str(n_wrap, "mk");
        let n_wrap_rec = arena.intern_name_str(n_wrap, "rec");
        let n_w_ax = arena.intern_name_str(NameId::ANONYMOUS, "w");
        let n_f = arena.intern_name_str(NameId::ANONYMOUS, "f");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");

        let single_c = arena.intern_const(n_single, &[]);
        let single_mk_c = arena.intern_const(n_single_mk, &[]);
        let nat_c = arena.intern_const(n_nat, &[]);
        let wrap_c = arena.intern_const(n_wrap, &[]);
        let wrap_mk_c = arena.intern_const(n_wrap_mk, &[]);
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);

        // Single.rec rule RHS: fun motive minor => minor
        let s_motive_ty = arena.intern_forall(nx, single_c, sort_u, BinderInfo::Default);
        let s_minor_ty = arena.intern_app(b0, single_mk_c);
        let s_app = arena.intern_app(b1, b0);
        let s_rec_t2 = arena.intern_forall(nx, single_c, s_app, BinderInfo::Default);
        let s_rec_t1 = arena.intern_forall(nx, s_minor_ty, s_rec_t2, BinderInfo::Default);
        let s_rec_ty = arena.intern_forall(nx, s_motive_ty, s_rec_t1, BinderInfo::Default);
        let s_rhs_inner = arena.intern_lam(nx, s_minor_ty, b0, BinderInfo::Default);
        let s_rhs = arena.intern_lam(nx, s_motive_ty, s_rhs_inner, BinderInfo::Default);

        // Wrap.rec rule RHS: fun motive minor n => minor n
        let w_mk_ty = arena.intern_forall(nx, nat_c, wrap_c, BinderInfo::Default);
        let w_motive_ty = arena.intern_forall(nx, wrap_c, sort_u, BinderInfo::Default);
        let w_mk_b0 = arena.intern_app(wrap_mk_c, b0);
        let w_m_mk = arena.intern_app(b1, w_mk_b0);
        let w_minor_ty = arena.intern_forall(nx, nat_c, w_m_mk, BinderInfo::Default);
        let w_m_b0 = arena.intern_app(b1, b0);
        let w_rec_t2 = arena.intern_forall(nx, wrap_c, w_m_b0, BinderInfo::Default);
        let w_rec_t1 = arena.intern_forall(nx, w_minor_ty, w_rec_t2, BinderInfo::Default);
        let w_rec_ty = arena.intern_forall(nx, w_motive_ty, w_rec_t1, BinderInfo::Default);
        let w_app = arena.intern_app(b1, b0);
        let w_rhs_n = arena.intern_lam(nx, nat_c, w_app, BinderInfo::Default);
        let w_rhs_min = arena.intern_lam(nx, w_minor_ty, w_rhs_n, BinderInfo::Default);
        let w_rhs = arena.intern_lam(nx, w_motive_ty, w_rhs_min, BinderInfo::Default);

        let nat_to_nat = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);

        let decls = vec![
            Decl::Axiom { name: n_nat, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_f, level_params: Box::new([]), ty: nat_to_nat, is_unsafe: false },
            Decl::Axiom { name: n_single, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Constructor(ConstructorInfo {
                name: n_single_mk,
                level_params: Box::new([]),
                ty: single_c,
                indep_ind: n_single,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Recursor(RecursorInfo {
                name: n_single_rec,
                level_params: Box::new([nu]),
                ty: s_rec_ty,
                all: Box::new([n_single]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule { ctor: n_single_mk, nfields: 0, rhs: s_rhs }]),
                k: false,
                is_unsafe: false,
            }),
            Decl::Axiom { name: n_s_ax, level_params: Box::new([]), ty: single_c, is_unsafe: false },
            Decl::Axiom { name: n_wrap, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Constructor(ConstructorInfo {
                name: n_wrap_mk,
                level_params: Box::new([]),
                ty: w_mk_ty,
                indep_ind: n_wrap,
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }),
            Decl::Recursor(RecursorInfo {
                name: n_wrap_rec,
                level_params: Box::new([nu]),
                ty: w_rec_ty,
                all: Box::new([n_wrap]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule { ctor: n_wrap_mk, nfields: 1, rhs: w_rhs }]),
                k: false,
                is_unsafe: false,
            }),
            Decl::Axiom { name: n_w_ax, level_params: Box::new([]), ty: wrap_c, is_unsafe: false },
        ];
        let arena = finalize_arena(arena, decls);
        let (mut env, mut tc) = setup_env(&arena);

        env.ind_metas.insert(
            n_single,
            InductiveMetadata {
                name: n_single,
                level_params: Box::new([]),
                all: Box::new([n_single]),
                ctors: Box::new([n_single_mk]),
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
                    ctor_name: Some(n_single_mk),
                    num_params: 0,
                    num_fields: 0,
                    is_unit_like: true,
                },
            },
        );
        env.ind_metas.insert(
            n_wrap,
            InductiveMetadata {
                name: n_wrap,
                level_params: Box::new([]),
                all: Box::new([n_wrap]),
                ctors: Box::new([n_wrap_mk]),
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
                    ctor_name: Some(n_wrap_mk),
                    num_params: 0,
                    num_fields: 1,
                    is_unit_like: false,
                },
            },
        );

        // `Single.rec motive minor s` -> `minor` (even though `s` is an axiom, `k = false`)
        let s_rec_c = tc.pool.mk_const(n_single_rec, &[l1]);
        let s_motive = tc.pool.mk_lam(nx, single_c, nat_to_nat, BinderInfo::Default);
        let f_c = tc.pool.mk_const(n_f, &[]);
        let s_ax = tc.pool.mk_const(n_s_ax, &[]);
        let sr1 = tc.pool.mk_app(s_rec_c, s_motive);
        let sr2 = tc.pool.mk_app(sr1, f_c);
        let sr3 = tc.pool.mk_app(sr2, s_ax);
        let got_sr = whnf_core(&env, &mut tc, sr3).unwrap();
        assert_expr_struct_eq(&tc.pool, got_sr, f_c);

        // `Wrap.rec motive f w` -> `f (Proj(Wrap, 0, w))`
        let w_rec_c = tc.pool.mk_const(n_wrap_rec, &[l1]);
        let w_motive = tc.pool.mk_lam(nx, wrap_c, nat_c, BinderInfo::Default);
        let w_ax = tc.pool.mk_const(n_w_ax, &[]);
        let wr1 = tc.pool.mk_app(w_rec_c, w_motive);
        let wr2 = tc.pool.mk_app(wr1, f_c);
        let wr3 = tc.pool.mk_app(wr2, w_ax);
        let proj_w = tc.pool.mk_proj(n_wrap, 0, w_ax);
        let expected_w = tc.pool.mk_app(f_c, proj_w);
        let got_wr = whnf_core(&env, &mut tc, wr3).unwrap();
        assert_expr_struct_eq(&tc.pool, got_wr, expected_w);
    }

    #[test]
    fn whnf_structure_eta_rec_blocks_indexed_recursive_and_prop() {
        use crate::kernel::inductive::{InductiveMetadata, StructureEtaInfo};
        use crate::types::{ConstructorInfo, RecursorRule};

        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort_u = arena.intern_sort(lu);

        // Recursive or indexed structure with `eligible = false` (like `Acc` / `IndexedUnit`)
        // and `PUnit.{u}` (`eligible = true`, `can_apply_at_runtime(true) == false` when `u = 0`).
        let n_idx = arena.intern_name_str(NameId::ANONYMOUS, "IdxStruct");
        let n_idx_mk = arena.intern_name_str(n_idx, "mk");
        let n_idx_rec = arena.intern_name_str(n_idx, "rec");
        let n_ix = arena.intern_name_str(NameId::ANONYMOUS, "ix");
        let n_punit = arena.intern_name_str(NameId::ANONYMOUS, "PUnit");
        let n_punit_mk = arena.intern_name_str(n_punit, "unit");
        let n_punit_rec = arena.intern_name_str(n_punit, "rec");
        let n_pu = arena.intern_name_str(NameId::ANONYMOUS, "pu");
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_zero = arena.intern_name_str(n_nat, "zero");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");

        let idx_c = arena.intern_const(n_idx, &[]);
        let idx_mk_c = arena.intern_const(n_idx_mk, &[]);
        let punit0_c = arena.intern_const(n_punit, &[LevelId::ZERO]);
        let punitu_c = arena.intern_const(n_punit, &[lu]);
        let punitu_mk_c = arena.intern_const(n_punit_mk, &[lu]);
        let nat_c = arena.intern_const(n_nat, &[]);
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);

        let idx_motive_ty = arena.intern_forall(nx, idx_c, sort_u, BinderInfo::Default);
        let idx_minor_ty = arena.intern_app(b0, idx_mk_c);
        let idx_app = arena.intern_app(b1, b0);
        let idx_rec_t2 = arena.intern_forall(nx, idx_c, idx_app, BinderInfo::Default);
        let idx_rec_t1 = arena.intern_forall(nx, idx_minor_ty, idx_rec_t2, BinderInfo::Default);
        let idx_rec_ty = arena.intern_forall(nx, idx_motive_ty, idx_rec_t1, BinderInfo::Default);
        let idx_rhs_in = arena.intern_lam(nx, idx_minor_ty, b0, BinderInfo::Default);
        let idx_rhs = arena.intern_lam(nx, idx_motive_ty, idx_rhs_in, BinderInfo::Default);

        let nv = arena.intern_name_str(NameId::ANONYMOUS, "v");
        let lv = arena.intern_level(LevelNode::Param(nv));
        let sort_v = arena.intern_sort(lv);
        let pu_motive_ty = arena.intern_forall(nx, punitu_c, sort_v, BinderInfo::Default);
        let pu_minor_ty = arena.intern_app(b0, punitu_mk_c);
        let pu_app = arena.intern_app(b1, b0);
        let pu_rec_t2 = arena.intern_forall(nx, punitu_c, pu_app, BinderInfo::Default);
        let pu_rec_t1 = arena.intern_forall(nx, pu_minor_ty, pu_rec_t2, BinderInfo::Default);
        let pu_rec_ty = arena.intern_forall(nx, pu_motive_ty, pu_rec_t1, BinderInfo::Default);
        let pu_rhs_in = arena.intern_lam(nx, pu_minor_ty, b0, BinderInfo::Default);
        let pu_rhs = arena.intern_lam(nx, pu_motive_ty, pu_rhs_in, BinderInfo::Default);

        let decls = vec![
            Decl::Axiom { name: n_nat, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_zero, level_params: Box::new([]), ty: nat_c, is_unsafe: false },
            Decl::Axiom { name: n_idx, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Constructor(ConstructorInfo {
                name: n_idx_mk,
                level_params: Box::new([]),
                ty: idx_c,
                indep_ind: n_idx,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Recursor(RecursorInfo {
                name: n_idx_rec,
                level_params: Box::new([nu]),
                ty: idx_rec_ty,
                all: Box::new([n_idx]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule { ctor: n_idx_mk, nfields: 0, rhs: idx_rhs }]),
                k: false,
                is_unsafe: false,
            }),
            Decl::Axiom { name: n_ix, level_params: Box::new([]), ty: idx_c, is_unsafe: false },
            Decl::Axiom { name: n_punit, level_params: Box::new([nu]), ty: sort_u, is_unsafe: false },
            Decl::Constructor(ConstructorInfo {
                name: n_punit_mk,
                level_params: Box::new([nu]),
                ty: punitu_c,
                indep_ind: n_punit,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            Decl::Recursor(RecursorInfo {
                name: n_punit_rec,
                level_params: Box::new([nv, nu]),
                ty: pu_rec_ty,
                all: Box::new([n_punit]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule { ctor: n_punit_mk, nfields: 0, rhs: pu_rhs }]),
                k: false,
                is_unsafe: false,
            }),
            Decl::Axiom { name: n_pu, level_params: Box::new([]), ty: punit0_c, is_unsafe: false },
        ];
        let arena = finalize_arena(arena, decls);
        let (mut env, mut tc) = setup_env(&arena);

        env.ind_metas.insert(
            n_idx,
            InductiveMetadata {
                name: n_idx,
                level_params: Box::new([]),
                all: Box::new([n_idx]),
                ctors: Box::new([n_idx_mk]),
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
                    ctor_name: Some(n_idx_mk),
                    num_params: 0,
                    num_fields: 0,
                    is_unit_like: false,
                },
            },
        );
        env.ind_metas.insert(
            n_punit,
            InductiveMetadata {
                name: n_punit,
                level_params: Box::new([nu]),
                all: Box::new([n_punit]),
                ctors: Box::new([n_punit_mk]),
                num_params: 0,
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
                    ctor_name: Some(n_punit_mk),
                    num_params: 0,
                    num_fields: 0,
                    is_unit_like: true,
                },
            },
        );

        let zero_c = tc.pool.mk_const(n_zero, &[]);
        // Ineligible (`eligible = false`): must stay stuck!
        let idx_rec_c = tc.pool.mk_const(n_idx_rec, &[l1]);
        let idx_motive = tc.pool.mk_lam(nx, idx_c, nat_c, BinderInfo::Default);
        let ix_c = tc.pool.mk_const(n_ix, &[]);
        let ir1 = tc.pool.mk_app(idx_rec_c, idx_motive);
        let ir2 = tc.pool.mk_app(ir1, zero_c);
        let ir3 = tc.pool.mk_app(ir2, ix_c);
        let got_ir = whnf(&env, &mut tc, ir3).unwrap();
        assert_expr_struct_eq(&tc.pool, got_ir, ir3);

        // `PUnit.{0} : Prop` (`inst_is_prop = true`, `k = false`): must stay stuck!
        let pu_rec_c = tc.pool.mk_const(n_punit_rec, &[l1, LevelId::ZERO]);
        let pu_motive = tc.pool.mk_lam(nx, punit0_c, nat_c, BinderInfo::Default);
        let pu_ax = tc.pool.mk_const(n_pu, &[]);
        let pr1 = tc.pool.mk_app(pu_rec_c, pu_motive);
        let pr2 = tc.pool.mk_app(pr1, zero_c);
        let pr3 = tc.pool.mk_app(pr2, pu_ax);
        let got_pr = whnf(&env, &mut tc, pr3).unwrap();
        assert_expr_struct_eq(&tc.pool, got_pr, pr3);
        let _ = prop;
    }

    #[test]
    fn whnf_p2a_is_already_whnf_fast_and_p3a_p4a_contracts() {
        use crate::types::ConstructorInfo;

        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);

        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_zero = arena.intern_name_str(n_nat, "zero");
        let n_succ = arena.intern_name_str(n_nat, "succ");
        let n_add = arena.intern_name_str(n_nat, "add");
        let n_sub = arena.intern_name_str(n_nat, "sub");
        let n_pow = arena.intern_name_str(n_nat, "pow");
        let n_pair = arena.intern_name_str(NameId::ANONYMOUS, "Pair");
        let n_pair_mk = arena.intern_name_str(n_pair, "mk");
        let n_reg = arena.intern_name_str(NameId::ANONYMOUS, "regVal");
        let n_abb = arena.intern_name_str(NameId::ANONYMOUS, "abbVal");
        let n_reg_pair = arena.intern_name_str(NameId::ANONYMOUS, "regPair");
        let n_abb_pair = arena.intern_name_str(NameId::ANONYMOUS, "abbPair");
        let n_ax = arena.intern_name_str(NameId::ANONYMOUS, "ax");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");

        let nat_c = arena.intern_const(n_nat, &[]);
        let pair_c = arena.intern_const(n_pair, &[]);
        let pair_mk_c = arena.intern_const(n_pair_mk, &[]);
        let lit7 = arena.intern_nat_u64(7);
        let lit9 = arena.intern_nat_u64(9);
        let pair_7 = arena.intern_app(pair_mk_c, lit7);
        let pair_7_9 = arena.intern_app(pair_7, lit9);
        let nat_to_nat = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);
        let nat2_to_nat = arena.intern_forall(nx, nat_c, nat_to_nat, BinderInfo::Default);
        let nat_to_pair = arena.intern_forall(nx, nat_c, pair_c, BinderInfo::Default);
        let pair_mk_ty = arena.intern_forall(nx, nat_c, nat_to_pair, BinderInfo::Default);

        let decls = vec![
            Decl::Axiom { name: n_nat, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_zero, level_params: Box::new([]), ty: nat_c, is_unsafe: false },
            Decl::Axiom { name: n_succ, level_params: Box::new([]), ty: nat_to_nat, is_unsafe: false },
            Decl::Axiom { name: n_add, level_params: Box::new([]), ty: nat2_to_nat, is_unsafe: false },
            Decl::Axiom { name: n_sub, level_params: Box::new([]), ty: nat2_to_nat, is_unsafe: false },
            Decl::Axiom { name: n_pow, level_params: Box::new([]), ty: nat2_to_nat, is_unsafe: false },
            Decl::Axiom { name: n_ax, level_params: Box::new([]), ty: nat_c, is_unsafe: false },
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
                name: n_reg,
                level_params: Box::new([]),
                ty: nat_c,
                val: lit7,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_reg]),
            },
            Decl::Definition {
                name: n_abb,
                level_params: Box::new([]),
                ty: nat_c,
                val: lit9,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: Box::new([n_abb]),
            },
            Decl::Definition {
                name: n_reg_pair,
                level_params: Box::new([]),
                ty: pair_c,
                val: pair_7_9,
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_reg_pair]),
            },
            Decl::Definition {
                name: n_abb_pair,
                level_params: Box::new([]),
                ty: pair_c,
                val: pair_7_9,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: Box::new([n_abb_pair]),
            },
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        let ax_c = tc.pool.mk_const(n_ax, &[]);
        let reg_c = tc.pool.mk_const(n_reg, &[]);
        let abb_c = tc.pool.mk_const(n_abb, &[]);
        let add_c = tc.pool.mk_const(n_add, &[]);
        let sub_c = tc.pool.mk_const(n_sub, &[]);
        let pow_c = tc.pool.mk_const(n_pow, &[]);
        let lit2 = tc.pool.mk_nat_u64(2);
        let lit3 = tc.pool.mk_nat_u64(3);
        let lit5 = tc.pool.mk_nat_u64(5);

        // 1. P2a `is_already_whnf_fast` checks
        assert_eq!(is_already_whnf_fast(&env, &tc, DeltaMode::Full, prop), Some(prop));
        let mdata_prop = tc.pool.mk_mdata(prop);
        assert_eq!(is_already_whnf_fast(&env, &tc, DeltaMode::Full, mdata_prop), Some(prop));
        assert_eq!(is_already_whnf_fast(&env, &tc, DeltaMode::Off, reg_c), Some(reg_c));
        assert_eq!(is_already_whnf_fast(&env, &tc, DeltaMode::AbbrevStrict, reg_c), Some(reg_c));
        assert_eq!(is_already_whnf_fast(&env, &tc, DeltaMode::Full, reg_c), None);
        assert_eq!(is_already_whnf_fast(&env, &tc, DeltaMode::Off, abb_c), Some(abb_c));
        assert_eq!(is_already_whnf_fast(&env, &tc, DeltaMode::AbbrevStrict, abb_c), None);
        // MData on `fn` chain must NOT fast-path.
        let mdata_ax = tc.pool.mk_mdata(ax_c);
        let mdata_fn_app = tc.pool.mk_app(mdata_ax, lit2);
        assert_eq!(is_already_whnf_fast(&env, &tc, DeltaMode::Full, mdata_fn_app), None);
        // LetE and Proj must NEVER fast-path.
        let b0 = tc.pool.mk_bvar(0);
        let let_e = tc.pool.mk_let(nx, nat_c, lit2, b0, false);
        assert_eq!(is_already_whnf_fast(&env, &tc, DeltaMode::Off, let_e), None);
        let reg_pair_c = tc.pool.mk_const(n_reg_pair, &[]);
        let abb_pair_c = tc.pool.mk_const(n_abb_pair, &[]);
        let proj_reg = tc.pool.mk_proj(n_pair, 0, reg_pair_c);
        let proj_abb = tc.pool.mk_proj(n_pair, 1, abb_pair_c);
        assert_eq!(is_already_whnf_fast(&env, &tc, DeltaMode::Off, proj_reg), None);

        // Non-let FVar fast-paths; let FVar does NOT.
        let fv_local = tc.local_ctx.push_local(nat_c, BinderInfo::Default);
        let fv_local_e = tc.pool.mk_fvar(fv_local);
        let fv_let = tc.local_ctx.push_let(nat_c, lit2, BinderInfo::Default);
        let fv_let_e = tc.pool.mk_fvar(fv_let);
        assert_eq!(is_already_whnf_fast(&env, &tc, DeltaMode::Off, fv_local_e), Some(fv_local_e));
        assert_eq!(is_already_whnf_fast(&env, &tc, DeltaMode::Off, fv_let_e), None);

        // 2. P3a `NatBinOp` arg1-first operand order preservation (`sub`, `pow`)
        let add_2 = tc.pool.mk_app(add_c, lit2);
        let two_plus_three = tc.pool.mk_app(add_2, lit3);
        let sub_lhs = tc.pool.mk_app(sub_c, two_plus_three);
        let sub_expr = tc.pool.mk_app(sub_lhs, lit2);
        assert_eq!(whnf_core(&env, &mut tc, sub_expr).unwrap(), lit3);
        let lit1 = tc.pool.mk_nat_u64(1);
        let add_1 = tc.pool.mk_app(add_c, lit1);
        let one_plus_one = tc.pool.mk_app(add_1, lit1);
        let pow_lhs = tc.pool.mk_app(pow_c, one_plus_one);
        let pow_expr = tc.pool.mk_app(pow_lhs, lit3);
        let lit8 = tc.pool.mk_nat_u64(8);
        assert_eq!(whnf_core(&env, &mut tc, pow_expr).unwrap(), lit8);
        // `arg0` already `LitNat`
        let sub_5 = tc.pool.mk_app(sub_c, lit5);
        let sub_lit = tc.pool.mk_app(sub_5, lit2);
        assert_eq!(whnf_core(&env, &mut tc, sub_lit).unwrap(), lit3);

        // 3. P3a `NatBinOp` stuck FVar guard & `AbbrevStrict` in `whnf_core`
        let add_fv = tc.pool.mk_app(add_c, fv_local_e);
        let stuck_add = tc.pool.mk_app(add_fv, two_plus_three);
        assert_eq!(whnf_core(&env, &mut tc, stuck_add).unwrap(), stuck_add);
        let add_reg = tc.pool.mk_app(add_c, reg_c);
        let stuck_add_r = tc.pool.mk_app(add_reg, fv_local_e);
        assert_eq!(whnf_core(&env, &mut tc, stuck_add_r).unwrap(), stuck_add_r);
        let reg_plus_2 = tc.pool.mk_app(add_reg, lit2);
        assert_eq!(whnf_core(&env, &mut tc, reg_plus_2).unwrap(), reg_plus_2);
        let add_abb = tc.pool.mk_app(add_c, abb_c);
        let abb_plus_2 = tc.pool.mk_app(add_abb, lit2);
        let lit11 = tc.pool.mk_nat_u64(11);
        assert_eq!(whnf_core(&env, &mut tc, abb_plus_2).unwrap(), lit11);

        // 4. P4a `cheap_proj`: `whnf_core` keeps `Off` and `whnf_abbrev` keeps `AbbrevStrict` on `Proj`
        assert_eq!(whnf_core(&env, &mut tc, proj_reg).unwrap(), proj_reg);
        assert_eq!(whnf_abbrev(&env, &mut tc, proj_reg).unwrap(), proj_reg);
        assert_eq!(whnf_abbrev(&env, &mut tc, proj_abb).unwrap(), lit9);
        assert_eq!(whnf(&env, &mut tc, proj_reg).unwrap(), lit7);

        // 5. P3a `whnf_cache` probe inside `eval_to_val` (Full only, isolated from Off/AbbrevStrict)
        let lit42 = tc.pool.mk_nat_u64(42);
        tc.scratch.whnf_cache.insert(ax_c.0, lit42.0);
        let add_ax = tc.pool.mk_app(add_c, ax_c);
        let ax_plus_1 = tc.pool.mk_app(add_ax, lit1);
        assert_eq!(whnf_core(&env, &mut tc, ax_plus_1).unwrap(), ax_plus_1);
        assert_eq!(whnf_abbrev(&env, &mut tc, ax_plus_1).unwrap(), ax_plus_1);
        let lit43 = tc.pool.mk_nat_u64(43);
        assert_eq!(whnf(&env, &mut tc, ax_plus_1).unwrap(), lit43);
    }

    #[test]
    fn whnf_core_reduces_nat_add_ofnat_regular_inst() {
        use crate::types::ConstructorInfo;

        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_zero = arena.intern_name_str(n_nat, "zero");
        let n_succ = arena.intern_name_str(n_nat, "succ");
        let n_add = arena.intern_name_str(n_nat, "add");
        let n_ofnat_cls = arena.intern_name_str(NameId::ANONYMOUS, "OfNat");
        let n_ofnat_mk = arena.intern_name_str(n_ofnat_cls, "mk");
        let n_ofnat_fn = arena.intern_name_str(n_ofnat_cls, "ofNat");
        let n_inst_nat = arena.intern_name_str(NameId::ANONYMOUS, "instOfNatNat");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");

        let nat_c = arena.intern_const(n_nat, &[]);
        let ofnat_cls_c = arena.intern_const(n_ofnat_cls, &[]);
        let ofnat_mk_c = arena.intern_const(n_ofnat_mk, &[]);
        let b0 = arena.intern_bvar(0);

        let nat_to_nat = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);
        let nat2_to_nat = arena.intern_forall(nx, nat_c, nat_to_nat, BinderInfo::Default);
        let ofnat_app_nat = arena.intern_app(ofnat_cls_c, nat_c);
        let ofnat_app_nat_n = arena.intern_app(ofnat_app_nat, b0);
        let inst_ty = arena.intern_forall(nx, nat_c, ofnat_app_nat_n, BinderInfo::Default);
        let ofnat_mk_app_b0 = arena.intern_app(ofnat_mk_c, b0);
        let inst_val = arena.intern_lam(nx, nat_c, ofnat_mk_app_b0, BinderInfo::Default);

        // `OfNat.ofNat : (α : Type) -> (n : Nat) -> OfNat α n -> α := fun α n inst => Proj(OfNat, 0, inst)`
        let ofnat_proj = arena.intern_proj(n_ofnat_cls, 0, b0);
        let ofnat_lam_inst = arena.intern_lam(nx, sort1, ofnat_proj, BinderInfo::Default);
        let ofnat_lam_n = arena.intern_lam(nx, nat_c, ofnat_lam_inst, BinderInfo::Default);
        let ofnat_val = arena.intern_lam(nx, sort1, ofnat_lam_n, BinderInfo::Default);

        let decls = vec![
            Decl::Axiom { name: n_nat, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_zero, level_params: Box::new([]), ty: nat_c, is_unsafe: false },
            Decl::Axiom { name: n_succ, level_params: Box::new([]), ty: nat_to_nat, is_unsafe: false },
            Decl::Axiom { name: n_add, level_params: Box::new([]), ty: nat2_to_nat, is_unsafe: false },
            Decl::Axiom { name: n_ofnat_cls, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Constructor(ConstructorInfo {
                name: n_ofnat_mk,
                level_params: Box::new([]),
                ty: sort1,
                indep_ind: n_ofnat_cls,
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }),
            Decl::Definition {
                name: n_ofnat_fn,
                level_params: Box::new([]),
                ty: sort1,
                val: ofnat_val,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: Box::new([n_ofnat_fn]),
            },
            Decl::Definition {
                name: n_inst_nat,
                level_params: Box::new([]),
                ty: inst_ty,
                val: inst_val,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_inst_nat]),
            },
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        let nat_e = tc.pool.mk_const(n_nat, &[]);
        let add_e = tc.pool.mk_const(n_add, &[]);
        let ofnat_e = tc.pool.mk_const(n_ofnat_fn, &[]);
        let inst_e = tc.pool.mk_const(n_inst_nat, &[]);
        let lit_a = tc.pool.mk_nat_u64(17);
        let lit_b = tc.pool.mk_nat_u64(25);
        let lit_sum = tc.pool.mk_nat_u64(42);

        let inst_a = tc.pool.mk_app(inst_e, lit_a);
        let ofnat_a1 = tc.pool.mk_app(ofnat_e, nat_e);
        let ofnat_a2 = tc.pool.mk_app(ofnat_a1, lit_a);
        let ofnat_a = tc.pool.mk_app(ofnat_a2, inst_a);

        let inst_b = tc.pool.mk_app(inst_e, lit_b);
        let ofnat_b1 = tc.pool.mk_app(ofnat_e, nat_e);
        let ofnat_b2 = tc.pool.mk_app(ofnat_b1, lit_b);
        let ofnat_b = tc.pool.mk_app(ofnat_b2, inst_b);

        let add_a = tc.pool.mk_app(add_e, ofnat_a);
        let add_ab = tc.pool.mk_app(add_a, ofnat_b);

        // `whnf_core` MUST reduce `Nat.add (OfNat.ofNat Nat 17 (instOfNatNat 17)) (OfNat.ofNat Nat 25 (instOfNatNat 25))` to `42`.
        assert_eq!(whnf_core(&env, &mut tc, add_ab).unwrap(), lit_sum);

        // `whnf_abbrev` MUST NOT unfold `Regular(1)` `instOfNatNat` inside `Proj(OfNat, 0, ...)`.
        let proj_inst_a = tc.pool.mk_proj(n_ofnat_cls, 0, inst_a);
        assert_eq!(whnf_abbrev(&env, &mut tc, ofnat_a).unwrap(), proj_inst_a);
    }

    #[test]
    fn whnf_proj_one_step_extracts_without_unfolding_field() {
        use crate::types::ConstructorInfo;

        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_nat_add = arena.intern_name_str(n_nat, "add");
        let n_add_cls = arena.intern_name_str(NameId::ANONYMOUS, "Add");
        let n_add_mk = arena.intern_name_str(n_add_cls, "mk");
        let n_inst_add_nat = arena.intern_name_str(NameId::ANONYMOUS, "instAddNat");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");

        let nat_c = arena.intern_const(n_nat, &[]);
        let nat_add_c = arena.intern_const(n_nat_add, &[]);
        let add_cls_c = arena.intern_const(n_add_cls, &[]);
        let add_mk_c = arena.intern_const(n_add_mk, &[]);
        let b0 = arena.intern_bvar(0);

        let nat_to_nat = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);
        let nat2_to_nat = arena.intern_forall(nx, nat_c, nat_to_nat, BinderInfo::Default);
        let nat_add_body = arena.intern_lam(nx, nat_c, b0, BinderInfo::Default);
        let nat_add_val = arena.intern_lam(nx, nat_c, nat_add_body, BinderInfo::Default);
        let add_mk_nat_add = arena.intern_app(add_mk_c, nat_add_c);
        let add_cls_nat = arena.intern_app(add_cls_c, nat_c);

        let decls = vec![
            Decl::Axiom { name: n_nat, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Definition {
                name: n_nat_add,
                level_params: Box::new([]),
                ty: nat2_to_nat,
                val: nat_add_val,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_nat_add]),
            },
            Decl::Axiom { name: n_add_cls, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Constructor(ConstructorInfo {
                name: n_add_mk,
                level_params: Box::new([]),
                ty: sort1,
                indep_ind: n_add_cls,
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }),
            Decl::Definition {
                name: n_inst_add_nat,
                level_params: Box::new([]),
                ty: add_cls_nat,
                val: add_mk_nat_add,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: Box::new([n_inst_add_nat]),
            },
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        let inst_e = tc.pool.mk_const(n_inst_add_nat, &[]);
        let nat_add_e = tc.pool.mk_const(n_nat_add, &[]);
        let proj_add = tc.pool.mk_proj(n_add_cls, 0, inst_e);

        // `whnf_core` leaves `Proj(Add, 0, instAddNat)` unreduced.
        assert_eq!(whnf_core(&env, &mut tc, proj_add).unwrap(), proj_add);

        // `whnf_proj_one_step` reduces `instAddNat` and returns `Nat.add` WITHOUT unfolding `Nat.add`.
        assert_eq!(whnf_proj_one_step(&env, &mut tc, proj_add).unwrap(), nat_add_e);
    }
}
