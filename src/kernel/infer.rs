//! Bidirectional Type Inference with Monotonic Session Caching.
//! OWNER: Role 2 (`nbe-defeq`).

use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::arena::intern::GlobalArena;
use crate::kernel::expr_pool::ExprPool;
use crate::kernel::inductive::{self, ProjOracle};
use crate::kernel::level::LevelPool;
use crate::kernel::{defeq, whnf, ExprStore, KernelEnv, LocalCtx, TcState};
use crate::sched::ClosedExprId;
use crate::types::{
    expr_flags, BinderInfo, ColdBinder, Decl, ExprHot, ExprId, ExprTag, FVarId, KernelError,
    LevelId, LevelNode, NameId,
};

/// Ensure `ty` reduces in WHNF to `Sort(lvl)`, returning `lvl`.
/// Rejects stuck or non-`Sort` types with `Err("TYPE_EXPECTED")`.
pub fn ensure_sort<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    ty: ExprId,
) -> Result<LevelId, KernelError> {
    let fast_clean = tc.pool.strip_mdata(ty);
    if let Some(hot) = tc.pool.get_expr(fast_clean) {
        if hot.tag == ExprTag::Sort {
            return Ok(LevelId(hot.a));
        }
    }
    let w = whnf::whnf(env, tc, ty)?;
    let clean = tc.pool.strip_mdata(w);
    match tc.pool.get_expr(clean) {
        Some(hot) if hot.tag == ExprTag::Sort => Ok(LevelId(hot.a)),
        Some(hot) => Err(KernelError::new(
            "TYPE_EXPECTED",
            format!("expected Sort, got {:?}", hot.tag),
        )),
        None => Err(KernelError::new(
            "INVALID_EXPR",
            format!("ExprId({}) out of bounds", clean.0),
        )),
    }
}

/// RedTeam Defense #2 (Lean #14807):
/// Returns `true` iff `ty : Prop` (`whnf(infer_type(ty)?) == Sort l` with `level_is_zero(l)`).
/// Stuck sorts MUST return `Err("TYPE_EXPECTED")`, NEVER `Ok(false)`!
pub fn is_prop<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    ty: ExprId,
) -> Result<bool, KernelError> {
    let fast_clean = tc.pool.strip_mdata(ty);
    if let Some(hot) = tc.pool.get_expr(fast_clean) {
        if hot.tag == ExprTag::Sort {
            check_level_allowed(&tc.pool.levels, LevelId(hot.a), &tc.allowed_level_params)?;
            return Ok(false);
        }
    }
    if let Some(cached) = tc
        .lookup_infer_cache(ty)
        .or_else(|| (fast_clean != ty).then(|| tc.lookup_infer_cache(fast_clean)).flatten())
    {
        let lvl = ensure_sort(env, tc, cached)?;
        return Ok(tc.pool.levels.is_zero(lvl));
    }
    let sort_ty = infer_type(env, tc, ty)?;
    let lvl = ensure_sort(env, tc, sort_ty)?;
    Ok(tc.pool.levels.is_zero(lvl))
}

/// Unchecked-argument `is_prop` for internal `defeq` / `whnf` proof-irrelevance queries on
/// already-checked terms (mirrors Lean 4 `type_checker::infer_type_core(e, /* infer_only */ true)`).
/// Strictly preserves Defense #2 (`ensure_sort` rejecting stuck `#14807` sorts with `TYPE_EXPECTED`).
pub(crate) fn is_prop_only<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    ty: ExprId,
) -> Result<bool, KernelError> {
    let fast_clean = tc.pool.strip_mdata(ty);
    if let Some(hot) = tc.pool.get_expr(fast_clean) {
        if hot.tag == ExprTag::Sort {
            return Ok(false);
        }
    }
    if let Some(cached) = tc
        .lookup_infer_only_cache(ty)
        .or_else(|| (fast_clean != ty).then(|| tc.lookup_infer_only_cache(fast_clean)).flatten())
    {
        let lvl = ensure_sort(env, tc, cached)?;
        return Ok(tc.pool.levels.is_zero(lvl));
    }
    let sort_ty = infer_type_only(env, tc, ty)?;
    let lvl = ensure_sort(env, tc, sort_ty)?;
    Ok(tc.pool.levels.is_zero(lvl))
}

/// Concrete `inductive::ProjOracle` implementation backed by `KernelEnv` + `TcState`.
struct EnvProjOracle<'a, 'b, 'c> {
    env: &'a KernelEnv<'c>,
    tc: &'b mut TcState<'c>,
    error: Option<KernelError>,
    infer_only: bool,
}

impl<'a, 'b, 'c> ProjOracle for EnvProjOracle<'a, 'b, 'c> {
    fn whnf(&mut self, expr: ExprId) -> ExprId {
        match whnf::whnf(self.env, self.tc, expr) {
            Ok(res) => res,
            Err(e) => {
                if self.error.is_none() {
                    self.error = Some(e);
                }
                expr
            }
        }
    }

    fn is_prop_type(&mut self, ty: ExprId) -> Result<bool, KernelError> {
        if self.infer_only {
            is_prop_only(self.env, self.tc, ty)
        } else {
            is_prop(self.env, self.tc, ty)
        }
    }

    fn instantiate_ctor_fields(
        &mut self,
        ctor_ty: ExprId,
        level_params: &[NameId],
        inst_levels: &[LevelId],
        param_args: &[ExprId],
    ) -> Result<ExprId, KernelError> {
        let mut cur = self
            .tc
            .pool
            .subst_levels(ctor_ty, level_params, inst_levels);
        cur = self.tc.pool.strip_mdata(cur);
        for _ in 0..param_args.len() {
            let hot = self.tc.pool.get_expr(cur).ok_or_else(|| {
                KernelError::new("PROJ_INVALID", "ctor field telescope out of bounds")
            })?;
            if hot.tag != ExprTag::ForallE {
                return Err(KernelError::new(
                    "PROJ_INVALID",
                    "constructor telescope shorter than num_params",
                ));
            }
            cur = self.tc.pool.strip_mdata(ExprId(hot.b));
        }
        Ok(self.tc.pool.instantiate_bvars_with(cur, param_args.len(), |_, i| {
            param_args[param_args.len() - 1 - i]
        }))
    }

    fn subst_bvar0_with_proj(
        &mut self,
        body: ExprId,
        struct_name: NameId,
        field_idx: u32,
        struct_expr: ExprId,
    ) -> Result<ExprId, KernelError> {
        let proj = self.tc.pool.mk_proj(struct_name, field_idx, struct_expr);
        Ok(self.tc.pool.instantiate_bvar0(body, proj))
    }

    fn lower_bvar0(&mut self, body: ExprId) -> Result<ExprId, KernelError> {
        Ok(self.tc.pool.lower_bvar0(body))
    }

    fn lower_bvars(
        &mut self,
        expr: ExprId,
        amount: u32,
        cutoff: u32,
    ) -> Result<ExprId, KernelError> {
        if amount == 0 {
            return Ok(expr);
        }
        let delta = -i32::try_from(amount)
            .map_err(|_| KernelError::new("PROJ_INVALID", "bvar shift overflow"))?;
        Ok(self.tc.pool.shift_bvars(expr, delta, cutoff))
    }

    fn resolve_expr(&self, _arena: &GlobalArena, id: ExprId) -> Option<ExprHot> {
        self.tc.pool.get_expr(id)
    }

    fn resolve_const_levels<'s>(
        &'s self,
        _arena: &'s GlobalArena,
        id: ExprId,
    ) -> Option<&'s [LevelId]> {
        self.tc.pool.get_const_levels(id)
    }

    fn resolve_level(&self, _arena: &GlobalArena, id: LevelId) -> Option<LevelNode> {
        self.tc.pool.get_level(id)
    }

    fn resolve_bignat<'s>(&'s self, _arena: &'s GlobalArena, id: ExprId) -> Option<&'s BigUint> {
        self.tc.pool.get_bignat(id)
    }

    fn resolve_str<'s>(&'s self, _arena: &'s GlobalArena, id: ExprId) -> Option<&'s str> {
        self.tc.pool.get_str(id)
    }

    fn resolve_binder(&self, _arena: &GlobalArena, id: ExprId) -> Option<ColdBinder> {
        self.tc.pool.get_binder(id)
    }
}

/// Check that every `LevelNode::Param(p)` reachable in `root` is in `allowed`
/// and every reachable `LevelId` is within `pool` bounds.
pub fn check_level_allowed(
    pool: &LevelPool<'_>,
    mut root: LevelId,
    allowed: &[NameId],
) -> Result<(), KernelError> {
    if root == LevelId::ZERO {
        return Ok(());
    }
    let mut succ_steps = 0usize;
    let max_succ_steps = pool.len().saturating_add(1);
    loop {
        if (root.0 as usize) >= pool.len() {
            return Err(KernelError::new(
                "INVALID_LEVEL",
                format!("LevelId({}) out of bounds", root.0),
            ));
        }
        match pool.get(root) {
            LevelNode::Zero => return Ok(()),
            LevelNode::Param(p) => {
                if !allowed.contains(&p) {
                    return Err(KernelError::new(
                        "UNDECLARED_LEVEL_PARAM",
                        format!("undeclared universe parameter {:?}", p),
                    ));
                }
                return Ok(());
            }
            LevelNode::Succ(a) => {
                succ_steps += 1;
                if succ_steps > max_succ_steps {
                    return Err(KernelError::new(
                        "INVALID_LEVEL",
                        format!("cyclic Succ chain at LevelId({})", root.0),
                    ));
                }
                root = a;
            }
            LevelNode::Max(_, _) | LevelNode::IMax(_, _) => break,
        }
    }

    let mut stack = [LevelId::ZERO; 32];
    stack[0] = root;
    let mut sp = 1usize;
    let mut stack_spill: Option<Vec<LevelId>> = None;
    let mut visited_small = [LevelId::ZERO; 16];
    let mut visited_len = 0usize;
    let mut visited_set: Option<FxHashSet<LevelId>> = None;

    loop {
        let id = if let Some(ref mut s) = stack_spill {
            match s.pop() {
                Some(x) => x,
                None => break,
            }
        } else if sp > 0 {
            sp -= 1;
            stack[sp]
        } else {
            break;
        };

        if let Some(ref mut vs) = visited_set {
            if !vs.insert(id) {
                continue;
            }
        } else if visited_small[..visited_len].contains(&id) {
            continue;
        } else if visited_len < visited_small.len() {
            visited_small[visited_len] = id;
            visited_len += 1;
        } else {
            let mut vs = FxHashSet::default();
            vs.reserve(32);
            for &prev in &visited_small {
                vs.insert(prev);
            }
            vs.insert(id);
            visited_set = Some(vs);
        }

        if (id.0 as usize) >= pool.len() {
            return Err(KernelError::new(
                "INVALID_LEVEL",
                format!("LevelId({}) out of bounds", id.0),
            ));
        }
        match pool.get(id) {
            LevelNode::Zero => {}
            LevelNode::Param(p) => {
                if !allowed.contains(&p) {
                    return Err(KernelError::new(
                        "UNDECLARED_LEVEL_PARAM",
                        format!("undeclared universe parameter {:?}", p),
                    ));
                }
            }
            LevelNode::Succ(a) => {
                if let Some(ref mut s) = stack_spill {
                    s.push(a);
                } else if sp < stack.len() {
                    stack[sp] = a;
                    sp += 1;
                } else {
                    let mut s = stack.to_vec();
                    s.push(a);
                    stack_spill = Some(s);
                }
            }
            LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                for (i, next) in [a, b].into_iter().enumerate() {
                    if i == 1 && a == b {
                        continue;
                    }
                    if let Some(ref mut s) = stack_spill {
                        s.push(next);
                    } else if sp < stack.len() {
                        stack[sp] = next;
                        sp += 1;
                    } else {
                        let mut s = stack.to_vec();
                        s.push(next);
                        stack_spill = Some(s);
                    }
                }
            }
        }
    }
    Ok(())
}

/// Full checked type inference for closed (and `LocalCtx`-scoped `FVar`) expressions.
/// Rejects any loose `BVar` (`loose_bvar_range != 0`), validates all subexpressions,
/// checks universe parameter closure against `tc.allowed_level_params`, and caches in `tc.scratch.infer_cache`.
pub fn infer_type<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    e: ExprId,
) -> Result<ExprId, KernelError> {
    let entry_ctx_len = tc.local_ctx.len();
    let res = infer_type_iter::<false>(env, tc, e);
    if res.is_err() {
        tc.local_ctx.pop_to(entry_ctx_len);
    } else if let Ok(ty) = res {
        if tc.temp_inds.is_empty() {
            if let Some(sc) = env.session_cache {
                if let Some(ce) = ClosedExprId::try_from_arena(env.arena, e) {
                    let hot = env.arena.get_expr(e);
                    if (hot.flags & expr_flags::HAS_LEVEL_PARAM) == 0 {
                        if let Some(cty) = ClosedExprId::try_from_arena(env.arena, ty) {
                            sc.insert_infer_type(ce, cty, tc.current_decl_id);
                        }
                    }
                }
            }
        }
    }
    res
}

/// Bidirectional type checking: verify `e : expected_ty` where `expected_ty` is ALREADY
/// well-typed (`expected_ty : Sort _`) and closed in `tc.local_ctx`.
///
/// Pushes `ForallE` domains downward through `Lam` telescopes (skipping redundant `ensure_sort`
/// and `is_def_eq` when `dom == expected_dom`, and avoiding `abstract_fvar_telescope` +
/// intermediate `ForallE` allocation) and through `LetE` chains, falling back to synthesis +
/// `is_def_eq` for neutral/eliminator forms.
pub fn check_type<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    e: ExprId,
    expected_ty: ExprId,
) -> Result<(), KernelError> {
    let hot = tc.pool.get_expr(e).ok_or_else(|| {
        KernelError::new("INVALID_EXPR", format!("ExprId({}) out of bounds", e.0))
    })?;
    if hot.loose_bvar_range != u16::MAX && hot.loose_bvar_range > 0 {
        return Err(KernelError::new(
            "LOOSE_BVAR",
            format!("loose BVar in expression (range={})", hot.loose_bvar_range),
        ));
    }
    if hot.loose_bvar_range == 0 {
        if let Some(cached) = tc.lookup_infer_cache_with_flags(e, hot.flags) {
            if cached == expected_ty
                || defeq::expr_quick_struct_eq(&tc.pool, cached, expected_ty)
                || defeq::is_def_eq(env, tc, cached, expected_ty)?
            {
                return Ok(());
            }
            return Err(KernelError::new(
                "TYPE_MISMATCH",
                format!(
                    "expression type ({}) is not definitionally equal to expected type ({})",
                    fmt_expr_summary(env, &tc.pool, cached),
                    fmt_expr_summary(env, &tc.pool, expected_ty),
                ),
            ));
        }
        if let Some(prev_ty) = tc.lookup_checked_binder(e, hot.flags) {
            if prev_ty == expected_ty
                || defeq::expr_quick_struct_eq(&tc.pool, prev_ty, expected_ty)
                || defeq::is_def_eq(env, tc, prev_ty, expected_ty)?
            {
                return Ok(());
            }
        }
    }

    let entry_ctx_len = tc.local_ctx.len();
    let mut is = tc.scratch.take_infer_scratch();
    let res = infer_type_iter_inner::<false>(
        env,
        tc,
        InferState::Check {
            expr: e,
            expected_ty,
            err_code: "TYPE_MISMATCH",
        },
        &mut is,
    );
    tc.scratch.return_infer_scratch(is);
    if res.is_err() {
        tc.local_ctx.pop_to(entry_ctx_len);
    }
    res.map(|_| ())
}

/// Unchecked-argument type inference (mirrors Lean 4 `infer_type_core(e, /* infer_only */ true)`).
/// Skips redundant `App` argument `is_def_eq` checks, `Lam` domain sort checks, and `Let` value
/// checks, and NEVER writes unchecked results into `tc.scratch.infer_cache` or `SessionCache`.
pub(crate) fn infer_type_only<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    e: ExprId,
) -> Result<ExprId, KernelError> {
    let entry_ctx_len = tc.local_ctx.len();
    let res = infer_type_iter::<true>(env, tc, e);
    if res.is_err() {
        tc.local_ctx.pop_to(entry_ctx_len);
    }
    res
}

#[derive(Debug)]
struct LamBinderRec {
    name: NameId,
    raw_dom: ExprId,
}

#[derive(Debug)]
struct LetBinderRec {
    name: NameId,
    inst_ty: ExprId,
    inst_val: ExprId,
    non_dep: bool,
    fv: FVarId,
}

/// A spine occupies a suffix of the shared application stack. From base
/// to next are unchecked arguments in reverse application order. From next
/// to the end are pending substitutions, already in de Bruijn order.
/// A nested call appends its own segment and truncates it on return.
#[derive(Debug, Clone, Copy)]
struct AppCursor {
    base: usize,
    next: usize,
}

#[derive(Debug, Clone, Copy)]
struct AppArgEntry {
    arg: ExprId,
    // Original application until checked, then its argument's closed form
    // (INVALID until resolved). The two lifetimes do not overlap.
    orig_or_closed: ExprId,
}

impl AppCursor {
    #[inline]
    fn defer(&mut self, apps: &mut [AppArgEntry]) {
        debug_assert!(self.next > self.base);
        self.next -= 1;
        apps[self.next].orig_or_closed = ExprId::INVALID;
    }

    #[inline]
    fn discard(&mut self, apps: &mut Vec<AppArgEntry>) {
        debug_assert!(self.next > self.base);
        self.next -= 1;
        apps.truncate(self.next);
    }
}

#[derive(Debug)]
enum InferFrame {
    AppHeadDone {
        base: usize,
    },
    AppArgCheck {
        cursor: AppCursor,
        inst_dom: ExprId,
        body: ExprId,
    },
    AppArgChecked {
        cursor: AppCursor,
        body: ExprId,
    },
    CheckSynthesize {
        expected_ty: ExprId,
        err_code: &'static str,
    },
    CheckLamDomain {
        orig_e: ExprId,
        orig_expected_ty: ExprId,
        saved_ctx_len: usize,
        saved_bvar_len: usize,
        cur_info: BinderInfo,
        cur_inst_dom: ExprId,
        cur_body: ExprId,
        exp_dom: ExprId,
        exp_body: ExprId,
        err_code: &'static str,
    },
    CheckLamBody {
        orig_e: ExprId,
        orig_expected_ty: ExprId,
        saved_ctx_len: usize,
        saved_bvar_len: usize,
        saved_streak: u32,
    },
    CheckLetTy {
        orig_e: ExprId,
        expected_ty: ExprId,
        saved_ctx_len: usize,
        saved_bvar_len: usize,
        cur_raw_ty: ExprId,
        cur_raw_val: ExprId,
        cur_raw_body: ExprId,
        err_code: &'static str,
    },
    CheckLetVal {
        orig_e: ExprId,
        expected_ty: ExprId,
        saved_ctx_len: usize,
        saved_bvar_len: usize,
        cur_inst_ty: ExprId,
        cur_raw_val: ExprId,
        cur_raw_body: ExprId,
        err_code: &'static str,
    },
    CheckLetBody {
        orig_e: ExprId,
        orig_expected_ty: ExprId,
        saved_ctx_len: usize,
        saved_bvar_len: usize,
        saved_streak: u32,
    },
    LetValChecked {
        orig_e: ExprId,
        saved_ctx_len: usize,
        saved_bvar_len: usize,
        binder_base: usize,
        cur_name: NameId,
        cur_inst_ty: ExprId,
        cur_raw_val: ExprId,
        cur_raw_body: ExprId,
        cur_non_dep: bool,
    },
    ProjFinish {
        orig_e: ExprId,
        struct_name: NameId,
        field_idx: u32,
        struct_expr: ExprId,
    },
    LamDomain {
        orig_e: ExprId,
        saved_ctx_len: usize,
        saved_bvar_len: usize,
        binder_base: usize,
        cur_name: NameId,
        cur_info: BinderInfo,
        cur_raw_dom: ExprId,
        cur_body: ExprId,
    },
    LamBody {
        orig_e: ExprId,
        saved_ctx_len: usize,
        saved_bvar_len: usize,
        saved_streak: u32,
        binder_base: usize,
    },
    ForallDomain {
        orig_e: ExprId,
        saved_ctx_len: usize,
        saved_bvar_len: usize,
        level_base: usize,
        cur_info: BinderInfo,
        cur_raw_dom: ExprId,
        cur_body: ExprId,
    },
    ForallBody {
        orig_e: ExprId,
        saved_ctx_len: usize,
        saved_bvar_len: usize,
        saved_streak: u32,
        level_base: usize,
    },
    LetTy {
        orig_e: ExprId,
        saved_ctx_len: usize,
        saved_bvar_len: usize,
        binder_base: usize,
        cur_name: NameId,
        cur_raw_ty: ExprId,
        cur_raw_val: ExprId,
        cur_raw_body: ExprId,
        cur_non_dep: bool,
    },
    LetVal {
        orig_e: ExprId,
        saved_ctx_len: usize,
        saved_bvar_len: usize,
        binder_base: usize,
        cur_name: NameId,
        cur_inst_ty: ExprId,
        cur_raw_val: ExprId,
        cur_raw_body: ExprId,
        cur_non_dep: bool,
    },
    LetBody {
        orig_e: ExprId,
        saved_ctx_len: usize,
        saved_bvar_len: usize,
        saved_streak: u32,
        binder_base: usize,
    },
}

#[derive(Debug)]
pub(crate) struct InferScratch {
    stack: Vec<InferFrame>,
    bvar_env: Vec<ExprId>,
    open_cache: FxHashMap<(u32, u32), ExprId>,
    open_checked_binders: FxHashMap<(u32, u32), ExprId>,
    open_inst_cache: FxHashMap<(u32, u32), ExprId>,
    seen_closed_prefix: FxHashSet<u32>,
    seen_open_prefix: FxHashSet<(u32, u32)>,
    apps: Vec<AppArgEntry>,
    u_levels: Vec<LevelId>,
    lam_binders: Vec<LamBinderRec>,
    let_binders: Vec<LetBinderRec>,
}

// Match the former aggregate bounds of 16 retained vectors with up to
// 1024 entries each, and 4 such vectors after a declaration reset.
#[inline]
fn clear_segment_stack<T>(v: &mut Vec<T>, limit: usize, retain: usize) {
    v.clear();
    if v.capacity() > limit {
        v.shrink_to(retain);
    }
}

impl InferScratch {
    pub(crate) fn new() -> Self {
        Self {
            stack: Vec::with_capacity(64),
            bvar_env: Vec::with_capacity(32),
            open_cache: FxHashMap::default(),
            open_checked_binders: FxHashMap::default(),
            open_inst_cache: FxHashMap::default(),
            seen_closed_prefix: FxHashSet::default(),
            seen_open_prefix: FxHashSet::default(),
            apps: Vec::new(),
            u_levels: Vec::new(),
            lam_binders: Vec::new(),
            let_binders: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        self.stack.clear();
        clear_segment_stack(&mut self.apps, 16_384, 1_024);
        clear_segment_stack(&mut self.u_levels, 16_384, 1_024);
        clear_segment_stack(&mut self.lam_binders, 16_384, 1_024);
        clear_segment_stack(&mut self.let_binders, 16_384, 1_024);
        self.bvar_env.clear();
        if !self.open_cache.is_empty() {
            if self.open_cache.capacity() > 4_096 {
                self.open_cache = FxHashMap::default();
            } else {
                self.open_cache.clear();
            }
        }
        if !self.open_checked_binders.is_empty() {
            if self.open_checked_binders.capacity() > 4_096 {
                self.open_checked_binders = FxHashMap::default();
            } else {
                self.open_checked_binders.clear();
            }
        }
        if !self.open_inst_cache.is_empty() {
            if self.open_inst_cache.capacity() > 4_096 {
                self.open_inst_cache = FxHashMap::default();
            } else {
                self.open_inst_cache.clear();
            }
        }
        if !self.seen_closed_prefix.is_empty() {
            if self.seen_closed_prefix.capacity() > 4_096 {
                self.seen_closed_prefix = FxHashSet::default();
            } else {
                self.seen_closed_prefix.clear();
            }
        }
        if !self.seen_open_prefix.is_empty() {
            if self.seen_open_prefix.capacity() > 4_096 {
                self.seen_open_prefix = FxHashSet::default();
            } else {
                self.seen_open_prefix.clear();
            }
        }
    }

    pub(crate) fn shrink_if_bloated(&mut self) {
        if self.stack.capacity() > 16_384 {
            self.stack.clear();
            self.stack.shrink_to(1_024);
        }
        if self.bvar_env.capacity() > 4_096 {
            self.bvar_env.clear();
            self.bvar_env.shrink_to(256);
        }
        clear_segment_stack(&mut self.apps, 4_096, 256);
        clear_segment_stack(&mut self.u_levels, 4_096, 256);
        clear_segment_stack(&mut self.lam_binders, 4_096, 256);
        clear_segment_stack(&mut self.let_binders, 4_096, 256);
        if self.open_cache.capacity() > 4_096 {
            self.open_cache = FxHashMap::default();
        }
        if self.open_checked_binders.capacity() > 4_096 {
            self.open_checked_binders = FxHashMap::default();
        }
        if self.open_inst_cache.capacity() > 4_096 {
            self.open_inst_cache = FxHashMap::default();
        }
        if self.seen_closed_prefix.capacity() > 4_096 {
            self.seen_closed_prefix = FxHashSet::default();
        }
        if self.seen_open_prefix.capacity() > 4_096 {
            self.seen_open_prefix = FxHashSet::default();
        }
    }
}

enum InferState {
    Enter(ExprId),
    Return(ExprId),
    Check {
        expr: ExprId,
        expected_ty: ExprId,
        err_code: &'static str,
    },
    CheckDone,
}

/// Adaptive eager/lazy binder opening thresholds.
///
/// Eager `FVar` substitution collapses shifted De Bruijn sub-DAGs via `ExprPool` hash-consing
/// (crucial on heavily shared proofs like `fueled-chain`), while lazy `bvar_env` avoids `O(N^2)`
/// rewriting on deep linear binder ladders (`app-lam`, `beta-ladder`, `let-ladder`).
/// Once a binder path allocates >= `EAGER_LADDER_DELTA_THRESHOLD` scratch nodes at
/// `EAGER_LADDER_STREAK_LIMIT` consecutive nested scopes (or reaches `EAGER_DEPTH_LIMIT`),
/// nested binders cleanly switch to lazy `bvar_env` until that scope exits.
const EAGER_DEPTH_LIMIT: usize = 48;
const EAGER_LADDER_STREAK_LIMIT: u32 = 2;
const EAGER_LADDER_DELTA_THRESHOLD: usize = 512;

#[inline]
fn finish_binder_telescope_body(
    pool: &mut ExprPool<'_>,
    bvar_env: &mut Vec<ExprId>,
    saved_ctx_len: usize,
    saved_bvar_len: usize,
    eager_ladder_streak: &mut u32,
    cur_body: ExprId,
) -> Result<(ExprId, u32), KernelError> {
    let saved_streak = *eager_ladder_streak;
    let use_eager = saved_bvar_len == 0
        && *eager_ladder_streak < EAGER_LADDER_STREAK_LIMIT
        && saved_ctx_len < EAGER_DEPTH_LIMIT;
    if !use_eager {
        return Ok((cur_body, saved_streak));
    }
    let body_hot = pool
        .get_expr(cur_body)
        .ok_or_else(|| KernelError::new("INVALID_EXPR", "binder body out of bounds"))?;
    if body_hot.loose_bvar_range != u16::MAX
        && (body_hot.loose_bvar_range as usize) > bvar_env.len()
    {
        return Err(KernelError::new(
            "LOOSE_BVAR",
            format!(
                "loose BVar in expression (range={})",
                body_hot.loose_bvar_range
            ),
        ));
    }
    let before = pool.scratch_len();
    let inst_body = if body_hot.loose_bvar_range == 0 {
        cur_body
    } else {
        pool.instantiate_fvars(cur_body, bvar_env)
    };
    let delta = pool.scratch_len().saturating_sub(before);
    *eager_ladder_streak = if delta >= EAGER_LADDER_DELTA_THRESHOLD {
        eager_ladder_streak.saturating_add(1)
    } else {
        0
    };
    bvar_env.clear();
    Ok((inst_body, saved_streak))
}

#[inline(always)]
fn lookup_infer_mode<const INFER_ONLY: bool>(
    tc: &TcState<'_>,
    id: ExprId,
    flags: u8,
) -> Option<ExprId> {
    if INFER_ONLY {
        tc.lookup_infer_only_cache_with_flags(id, flags)
    } else {
        tc.lookup_infer_cache_with_flags(id, flags)
    }
}

#[inline(always)]
fn insert_infer_mode<const INFER_ONLY: bool>(
    tc: &mut TcState<'_>,
    id: ExprId,
    flags: u8,
    ty: ExprId,
) {
    if INFER_ONLY {
        tc.insert_infer_only_cache_with_flags(id, flags, ty);
    } else {
        tc.insert_infer_cache_with_flags(id, flags, ty);
    }
}

#[inline]
fn cache_inferred<const INFER_ONLY: bool>(
    tc: &mut TcState<'_>,
    open_cache: &mut FxHashMap<(u32, u32), ExprId>,
    bvar_env: &[ExprId],
    e: ExprId,
    ty: ExprId,
) {
    if let Some(h) = tc.pool.get_expr(e) {
        if h.loose_bvar_range == 0 {
            insert_infer_mode::<INFER_ONLY>(tc, e, h.flags, ty);
            return;
        }
    }
    if let Some(&top_fv) = bvar_env.last() {
        open_cache.insert((e.0, top_fv.0), ty);
    }
}

#[inline]
fn instantiate_with_fwd_fvars(
    pool: &mut ExprPool<'_>,
    expr: ExprId,
    fvars_fwd: &[ExprId],
    open_inst_cache: &mut FxHashMap<(u32, u32), ExprId>,
) -> ExprId {
    if fvars_fwd.is_empty() {
        return expr;
    }
    let top_fv = *fvars_fwd.last().unwrap();
    if let Some(hot) = pool.get_expr(expr) {
        if hot.loose_bvar_range == 0 {
            return expr;
        }
        if hot.tag == ExprTag::BVar && (hot.a as usize) < fvars_fwd.len() {
            return fvars_fwd[fvars_fwd.len() - 1 - hot.a as usize];
        }
    }
    if let Some(&cached) = open_inst_cache.get(&(expr.0, top_fv.0)) {
        return cached;
    }
    let res = pool.instantiate_fvars(expr, fvars_fwd);
    open_inst_cache.insert((expr.0, top_fv.0), res);
    res
}

#[inline]
fn resolve_pending_arg(
    pool: &mut ExprPool<'_>,
    entry: &mut AppArgEntry,
    bvar_env: &[ExprId],
    open_inst_cache: &mut FxHashMap<(u32, u32), ExprId>,
) -> ExprId {
    if entry.orig_or_closed == ExprId::INVALID {
        entry.orig_or_closed =
            instantiate_with_fwd_fvars(pool, entry.arg, bvar_env, open_inst_cache);
    }
    entry.orig_or_closed
}

#[inline]
fn instantiate_pending(
    pool: &mut ExprPool<'_>,
    expr: ExprId,
    pending_args: &mut [AppArgEntry],
    bvar_env: &[ExprId],
    open_inst_cache: &mut FxHashMap<(u32, u32), ExprId>,
) -> ExprId {
    // Closing an argument is independent of checking its type. Only close
    // the slots referenced by this domain or result, and keep the closed
    // form for later domains on the same application spine.
    pool.instantiate_bvars_with(expr, pending_args.len(), |pool, i| {
        resolve_pending_arg(pool, &mut pending_args[i], bvar_env, open_inst_cache)
    })
}

#[allow(clippy::too_many_arguments)]
fn step_app_spine<'a, const INFER_ONLY: bool>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    stack: &mut Vec<InferFrame>,
    apps: &mut Vec<AppArgEntry>,
    bvar_env: &[ExprId],
    open_cache: &mut FxHashMap<(u32, u32), ExprId>,
    open_inst_cache: &mut FxHashMap<(u32, u32), ExprId>,
    mut cursor: AppCursor,
    mut cur_ty: ExprId,
    mut last_orig_e: Option<ExprId>,
) -> Result<InferState, KernelError> {
    loop {
        if cursor.next == cursor.base {
            let res_ty = instantiate_pending(
                &mut tc.pool,
                cur_ty,
                &mut apps[cursor.next..],
                bvar_env,
                open_inst_cache,
            );
            apps.truncate(cursor.base);
            if let Some(orig) = last_orig_e {
                cache_inferred::<INFER_ONLY>(tc, open_cache, bvar_env, orig, res_ty);
            }
            return Ok(InferState::Return(res_ty));
        }
        let entry = apps[cursor.next - 1];

        if apps.len() > cursor.next
            && tc
                .pool
                .get_expr(cur_ty)
                .is_some_and(|h| h.loose_bvar_range == 0)
        {
            apps.truncate(cursor.next);
            if let Some(orig) = last_orig_e {
                cache_inferred::<INFER_ONLY>(tc, open_cache, bvar_env, orig, cur_ty);
            }
        }

        let mut clean_ty = tc.pool.strip_mdata(cur_ty);
        let mut fn_hot = tc
            .pool
            .get_expr(clean_ty)
            .ok_or_else(|| KernelError::new("INVALID_EXPR", "App fn_ty out of bounds"))?;

        if fn_hot.tag != ExprTag::ForallE {
            if apps.len() > cursor.next {
                cur_ty = instantiate_pending(
                    &mut tc.pool,
                    cur_ty,
                    &mut apps[cursor.next..],
                    bvar_env,
                    open_inst_cache,
                );
                apps.truncate(cursor.next);
                if let Some(orig) = last_orig_e {
                    cache_inferred::<INFER_ONLY>(tc, open_cache, bvar_env, orig, cur_ty);
                }
            }
            let fn_ty_w = whnf::whnf(env, tc, cur_ty)?;
            clean_ty = tc.pool.strip_mdata(fn_ty_w);
            fn_hot = tc
                .pool
                .get_expr(clean_ty)
                .ok_or_else(|| KernelError::new("INVALID_EXPR", "App fn_ty out of bounds"))?;
            if fn_hot.tag != ExprTag::ForallE {
                return Err(KernelError::new(
                    "FUNCTION_EXPECTED",
                    format!(
                        "expected ForallE in App, got {} (app={}, arg={})",
                        fmt_expr_summary(env, &tc.pool, clean_ty),
                        fmt_expr_summary(env, &tc.pool, entry.orig_or_closed),
                        fmt_expr_summary(env, &tc.pool, entry.arg),
                    ),
                ));
            }
        }

        let dom = ExprId(fn_hot.a);
        let body = ExprId(fn_hot.b);
        if INFER_ONLY {
            let body_closed = tc
                .pool
                .get_expr(body)
                .is_some_and(|h| h.loose_bvar_range == 0);
            if body_closed {
                cursor.discard(apps);
            } else {
                cursor.defer(apps);
            }
            cur_ty = body;
            last_orig_e = Some(entry.orig_or_closed);
            continue;
        }

        let inst_dom = instantiate_pending(
            &mut tc.pool,
            dom,
            &mut apps[cursor.next..],
            bvar_env,
            open_inst_cache,
        );

        let arg_clean = tc.pool.strip_mdata(entry.arg);
        if tc
            .pool
            .get_expr(arg_clean)
            .is_some_and(|h| matches!(h.tag, ExprTag::Lam | ExprTag::LetE))
        {
            stack.push(InferFrame::AppArgChecked { cursor, body });
            return Ok(InferState::Check {
                expr: entry.arg,
                expected_ty: inst_dom,
                err_code: "APP_TYPE_MISMATCH",
            });
        }

        stack.push(InferFrame::AppArgCheck {
            cursor,
            inst_dom,
            body,
        });
        return Ok(InferState::Enter(entry.arg));
    }
}

/// Advance a checked `App` spine by one argument after its type matched `inst_dom`.
#[allow(clippy::too_many_arguments)]
fn finish_app_arg_step<'a, const INFER_ONLY: bool>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    stack: &mut Vec<InferFrame>,
    apps: &mut Vec<AppArgEntry>,
    bvar_env: &[ExprId],
    open_cache: &mut FxHashMap<(u32, u32), ExprId>,
    open_inst_cache: &mut FxHashMap<(u32, u32), ExprId>,
    seen_closed_prefix: &mut FxHashSet<u32>,
    seen_open_prefix: &mut FxHashSet<(u32, u32)>,
    mut cursor: AppCursor,
    body: ExprId,
) -> Result<InferState, KernelError> {
    let AppArgEntry {
        arg,
        orig_or_closed: orig_e,
    } = apps[cursor.next - 1];
    if cursor.next == cursor.base + 1 {
        let res_ty = if apps.len() == cursor.next {
            if tc
                .pool
                .get_expr(body)
                .is_some_and(|h| h.loose_bvar_range == 0)
            {
                body
            } else {
                let closed_arg =
                    instantiate_with_fwd_fvars(&mut tc.pool, arg, bvar_env, open_inst_cache);
                tc.pool.instantiate_bvar0(body, closed_arg)
            }
        } else {
            cursor.defer(apps);
            instantiate_pending(
                &mut tc.pool,
                body,
                &mut apps[cursor.next..],
                bvar_env,
                open_inst_cache,
            )
        };
        apps.truncate(cursor.base);
        cache_inferred::<INFER_ONLY>(tc, open_cache, bvar_env, orig_e, res_ty);
        Ok(InferState::Return(res_ty))
    } else {
        let body_closed = tc
            .pool
            .get_expr(body)
            .is_some_and(|h| h.loose_bvar_range == 0);
        let (next_ty, next_last_orig) = if body_closed {
            cursor.discard(apps);
            cache_inferred::<INFER_ONLY>(tc, open_cache, bvar_env, orig_e, body);
            (body, Some(orig_e))
        } else {
            let already_seen = if tc
                .pool
                .get_expr(orig_e)
                .is_some_and(|h| h.loose_bvar_range == 0)
            {
                !seen_closed_prefix.insert(orig_e.0)
            } else if let Some(&top_fv) = bvar_env.last() {
                !seen_open_prefix.insert((orig_e.0, top_fv.0))
            } else {
                false
            };
            if already_seen {
                cursor.defer(apps);
                let res_ty = instantiate_pending(
                    &mut tc.pool,
                    body,
                    &mut apps[cursor.next..],
                    bvar_env,
                    open_inst_cache,
                );
                apps.truncate(cursor.next);
                cache_inferred::<INFER_ONLY>(tc, open_cache, bvar_env, orig_e, res_ty);
                (res_ty, None)
            } else {
                cursor.defer(apps);
                (body, Some(orig_e))
            }
        };
        step_app_spine::<INFER_ONLY>(
            env,
            tc,
            stack,
            apps,
            bvar_env,
            open_cache,
            open_inst_cache,
            cursor,
            next_ty,
            next_last_orig,
        )
    }
}

/// Bidirectional lambda-telescope stepper: peels consecutive `Lam` binders against
/// consecutive `ForallE` binders in `cur_expected`, skipping `ensure_sort` and `is_def_eq`
/// whenever the lambda domain matches the already-checked expected domain.
#[allow(clippy::too_many_arguments)]
fn step_check_lam_telescope<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    stack: &mut Vec<InferFrame>,
    bvar_env: &mut Vec<ExprId>,
    open_inst_cache: &mut FxHashMap<(u32, u32), ExprId>,
    eager_ladder_streak: &mut u32,
    orig_e: ExprId,
    orig_expected_ty: ExprId,
    saved_ctx_len: usize,
    saved_bvar_len: usize,
    mut cur_body: ExprId,
    mut cur_expected: ExprId,
    err_code: &'static str,
) -> Result<InferState, KernelError> {
    loop {
        let clean = tc.pool.strip_mdata(cur_body);
        let hot = tc.pool.get_expr(clean).ok_or_else(|| {
            KernelError::new("INVALID_EXPR", format!("ExprId({}) out of bounds", clean.0))
        })?;
        if hot.loose_bvar_range != u16::MAX && (hot.loose_bvar_range as usize) > bvar_env.len() {
            return Err(KernelError::new(
                "LOOSE_BVAR",
                format!("loose BVar in expression (range={})", hot.loose_bvar_range),
            ));
        }
        if hot.tag != ExprTag::Lam {
            let (next_body, saved_streak) = finish_binder_telescope_body(
                &mut tc.pool,
                bvar_env,
                saved_ctx_len,
                saved_bvar_len,
                eager_ladder_streak,
                cur_body,
            )?;
            stack.push(InferFrame::CheckLamBody {
                orig_e,
                orig_expected_ty,
                saved_ctx_len,
                saved_bvar_len,
                saved_streak,
            });
            return Ok(InferState::Check {
                expr: next_body,
                expected_ty: cur_expected,
                err_code,
            });
        }

        let mut exp_clean = tc.pool.strip_mdata(cur_expected);
        let mut exp_hot = tc.pool.get_expr(exp_clean).ok_or_else(|| {
            KernelError::new("INVALID_EXPR", "expected type out of bounds in Lam check")
        })?;
        if exp_hot.tag != ExprTag::ForallE {
            let w = whnf::whnf(env, tc, cur_expected)?;
            exp_clean = tc.pool.strip_mdata(w);
            exp_hot = tc.pool.get_expr(exp_clean).ok_or_else(|| {
                KernelError::new("INVALID_EXPR", "expected type out of bounds in Lam check")
            })?;
            if exp_hot.tag != ExprTag::ForallE {
                return Err(KernelError::new(
                    err_code,
                    format!(
                        "lambda checked against non-function type {}",
                        fmt_expr_summary(env, &tc.pool, exp_clean)
                    ),
                ));
            }
        }
        let exp_dom = ExprId(exp_hot.a);
        let exp_body = ExprId(exp_hot.b);
        let cb = tc.pool.get_binder(clean).unwrap_or(ColdBinder {
            name: NameId::ANONYMOUS,
            info: BinderInfo::Default,
        });
        let raw_dom = ExprId(hot.a);
        let next_body = ExprId(hot.b);
        let raw_dom_hot = tc.pool.get_expr(raw_dom).ok_or_else(|| {
            KernelError::new("INVALID_EXPR", "Lam domain out of bounds")
        })?;
        if raw_dom_hot.loose_bvar_range != u16::MAX
            && (raw_dom_hot.loose_bvar_range as usize) > bvar_env.len()
        {
            return Err(KernelError::new(
                "LOOSE_BVAR",
                format!(
                    "loose BVar in expression (range={})",
                    raw_dom_hot.loose_bvar_range
                ),
            ));
        }
        let inst_dom =
            instantiate_with_fwd_fvars(&mut tc.pool, raw_dom, bvar_env, open_inst_cache);
        if inst_dom == exp_dom || defeq::expr_quick_struct_eq(&tc.pool, inst_dom, exp_dom) {
            let fv = tc.local_ctx.push_local(inst_dom, cb.info);
            let fv_expr = tc.pool.mk_fvar(fv);
            bvar_env.push(fv_expr);
            cur_expected = tc.pool.instantiate_bvar0(exp_body, fv_expr);
            cur_body = next_body;
            continue;
        }
        stack.push(InferFrame::CheckLamDomain {
            orig_e,
            orig_expected_ty,
            saved_ctx_len,
            saved_bvar_len,
            cur_info: cb.info,
            cur_inst_dom: inst_dom,
            cur_body: next_body,
            exp_dom,
            exp_body,
            err_code,
        });
        return Ok(InferState::Enter(raw_dom));
    }
}

#[inline]
fn is_level_one(pool: &mut LevelPool<'_>, lvl: LevelId) -> bool {
    if (lvl.0 as usize) >= pool.len() {
        return false;
    }
    if matches!(pool.get(lvl), LevelNode::Succ(inner) if inner == LevelId::ZERO) {
        return true;
    }
    if check_level_allowed(pool, lvl, &[]).is_err() {
        return false;
    }
    let l1 = pool.mk_const(1);
    pool.is_equiv(lvl, l1)
}

#[inline]
fn is_const_with_no_levels(pool: &ExprPool<'_>, expr: ExprId, expected_name: NameId) -> bool {
    let clean = pool.strip_mdata(expr);
    matches!(
        pool.get_expr(clean),
        Some(hot) if hot.tag == ExprTag::Const && NameId(hot.a) == expected_name && hot.c == 0
    )
}

#[inline]
fn is_sort_type0(pool: &mut ExprPool<'_>, expr: ExprId) -> bool {
    let clean = pool.strip_mdata(expr);
    match pool.get_expr(clean) {
        Some(hot) if hot.tag == ExprTag::Sort => is_level_one(&mut pool.levels, LevelId(hot.a)),
        _ => false,
    }
}

#[inline]
fn is_sort_prop(pool: &mut ExprPool<'_>, expr: ExprId) -> bool {
    let clean = pool.strip_mdata(expr);
    match pool.get_expr(clean) {
        Some(hot) if hot.tag == ExprTag::Sort => {
            let lvl = LevelId(hot.a);
            check_level_allowed(&pool.levels, lvl, &[]).is_ok() && pool.levels.is_zero(lvl)
        }
        _ => false,
    }
}

#[inline]
fn decl_as_constructor(d: &Decl) -> Option<&crate::types::ConstructorInfo> {
    match d {
        Decl::Constructor(info) => Some(info),
        Decl::Axiom { .. }
        | Decl::Definition { .. }
        | Decl::Theorem { .. }
        | Decl::Opaque { .. }
        | Decl::Quot { .. }
        | Decl::Inductive(_)
        | Decl::Recursor(_) => None,
    }
}

#[inline]
fn decl_type_expr(d: &Decl) -> ExprId {
    match d {
        Decl::Axiom { ty, .. }
        | Decl::Definition { ty, .. }
        | Decl::Theorem { ty, .. }
        | Decl::Opaque { ty, .. }
        | Decl::Quot { ty, .. } => *ty,
        Decl::Inductive(info) => info.ty,
        Decl::Constructor(info) => info.ty,
        Decl::Recursor(info) => info.ty,
    }
}

fn validate_nat_lit_prereq(
    env: &KernelEnv<'_>,
    tc: &mut TcState<'_>,
    nat_name: NameId,
) -> Result<(), KernelError> {
    let Some(did) = env.get_registered(tc.decl_cutoff, nat_name) else {
        return Err(KernelError::new(
            "UNKNOWN_CONST",
            "Nat must be registered before Nat literals",
        ));
    };
    let Decl::Inductive(ind) = env.arena.get_decl(did) else {
        return Err(KernelError::new(
            "INVALID_NAT_DECL",
            "Nat literal requires Nat to be a registered inductive type",
        ));
    };
    if ind.is_unsafe
        || ind.num_nested != 0
        || !ind.level_params.is_empty()
        || ind.num_params != 0
        || ind.num_indices != 0
        || ind.all.as_ref() != [nat_name]
        || !is_sort_type0(&mut tc.pool, ind.ty)
    {
        return Err(KernelError::new(
            "INVALID_NAT_DECL",
            "Nat literal requires `inductive Nat : Type 0` with no parameters or indices",
        ));
    }
    let (Some(zero_name), Some(succ_name)) = (env.well_known.nat_zero, env.well_known.nat_succ)
    else {
        return Err(KernelError::new(
            "INVALID_NAT_DECL",
            "Nat literal requires Nat.zero and Nat.succ constructors",
        ));
    };
    if ind.ctors.as_ref() != [zero_name, succ_name] {
        return Err(KernelError::new(
            "INVALID_NAT_DECL",
            "Nat literal requires constructors [Nat.zero, Nat.succ]",
        ));
    }
    let Some(zero_did) = env.get_registered(tc.decl_cutoff, zero_name) else {
        return Err(KernelError::new(
            "INVALID_NAT_DECL",
            "Nat.zero must be registered before Nat literals",
        ));
    };
    let Decl::Constructor(c_zero) = env.arena.get_decl(zero_did) else {
        return Err(KernelError::new(
            "INVALID_NAT_DECL",
            "Nat.zero must be a registered constructor",
        ));
    };
    if c_zero.is_unsafe
        || c_zero.indep_ind != nat_name
        || !c_zero.level_params.is_empty()
        || c_zero.num_params != 0
        || c_zero.num_fields != 0
        || c_zero.cidx != 0
        || !is_const_with_no_levels(&tc.pool, c_zero.ty, nat_name)
    {
        return Err(KernelError::new(
            "INVALID_NAT_DECL",
            "Nat.zero must have signature `Nat.zero : Nat`",
        ));
    }
    let Some(succ_did) = env.get_registered(tc.decl_cutoff, succ_name) else {
        return Err(KernelError::new(
            "INVALID_NAT_DECL",
            "Nat.succ must be registered before Nat literals",
        ));
    };
    let Decl::Constructor(c_succ) = env.arena.get_decl(succ_did) else {
        return Err(KernelError::new(
            "INVALID_NAT_DECL",
            "Nat.succ must be a registered constructor",
        ));
    };
    if c_succ.is_unsafe
        || c_succ.indep_ind != nat_name
        || !c_succ.level_params.is_empty()
        || c_succ.num_params != 0
        || c_succ.num_fields != 1
        || c_succ.cidx != 1
    {
        return Err(KernelError::new(
            "INVALID_NAT_DECL",
            "Nat.succ must have signature `Nat.succ : Nat -> Nat`",
        ));
    }
    let succ_ty_clean = tc.pool.strip_mdata(c_succ.ty);
    let Some(succ_hot) = tc.pool.get_expr(succ_ty_clean) else {
        return Err(KernelError::new(
            "INVALID_NAT_DECL",
            "Nat.succ type out of bounds",
        ));
    };
    if succ_hot.tag != ExprTag::ForallE
        || !is_const_with_no_levels(&tc.pool, ExprId(succ_hot.a), nat_name)
        || !is_const_with_no_levels(&tc.pool, ExprId(succ_hot.b), nat_name)
    {
        return Err(KernelError::new(
            "INVALID_NAT_DECL",
            "Nat.succ must have signature `Nat.succ : Nat -> Nat`",
        ));
    }
    Ok(())
}

fn validate_str_lit_prereq(
    env: &KernelEnv<'_>,
    tc: &mut TcState<'_>,
    str_name: NameId,
) -> Result<(), KernelError> {
    let Some(did) = env.get_registered(tc.decl_cutoff, str_name) else {
        return Err(KernelError::new(
            "UNKNOWN_CONST",
            "String must be registered before String literals",
        ));
    };
    let Decl::Inductive(ind) = env.arena.get_decl(did) else {
        return Err(KernelError::new(
            "INVALID_STRING_DECL",
            "String literal requires String to be a registered inductive type",
        ));
    };
    if ind.is_unsafe
        || ind.num_nested != 0
        || !ind.level_params.is_empty()
        || ind.num_params != 0
        || ind.num_indices != 0
        || ind.all.as_ref() != [str_name]
        || !is_sort_type0(&mut tc.pool, ind.ty)
    {
        return Err(KernelError::new(
            "INVALID_STRING_DECL",
            "String literal requires `inductive String : Type 0` with no parameters or indices",
        ));
    }
    if ind.ctors.len() != 1 {
        return Err(KernelError::new(
            "INVALID_STRING_DECL",
            format!(
                "String literal requires String to have exactly 1 constructor, got {}",
                ind.ctors.len()
            ),
        ));
    }
    let ctor_name = ind.ctors[0];
    let Some(ctor_did) = env.get_registered(tc.decl_cutoff, ctor_name) else {
        return Err(KernelError::new(
            "INVALID_STRING_DECL",
            "String constructor must be registered before String literals",
        ));
    };
    let Decl::Constructor(ctor) = env.arena.get_decl(ctor_did) else {
        return Err(KernelError::new(
            "INVALID_STRING_DECL",
            "String constructor must be a registered constructor",
        ));
    };
    if ctor.is_unsafe
        || ctor.indep_ind != str_name
        || !ctor.level_params.is_empty()
        || ctor.num_params != 0
        || ctor.cidx != 0
    {
        return Err(KernelError::new(
            "INVALID_STRING_DECL",
            "String constructor has invalid metadata",
        ));
    }

    // Accept both canonical Lean 4 `String` inductive shapes, while validating companion
    // declarations (`ByteArray`/`ByteArray.IsValidUTF8`, or `List`/`List.nil`/`List.cons`/`Char`/`Char.ofNat`)
    // so forged companion types cannot manufacture 0-axiom `False` proofs in default mode.
    if crate::kernel::quot::name_matches_str_path(env.arena, ctor_name, &["String", "ofByteArray"])
        && ctor.num_fields == 2
    {
        let cty = tc.pool.strip_mdata(ctor.ty);
        if let Some(h1) = tc.pool.get_expr(cty).filter(|h| h.tag == ExprTag::ForallE) {
            let dom0 = tc.pool.strip_mdata(ExprId(h1.a));
            let rest = tc.pool.strip_mdata(ExprId(h1.b));
            let ba_name = match tc.pool.get_expr(dom0) {
                Some(dh)
                    if dh.tag == ExprTag::Const
                        && dh.c == 0
                        && crate::kernel::quot::name_matches_str_path(
                            env.arena,
                            NameId(dh.a),
                            &["ByteArray"],
                        ) =>
                {
                    Some(NameId(dh.a))
                }
                _ => None,
            };
            if let Some(ba_n) = ba_name {
                if let Some(h2) = tc.pool.get_expr(rest).filter(|h| h.tag == ExprTag::ForallE) {
                    let dom1 = tc.pool.strip_mdata(ExprId(h2.a));
                    let body = ExprId(h2.b);
                    let utf8_name = if let Some(ah) =
                        tc.pool.get_expr(dom1).filter(|h| h.tag == ExprTag::App)
                    {
                        let pred = tc.pool.strip_mdata(ExprId(ah.a));
                        let arg = tc.pool.strip_mdata(ExprId(ah.b));
                        let arg_ok = matches!(
                            tc.pool.get_expr(arg),
                            Some(bh) if bh.tag == ExprTag::BVar && bh.a == 0
                        );
                        if arg_ok {
                            match tc.pool.get_expr(pred) {
                                Some(ph)
                                    if ph.tag == ExprTag::Const
                                        && ph.c == 0
                                        && crate::kernel::quot::name_matches_str_path(
                                            env.arena,
                                            NameId(ph.a),
                                            &["ByteArray", "IsValidUTF8"],
                                        ) =>
                                {
                                    Some(NameId(ph.a))
                                }
                                _ => None,
                            }
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some(utf8_n) = utf8_name {
                        let ba_ok = env
                            .get_registered(tc.decl_cutoff, ba_n)
                            .is_some_and(|d| match env.arena.get_decl(d) {
                                Decl::Inductive(bi) => {
                                    !bi.is_unsafe
                                        && bi.level_params.is_empty()
                                        && bi.num_params == 0
                                        && bi.num_indices == 0
                                        && bi.num_nested == 0
                                        && bi.all.as_ref() == [ba_n]
                                        && bi.ctors.len() == 1
                                        && is_sort_type0(&mut tc.pool, bi.ty)
                                }
                                Decl::Axiom {
                                    level_params,
                                    ty,
                                    is_unsafe,
                                    ..
                                } => {
                                    !*is_unsafe
                                        && level_params.is_empty()
                                        && is_sort_type0(&mut tc.pool, *ty)
                                }
                                Decl::Definition { .. }
                                | Decl::Theorem { .. }
                                | Decl::Opaque { .. }
                                | Decl::Quot { .. }
                                | Decl::Constructor(_)
                                | Decl::Recursor(_) => false,
                            });
                        let utf8_ok = env
                            .get_registered(tc.decl_cutoff, utf8_n)
                            .is_some_and(|d| match env.arena.get_decl(d) {
                                Decl::Inductive(ui) => {
                                    let ty_ok = tc
                                        .pool
                                        .get_expr(tc.pool.strip_mdata(ui.ty))
                                        .filter(|h| h.tag == ExprTag::ForallE)
                                        .is_some_and(|fh| {
                                            is_const_with_no_levels(&tc.pool, ExprId(fh.a), ba_n)
                                                && is_sort_prop(&mut tc.pool, ExprId(fh.b))
                                        });
                                    !ui.is_unsafe
                                        && ui.level_params.is_empty()
                                        && ui.num_params == 1
                                        && ui.num_indices == 0
                                        && ui.num_nested == 0
                                        && ui.all.as_ref() == [utf8_n]
                                        && ui.ctors.len() == 1
                                        && ty_ok
                                }
                                Decl::Axiom {
                                    level_params,
                                    ty,
                                    is_unsafe,
                                    ..
                                } => {
                                    !*is_unsafe
                                        && level_params.is_empty()
                                        && tc
                                            .pool
                                            .get_expr(tc.pool.strip_mdata(*ty))
                                            .filter(|h| h.tag == ExprTag::ForallE)
                                            .is_some_and(|fh| {
                                                is_const_with_no_levels(&tc.pool, ExprId(fh.a), ba_n)
                                                    && is_sort_prop(&mut tc.pool, ExprId(fh.b))
                                            })
                                }
                                Decl::Definition { .. }
                                | Decl::Theorem { .. }
                                | Decl::Opaque { .. }
                                | Decl::Quot { .. }
                                | Decl::Constructor(_)
                                | Decl::Recursor(_) => false,
                            });
                        if ba_ok && utf8_ok && is_const_with_no_levels(&tc.pool, body, str_name) {
                            return Ok(());
                        }
                    }
                }
            }
        }
    } else if (Some(ctor_name) == env.well_known.string_mk
        || Some(ctor_name) == env.well_known.string_of_list)
        && ctor.num_fields == 1
    {
        let cty = tc.pool.strip_mdata(ctor.ty);
        if let Some(h1) = tc.pool.get_expr(cty).filter(|h| h.tag == ExprTag::ForallE) {
            let dom0 = tc.pool.strip_mdata(ExprId(h1.a));
            let body = ExprId(h1.b);
            if is_const_with_no_levels(&tc.pool, body, str_name) {
                if let (Some(list_n), Some(char_n)) = (env.well_known.list, env.well_known.char_) {
                    if let Some(ah) = tc.pool.get_expr(dom0).filter(|h| h.tag == ExprTag::App) {
                        let list_head = tc.pool.strip_mdata(ExprId(ah.a));
                        let char_arg = ExprId(ah.b);
                        let list_head_ok = match tc.pool.get_expr(list_head) {
                            Some(lh)
                                if lh.tag == ExprTag::Const
                                    && NameId(lh.a) == list_n
                                    && lh.c == 1 =>
                            {
                                tc.pool
                                    .get_const_levels(list_head)
                                    .and_then(|ls| ls.first().copied())
                                    .is_some_and(|lvl| {
                                        check_level_allowed(&tc.pool.levels, lvl, &[]).is_ok()
                                            && tc.pool.levels.is_zero(lvl)
                                    })
                            }
                            _ => false,
                        };
                        let list_decl_ok = env
                            .get_registered(tc.decl_cutoff, list_n)
                            .is_some_and(|d| match env.arena.get_decl(d) {
                                Decl::Inductive(li) => {
                                    let (Some(nil_n), Some(cons_n)) =
                                        (env.well_known.list_nil, env.well_known.list_cons)
                                    else {
                                        return false;
                                    };
                                    let nil_ok = env
                                        .get_registered(tc.decl_cutoff, nil_n)
                                        .and_then(|d| decl_as_constructor(env.arena.get_decl(d)))
                                        .is_some_and(|c| {
                                            !c.is_unsafe
                                                && c.indep_ind == list_n
                                                && c.num_params == 1
                                                && c.num_fields == 0
                                        });
                                    let cons_ok = env
                                        .get_registered(tc.decl_cutoff, cons_n)
                                        .and_then(|d| decl_as_constructor(env.arena.get_decl(d)))
                                        .is_some_and(|c| {
                                            !c.is_unsafe
                                                && c.indep_ind == list_n
                                                && c.num_params == 1
                                                && c.num_fields == 2
                                        });
                                    !li.is_unsafe
                                        && li.level_params.len() == 1
                                        && li.num_params == 1
                                        && li.num_indices == 0
                                        && li.num_nested == 0
                                        && li.all.as_ref() == [list_n]
                                        && li.ctors.len() == 2
                                        && li.ctors.contains(&nil_n)
                                        && li.ctors.contains(&cons_n)
                                        && nil_ok
                                        && cons_ok
                                }
                                Decl::Axiom {
                                    level_params,
                                    is_unsafe,
                                    ..
                                } => !*is_unsafe && level_params.len() == 1,
                                Decl::Definition { .. }
                                | Decl::Theorem { .. }
                                | Decl::Opaque { .. }
                                | Decl::Quot { .. }
                                | Decl::Constructor(_)
                                | Decl::Recursor(_) => false,
                            });
                        let char_decl_ok = env
                            .get_registered(tc.decl_cutoff, char_n)
                            .is_some_and(|d| match env.arena.get_decl(d) {
                                Decl::Inductive(ci) => {
                                    !ci.is_unsafe
                                        && ci.level_params.is_empty()
                                        && ci.num_params == 0
                                        && ci.num_indices == 0
                                        && ci.num_nested == 0
                                        && ci.all.as_ref() == [char_n]
                                        && ci.ctors.len() == 1
                                        && is_sort_type0(&mut tc.pool, ci.ty)
                                }
                                Decl::Axiom {
                                    level_params,
                                    ty,
                                    is_unsafe,
                                    ..
                                } => {
                                    !*is_unsafe
                                        && level_params.is_empty()
                                        && is_sort_type0(&mut tc.pool, *ty)
                                }
                                Decl::Definition { .. }
                                | Decl::Theorem { .. }
                                | Decl::Opaque { .. }
                                | Decl::Quot { .. }
                                | Decl::Constructor(_)
                                | Decl::Recursor(_) => false,
                            });
                        let char_of_nat_ok = match env.well_known.char_of_nat {
                            Some(con_n) => match env.get_registered(tc.decl_cutoff, con_n) {
                                Some(con_did) => {
                                    let Some(nat_n) = env.well_known.nat else {
                                        return Err(KernelError::new(
                                            "INVALID_STRING_DECL",
                                            "Char.ofNat requires Nat to be registered",
                                        ));
                                    };
                                    let con_ty =
                                        tc.pool.strip_mdata(decl_type_expr(env.arena.get_decl(con_did)));
                                    tc.pool
                                        .get_expr(con_ty)
                                        .filter(|h| h.tag == ExprTag::ForallE)
                                        .is_some_and(|fh| {
                                            is_const_with_no_levels(&tc.pool, ExprId(fh.a), nat_n)
                                                && is_const_with_no_levels(
                                                    &tc.pool,
                                                    ExprId(fh.b),
                                                    char_n,
                                                )
                                        })
                                }
                                None => true,
                            },
                            None => true,
                        };
                        if list_head_ok
                            && list_decl_ok
                            && char_decl_ok
                            && char_of_nat_ok
                            && is_const_with_no_levels(&tc.pool, char_arg, char_n)
                        {
                            return Ok(());
                        }
                    }
                }
            }
        }
    }

    Err(KernelError::new(
        "INVALID_STRING_DECL",
        "String constructor does not match canonical Lean 4 String.ofByteArray or String.mk signature",
    ))
}

#[inline]
fn infer_leaf_closed<'a, const INFER_ONLY: bool>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    e: ExprId,
    clean: ExprId,
    chot: ExprHot,
) -> Result<Option<ExprId>, KernelError> {
    match chot.tag {
        ExprTag::FVar => {
            let fv = FVarId(chot.a);
            let decl = tc.local_ctx.get(fv).ok_or_else(|| {
                KernelError::new("UNKNOWN_FVAR", format!("unknown local FVar({})", fv.0))
            })?;
            let ty = decl.ty;
            insert_infer_mode::<INFER_ONLY>(tc, e, chot.flags, ty);
            Ok(Some(ty))
        }
        ExprTag::Sort => {
            let lvl = LevelId(chot.a);
            check_level_allowed(&tc.pool.levels, lvl, &tc.allowed_level_params)?;
            let succ_l = tc.pool.levels.mk_succ(lvl);
            let ty = tc.pool.mk_sort(succ_l);
            insert_infer_mode::<INFER_ONLY>(tc, e, chot.flags, ty);
            Ok(Some(ty))
        }
        ExprTag::LitNat => {
            let Some(nat_name) = env.well_known.nat else {
                return Err(KernelError::new(
                    "UNKNOWN_CONST",
                    "Nat must be declared before Nat literals",
                ));
            };
            if !tc.nat_lit_ok || !tc.temp_inds.is_empty() {
                validate_nat_lit_prereq(env, tc, nat_name)?;
                if tc.temp_inds.is_empty() {
                    tc.nat_lit_ok = true;
                }
            }
            let ty = tc.pool.mk_const(nat_name, &[]);
            insert_infer_mode::<INFER_ONLY>(tc, e, chot.flags, ty);
            Ok(Some(ty))
        }
        ExprTag::LitStr => {
            let Some(str_name) = env.well_known.string else {
                return Err(KernelError::new(
                    "UNKNOWN_CONST",
                    "String must be declared before String literals",
                ));
            };
            if !tc.str_lit_ok || !tc.temp_inds.is_empty() {
                validate_str_lit_prereq(env, tc, str_name)?;
                if tc.temp_inds.is_empty() {
                    tc.str_lit_ok = true;
                }
            }
            let ty = tc.pool.mk_const(str_name, &[]);
            insert_infer_mode::<INFER_ONLY>(tc, e, chot.flags, ty);
            Ok(Some(ty))
        }
        ExprTag::Const => {
            let name = NameId(chot.a);
            enum LpSrc<'e> {
                Arena(&'e [NameId]),
                Inline([NameId; 16], usize),
                Heap(Vec<NameId>),
            }
            let (lps_src, raw_ty) = if let Some(did) = env.get_registered(tc.decl_cutoff, name) {
                match env.arena.get_decl(did) {
                    Decl::Axiom {
                        level_params, ty, ..
                    }
                    | Decl::Definition {
                        level_params, ty, ..
                    }
                    | Decl::Theorem {
                        level_params, ty, ..
                    }
                    | Decl::Opaque {
                        level_params, ty, ..
                    }
                    | Decl::Quot {
                        level_params, ty, ..
                    } => (LpSrc::Arena(level_params), *ty),
                    Decl::Inductive(i) => (LpSrc::Arena(&i.level_params), i.ty),
                    Decl::Constructor(c) => (LpSrc::Arena(&c.level_params), c.ty),
                    Decl::Recursor(r) => (LpSrc::Arena(&r.level_params), r.ty),
                }
            } else if let Some(ind) = tc.temp_inds.get(&name) {
                let n = ind.level_params.len();
                let lp = if n <= 16 {
                    let mut arr = [NameId::ANONYMOUS; 16];
                    arr[..n].copy_from_slice(&ind.level_params);
                    LpSrc::Inline(arr, n)
                } else {
                    LpSrc::Heap(ind.level_params.to_vec())
                };
                (lp, ind.ty)
            } else {
                return Err(KernelError::new(
                    "UNKNOWN_CONST",
                    format!("unknown constant {}", env.arena.format_name(name)),
                ));
            };
            let lps: &[NameId] = match &lps_src {
                LpSrc::Arena(s) => s,
                LpSrc::Inline(arr, n) => &arr[..*n],
                LpSrc::Heap(v) => v,
            };

            let ls_raw = tc.pool.get_const_levels(clean).ok_or_else(|| {
                KernelError::new("INVALID_EXPR", "invalid Const level slice")
            })?;
            let ls_len = ls_raw.len();
            if ls_len != lps.len() {
                return Err(KernelError::new(
                    "CONST_LEVEL_ARITY",
                    format!(
                        "constant {} expects {} universe args, got {}",
                        env.arena.format_name(name),
                        lps.len(),
                        ls_len
                    ),
                ));
            }
            let ty = if ls_len == 0 {
                raw_ty
            } else {
                for &l in ls_raw {
                    check_level_allowed(&tc.pool.levels, l, &tc.allowed_level_params)?;
                }
                let no_param = tc
                    .pool
                    .get_expr(raw_ty)
                    .is_some_and(|h| (h.flags & expr_flags::HAS_LEVEL_PARAM) == 0);
                if no_param {
                    raw_ty
                } else if ls_len <= 16 {
                    let mut arr = [LevelId::ZERO; 16];
                    arr[..ls_len].copy_from_slice(ls_raw);
                    tc.pool.subst_levels(raw_ty, lps, &arr[..ls_len])
                } else {
                    let ls_vec = ls_raw.to_vec();
                    tc.pool.subst_levels(raw_ty, lps, &ls_vec)
                }
            };
            insert_infer_mode::<INFER_ONLY>(tc, e, chot.flags, ty);
            Ok(Some(ty))
        }
        ExprTag::BVar | ExprTag::App | ExprTag::Lam | ExprTag::ForallE | ExprTag::LetE | ExprTag::Proj | ExprTag::MData => Ok(None),
    }
}

fn infer_type_iter<'a, const INFER_ONLY: bool>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    root_e: ExprId,
) -> Result<ExprId, KernelError> {
    let hot = tc.pool.get_expr(root_e).ok_or_else(|| {
        KernelError::new("INVALID_EXPR", format!("ExprId({}) out of bounds", root_e.0))
    })?;
    if hot.loose_bvar_range != u16::MAX && hot.loose_bvar_range > 0 {
        return Err(KernelError::new(
            "LOOSE_BVAR",
            format!("loose BVar in expression (range={})", hot.loose_bvar_range),
        ));
    }
    if hot.loose_bvar_range == 0 {
        if let Some(cached) = lookup_infer_mode::<INFER_ONLY>(tc, root_e, hot.flags) {
            return Ok(cached);
        }
        if let Some(sc) = env.session_cache.filter(|_| tc.temp_inds.is_empty()) {
            if (hot.flags & expr_flags::HAS_LEVEL_PARAM) == 0 {
                if let Some(ce) = ClosedExprId::try_from_arena(env.arena, root_e) {
                    if let Some(hit) = sc.get_infer_type(ce, tc.current_decl_id) {
                        let hit_id = hit.expr_id();
                        tc.scratch.infer_cache.insert(root_e.0, hit_id.0);
                        return Ok(hit_id);
                    }
                }
            }
        }
    }
    let clean = tc.pool.strip_mdata(root_e);
    if clean != root_e && hot.loose_bvar_range == 0 {
        if let Some(cached) = lookup_infer_mode::<INFER_ONLY>(tc, clean, hot.flags) {
            insert_infer_mode::<INFER_ONLY>(tc, root_e, hot.flags, cached);
            return Ok(cached);
        }
    }
    let chot = tc.pool.get_expr(clean).ok_or_else(|| {
        KernelError::new("INVALID_EXPR", format!("ExprId({}) out of bounds", clean.0))
    })?;
    if chot.loose_bvar_range != u16::MAX && chot.loose_bvar_range > 0 {
        return Err(KernelError::new("LOOSE_BVAR", "loose BVar in expression"));
    }
    if let Some(ty) = infer_leaf_closed::<INFER_ONLY>(env, tc, root_e, clean, chot)? {
        return Ok(ty);
    }

    let mut is = tc.scratch.take_infer_scratch();
    let res = infer_type_iter_inner::<INFER_ONLY>(env, tc, InferState::Enter(root_e), &mut is);
    tc.scratch.return_infer_scratch(is);
    res.map(|opt| opt.expect("Enter mode returns an inferred type"))
}

fn infer_type_iter_inner<'a, const INFER_ONLY: bool>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    initial_state: InferState,
    is: &mut InferScratch,
) -> Result<Option<ExprId>, KernelError> {
    let stack = &mut is.stack;
    let bvar_env = &mut is.bvar_env;
    let open_cache = &mut is.open_cache;
    let open_checked_binders = &mut is.open_checked_binders;
    let open_inst_cache = &mut is.open_inst_cache;
    let seen_closed_prefix = &mut is.seen_closed_prefix;
    let seen_open_prefix = &mut is.seen_open_prefix;
    let apps = &mut is.apps;
    let u_levels = &mut is.u_levels;
    let lam_binders = &mut is.lam_binders;
    let let_binders = &mut is.let_binders;
    let mut eager_ladder_streak: u32 = 0;
    let mut state = initial_state;

    loop {
        match state {
            InferState::Enter(e) => {
                let hot = tc.pool.get_expr(e).ok_or_else(|| {
                    KernelError::new("INVALID_EXPR", format!("ExprId({}) out of bounds", e.0))
                })?;
                if hot.loose_bvar_range != u16::MAX
                    && (hot.loose_bvar_range as usize) > bvar_env.len()
                {
                    return Err(KernelError::new(
                        "LOOSE_BVAR",
                        format!("loose BVar in expression (range={})", hot.loose_bvar_range),
                    ));
                }
                if hot.loose_bvar_range == 0 {
                    if let Some(cached) = lookup_infer_mode::<INFER_ONLY>(tc, e, hot.flags) {
                        state = InferState::Return(cached);
                        continue;
                    }
                    if let Some(sc) = env.session_cache.filter(|_| tc.temp_inds.is_empty()) {
                        if (hot.flags & expr_flags::HAS_LEVEL_PARAM) == 0 {
                            if let Some(ce) = ClosedExprId::try_from_arena(env.arena, e) {
                                if let Some(hit) = sc.get_infer_type(ce, tc.current_decl_id) {
                                    let hit_id = hit.expr_id();
                                    tc.scratch.infer_cache.insert(e.0, hit_id.0);
                                    state = InferState::Return(hit_id);
                                    continue;
                                }
                            }
                        }
                    }
                } else if let Some(&top_fv) = bvar_env.last() {
                    if let Some(&cached) = open_cache.get(&(e.0, top_fv.0)) {
                        state = InferState::Return(cached);
                        continue;
                    }
                }

                let (clean, chot) = if hot.tag == ExprTag::MData {
                    let clean = tc.pool.strip_mdata(ExprId(hot.a));
                    if hot.loose_bvar_range == 0 {
                        if let Some(cached) = lookup_infer_mode::<INFER_ONLY>(tc, clean, hot.flags)
                        {
                            insert_infer_mode::<INFER_ONLY>(tc, e, hot.flags, cached);
                            state = InferState::Return(cached);
                            continue;
                        }
                    } else if let Some(&top_fv) = bvar_env.last() {
                        if let Some(&cached) = open_cache.get(&(clean.0, top_fv.0)) {
                            open_cache.insert((e.0, top_fv.0), cached);
                            state = InferState::Return(cached);
                            continue;
                        }
                    }
                    let chot = tc.pool.get_expr(clean).ok_or_else(|| {
                        KernelError::new("INVALID_EXPR", format!("ExprId({}) out of bounds", clean.0))
                    })?;
                    if chot.loose_bvar_range != u16::MAX
                        && (chot.loose_bvar_range as usize) > bvar_env.len()
                    {
                        return Err(KernelError::new("LOOSE_BVAR", "loose BVar in expression"));
                    }
                    (clean, chot)
                } else {
                    (e, hot)
                };

                match chot.tag {
                    ExprTag::MData => unreachable!("strip_mdata stripped MData"),
                    ExprTag::FVar
                    | ExprTag::Sort
                    | ExprTag::LitNat
                    | ExprTag::LitStr
                    | ExprTag::Const => {
                        let ty = infer_leaf_closed::<INFER_ONLY>(env, tc, e, clean, chot)?
                            .expect("matched a leaf expression");
                        state = InferState::Return(ty);
                    }
                    ExprTag::BVar => {
                        let idx = chot.a as usize;
                        if idx >= bvar_env.len() {
                            return Err(KernelError::new(
                                "LOOSE_BVAR",
                                format!("unexpected loose BVar #{}", chot.a),
                            ));
                        }
                        let fv_expr = bvar_env[bvar_env.len() - 1 - idx];
                        let fv_hot = tc.pool.get_expr(fv_expr).ok_or_else(|| {
                            KernelError::new("INVALID_EXPR", "bvar_env FVar out of bounds")
                        })?;
                        let fv = FVarId(fv_hot.a);
                        let decl = tc.local_ctx.get(fv).ok_or_else(|| {
                            KernelError::new(
                                "UNKNOWN_FVAR",
                                format!("unknown local FVar({})", fv.0),
                            )
                        })?;
                        state = InferState::Return(decl.ty);
                    }
                    ExprTag::App => {
                        // Re-enter through the normal cache and metadata checks.
                        // Consecutive function positions share one continuation.
                        // Entering an argument always has AppArgCheck above it.
                        if !matches!(stack.last(), Some(InferFrame::AppHeadDone { .. })) {
                            stack.push(InferFrame::AppHeadDone { base: apps.len() });
                        }
                        apps.push(AppArgEntry {
                            orig_or_closed: e,
                            arg: ExprId(chot.b),
                        });
                        state = InferState::Enter(ExprId(chot.a));
                    }
                    ExprTag::Proj => {
                        let struct_name = NameId(chot.a);
                        let field_idx = chot.b;
                        let struct_expr = ExprId(chot.c);
                        stack.push(InferFrame::ProjFinish {
                            orig_e: e,
                            struct_name,
                            field_idx,
                            struct_expr,
                        });
                        state = InferState::Enter(struct_expr);
                    }
                    ExprTag::Lam => {
                        let cb = tc.pool.get_binder(clean).unwrap_or(ColdBinder {
                            name: NameId::ANONYMOUS,
                            info: BinderInfo::Default,
                        });
                        let dom = ExprId(chot.a);
                        let body = ExprId(chot.b);
                        let saved_ctx_len = tc.local_ctx.len();
                        let saved_bvar_len = bvar_env.len();
                        let binder_base = lam_binders.len();
                        if INFER_ONLY {
                            let mut cur_name = cb.name;
                            let mut cur_info = cb.info;
                            let mut cur_raw_dom = dom;
                            let mut cur_body = body;
                            loop {
                                let cur_inst_dom = instantiate_with_fwd_fvars(
                                    &mut tc.pool,
                                    cur_raw_dom,
                                    bvar_env,
                                    open_inst_cache,
                                );
                                let fv = tc.local_ctx.push_local(cur_inst_dom, cur_info);
                                let fv_expr = tc.pool.mk_fvar(fv);
                                bvar_env.push(fv_expr);
                                lam_binders.push(LamBinderRec {
                                    name: cur_name,
                                    raw_dom: cur_raw_dom,
                                });
                                let next_clean = tc.pool.strip_mdata(cur_body);
                                let next_hot = tc.pool.get_expr(next_clean).ok_or_else(|| {
                                    KernelError::new("INVALID_EXPR", "Lam body out of bounds")
                                })?;
                                if next_hot.tag == ExprTag::Lam {
                                    let ncb =
                                        tc.pool.get_binder(next_clean).unwrap_or(ColdBinder {
                                            name: NameId::ANONYMOUS,
                                            info: BinderInfo::Default,
                                        });
                                    cur_name = ncb.name;
                                    cur_info = ncb.info;
                                    cur_raw_dom = ExprId(next_hot.a);
                                    cur_body = ExprId(next_hot.b);
                                } else {
                                    break;
                                }
                            }
                            let (next_body, saved_streak) = finish_binder_telescope_body(
                                &mut tc.pool,
                                bvar_env,
                                saved_ctx_len,
                                saved_bvar_len,
                                &mut eager_ladder_streak,
                                cur_body,
                            )?;
                            stack.push(InferFrame::LamBody {
                                orig_e: e,
                                saved_ctx_len,
                                saved_bvar_len,
                                saved_streak,
                                binder_base,
                            });
                            state = InferState::Enter(next_body);
                        } else {
                            stack.push(InferFrame::LamDomain {
                                orig_e: e,
                                saved_ctx_len,
                                saved_bvar_len,
                                binder_base,
                                cur_name: cb.name,
                                cur_info: cb.info,
                                cur_raw_dom: dom,
                                cur_body: body,
                            });
                            state = InferState::Enter(dom);
                        }
                    }
                    ExprTag::ForallE => {
                        let cb = tc.pool.get_binder(clean).unwrap_or(ColdBinder {
                            name: NameId::ANONYMOUS,
                            info: BinderInfo::Default,
                        });
                        let dom = ExprId(chot.a);
                        let body = ExprId(chot.b);
                        let saved_ctx_len = tc.local_ctx.len();
                        let saved_bvar_len = bvar_env.len();
                        stack.push(InferFrame::ForallDomain {
                            orig_e: e,
                            saved_ctx_len,
                            saved_bvar_len,
                            level_base: u_levels.len(),
                            cur_info: cb.info,
                            cur_raw_dom: dom,
                            cur_body: body,
                        });
                        state = InferState::Enter(dom);
                    }
                    ExprTag::LetE => {
                        let ty = ExprId(chot.a);
                        let val = ExprId(chot.b);
                        let body = ExprId(chot.c);
                        let non_dep = (chot.flags & expr_flags::NON_DEP_LET) != 0;
                        let saved_ctx_len = tc.local_ctx.len();
                        let saved_bvar_len = bvar_env.len();
                        let binder_base = let_binders.len();
                        if INFER_ONLY {
                            let mut cur_raw_ty = ty;
                            let mut cur_raw_val = val;
                            let mut cur_raw_body = body;
                            let mut cur_non_dep = non_dep;
                            loop {
                                let cur_inst_ty = instantiate_with_fwd_fvars(
                                    &mut tc.pool,
                                    cur_raw_ty,
                                    bvar_env,
                                    open_inst_cache,
                                );
                                let cur_inst_val = instantiate_with_fwd_fvars(
                                    &mut tc.pool,
                                    cur_raw_val,
                                    bvar_env,
                                    open_inst_cache,
                                );
                                let fv = tc.local_ctx.push_let(
                                    cur_inst_ty,
                                    cur_inst_val,
                                    BinderInfo::Default,
                                );
                                let_binders.push(LetBinderRec {
                                    name: NameId::ANONYMOUS,
                                    inst_ty: cur_inst_ty,
                                    inst_val: cur_inst_val,
                                    non_dep: cur_non_dep,
                                    fv,
                                });
                                bvar_env.push(tc.pool.mk_fvar(fv));
                                let next_clean = tc.pool.strip_mdata(cur_raw_body);
                                let next_hot = tc.pool.get_expr(next_clean).ok_or_else(|| {
                                    KernelError::new("INVALID_EXPR", "LetE body out of bounds")
                                })?;
                                if next_hot.tag == ExprTag::LetE {
                                    cur_raw_ty = ExprId(next_hot.a);
                                    cur_raw_val = ExprId(next_hot.b);
                                    cur_raw_body = ExprId(next_hot.c);
                                    cur_non_dep = (next_hot.flags & expr_flags::NON_DEP_LET) != 0;
                                } else {
                                    break;
                                }
                            }
                            let (next_body, saved_streak) = finish_binder_telescope_body(
                                &mut tc.pool,
                                bvar_env,
                                saved_ctx_len,
                                saved_bvar_len,
                                &mut eager_ladder_streak,
                                cur_raw_body,
                            )?;
                            stack.push(InferFrame::LetBody {
                                orig_e: e,
                                saved_ctx_len,
                                saved_bvar_len,
                                saved_streak,
                                binder_base,
                            });
                            state = InferState::Enter(next_body);
                        } else {
                            stack.push(InferFrame::LetTy {
                                orig_e: e,
                                saved_ctx_len,
                                saved_bvar_len,
                                binder_base,
                                cur_name: NameId::ANONYMOUS,
                                cur_raw_ty: ty,
                                cur_raw_val: val,
                                cur_raw_body: body,
                                cur_non_dep: non_dep,
                            });
                            state = InferState::Enter(ty);
                        }
                    }
                }
            }

            InferState::Check {
                expr: e,
                expected_ty,
                err_code,
            } => {
                let hot = tc.pool.get_expr(e).ok_or_else(|| {
                    KernelError::new("INVALID_EXPR", format!("ExprId({}) out of bounds", e.0))
                })?;
                if hot.loose_bvar_range != u16::MAX
                    && (hot.loose_bvar_range as usize) > bvar_env.len()
                {
                    return Err(KernelError::new(
                        "LOOSE_BVAR",
                        format!("loose BVar in expression (range={})", hot.loose_bvar_range),
                    ));
                }
                if hot.loose_bvar_range == 0 {
                    if let Some(cached) = tc.lookup_infer_cache_with_flags(e, hot.flags) {
                        if cached == expected_ty
                            || defeq::expr_quick_struct_eq(&tc.pool, cached, expected_ty)
                            || defeq::is_def_eq(env, tc, cached, expected_ty)?
                        {
                            state = InferState::CheckDone;
                            continue;
                        }
                        return Err(KernelError::new(
                            err_code,
                            format!(
                                "expression type ({}) is not definitionally equal to expected type ({})",
                                fmt_expr_summary(env, &tc.pool, cached),
                                fmt_expr_summary(env, &tc.pool, expected_ty),
                            ),
                        ));
                    }
                    if let Some(prev_ty) = tc.lookup_checked_binder(e, hot.flags) {
                        if prev_ty == expected_ty
                            || defeq::expr_quick_struct_eq(&tc.pool, prev_ty, expected_ty)
                            || defeq::is_def_eq(env, tc, prev_ty, expected_ty)?
                        {
                            state = InferState::CheckDone;
                            continue;
                        }
                    }
                } else if let Some(&top_fv) = bvar_env.last() {
                    if let Some(&cached) = open_cache.get(&(e.0, top_fv.0)) {
                        if cached == expected_ty
                            || defeq::expr_quick_struct_eq(&tc.pool, cached, expected_ty)
                            || defeq::is_def_eq(env, tc, cached, expected_ty)?
                        {
                            state = InferState::CheckDone;
                            continue;
                        }
                        return Err(KernelError::new(
                            err_code,
                            format!(
                                "expression type ({}) is not definitionally equal to expected type ({})",
                                fmt_expr_summary(env, &tc.pool, cached),
                                fmt_expr_summary(env, &tc.pool, expected_ty),
                            ),
                        ));
                    }
                    if let Some(&prev_ty) = open_checked_binders.get(&(e.0, top_fv.0)) {
                        if prev_ty == expected_ty
                            || defeq::expr_quick_struct_eq(&tc.pool, prev_ty, expected_ty)
                            || defeq::is_def_eq(env, tc, prev_ty, expected_ty)?
                        {
                            state = InferState::CheckDone;
                            continue;
                        }
                    }
                }

                let clean = tc.pool.strip_mdata(e);
                let chot = if clean == e {
                    hot
                } else {
                    let ch = tc.pool.get_expr(clean).ok_or_else(|| {
                        KernelError::new("INVALID_EXPR", format!("ExprId({}) out of bounds", clean.0))
                    })?;
                    if ch.loose_bvar_range != u16::MAX
                        && (ch.loose_bvar_range as usize) > bvar_env.len()
                    {
                        return Err(KernelError::new("LOOSE_BVAR", "loose BVar in expression"));
                    }
                    ch
                };

                match chot.tag {
                    ExprTag::Lam => {
                        let saved_ctx_len = tc.local_ctx.len();
                        let saved_bvar_len = bvar_env.len();
                        state = step_check_lam_telescope(
                            env,
                            tc,
                            stack,
                            bvar_env,
                            open_inst_cache,
                            &mut eager_ladder_streak,
                            e,
                            expected_ty,
                            saved_ctx_len,
                            saved_bvar_len,
                            clean,
                            expected_ty,
                            err_code,
                        )?;
                    }
                    ExprTag::LetE => {
                        let ty = ExprId(chot.a);
                        let val = ExprId(chot.b);
                        let body = ExprId(chot.c);
                        let saved_ctx_len = tc.local_ctx.len();
                        let saved_bvar_len = bvar_env.len();
                        stack.push(InferFrame::CheckLetTy {
                            orig_e: e,
                            expected_ty,
                            saved_ctx_len,
                            saved_bvar_len,
                            cur_raw_ty: ty,
                            cur_raw_val: val,
                            cur_raw_body: body,
                            err_code,
                        });
                        state = InferState::Enter(ty);
                    }
                    ExprTag::BVar
                    | ExprTag::Sort
                    | ExprTag::Const
                    | ExprTag::App
                    | ExprTag::ForallE
                    | ExprTag::LitNat
                    | ExprTag::LitStr
                    | ExprTag::Proj
                    | ExprTag::MData
                    | ExprTag::FVar => {
                        stack.push(InferFrame::CheckSynthesize {
                            expected_ty,
                            err_code,
                        });
                        state = InferState::Enter(e);
                    }
                }
            }

            InferState::CheckDone => {
                let Some(frame) = stack.pop() else {
                    return Ok(None);
                };
                match frame {
                    InferFrame::CheckLamBody {
                        orig_e,
                        orig_expected_ty,
                        saved_ctx_len,
                        saved_bvar_len,
                        saved_streak,
                    } => {
                        tc.local_ctx.pop_to(saved_ctx_len);
                        bvar_env.truncate(saved_bvar_len);
                        eager_ladder_streak = saved_streak;
                        if let Some(h) = tc.pool.get_expr(orig_e) {
                            if h.loose_bvar_range == 0 {
                                tc.insert_checked_binder(orig_e, h.flags, orig_expected_ty);
                            } else if let Some(&top_fv) = bvar_env.last() {
                                open_checked_binders.insert((orig_e.0, top_fv.0), orig_expected_ty);
                            }
                        }
                        state = InferState::CheckDone;
                    }
                    InferFrame::CheckLetVal {
                        orig_e,
                        expected_ty,
                        saved_ctx_len,
                        saved_bvar_len,
                        cur_inst_ty,
                        cur_raw_val,
                        cur_raw_body,
                        err_code,
                    } => {
                        let cur_inst_val = instantiate_with_fwd_fvars(
                            &mut tc.pool,
                            cur_raw_val,
                            bvar_env,
                            open_inst_cache,
                        );
                        let fv = tc.local_ctx.push_let(
                            cur_inst_ty,
                            cur_inst_val,
                            BinderInfo::Default,
                        );
                        bvar_env.push(tc.pool.mk_fvar(fv));

                        let next_clean = tc.pool.strip_mdata(cur_raw_body);
                        let next_hot = tc.pool.get_expr(next_clean).ok_or_else(|| {
                            KernelError::new("INVALID_EXPR", "LetE body out of bounds")
                        })?;
                        if next_hot.tag == ExprTag::LetE {
                            let next_raw_ty = ExprId(next_hot.a);
                            let next_raw_val = ExprId(next_hot.b);
                            let next_raw_body = ExprId(next_hot.c);
                            stack.push(InferFrame::CheckLetTy {
                                orig_e,
                                expected_ty,
                                saved_ctx_len,
                                saved_bvar_len,
                                cur_raw_ty: next_raw_ty,
                                cur_raw_val: next_raw_val,
                                cur_raw_body: next_raw_body,
                                err_code,
                            });
                            state = InferState::Enter(next_raw_ty);
                        } else {
                            let (next_body, saved_streak) = finish_binder_telescope_body(
                                &mut tc.pool,
                                bvar_env,
                                saved_ctx_len,
                                saved_bvar_len,
                                &mut eager_ladder_streak,
                                cur_raw_body,
                            )?;
                            stack.push(InferFrame::CheckLetBody {
                                orig_e,
                                orig_expected_ty: expected_ty,
                                saved_ctx_len,
                                saved_bvar_len,
                                saved_streak,
                            });
                            state = InferState::Check {
                                expr: next_body,
                                expected_ty,
                                err_code,
                            };
                        }
                    }
                    InferFrame::CheckLetBody {
                        orig_e,
                        orig_expected_ty,
                        saved_ctx_len,
                        saved_bvar_len,
                        saved_streak,
                    } => {
                        tc.local_ctx.pop_to(saved_ctx_len);
                        bvar_env.truncate(saved_bvar_len);
                        eager_ladder_streak = saved_streak;
                        if let Some(h) = tc.pool.get_expr(orig_e) {
                            if h.loose_bvar_range == 0 {
                                tc.insert_checked_binder(orig_e, h.flags, orig_expected_ty);
                            } else if let Some(&top_fv) = bvar_env.last() {
                                open_checked_binders.insert((orig_e.0, top_fv.0), orig_expected_ty);
                            }
                        }
                        state = InferState::CheckDone;
                    }
                    InferFrame::AppArgChecked { cursor, body } => {
                        state = finish_app_arg_step::<INFER_ONLY>(
                            env,
                            tc,
                            stack,
                            apps,
                            bvar_env,
                            open_cache,
                            open_inst_cache,
                            seen_closed_prefix,
                            seen_open_prefix,
                            cursor,
                            body,
                        )?;
                    }
                    InferFrame::LetValChecked {
                        orig_e,
                        saved_ctx_len,
                        saved_bvar_len,
                        binder_base,
                        cur_name,
                        cur_inst_ty,
                        cur_raw_val,
                        cur_raw_body,
                        cur_non_dep,
                    } => {
                        let cur_inst_val = instantiate_with_fwd_fvars(
                            &mut tc.pool,
                            cur_raw_val,
                            bvar_env,
                            open_inst_cache,
                        );
                        let fv =
                            tc.local_ctx
                                .push_let(cur_inst_ty, cur_inst_val, BinderInfo::Default);
                        let_binders.push(LetBinderRec {
                            name: cur_name,
                            inst_ty: cur_inst_ty,
                            inst_val: cur_inst_val,
                            non_dep: cur_non_dep,
                            fv,
                        });
                        bvar_env.push(tc.pool.mk_fvar(fv));

                        let next_clean = tc.pool.strip_mdata(cur_raw_body);
                        let next_hot = tc.pool.get_expr(next_clean).ok_or_else(|| {
                            KernelError::new("INVALID_EXPR", "LetE body out of bounds")
                        })?;
                        if next_hot.tag == ExprTag::LetE {
                            let next_raw_ty = ExprId(next_hot.a);
                            let next_raw_val = ExprId(next_hot.b);
                            let next_raw_body = ExprId(next_hot.c);
                            let next_non_dep = (next_hot.flags & expr_flags::NON_DEP_LET) != 0;
                            stack.push(InferFrame::LetTy {
                                orig_e,
                                saved_ctx_len,
                                saved_bvar_len,
                                binder_base,
                                cur_name: NameId::ANONYMOUS,
                                cur_raw_ty: next_raw_ty,
                                cur_raw_val: next_raw_val,
                                cur_raw_body: next_raw_body,
                                cur_non_dep: next_non_dep,
                            });
                            state = InferState::Enter(next_raw_ty);
                        } else {
                            let (next_body, saved_streak) = finish_binder_telescope_body(
                                &mut tc.pool,
                                bvar_env,
                                saved_ctx_len,
                                saved_bvar_len,
                                &mut eager_ladder_streak,
                                cur_raw_body,
                            )?;
                            stack.push(InferFrame::LetBody {
                                orig_e,
                                saved_ctx_len,
                                saved_bvar_len,
                                saved_streak,
                                binder_base,
                            });
                            state = InferState::Enter(next_body);
                        }
                    }
                    other @ (InferFrame::AppHeadDone { .. }
                    | InferFrame::AppArgCheck { .. }
                    | InferFrame::CheckSynthesize { .. }
                    | InferFrame::CheckLamDomain { .. }
                    | InferFrame::CheckLetTy { .. }
                    | InferFrame::ProjFinish { .. }
                    | InferFrame::LamDomain { .. }
                    | InferFrame::LamBody { .. }
                    | InferFrame::ForallDomain { .. }
                    | InferFrame::ForallBody { .. }
                    | InferFrame::LetTy { .. }
                    | InferFrame::LetVal { .. }
                    | InferFrame::LetBody { .. }) => {
                        unreachable!("unexpected frame on CheckDone: {:?}", other);
                    }
                }
            }

            InferState::Return(ret_ty) => {
                let Some(frame) = stack.pop() else {
                    return Ok(Some(ret_ty));
                };
                match frame {
                    InferFrame::AppHeadDone { base } => {
                        let cursor = AppCursor { base, next: apps.len() };
                        state = step_app_spine::<INFER_ONLY>(
                            env,
                            tc,
                            stack,
                            apps,
                            bvar_env,
                            open_cache,
                            open_inst_cache,
                            cursor,
                            ret_ty,
                            None,
                        )?;
                    }

                    InferFrame::AppArgCheck {
                        cursor,
                        inst_dom,
                        body,
                    } => {
                        let AppArgEntry { orig_or_closed: orig_e, .. } = apps[cursor.next - 1];
                        if !defeq::is_def_eq(env, tc, ret_ty, inst_dom)? {
                            return Err(KernelError::new(
                                "APP_TYPE_MISMATCH",
                                format!(
                                    "argument type ({}) is not definitionally equal to domain type ({}) on app={}",
                                    fmt_expr_summary(env, &tc.pool, ret_ty),
                                    fmt_expr_summary(env, &tc.pool, inst_dom),
                                    fmt_expr_summary(env, &tc.pool, orig_e),
                                ),
                            ));
                        }
                        state = finish_app_arg_step::<INFER_ONLY>(
                            env,
                            tc,
                            stack,
                            apps,
                            bvar_env,
                            open_cache,
                            open_inst_cache,
                            seen_closed_prefix,
                            seen_open_prefix,
                            cursor,
                            body,
                        )?;
                    }

                    InferFrame::CheckSynthesize {
                        expected_ty,
                        err_code,
                    } => {
                        if ret_ty == expected_ty
                            || defeq::expr_quick_struct_eq(&tc.pool, ret_ty, expected_ty)
                            || defeq::is_def_eq(env, tc, ret_ty, expected_ty)?
                        {
                            state = InferState::CheckDone;
                        } else {
                            return Err(KernelError::new(
                                err_code,
                                format!(
                                    "expression type ({}) is not definitionally equal to expected type ({})",
                                    fmt_expr_summary(env, &tc.pool, ret_ty),
                                    fmt_expr_summary(env, &tc.pool, expected_ty),
                                ),
                            ));
                        }
                    }

                    InferFrame::CheckLamDomain {
                        orig_e,
                        orig_expected_ty,
                        saved_ctx_len,
                        saved_bvar_len,
                        cur_info,
                        cur_inst_dom,
                        cur_body,
                        exp_dom,
                        exp_body,
                        err_code,
                    } => {
                        let _ = ensure_sort(env, tc, ret_ty)?;
                        if !defeq::is_def_eq(env, tc, cur_inst_dom, exp_dom)? {
                            return Err(KernelError::new(
                                err_code,
                                format!(
                                    "lambda domain type ({}) is not definitionally equal to expected domain ({})",
                                    fmt_expr_summary(env, &tc.pool, cur_inst_dom),
                                    fmt_expr_summary(env, &tc.pool, exp_dom),
                                ),
                            ));
                        }
                        let fv = tc.local_ctx.push_local(cur_inst_dom, cur_info);
                        let fv_expr = tc.pool.mk_fvar(fv);
                        bvar_env.push(fv_expr);
                        let next_expected = tc.pool.instantiate_bvar0(exp_body, fv_expr);
                        state = step_check_lam_telescope(
                            env,
                            tc,
                            stack,
                            bvar_env,
                            open_inst_cache,
                            &mut eager_ladder_streak,
                            orig_e,
                            orig_expected_ty,
                            saved_ctx_len,
                            saved_bvar_len,
                            cur_body,
                            next_expected,
                            err_code,
                        )?;
                    }

                    InferFrame::CheckLetTy {
                        orig_e,
                        expected_ty,
                        saved_ctx_len,
                        saved_bvar_len,
                        cur_raw_ty,
                        cur_raw_val,
                        cur_raw_body,
                        err_code,
                    } => {
                        let _ = ensure_sort(env, tc, ret_ty)?;
                        let cur_inst_ty = instantiate_with_fwd_fvars(
                            &mut tc.pool,
                            cur_raw_ty,
                            bvar_env,
                            open_inst_cache,
                        );
                        stack.push(InferFrame::CheckLetVal {
                            orig_e,
                            expected_ty,
                            saved_ctx_len,
                            saved_bvar_len,
                            cur_inst_ty,
                            cur_raw_val,
                            cur_raw_body,
                            err_code,
                        });
                        state = InferState::Check {
                            expr: cur_raw_val,
                            expected_ty: cur_inst_ty,
                            err_code: "LET_TYPE_MISMATCH",
                        };
                    }

                    InferFrame::AppArgChecked { .. }
                    | InferFrame::CheckLamBody { .. }
                    | InferFrame::CheckLetVal { .. }
                    | InferFrame::CheckLetBody { .. }
                    | InferFrame::LetValChecked { .. } => {
                        unreachable!("unexpected check frame on Return");
                    }

                    InferFrame::ProjFinish {
                        orig_e,
                        struct_name,
                        field_idx,
                        struct_expr,
                    } => {
                        let struct_expr_ty = ret_ty;
                        let inst_struct_expr = instantiate_with_fwd_fvars(
                            &mut tc.pool,
                            struct_expr,
                            bvar_env,
                            open_inst_cache,
                        );
                        let ind_meta =
                            env.get_ind_meta(tc.decl_cutoff, struct_name).ok_or_else(|| {
                                KernelError::new(
                                    "PROJ_UNKNOWN_STRUCT",
                                    format!(
                                        "unknown inductive {} in Proj",
                                        env.arena.format_name(struct_name)
                                    ),
                                )
                            })?;
                        if ind_meta.ctors.len() != 1 {
                            return Err(KernelError::new(
                                "PROJ_NOT_STRUCTURE",
                                format!(
                                    "inductive {} has {} constructors",
                                    env.arena.format_name(struct_name),
                                    ind_meta.ctors.len()
                                ),
                            ));
                        }
                        let ctor_name = ind_meta.ctors[0];
                        let ctor = env.get_ctor(tc.decl_cutoff, ctor_name).ok_or_else(|| {
                            KernelError::new("PROJ_INVALID", "missing constructor metadata")
                        })?;
                        let mut oracle = EnvProjOracle {
                            env,
                            tc,
                            error: None,
                            infer_only: INFER_ONLY,
                        };
                        let check = inductive::validate_proj_safety(
                            env.arena,
                            &mut oracle,
                            struct_name,
                            field_idx,
                            inst_struct_expr,
                            struct_expr_ty,
                            ind_meta,
                            ctor,
                        );
                        let oracle_err = oracle.error.take();
                        if let Some(err) = oracle_err {
                            return Err(err);
                        }
                        let check = check.map_err(KernelError::from)?;
                        cache_inferred::<INFER_ONLY>(
                            tc,
                            open_cache,
                            bvar_env,
                            orig_e,
                            check.field_type,
                        );
                        state = InferState::Return(check.field_type);
                    }

                    InferFrame::LamDomain {
                        orig_e,
                        saved_ctx_len,
                        saved_bvar_len,
                        binder_base,
                        cur_name,
                        cur_info,
                        cur_raw_dom,
                        cur_body,
                    } => {
                        let _ = ensure_sort(env, tc, ret_ty)?;
                        let cur_inst_dom = instantiate_with_fwd_fvars(
                            &mut tc.pool,
                            cur_raw_dom,
                            bvar_env,
                            open_inst_cache,
                        );
                        let fv = tc.local_ctx.push_local(cur_inst_dom, cur_info);
                        let fv_expr = tc.pool.mk_fvar(fv);
                        bvar_env.push(fv_expr);
                        lam_binders.push(LamBinderRec {
                            name: cur_name,
                            raw_dom: cur_raw_dom,
                        });

                        // Continue peeling consecutive `Lam`s in this telescope without rebuilding `cur_body`.
                        let next_clean = tc.pool.strip_mdata(cur_body);
                        let next_hot = tc.pool.get_expr(next_clean).ok_or_else(|| {
                            KernelError::new("INVALID_EXPR", "Lam body out of bounds")
                        })?;
                        if next_hot.tag == ExprTag::Lam {
                            let cb = tc.pool.get_binder(next_clean).unwrap_or(ColdBinder {
                                name: NameId::ANONYMOUS,
                                info: BinderInfo::Default,
                            });
                            let raw_dom = ExprId(next_hot.a);
                            let body = ExprId(next_hot.b);
                            stack.push(InferFrame::LamDomain {
                                orig_e,
                                saved_ctx_len,
                                saved_bvar_len,
                                binder_base,
                                cur_name: cb.name,
                                cur_info: cb.info,
                                cur_raw_dom: raw_dom,
                                cur_body: body,
                            });
                            state = InferState::Enter(raw_dom);
                        } else {
                            let (next_body, saved_streak) = finish_binder_telescope_body(
                                &mut tc.pool,
                                bvar_env,
                                saved_ctx_len,
                                saved_bvar_len,
                                &mut eager_ladder_streak,
                                cur_body,
                            )?;
                            stack.push(InferFrame::LamBody {
                                orig_e,
                                saved_ctx_len,
                                saved_bvar_len,
                                saved_streak,
                                binder_base,
                            });
                            state = InferState::Enter(next_body);
                        }
                    }

                    InferFrame::LamBody {
                        orig_e,
                        saved_ctx_len,
                        saved_bvar_len,
                        saved_streak,
                        binder_base,
                    } => {
                        bvar_env.truncate(saved_bvar_len);
                        eager_ladder_streak = saved_streak;
                        // Each lambda pushed one local. Keep them alive until
                        // abstraction finishes so all prefixes share one index.
                        let binders = &lam_binders[binder_base..];
                        let ctx = &tc.local_ctx;
                        let locals = &ctx.decls()[saved_ctx_len..];
                        debug_assert_eq!(locals.len(), binders.len());
                        let mut acc = abstract_fvar_telescope(
                            &mut tc.pool, ret_ty, ctx, saved_ctx_len, binders.len(),
                        );
                        for (i, b) in binders.iter().enumerate().rev() {
                            let local = &locals[i];
                            let dom = if saved_bvar_len == 0
                                || tc.pool.get_expr(b.raw_dom).is_some_and(|h| {
                                    h.loose_bvar_range != u16::MAX
                                        && (h.loose_bvar_range as usize) <= i
                                }) {
                                b.raw_dom
                            } else {
                                abstract_fvar_telescope(
                                    &mut tc.pool, local.ty, ctx, saved_ctx_len, i,
                                )
                            };
                            acc = tc.pool.mk_forall(b.name, dom, acc, local.binder_info);
                        }
                        tc.local_ctx.pop_to(saved_ctx_len);
                        lam_binders.truncate(binder_base);
                        cache_inferred::<INFER_ONLY>(tc, open_cache, bvar_env, orig_e, acc);
                        state = InferState::Return(acc);
                    }

                    InferFrame::ForallDomain {
                        orig_e,
                        saved_ctx_len,
                        saved_bvar_len,
                        level_base,
                        cur_info,
                        cur_raw_dom,
                        cur_body,
                    } => {
                        let u = ensure_sort(env, tc, ret_ty)?;
                        u_levels.push(u);
                        let cur_inst_dom = instantiate_with_fwd_fvars(
                            &mut tc.pool,
                            cur_raw_dom,
                            bvar_env,
                            open_inst_cache,
                        );
                        let fv = tc.local_ctx.push_local(cur_inst_dom, cur_info);
                        let fv_expr = tc.pool.mk_fvar(fv);
                        bvar_env.push(fv_expr);

                        // Continue peeling consecutive `ForallE`s in this telescope without rebuilding `cur_body`.
                        let next_clean = tc.pool.strip_mdata(cur_body);
                        let next_hot = tc.pool.get_expr(next_clean).ok_or_else(|| {
                            KernelError::new("INVALID_EXPR", "ForallE body out of bounds")
                        })?;
                        if next_hot.tag == ExprTag::ForallE {
                            let cb = tc.pool.get_binder(next_clean).unwrap_or(ColdBinder {
                                name: NameId::ANONYMOUS,
                                info: BinderInfo::Default,
                            });
                            let raw_dom = ExprId(next_hot.a);
                            let body = ExprId(next_hot.b);
                            stack.push(InferFrame::ForallDomain {
                                orig_e,
                                saved_ctx_len,
                                saved_bvar_len,
                                level_base,
                                cur_info: cb.info,
                                cur_raw_dom: raw_dom,
                                cur_body: body,
                            });
                            state = InferState::Enter(raw_dom);
                        } else {
                            let (next_body, saved_streak) = finish_binder_telescope_body(
                                &mut tc.pool,
                                bvar_env,
                                saved_ctx_len,
                                saved_bvar_len,
                                &mut eager_ladder_streak,
                                cur_body,
                            )?;
                            stack.push(InferFrame::ForallBody {
                                orig_e,
                                saved_ctx_len,
                                saved_bvar_len,
                                saved_streak,
                                level_base,
                            });
                            state = InferState::Enter(next_body);
                        }
                    }

                    InferFrame::ForallBody {
                        orig_e,
                        saved_ctx_len,
                        saved_bvar_len,
                        saved_streak,
                        level_base,
                    } => {
                        tc.local_ctx.pop_to(saved_ctx_len);
                        bvar_env.truncate(saved_bvar_len);
                        eager_ladder_streak = saved_streak;
                        let mut acc = ensure_sort(env, tc, ret_ty)?;
                        for &u in u_levels[level_base..].iter().rev() {
                            acc = tc.pool.levels.mk_imax(u, acc);
                        }
                        u_levels.truncate(level_base);
                        let res = tc.pool.mk_sort(acc);
                        cache_inferred::<INFER_ONLY>(tc, open_cache, bvar_env, orig_e, res);
                        state = InferState::Return(res);
                    }

                    InferFrame::LetTy {
                        orig_e,
                        saved_ctx_len,
                        saved_bvar_len,
                        binder_base,
                        cur_name,
                        cur_raw_ty,
                        cur_raw_val,
                        cur_raw_body,
                        cur_non_dep,
                    } => {
                        let _ = ensure_sort(env, tc, ret_ty)?;
                        let cur_inst_ty = instantiate_with_fwd_fvars(
                            &mut tc.pool,
                            cur_raw_ty,
                            bvar_env,
                            open_inst_cache,
                        );
                        let val_clean = tc.pool.strip_mdata(cur_raw_val);
                        if tc
                            .pool
                            .get_expr(val_clean)
                            .is_some_and(|h| matches!(h.tag, ExprTag::Lam | ExprTag::LetE))
                        {
                            stack.push(InferFrame::LetValChecked {
                                orig_e,
                                saved_ctx_len,
                                saved_bvar_len,
                                binder_base,
                                cur_name,
                                cur_inst_ty,
                                cur_raw_val,
                                cur_raw_body,
                                cur_non_dep,
                            });
                            state = InferState::Check {
                                expr: cur_raw_val,
                                expected_ty: cur_inst_ty,
                                err_code: "LET_TYPE_MISMATCH",
                            };
                        } else {
                            stack.push(InferFrame::LetVal {
                                orig_e,
                                saved_ctx_len,
                                saved_bvar_len,
                                binder_base,
                                cur_name,
                                cur_inst_ty,
                                cur_raw_val,
                                cur_raw_body,
                                cur_non_dep,
                            });
                            state = InferState::Enter(cur_raw_val);
                        }
                    }

                    InferFrame::LetVal {
                        orig_e,
                        saved_ctx_len,
                        saved_bvar_len,
                        binder_base,
                        cur_name,
                        cur_inst_ty,
                        cur_raw_val,
                        cur_raw_body,
                        cur_non_dep,
                    } => {
                        if !defeq::is_def_eq(env, tc, ret_ty, cur_inst_ty)? {
                            let_binders.truncate(binder_base);
                            return Err(KernelError::new(
                                "LET_TYPE_MISMATCH",
                                "let value type is not definitionally equal to declared type",
                            ));
                        }
                        let cur_inst_val = instantiate_with_fwd_fvars(
                            &mut tc.pool,
                            cur_raw_val,
                            bvar_env,
                            open_inst_cache,
                        );
                        let fv =
                            tc.local_ctx
                                .push_let(cur_inst_ty, cur_inst_val, BinderInfo::Default);
                        let_binders.push(LetBinderRec {
                            name: cur_name,
                            inst_ty: cur_inst_ty,
                            inst_val: cur_inst_val,
                            non_dep: cur_non_dep,
                            fv,
                        });
                        bvar_env.push(tc.pool.mk_fvar(fv));

                        let next_clean = tc.pool.strip_mdata(cur_raw_body);
                        let next_hot = tc.pool.get_expr(next_clean).ok_or_else(|| {
                            KernelError::new("INVALID_EXPR", "LetE body out of bounds")
                        })?;
                        if next_hot.tag == ExprTag::LetE {
                            let next_raw_ty = ExprId(next_hot.a);
                            let next_raw_val = ExprId(next_hot.b);
                            let next_raw_body = ExprId(next_hot.c);
                            let next_non_dep = (next_hot.flags & expr_flags::NON_DEP_LET) != 0;
                            stack.push(InferFrame::LetTy {
                                orig_e,
                                saved_ctx_len,
                                saved_bvar_len,
                                binder_base,
                                cur_name: NameId::ANONYMOUS,
                                cur_raw_ty: next_raw_ty,
                                cur_raw_val: next_raw_val,
                                cur_raw_body: next_raw_body,
                                cur_non_dep: next_non_dep,
                            });
                            state = InferState::Enter(next_raw_ty);
                        } else {
                            let (next_body, saved_streak) = finish_binder_telescope_body(
                                &mut tc.pool,
                                bvar_env,
                                saved_ctx_len,
                                saved_bvar_len,
                                &mut eager_ladder_streak,
                                cur_raw_body,
                            )?;
                            stack.push(InferFrame::LetBody {
                                orig_e,
                                saved_ctx_len,
                                saved_bvar_len,
                                saved_streak,
                                binder_base,
                            });
                            state = InferState::Enter(next_body);
                        }
                    }

                    InferFrame::LetBody {
                        orig_e,
                        saved_ctx_len,
                        saved_bvar_len,
                        saved_streak,
                        binder_base,
                    } => {
                        tc.local_ctx.pop_to(saved_ctx_len);
                        bvar_env.truncate(saved_bvar_len);
                        eager_ladder_streak = saved_streak;
                        let acc = close_let_telescope(
                            &mut tc.pool, ret_ty, &let_binders[binder_base..],
                        );
                        let_binders.truncate(binder_base);
                        cache_inferred::<INFER_ONLY>(tc, open_cache, bvar_env, orig_e, acc);
                        state = InferState::Return(acc);
                    }
                }
            }
        }
    }
}

/// Keep only lets used by the result type or by another retained let.
/// Number them from the inside out, then close each component in its own
/// prefix. Re-abstracting the entire growing result per binder can allocate
/// a quadratic number of intermediate expressions.
fn close_let_telescope(pool: &mut ExprPool<'_>, ty: ExprId, binders: &[LetBinderRec]) -> ExprId {
    let Some(hot) = pool.get_expr(ty) else { return ty };
    if hot.flags & expr_flags::HAS_FVAR == 0 {
        return ty;
    }
    if let [b] = binders {
        let body = pool.abstract_fvar(ty, b.fv);
        return if ty == body {
            ty
        } else {
            pool.mk_let(b.name, b.inst_ty, b.inst_val, body, b.non_dep)
        };
    }

    // None records a referenced local whose binder we have not reached.
    // Outer locals stay unnumbered. All roots are in the same FVar context.
    let mut ranks = FxHashMap::default();
    let mut visited = FxHashSet::default();
    let mut stack = Vec::new();
    let mut scan = |id, ranks: &mut FxHashMap<FVarId, Option<u32>>| {
        collect_present_fvars(pool, id, ranks, &mut visited, &mut stack);
    };
    scan(ty, &mut ranks);
    let mut count = 0u32;
    for b in binders.iter().rev() {
        if let Some(rank) = ranks.get_mut(&b.fv) {
            *rank = Some(count);
            count += 1;
            scan(b.inst_ty, &mut ranks);
            scan(b.inst_val, &mut ranks);
        }
    }
    if count == 0 {
        return ty;
    }

    let mut acc = pool.abstract_fvars_with(ty, hot, |fv| ranks.get(&fv).copied().flatten());
    for b in binders.iter().rev() {
        let Some(&Some(rank)) = ranks.get(&b.fv) else { continue };
        // The type and value are outside this binder and all inner ones.
        let close = |pool: &mut ExprPool<'_>, id| {
            let Some(hot) = pool.get_expr(id) else { return id };
            pool.abstract_fvars_with(id, hot, |fv| {
                ranks.get(&fv).copied().flatten()?.checked_sub(rank + 1)
            })
        };
        let ty = close(pool, b.inst_ty);
        let val = close(pool, b.inst_val);
        acc = pool.mk_let(b.name, ty, val, acc, b.non_dep);
    }
    acc
}

fn collect_present_fvars(
    pool: &ExprPool<'_>,
    root: ExprId,
    ranks: &mut FxHashMap<FVarId, Option<u32>>,
    visited: &mut FxHashSet<ExprId>,
    stack: &mut Vec<ExprId>,
) {
    stack.push(root);
    while let Some(id) = stack.pop() {
        let Some(hot) = pool.get_expr(id) else {
            continue;
        };
        if hot.flags & expr_flags::HAS_FVAR == 0 || !visited.insert(id) {
            continue;
        }
        match hot.tag {
            ExprTag::FVar => {
                ranks.entry(FVarId(hot.a)).or_default();
            }
            ExprTag::App | ExprTag::Lam | ExprTag::ForallE => {
                stack.push(ExprId(hot.b));
                stack.push(ExprId(hot.a));
            }
            ExprTag::LetE => {
                stack.push(ExprId(hot.c));
                stack.push(ExprId(hot.b));
                stack.push(ExprId(hot.a));
            }
            ExprTag::Proj | ExprTag::MData => {
                let child = if hot.tag == ExprTag::Proj {
                    ExprId(hot.c)
                } else {
                    ExprId(hot.a)
                };
                stack.push(child);
            }
            ExprTag::BVar | ExprTag::Sort | ExprTag::Const | ExprTag::LitNat
            | ExprTag::LitStr => {}
        }
    }
}

fn fmt_expr_summary(env: &KernelEnv<'_>, pool: &ExprPool<'_>, root: ExprId) -> String {
    let mut cur = pool.strip_mdata(root);
    let mut nargs = 0usize;
    for _ in 0..64 {
        let Some(hot) = pool.get_expr(cur) else {
            return format!("Invalid({})", cur.0);
        };
        if hot.tag == ExprTag::App {
            nargs += 1;
            cur = pool.strip_mdata(ExprId(hot.a));
        } else {
            return match hot.tag {
                ExprTag::Const => format!(
                    "Const({})(args={})",
                    env.arena.format_name(NameId(hot.a)),
                    nargs
                ),
                ExprTag::FVar => format!("FVar({})(args={})", hot.a, nargs),
                ExprTag::BVar => format!("BVar({})(args={})", hot.a, nargs),
                ExprTag::Proj => format!(
                    "Proj({}.{})(args={})",
                    env.arena.format_name(NameId(hot.a)),
                    hot.b,
                    nargs
                ),
                other @ ExprTag::Sort | other @ ExprTag::App | other @ ExprTag::Lam | other @ ExprTag::ForallE | other @ ExprTag::LetE | other @ ExprTag::LitNat | other @ ExprTag::LitStr | other @ ExprTag::MData => format!("{other:?}(args={nargs})"),
            };
        }
    }
    format!("DeepApp(args>={nargs})")
}

/// Abstract a telescope of `FVarId`s `[fv_0, ..., fv_{k-1}]` (`fv_0` = outermost, `fv_{k-1}` = innermost)
/// into `BVar(depth + k - 1 - i)` in a single iterative DAG-memoized traversal.
pub(super) fn abstract_fvar_telescope(
    pool: &mut ExprPool<'_>,
    expr: ExprId,
    ctx: &LocalCtx,
    base: usize,
    count: usize,
) -> ExprId {
    if count == 0 {
        return expr;
    }
    if count == 1 {
        return pool.abstract_fvar(expr, ctx.decls()[base].id);
    }
    let root_hot = match pool.get_expr(expr) {
        Some(h) => h,
        None => return expr,
    };
    // Keep the extra lookups bounded for long dependent telescopes.
    if count <= 8 {
        let mut ids = [FVarId(0); 8];
        for (dst, local) in ids.iter_mut().zip(&ctx.decls()[base..base + count]) {
            *dst = local.id;
        }
        return pool.abstract_short_prefix(expr, root_hot, &ids[..count]);
    }
    // Exclude both outer locals and binders beyond this prefix.
    pool.abstract_fvars_with(expr, root_hot, |id| {
        let index = ctx.index_of(id)?.checked_sub(base)?;
        (count - 1).checked_sub(index).map(|i| i as u32)
    })
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::intern::GlobalArena;
    use crate::types::LevelNode;

    #[test]
    fn pending_instantiation_only_closes_referenced_arguments() {
        let arena = GlobalArena::new();
        let mut pool = ExprPool::new(&arena);
        let b0 = pool.mk_bvar(0);
        let b1 = pool.mk_bvar(1);
        let b3 = pool.mk_bvar(3);
        let b4 = pool.mk_bvar(4);
        let x = pool.mk_fvar(FVarId(0));
        let y = pool.mk_fvar(FVarId(1));
        let raw = pool.mk_app(b1, b0);
        let closed = pool.mk_app(x, y);
        let mut pending = [b1, b0, raw].map(|arg| AppArgEntry { arg, orig_or_closed: ExprId::INVALID });
        let mut cache = FxHashMap::default();
        let inner = pool.mk_app(b3, b0);
        let term = pool.mk_lam(NameId::ANONYMOUS, b4, inner, BinderInfo::Default);
        let expected = pool.instantiate_bvars(term, &[x, y, closed]);
        let got = instantiate_pending(&mut pool, term, &mut pending, &[x, y], &mut cache);
        assert_eq!(got, expected);
        assert_eq!(pending[2].orig_or_closed, closed);
        assert_eq!(pending[1].orig_or_closed, ExprId::INVALID);
        let got = instantiate_pending(&mut pool, b1, &mut pending, &[x, y], &mut cache);
        assert_eq!(got, y);
        assert_eq!(pending[0].orig_or_closed, ExprId::INVALID);
    }

    #[test]
    fn pending_instantiation_shifts_open_arguments_under_binders() {
        let arena = GlobalArena::new();
        let mut pool = ExprPool::new(&arena);
        let b0 = pool.mk_bvar(0);
        let b1 = pool.mk_bvar(1);
        let b2 = pool.mk_bvar(2);
        let body = pool.mk_app(b1, b2);
        let term = pool.mk_lam(NameId::ANONYMOUS, b0, body, BinderInfo::Default);
        let mut pending = [b0, b1].map(|arg| AppArgEntry { arg, orig_or_closed: ExprId::INVALID });
        let expected = pool.try_instantiate_bvars(term, &[b0, b1]).unwrap();
        let got = instantiate_pending(&mut pool, term, &mut pending, &[], &mut FxHashMap::default());
        assert_eq!(got, expected);
        assert_eq!(pool.instantiate_fvars(term, &[]), term);
    }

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
        }
        let tc = TcState::new(arena);
        (env, tc)
    }

    #[test]
    fn infer_rejects_loose_bvar_and_undeclared_level_param_and_const_arity() {
        let mut arena = GlobalArena::new();
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort0 = arena.intern_sort(LevelId::ZERO);
        let sort_u = arena.intern_sort(lu);
        let n_mono = arena.intern_name_str(NameId::ANONYMOUS, "mono");

        let d_mono = Decl::Axiom {
            name: n_mono,
            level_params: Box::new([]),
            ty: sort0,
            is_unsafe: false,
        };
        let arena = finalize_arena(arena, vec![d_mono]);
        let (env, mut tc) = setup_env(&arena);

        // 1. Loose BVar rejected
        let b0 = tc.pool.mk_bvar(0);
        let err = infer_type(&env, &mut tc, b0).unwrap_err();
        assert_eq!(err.code, "LOOSE_BVAR");

        // 2. Undeclared universe param rejected (`allowed_level_params = []`)
        let err = infer_type(&env, &mut tc, sort_u).unwrap_err();
        assert_eq!(err.code, "UNDECLARED_LEVEL_PARAM");

        // 3. Const level arity mismatch on mono.{0} (`const-level-arity`)
        let bad_mono = tc.pool.mk_const(n_mono, &[LevelId::ZERO]);
        let err = infer_type(&env, &mut tc, bad_mono).unwrap_err();
        assert_eq!(err.code, "CONST_LEVEL_ARITY");
    }

    #[test]
    fn infer_is_prop_rejects_stuck_sort_defense_2() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_ty = arena.intern_name_str(NameId::ANONYMOUS, "StuckType");
        let n_val = arena.intern_name_str(NameId::ANONYMOUS, "stuckVal");
        let ty_c = arena.intern_const(n_ty, &[]);
        // `stuckVal : StuckType` where `StuckType : Type` (wait: `StuckType` is Axiom : Type,
        // so `is_prop(stuckVal)` asks whether `stuckVal` is a Prop, i.e., `infer(stuckVal) = StuckType`,
        // `whnf(infer(StuckType)) = Type`, NOT `StuckType`! Wait: to make `infer(ty)` stuck, `ty : F` where `F : Type` is stuck!)
        let n_f = arena.intern_name_str(NameId::ANONYMOUS, "StuckSortFn");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let f_ty = arena.intern_forall(nx, ty_c, sort1, BinderInfo::Default);
        let f_c = arena.intern_const(n_f, &[]);
        let val_c = arena.intern_const(n_val, &[]);
        let stuck_sort = arena.intern_app(f_c, val_c); // `StuckSortFn stuckVal : Sort 1`, NOT a Sort!
        let n_owner = arena.intern_name_str(NameId::ANONYMOUS, "Owner");

        let decls = vec![
            Decl::Axiom { name: n_ty, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_val, level_params: Box::new([]), ty: ty_c, is_unsafe: false },
            Decl::Axiom { name: n_f, level_params: Box::new([]), ty: f_ty, is_unsafe: false },
            Decl::Axiom { name: n_owner, level_params: Box::new([]), ty: stuck_sort, is_unsafe: false },
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        let owner_c = tc.pool.mk_const(n_owner, &[]);
        // `is_prop(Owner)` calls `ensure_sort(infer(Owner))` -> `whnf(StuckSortFn stuckVal)` is stuck, NOT Sort!
        // MUST return Err("TYPE_EXPECTED"), NEVER Ok(false)!
        let err = is_prop(&env, &mut tc, owner_c).unwrap_err();
        assert_eq!(err.code, "TYPE_EXPECTED");
    }

    #[test]
    fn infer_open_term_cache_isolation_and_pi_eval_separation_defense_3() {
        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_a = arena.intern_name_str(NameId::ANONYMOUS, "A");
        let n_b = arena.intern_name_str(NameId::ANONYMOUS, "B");
        let n_t = arena.intern_name_str(NameId::ANONYMOUS, "T");
        let a_c = arena.intern_const(n_a, &[]);
        let b_c = arena.intern_const(n_b, &[]);
        let t_c = arena.intern_const(n_t, &[]);
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let ny = arena.intern_name_str(NameId::ANONYMOUS, "y");

        // `f : ∀ (X : Prop), X -> X` (polymorphic id-like fn so `f A x : A` when `x : A`, `f B y : B` when `y : B`)
        let n_f = arena.intern_name_str(NameId::ANONYMOUS, "f");
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);
        let f_inner_ty = arena.intern_forall(ny, b0, b1, BinderInfo::Default);
        let f_ty = arena.intern_forall(nx, prop, f_inner_ty, BinderInfo::Default);
        let decls = vec![
            Decl::Axiom { name: n_a, level_params: Box::new([]), ty: prop, is_unsafe: false },
            Decl::Axiom { name: n_b, level_params: Box::new([]), ty: prop, is_unsafe: false },
            Decl::Axiom { name: n_t, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_f, level_params: Box::new([]), ty: f_ty, is_unsafe: false },
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        let f_c = tc.pool.mk_const(n_f, &[]);
        // `(fun x : A => f A x)` has type `A -> A`
        let f_a = tc.pool.mk_app(f_c, a_c);
        let f_a_b0 = tc.pool.mk_app(f_a, b0);
        let lam_a = tc.pool.mk_lam(nx, a_c, f_a_b0, BinderInfo::Default);
        let ty_a = infer_type(&env, &mut tc, lam_a).unwrap();
        assert_eq!(ty_a, tc.pool.mk_forall(nx, a_c, a_c, BinderInfo::Default));

        // `(fun y : B => f B y)` has type `B -> B` (no open-term cache collision!)
        let f_b = tc.pool.mk_app(f_c, b_c);
        let f_b_b0 = tc.pool.mk_app(f_b, b0);
        let lam_b = tc.pool.mk_lam(ny, b_c, f_b_b0, BinderInfo::Default);
        let ty_b = infer_type(&env, &mut tc, lam_b).unwrap();
        assert_eq!(ty_b, tc.pool.mk_forall(ny, b_c, b_c, BinderInfo::Default));
        assert_ne!(ty_a, ty_b);

        // `pi-closure-context`: `fun (_ : T) => B` has type `T -> Prop`, NOT `T -> B`!
        let lam_pi_sep = tc.pool.mk_lam(nx, t_c, b_c, BinderInfo::Default);
        let ty_pi_sep = infer_type(&env, &mut tc, lam_pi_sep).unwrap();
        let expected_pi = tc.pool.mk_forall(nx, t_c, prop, BinderInfo::Default);
        assert_eq!(ty_pi_sep, expected_pi);
        assert_ne!(
            ty_pi_sep,
            tc.pool.mk_forall(nx, t_c, b_c, BinderInfo::Default)
        );
    }

    #[test]
    fn infer_literal_prerequisites_and_deep_lam_telescope() {
        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_str = arena.intern_name_str(NameId::ANONYMOUS, "String");
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);

        // Empty env: LitNat and LitStr must fail!
        let env_empty = KernelEnv::new(&arena);
        let mut tc = TcState::new(&arena);
        let nat42 = tc.pool.mk_nat_u64(42);
        let str_hi = tc.pool.mk_str("hi");
        assert!(infer_type(&env_empty, &mut tc, nat42).is_err());
        assert!(infer_type(&env_empty, &mut tc, str_hi).is_err());

        // Registered canonical Nat & String inductives: LitNat : Nat, LitStr : String
        let n_zero = arena.intern_name_str(n_nat, "zero");
        let n_succ = arena.intern_name_str(n_nat, "succ");
        let n_str_mk = arena.intern_name_str(n_str, "mk");
        let n_list = arena.intern_name_str(NameId::ANONYMOUS, "List");
        let n_char = arena.intern_name_str(NameId::ANONYMOUS, "Char");
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let lu_succ = arena.intern_level(LevelNode::Succ(lu));
        let sort_u_succ = arena.intern_sort(lu_succ);
        let nat_c = arena.intern_const(n_nat, &[]);
        let str_c = arena.intern_const(n_str, &[]);
        let char_c = arena.intern_const(n_char, &[]);
        let list0_c = arena.intern_const(n_list, &[LevelId::ZERO]);
        let list_char = arena.intern_app(list0_c, char_c);
        let succ_ty = arena.intern_forall(NameId::ANONYMOUS, nat_c, nat_c, BinderInfo::Default);
        let list_ty = arena.intern_forall(NameId::ANONYMOUS, sort_u_succ, sort_u_succ, BinderInfo::Default);
        let str_mk_ty = arena.intern_forall(NameId::ANONYMOUS, list_char, str_c, BinderInfo::Default);
        let n_char_mk = arena.intern_name_str(n_char, "mk");
        let n_list_nil = arena.intern_name_str(n_list, "nil");
        let n_list_cons = arena.intern_name_str(n_list, "cons");
        let arena = finalize_arena(
            arena,
            vec![
                Decl::Inductive(crate::types::InductiveInfo {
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
                Decl::Constructor(crate::types::ConstructorInfo {
                    name: n_zero,
                    level_params: Box::new([]),
                    ty: nat_c,
                    indep_ind: n_nat,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                }),
                Decl::Constructor(crate::types::ConstructorInfo {
                    name: n_succ,
                    level_params: Box::new([]),
                    ty: succ_ty,
                    indep_ind: n_nat,
                    cidx: 1,
                    num_params: 0,
                    num_fields: 1,
                    is_unsafe: false,
                }),
                Decl::Inductive(crate::types::InductiveInfo {
                    name: n_char,
                    level_params: Box::new([]),
                    ty: sort1,
                    num_params: 0,
                    num_indices: 0,
                    all: Box::new([n_char]),
                    ctors: Box::new([n_char_mk]),
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                Decl::Constructor(crate::types::ConstructorInfo {
                    name: n_char_mk,
                    level_params: Box::new([]),
                    ty: char_c,
                    indep_ind: n_char,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                }),
                Decl::Inductive(crate::types::InductiveInfo {
                    name: n_list,
                    level_params: Box::new([nu]),
                    ty: list_ty,
                    num_params: 1,
                    num_indices: 0,
                    all: Box::new([n_list]),
                    ctors: Box::new([n_list_nil, n_list_cons]),
                    num_nested: 0,
                    is_rec: true,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                Decl::Constructor(crate::types::ConstructorInfo {
                    name: n_list_nil,
                    level_params: Box::new([nu]),
                    ty: prop,
                    indep_ind: n_list,
                    cidx: 0,
                    num_params: 1,
                    num_fields: 0,
                    is_unsafe: false,
                }),
                Decl::Constructor(crate::types::ConstructorInfo {
                    name: n_list_cons,
                    level_params: Box::new([nu]),
                    ty: prop,
                    indep_ind: n_list,
                    cidx: 1,
                    num_params: 1,
                    num_fields: 2,
                    is_unsafe: false,
                }),
                Decl::Inductive(crate::types::InductiveInfo {
                    name: n_str,
                    level_params: Box::new([]),
                    ty: sort1,
                    num_params: 0,
                    num_indices: 0,
                    all: Box::new([n_str]),
                    ctors: Box::new([n_str_mk]),
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                Decl::Constructor(crate::types::ConstructorInfo {
                    name: n_str_mk,
                    level_params: Box::new([]),
                    ty: str_mk_ty,
                    indep_ind: n_str,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 1,
                    is_unsafe: false,
                }),
            ],
        );
        let (env, mut tc) = setup_env(&arena);
        let nat42 = tc.pool.mk_nat_u64(42);
        let str_hi = tc.pool.mk_str("hi");
        assert_eq!(infer_type(&env, &mut tc, nat42).unwrap(), tc.pool.mk_const(n_nat, &[]));
        assert_eq!(infer_type(&env, &mut tc, str_hi).unwrap(), tc.pool.mk_const(n_str, &[]));

        // Deep 10,000 Lam telescope (no stack overflow!)
        let b0 = tc.pool.mk_bvar(0);
        let mut deep_lam = b0;
        for _ in 0..10_000 {
            deep_lam = tc.pool.mk_lam(NameId::ANONYMOUS, prop, deep_lam, BinderInfo::Default);
        }
        let deep_ty = infer_type(&env, &mut tc, deep_lam).unwrap();
        let mut expected = prop;
        for _ in 0..10_000 {
            expected = tc.pool.mk_forall(NameId::ANONYMOUS, prop, expected, BinderInfo::Default);
        }
        assert_eq!(deep_ty, expected);
    }

    #[test]
    fn let_prefixes_match_successive_abstraction_with_gaps_and_shared_terms() {
        let arena = GlobalArena::new();
        let mut pool = ExprPool::new(&arena);
        let name = NameId::ANONYMOUS;
        for seed in 0..32u32 {
            pool.clear_scratch();
            let outside = pool.mk_fvar(FVarId(1));
            let mut terms = vec![outside, pool.mk_sort(LevelId::ZERO)];
            let mut lets = Vec::new();
            for i in 0..16 {
                let fv = FVarId(4 * i + 3);
                let prev = terms[(seed + 3 * i) as usize % terms.len()];
                let shared = pool.mk_app(prev, outside);
                let ty = pool.mk_forall(name, shared, prev, BinderInfo::Implicit);
                let val = pool.mk_let(name, prev, shared, ty, false);
                lets.push(LetBinderRec {
                    name, inst_ty: ty, inst_val: val, non_dep: i % 2 == 0, fv,
                });
                terms.push(pool.mk_fvar(fv));
            }
            for (i, &term) in terms.iter().enumerate() {
                let lam = pool.mk_lam(name, outside, term, BinderInfo::Default);
                let pair = pool.mk_app(lam, term);
                let ty = pool.mk_app(pair, pair);
                let slice = &lets[..i.saturating_sub(1)];
                let actual = close_let_telescope(&mut pool, ty, slice);
                let mut expected = ty;
                for b in slice.iter().rev() {
                    let body = pool.abstract_fvar(expected, b.fv);
                    if body != expected {
                        expected = pool.mk_let(b.name, b.inst_ty, b.inst_val, body, b.non_dep);
                    }
                }
                assert_eq!(actual, expected, "seed={seed}, term={i}");
            }
        }
    }

    #[test]
    fn dependent_let_telescope_does_not_materialize_intermediate_prefixes() {
        let arena = GlobalArena::new();
        let mut pool = ExprPool::new(&arena);
        let name = NameId::ANONYMOUS;
        let sort = pool.mk_sort(LevelId::ZERO);
        let mut ty = sort;
        let mut lets = Vec::new();
        let mut prev = sort;
        const N: usize = 512;
        for i in 0..N {
            let fv = FVarId(i as u32);
            lets.push(LetBinderRec {
                name, inst_ty: sort, inst_val: prev, non_dep: false, fv,
            });
            prev = pool.mk_fvar(fv);
            ty = pool.mk_forall(name, prev, ty, BinderInfo::Default);
        }
        let before = pool.scratch_len();
        let actual = close_let_telescope(&mut pool, ty, &lets);
        assert!(pool.scratch_len() - before <= 3 * N);
        let zero = pool.mk_bvar(0);
        let mut expected = sort;
        for i in (0..N).rev() {
            let var = pool.mk_bvar((2 * i) as u32);
            expected = pool.mk_forall(name, var, expected, BinderInfo::Default);
        }
        for i in (0..N).rev() {
            let value = if i == 0 { sort } else { zero };
            expected = pool.mk_let(name, sort, value, expected, false);
        }
        assert_eq!(actual, expected);
    }

    #[test]
    fn telescope_gaps_and_prefixes_preserve_unrelated_locals() {
        let arena = GlobalArena::new();
        let mut tc = TcState::new(&arena);
        let ty = tc.pool.mk_sort(LevelId::ZERO);
        let mut ids = Vec::new();
        let base = 3;
        for i in 0..48 {
            let fv = if i % 5 == 2 {
                tc.local_ctx.alloc_fvar()
            } else {
                tc.local_ctx.push_local(ty, BinderInfo::Default)
            };
            ids.push((fv, tc.pool.mk_fvar(fv)));
        }
        let ctx = &tc.local_ctx;
        for n in 0..=ctx.len() - base {
            let prefix = &ctx.decls()[base..base + n];
            for &(fv, expr) in &ids {
                let pos = prefix.iter().rev().position(|b| b.id == fv);
                let expected = pos.map_or(expr, |i| tc.pool.mk_bvar(i as u32));
                assert_eq!(abstract_fvar_telescope(&mut tc.pool, expr, ctx, base, n), expected);
                let body = tc.pool.mk_lam(NameId::ANONYMOUS, ty, expr, BinderInfo::Default);
                let shifted = pos.map_or(expr, |i| tc.pool.mk_bvar(i as u32 + 1));
                let expected =
                    tc.pool.mk_lam(NameId::ANONYMOUS, ty, shifted, BinderInfo::Default);
                assert_eq!(abstract_fvar_telescope(&mut tc.pool, body, ctx, base, n), expected);
            }
        }
    }

    #[test]
    fn infer_batch_app_spine_dependent_nondep_mdata_whnf_and_reject() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_fam = arena.intern_name_str(NameId::ANONYMOUS, "Fam");
        let n_zero = arena.intern_name_str(NameId::ANONYMOUS, "z");
        let n_witness = arena.intern_name_str(NameId::ANONYMOUS, "w");
        let n_id = arena.intern_name_str(NameId::ANONYMOUS, "IdTy");
        let n_dep_fn = arena.intern_name_str(NameId::ANONYMOUS, "depFn");
        let n_nondep_fn = arena.intern_name_str(NameId::ANONYMOUS, "nonDepFn");
        let n_whnf_fn = arena.intern_name_str(NameId::ANONYMOUS, "whnfFn");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);

        let nat_c = arena.intern_const(n_nat, &[]);
        let fam_c = arena.intern_const(n_fam, &[]);
        let zero_c = arena.intern_const(n_zero, &[]);
        let w_c = arena.intern_const(n_witness, &[]);
        let id_c = arena.intern_const(n_id, &[]);

        // `Fam : Nat -> Type`, `w : Fam z`
        let fam_ty = arena.intern_forall(nx, nat_c, sort1, BinderInfo::Default);
        let fam_zero = arena.intern_app(fam_c, zero_c);

        // `IdTy := fun (T : Type) => T` (reduces only under `whnf`)
        let id_ty = arena.intern_forall(nx, sort1, sort1, BinderInfo::Default);
        let id_val = arena.intern_lam(nx, sort1, b0, BinderInfo::Default);

        // Dependent 4-arg telescope with `MData`-wrapped `Pi` and multi-arg BVar references:
        // `depFn : ∀ (a : Nat) (b : Fam a), MData (∀ (c : Fam a) (d : Nat), Fam a)`
        let fam_b0 = arena.intern_app(fam_c, b0);
        let fam_b1 = arena.intern_app(fam_c, b1);
        let b3 = arena.intern_bvar(3);
        let fam_b3 = arena.intern_app(fam_c, b3);
        let tail_pi = arena.intern_forall(nx, nat_c, fam_b3, BinderInfo::Default);
        let dep_inner2 = arena.intern_forall(nx, fam_b1, tail_pi, BinderInfo::Default);
        let md_inner2 = arena.intern_mdata(dep_inner2);
        let dep_inner1 = arena.intern_forall(nx, fam_b0, md_inner2, BinderInfo::Default);
        let dep_ty = arena.intern_forall(nx, nat_c, dep_inner1, BinderInfo::Default);

        // `whnfFn : ∀ (a : Nat), IdTy (∀ (b : Fam a), Fam a)` — forces mid-spine batch flush + `whnf`!
        let inner_pi_at_b0 = arena.intern_forall(nx, fam_b0, fam_b1, BinderInfo::Default);
        let id_app_pi = arena.intern_app(id_c, inner_pi_at_b0);
        let whnf_ty = arena.intern_forall(nx, nat_c, id_app_pi, BinderInfo::Default);

        // 500-arg non-dependent `Pi` spine `Nat -> ... -> Nat`
        let mut nondep_ty = nat_c;
        for _ in 0..500 {
            nondep_ty = arena.intern_forall(nx, nat_c, nondep_ty, BinderInfo::Default);
        }

        let decls = vec![
            Decl::Axiom { name: n_nat, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_fam, level_params: Box::new([]), ty: fam_ty, is_unsafe: false },
            Decl::Axiom { name: n_zero, level_params: Box::new([]), ty: nat_c, is_unsafe: false },
            Decl::Axiom { name: n_witness, level_params: Box::new([]), ty: fam_zero, is_unsafe: false },
            Decl::Definition {
                name: n_id,
                level_params: Box::new([]),
                ty: id_ty,
                val: id_val,
                hints: crate::types::ReducibilityHints::Abbrev,
                safety: crate::types::DefinitionSafety::Safe,
                all: Box::new([n_id]),
            },
            Decl::Axiom { name: n_dep_fn, level_params: Box::new([]), ty: dep_ty, is_unsafe: false },
            Decl::Axiom { name: n_whnf_fn, level_params: Box::new([]), ty: whnf_ty, is_unsafe: false },
            Decl::Axiom { name: n_nondep_fn, level_params: Box::new([]), ty: nondep_ty, is_unsafe: false },
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        // 1. Batch dependent spine + `MData` without `whnf` (`depFn z w w z : Fam z`)
        let dep_c = tc.pool.mk_const(n_dep_fn, &[]);
        let e_dep = [zero_c, w_c, w_c, zero_c]
            .into_iter()
            .fold(dep_c, |acc, arg| tc.pool.mk_app(acc, arg));
        assert_eq!(infer_type(&env, &mut tc, e_dep).unwrap(), fam_zero);

        // 2. Mid-spine `whnf` flush (`whnfFn z w : Fam z`)
        let whnf_c = tc.pool.mk_const(n_whnf_fn, &[]);
        let e_whnf_0 = tc.pool.mk_app(whnf_c, zero_c);
        let e_whnf = tc.pool.mk_app(e_whnf_0, w_c);
        assert_eq!(infer_type(&env, &mut tc, e_whnf).unwrap(), fam_zero);

        // 3. 500-arg non-dependent spine (`nonDepFn z ... z : Nat`)
        let nondep_c = tc.pool.mk_const(n_nondep_fn, &[]);
        let mut e_nondep = nondep_c;
        for _ in 0..500 {
            e_nondep = tc.pool.mk_app(e_nondep, zero_c);
        }
        assert_eq!(infer_type(&env, &mut tc, e_nondep).unwrap(), nat_c);

        // 4. Mid-spine type mismatch (`depFn z z w z` -> `APP_TYPE_MISMATCH`)
        let bad_mid = [zero_c, zero_c, w_c, zero_c]
            .into_iter()
            .fold(dep_c, |acc, arg| tc.pool.mk_app(acc, arg));
        assert_eq!(
            infer_type(&env, &mut tc, bad_mid).unwrap_err().code,
            "APP_TYPE_MISMATCH"
        );

        // 5. Over-applied spine (`depFn z w w z z` -> `FUNCTION_EXPECTED`)
        let bad_over = tc.pool.mk_app(e_dep, zero_c);
        assert_eq!(
            infer_type(&env, &mut tc, bad_over).unwrap_err().code,
            "FUNCTION_EXPECTED"
        );

        // Keep a dependent argument pending across a nested application.
        // The wrong middle argument must unwind both active segments. Reuse
        // the same scratch for a valid application immediately afterwards.
        let (_, mut tc) = setup_env(&arena);
        let dep = tc.pool.mk_const(n_dep_fn, &[]);
        let f = tc.pool.mk_const(n_whnf_fn, &[]);
        let fz = tc.pool.mk_app(f, zero_c);
        let wrong = tc.pool.mk_app(fz, zero_c);
        let good = tc.pool.mk_app(fz, w_c);
        let mut nested = w_c;
        let mut bad = wrong;
        for _ in 0..128 {
            nested = [zero_c, nested, good, zero_c].into_iter()
                .fold(dep, |acc, arg| tc.pool.mk_app(acc, arg));
            bad = [zero_c, bad, good, zero_c].into_iter()
                .fold(dep, |acc, arg| tc.pool.mk_app(acc, arg));
        }
        assert_eq!(infer_type(&env, &mut tc, bad).unwrap_err().code, "APP_TYPE_MISMATCH");
        assert_eq!(infer_type_only(&env, &mut tc, nested).unwrap(), fam_zero);
        assert_eq!(infer_type(&env, &mut tc, nested).unwrap(), fam_zero);
        assert_eq!(infer_type(&env, &mut tc, bad).unwrap_err().code, "APP_TYPE_MISMATCH");
    }

    #[test]
    fn infer_app_lam_dag_beta_ladder_and_let_ladder_linear_time() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_zero = arena.intern_name_str(NameId::ANONYMOUS, "z");
        let n_add = arena.intern_name_str(NameId::ANONYMOUS, "add");
        let n_wrap2 = arena.intern_name_str(NameId::ANONYMOUS, "wrap2");
        let n_id = arena.intern_name_str(NameId::ANONYMOUS, "idNat");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");

        let nat_c = arena.intern_const(n_nat, &[]);
        let zero_c = arena.intern_const(n_zero, &[]);
        let add_c = arena.intern_const(n_add, &[]);
        let wrap2_c = arena.intern_const(n_wrap2, &[]);
        let id_c = arena.intern_const(n_id, &[]);

        let nat_to_nat = arena.intern_forall(nx, nat_c, nat_c, BinderInfo::Default);
        let add_ty = arena.intern_forall(nx, nat_c, nat_to_nat, BinderInfo::Default);
        let wrap2_inner = arena.intern_forall(nx, nat_to_nat, nat_c, BinderInfo::Default);
        let wrap2_ty = arena.intern_forall(nx, nat_to_nat, wrap2_inner, BinderInfo::Default);

        let decls = vec![
            Decl::Axiom { name: n_nat, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_zero, level_params: Box::new([]), ty: nat_c, is_unsafe: false },
            Decl::Axiom { name: n_add, level_params: Box::new([]), ty: add_ty, is_unsafe: false },
            Decl::Axiom { name: n_wrap2, level_params: Box::new([]), ty: wrap2_ty, is_unsafe: false },
            Decl::Axiom { name: n_id, level_params: Box::new([]), ty: nat_to_nat, is_unsafe: false },
        ];
        let arena = finalize_arena(arena, decls);
        let (env, mut tc) = setup_env(&arena);

        // 1. `app-lam` DAG: `L_k = fun x : Nat => wrap2 L_{k+1} L_{k+1}` (depth 1500)
        // with bottom leaf summing all 1500 bound variables (`BVar(0)..BVar(1499)`).
        const DEPTH: u32 = 1500;
        let mut leaf = tc.pool.mk_bvar(DEPTH - 1);
        for i in (0..(DEPTH - 1)).rev() {
            let bv = tc.pool.mk_bvar(i);
            let step = tc.pool.mk_app(add_c, leaf);
            leaf = tc.pool.mk_app(step, bv);
        }
        let mut cur = tc.pool.mk_lam(nx, nat_c, leaf, BinderInfo::Default);
        for _ in 1..DEPTH {
            let app1 = tc.pool.mk_app(wrap2_c, cur);
            let app2 = tc.pool.mk_app(app1, cur);
            cur = tc.pool.mk_lam(nx, nat_c, app2, BinderInfo::Default);
        }
        let root_step = tc.pool.mk_app(wrap2_c, cur);
        let root_app_lam = tc.pool.mk_app(root_step, cur);
        assert_eq!(infer_type(&env, &mut tc, root_app_lam).unwrap(), nat_c);

        // 2. `beta-ladder` (depth 1500): `(fun x : Nat => ... ) z`
        let mut beta = tc.pool.mk_bvar(DEPTH - 1);
        for _ in 0..DEPTH {
            let lam = tc.pool.mk_lam(nx, nat_c, beta, BinderInfo::Default);
            beta = tc.pool.mk_app(lam, zero_c);
        }
        assert_eq!(infer_type(&env, &mut tc, beta).unwrap(), nat_c);

        // 3. `let-ladder` (depth 1500): `let x : Nat := z in idNat (let ...)`
        let mut let_lad = tc.pool.mk_bvar(DEPTH - 1);
        for _ in 0..DEPTH {
            let wrapped = tc.pool.mk_app(id_c, let_lad);
            let_lad = tc.pool.mk_let(nx, nat_c, zero_c, wrapped, false);
        }
        assert_eq!(infer_type(&env, &mut tc, let_lad).unwrap(), nat_c);
    }

    #[test]
    fn infer_nested_dependent_lam_let_proj_under_bvar_env() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);

        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_zero = arena.intern_name_str(NameId::ANONYMOUS, "z");
        let n_p = arena.intern_name_str(NameId::ANONYMOUS, "P");
        let n_mkp = arena.intern_name_str(NameId::ANONYMOUS, "mkP");
        let n_dep = arena.intern_name_str(NameId::ANONYMOUS, "Dep");
        let n_pair = arena.intern_name_str(NameId::ANONYMOUS, "DepPair");
        let n_pair_mk = arena.intern_name_str(NameId::ANONYMOUS, "DepPair.mk");
        let na = arena.intern_name_str(NameId::ANONYMOUS, "A");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let ny = arena.intern_name_str(NameId::ANONYMOUS, "y");
        let ns = arena.intern_name_str(NameId::ANONYMOUS, "s");

        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);
        let b2 = arena.intern_bvar(2);
        let nat_c = arena.intern_const(n_nat, &[]);
        let zero_c = arena.intern_const(n_zero, &[]);
        let p_c = arena.intern_const(n_p, &[]);
        let dep_c = arena.intern_const(n_dep, &[]);
        let mkp_c = arena.intern_const(n_mkp, &[]);
        let pair_c = arena.intern_const(n_pair, &[]);

        // `P : ∀ (A : Type), A -> Type`, `Dep : Nat -> Type`, `mkP : ∀ (x : Nat), Dep x`
        let p_inner = arena.intern_forall(nx, b0, sort1, BinderInfo::Default);
        let p_ty = arena.intern_forall(na, sort1, p_inner, BinderInfo::Default);
        let dep_ty = arena.intern_forall(nx, nat_c, sort1, BinderInfo::Default);
        let dep_b0 = arena.intern_app(dep_c, b0);
        let mkp_ty = arena.intern_forall(nx, nat_c, dep_b0, BinderInfo::Default);

        // `structure DepPair : Type where (fst : Nat) (snd : Dep fst)`
        let ctor_inner = arena.intern_forall(ny, dep_b0, pair_c, BinderInfo::Default);
        let ctor_ty = arena.intern_forall(nx, nat_c, ctor_inner, BinderInfo::Default);
        let ctor_info = crate::types::ConstructorInfo {
            name: n_pair_mk,
            level_params: Box::new([]),
            ty: ctor_ty,
            indep_ind: n_pair,
            cidx: 0,
            num_params: 0,
            num_fields: 2,
            is_unsafe: false,
        };

        let decls = vec![
            Decl::Axiom { name: n_nat, level_params: Box::new([]), ty: sort1, is_unsafe: false },
            Decl::Axiom { name: n_zero, level_params: Box::new([]), ty: nat_c, is_unsafe: false },
            Decl::Axiom { name: n_p, level_params: Box::new([]), ty: p_ty, is_unsafe: false },
            Decl::Axiom { name: n_dep, level_params: Box::new([]), ty: dep_ty, is_unsafe: false },
            Decl::Axiom { name: n_mkp, level_params: Box::new([]), ty: mkp_ty, is_unsafe: false },
            Decl::Inductive(crate::types::InductiveInfo {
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
            Decl::Constructor(ctor_info.clone()),
        ];

        // Dependent `Lam` inside `Lam`:
        // `fun (A : Type) => (let _ := z in fun (x : A) (y : P A x) => y)`
        let p_b1 = arena.intern_app(p_c, b1);
        let p_b1_b0 = arena.intern_app(p_b1, b0);
        let p_b2 = arena.intern_app(p_c, b2);
        let p_b2_b0 = arena.intern_app(p_b2, b0);
        let p_b2_b1 = arena.intern_app(p_b2, b1);
        let inner_lam_y = arena.intern_lam(ny, p_b2_b0, b0, BinderInfo::Default);
        let inner_lam = arena.intern_lam(nx, b1, inner_lam_y, BinderInfo::Default);
        let let_wrap = arena.intern_let(nx, nat_c, zero_c, inner_lam, false);
        let outer_lam = arena.intern_lam(na, sort1, let_wrap, BinderInfo::Default);
        let expected_dep_pi_y = arena.intern_forall(ny, p_b1_b0, p_b2_b1, BinderInfo::Default);
        let expected_dep_pi_x = arena.intern_forall(nx, b0, expected_dep_pi_y, BinderInfo::Default);
        let expected_dep_lam_ty =
            arena.intern_forall(na, sort1, expected_dep_pi_x, BinderInfo::Default);

        // Dependent `Let` inside `Lam`: `fun (w : Nat) => let y : Nat := w in mkP y`
        let mkp_b0 = arena.intern_app(mkp_c, b0);
        let dep_let_inner = arena.intern_let(ny, nat_c, b0, mkp_b0, false);
        let dep_let_in_lam = arena.intern_lam(nx, nat_c, dep_let_inner, BinderInfo::Default);
        let expected_dep_let_body = arena.intern_let(ny, nat_c, b0, dep_b0, false);
        let expected_dep_let_ty =
            arena.intern_forall(nx, nat_c, expected_dep_let_body, BinderInfo::Default);

        // Dependent `Proj` inside `Lam`: `fun (s : DepPair) => DepPair.2 s`
        // Expected type: `∀ (s : DepPair), Dep (DepPair.1 s)`
        let proj_fst = arena.intern_proj(n_pair, 0, b0);
        let proj_snd = arena.intern_proj(n_pair, 1, b0);
        let lam_proj = arena.intern_lam(ns, pair_c, proj_snd, BinderInfo::Default);
        let expected_proj_body = arena.intern_app(dep_c, proj_fst);
        let expected_proj_ty =
            arena.intern_forall(ns, pair_c, expected_proj_body, BinderInfo::Default);

        let arena = finalize_arena(arena, decls);
        let (mut env, mut tc) = setup_env(&arena);
        env.ctors.insert(n_pair_mk, ctor_info);
        env.ind_metas.insert(
            n_pair,
            inductive::InductiveMetadata {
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
                structure_eta: inductive::StructureEtaInfo {
                    eligible: true,
                    ctor_name: Some(n_pair_mk),
                    num_params: 0,
                    num_fields: 2,
                    is_unit_like: false,
                },
            },
        );

        assert_eq!(infer_type(&env, &mut tc, outer_lam).unwrap(), expected_dep_lam_ty);
        assert_eq!(
            infer_type(&env, &mut tc, dep_let_in_lam).unwrap(),
            expected_dep_let_ty
        );
        assert_eq!(infer_type(&env, &mut tc, lam_proj).unwrap(), expected_proj_ty);
    }

    #[test]
    fn infer_ensure_sort_and_is_prop_fast_paths() {
        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_p = arena.intern_name_str(NameId::ANONYMOUS, "P");
        let p_c = arena.intern_const(n_p, &[]);
        let arena = finalize_arena(
            arena,
            vec![Decl::Axiom {
                name: n_p,
                level_params: Box::new([]),
                ty: prop,
                is_unsafe: false,
            }],
        );
        let (env, mut tc) = setup_env(&arena);

        let md_prop = tc.pool.mk_mdata(prop);
        let md_sort1 = tc.pool.mk_mdata(sort1);
        assert_eq!(ensure_sort(&env, &mut tc, md_prop).unwrap(), LevelId::ZERO);
        assert_eq!(ensure_sort(&env, &mut tc, md_sort1).unwrap(), l1);
        assert!(!is_prop(&env, &mut tc, md_prop).unwrap());
        assert!(!is_prop(&env, &mut tc, md_sort1).unwrap());

        // Populate `infer_cache` for `P` and verify `is_prop` hits cached path cleanly.
        assert_eq!(infer_type(&env, &mut tc, p_c).unwrap(), prop);
        let md_p = tc.pool.mk_mdata(p_c);
        assert!(is_prop(&env, &mut tc, md_p).unwrap());
    }

    #[test]
    fn infer_shared_dag_and_eager_to_lazy_transition_soundness() {
        let mut arena = GlobalArena::new();
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_comb = arena.intern_name_str(NameId::ANONYMOUS, "comb");
        let n_wrap = arena.intern_name_str(NameId::ANONYMOUS, "wrap");
        let n_a = arena.intern_name_str(NameId::ANONYMOUS, "A");
        let n_x = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let n_y = arena.intern_name_str(NameId::ANONYMOUS, "y");

        let nat_c = arena.intern_const(n_nat, &[]);
        let comb_c = arena.intern_const(n_comb, &[]);
        let wrap_c = arena.intern_const(n_wrap, &[]);
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);
        let b2 = arena.intern_bvar(2);

        // comb : ∀ (A : Type) (x : A) (y : A), A
        let comb_ty_y = arena.intern_forall(n_y, b1, b2, BinderInfo::Default);
        let comb_ty_x = arena.intern_forall(n_x, b0, comb_ty_y, BinderInfo::Default);
        let comb_ty = arena.intern_forall(n_a, sort1, comb_ty_x, BinderInfo::Default);

        // wrap : (Nat → Nat) → Nat
        let nat_to_nat = arena.intern_forall(n_x, nat_c, nat_c, BinderInfo::Default);
        let wrap_ty = arena.intern_forall(n_x, nat_to_nat, nat_c, BinderInfo::Default);

        // 1. Exponentially shared DAG with dependent App prefix (`comb Nat`) under nested Lams.
        let comb_nat = arena.intern_app(comb_c, nat_c);
        let mut dag_node = b0;
        for _ in 0..20 {
            let pfx = arena.intern_app(comb_nat, dag_node);
            dag_node = arena.intern_app(pfx, dag_node);
        }
        let shared_lam = arena.intern_lam(n_x, nat_c, dag_node, BinderInfo::Default);

        // 2. Interleaved `wrap (fun x => ...)` ladder deeper than `EAGER_DEPTH_LIMIT` (80 levels)
        // crossing from eager mode -> lazy `bvar_env` mode -> back to eager mode.
        let mut deep_good = b0;
        let mut deep_bad = arena.intern_bvar(100); // loose BVar past all 80 binders
        for _ in 0..80 {
            let lam_good = arena.intern_lam(n_x, nat_c, deep_good, BinderInfo::Default);
            deep_good = arena.intern_app(wrap_c, lam_good);
            let lam_bad = arena.intern_lam(n_x, nat_c, deep_bad, BinderInfo::Default);
            deep_bad = arena.intern_app(wrap_c, lam_bad);
        }

        // 3. Loose BVar inside shallow eager Lam must also be rejected with LOOSE_BVAR.
        let shallow_bad = arena.intern_lam(n_x, nat_c, b1, BinderInfo::Default);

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
                    name: n_comb,
                    level_params: Box::new([]),
                    ty: comb_ty,
                    is_unsafe: false,
                },
                Decl::Axiom {
                    name: n_wrap,
                    level_params: Box::new([]),
                    ty: wrap_ty,
                    is_unsafe: false,
                },
            ],
        );
        let (env, mut tc) = setup_env(&arena);

        assert_eq!(infer_type(&env, &mut tc, shared_lam).unwrap(), nat_to_nat);
        assert_eq!(infer_type(&env, &mut tc, deep_good).unwrap(), nat_c);
        assert_eq!(
            infer_type(&env, &mut tc, shallow_bad).unwrap_err().code,
            "LOOSE_BVAR"
        );
        assert_eq!(
            infer_type(&env, &mut tc, deep_bad).unwrap_err().code,
            "LOOSE_BVAR"
        );
    }

    #[test]
    fn issue239_infer_type_does_not_publish_session_cache_while_temp_inds_non_empty() {
        use crate::sched::session_cache::{ClosedExprId, MonotonicSessionCache};
        use crate::types::{DeclId, InductiveInfo};

        let mut arena = GlobalArena::new();
        let n_p = arena.intern_name_str(NameId::ANONYMOUS, "P");
        let prop = arena.intern_sort(LevelId::ZERO);
        let p_c = arena.intern_const(n_p, &[]);
        arena.push_decl(Decl::Axiom {
            name: n_p,
            level_params: Box::new([]),
            ty: prop,
            is_unsafe: false,
        });
        let cache = MonotonicSessionCache::new(&arena, 1024);
        let mut env = KernelEnv::new(&arena);
        env.session_cache = Some(&cache);
        env.registered.insert(n_p, DeclId(0));
        let mut tc = TcState::new(&arena);
        tc.set_decl_context(1, DeclId(1));

        // Simulate `check_inductive_block` phase 2 with speculative `temp_inds` present.
        tc.temp_inds.insert(
            n_p,
            InductiveInfo {
                name: n_p,
                level_params: Box::new([]),
                ty: prop,
                num_params: 0,
                num_indices: 0,
                all: Box::new([n_p]),
                ctors: Box::new([]),
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
                num_nested: 0,
            },
        );
        assert_eq!(infer_type(&env, &mut tc, p_c).unwrap(), prop);
        let ce = ClosedExprId::try_from_arena(&arena, p_c).unwrap();
        assert!(
            cache.get_infer_type(ce, DeclId(1)).is_none(),
            "infer_type must NOT publish into MonotonicSessionCache while tc.temp_inds is non-empty"
        );
    }

    #[test]
    fn infer_type_only_matches_valid_terms_and_never_poisons_caches() {
        use crate::sched::session_cache::{ClosedExprId, MonotonicSessionCache};
        use crate::types::DeclId;

        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let l1 = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let sort1 = arena.intern_sort(l1);
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_zero = arena.intern_name_str(n_nat, "zero");
        let n_id = arena.intern_name_str(NameId::ANONYMOUS, "idNat");
        let n_x = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let nat_c = arena.intern_const(n_nat, &[]);
        let zero_c = arena.intern_const(n_zero, &[]);
        let id_ty = arena.intern_forall(n_x, nat_c, nat_c, BinderInfo::Default);
        let b0 = arena.intern_bvar(0);
        let id_lam = arena.intern_lam(n_x, nat_c, b0, BinderInfo::Default);

        // Well-typed expressions & ill-typed closed expressions that `infer_type_only` skips checks on.
        let valid_let = arena.intern_let(n_x, nat_c, zero_c, b0, false);
        let valid_app = arena.intern_app(id_lam, zero_c);
        let bad_lam_dom = arena.intern_lam(n_x, zero_c, zero_c, BinderInfo::Default);
        let bad_app_arg = arena.intern_app(id_lam, prop);
        let bad_let_val = arena.intern_let(n_x, nat_c, prop, b0, false);
        let non_fn_app = arena.intern_app(zero_c, zero_c);

        arena.push_decl(Decl::Axiom {
            name: n_nat,
            level_params: Box::new([]),
            ty: sort1,
            is_unsafe: false,
        });
        arena.push_decl(Decl::Axiom {
            name: n_zero,
            level_params: Box::new([]),
            ty: nat_c,
            is_unsafe: false,
        });
        arena.push_decl(Decl::Axiom {
            name: n_id,
            level_params: Box::new([]),
            ty: id_ty,
            is_unsafe: false,
        });

        let cache = MonotonicSessionCache::new(&arena, 1024);
        let mut env = KernelEnv::new(&arena);
        env.session_cache = Some(&cache);
        env.registered.insert(n_nat, DeclId(0));
        env.registered.insert(n_zero, DeclId(1));
        env.registered.insert(n_id, DeclId(2));

        let mut tc = TcState::new(&arena);
        tc.set_decl_context(3, DeclId(3));

        // 1. `infer_type_only` NEVER writes into `tc.scratch.infer_cache` or `MonotonicSessionCache`.
        let only_results: Vec<(ExprId, ExprId)> = [valid_let, valid_app, id_lam, id_ty]
            .into_iter()
            .map(|valid| {
                let t_only = infer_type_only(&env, &mut tc, valid).unwrap();
                assert!(
                    tc.scratch.infer_cache.get(&valid.0).is_none(),
                    "infer_type_only must not write into tc.scratch.infer_cache"
                );
                if let Some(ce) = ClosedExprId::try_from_arena(&arena, valid) {
                    assert!(
                        cache.get_infer_type(ce, DeclId(3)).is_none(),
                        "infer_type_only must not publish into MonotonicSessionCache"
                    );
                }
                (valid, t_only)
            })
            .collect();
        for (valid, t_only) in only_results {
            let t_full = infer_type(&env, &mut tc, valid).unwrap();
            assert!(defeq::is_def_eq(&env, &mut tc, t_only, t_full).unwrap());
        }

        // Reset `tc` cleanly, then call `infer_type_only` on ill-typed closed expressions BEFORE
        // calling `infer_type`: `infer_type` must STILL strictly reject every single one!
        tc.reset_for_decl(&env, &[]);
        tc.set_decl_context(3, DeclId(4));
        for (bad_expr, expected_err) in [
            (bad_lam_dom, "TYPE_EXPECTED"),
            (bad_app_arg, "APP_TYPE_MISMATCH"),
            (bad_let_val, "LET_TYPE_MISMATCH"),
        ] {
            let _ = infer_type_only(&env, &mut tc, bad_expr);
            assert!(tc.scratch.infer_cache.get(&bad_expr.0).is_none());
            if let Some(ce) = ClosedExprId::try_from_arena(&arena, bad_expr) {
                assert!(cache.get_infer_type(ce, DeclId(4)).is_none());
            }
            let err = infer_type(&env, &mut tc, bad_expr)
                .expect_err("full infer_type must still reject bad expression after infer_type_only");
            assert_eq!(err.code, expected_err, "bad_expr error mismatch: {err:?}");
        }

        // 3. Hard error inside `infer_type_only` restores `local_ctx.len()`.
        let ctx_before = tc.local_ctx.len();
        let bad_lam_nonfn = tc.pool.mk_lam(n_x, nat_c, non_fn_app, BinderInfo::Default);
        let err_nonfn = infer_type_only(&env, &mut tc, bad_lam_nonfn)
            .expect_err("non-function application must still fail under infer_type_only");
        assert_eq!(err_nonfn.code, "FUNCTION_EXPECTED");
        assert_eq!(tc.local_ctx.len(), ctx_before);
    }

    #[test]
    fn issue266_check_level_allowed_oob_and_is_prop_sort_guard() {
        let mut arena = GlobalArena::new();
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort_u = arena.intern_sort(lu);
        let md_sort_u = arena.intern_mdata(sort_u);
        let oob = LevelId(99_999);
        let env = KernelEnv::new(&arena);
        let mut tc = TcState::new(&arena);

        // OOB LevelId returns Err("INVALID_LEVEL") instead of panicking in `has_param`.
        let err = check_level_allowed(&tc.pool.levels, oob, &[]).unwrap_err();
        assert_eq!(err.code, "INVALID_LEVEL");

        // `is_prop` Sort fast path must still run `check_level_allowed`.
        let err = is_prop(&env, &mut tc, sort_u).unwrap_err();
        assert_eq!(err.code, "UNDECLARED_LEVEL_PARAM");
        let err = is_prop(&env, &mut tc, md_sort_u).unwrap_err();
        assert_eq!(err.code, "UNDECLARED_LEVEL_PARAM");

        tc.allowed_level_params.push(nu);
        assert!(!is_prop(&env, &mut tc, sort_u).unwrap());

        // `Max(u, u)` and `IMax(u, u)` MUST inspect `u` (must not skip both branches when a == b),
        // and `Max(oob, oob)` / `IMax(oob, oob)` / cyclic `Succ` must return `INVALID_LEVEL`.
        let mut arena2 = GlobalArena::new();
        let nu2 = arena2.intern_name_str(NameId::ANONYMOUS, "u");
        let lu2 = arena2.intern_level(LevelNode::Param(nu2));
        let max_uu = LevelId(arena2.levels.len() as u32);
        arena2.levels.push(LevelNode::Max(lu2, lu2));
        arena2.level_has_param.push(true);
        let imax_uu = LevelId(arena2.levels.len() as u32);
        arena2.levels.push(LevelNode::IMax(lu2, lu2));
        arena2.level_has_param.push(true);
        let max_oob = LevelId(arena2.levels.len() as u32);
        arena2.levels.push(LevelNode::Max(oob, oob));
        arena2.level_has_param.push(false);
        let imax_oob = LevelId(arena2.levels.len() as u32);
        arena2.levels.push(LevelNode::IMax(oob, oob));
        arena2.level_has_param.push(false);
        let cyc_succ = LevelId(arena2.levels.len() as u32);
        arena2.levels.push(LevelNode::Succ(cyc_succ));
        arena2.level_has_param.push(false);

        let sort_max_uu = arena2.intern_sort(max_uu);
        let sort_imax_uu = arena2.intern_sort(imax_uu);
        let env2 = KernelEnv::new(&arena2);
        let mut tc2 = TcState::new(&arena2);

        assert_eq!(
            check_level_allowed(&tc2.pool.levels, max_uu, &[]).unwrap_err().code,
            "UNDECLARED_LEVEL_PARAM"
        );
        assert_eq!(
            check_level_allowed(&tc2.pool.levels, imax_uu, &[]).unwrap_err().code,
            "UNDECLARED_LEVEL_PARAM"
        );
        assert_eq!(
            is_prop(&env2, &mut tc2, sort_max_uu).unwrap_err().code,
            "UNDECLARED_LEVEL_PARAM"
        );
        assert_eq!(
            is_prop(&env2, &mut tc2, sort_imax_uu).unwrap_err().code,
            "UNDECLARED_LEVEL_PARAM"
        );
        assert_eq!(
            check_level_allowed(&tc2.pool.levels, max_oob, &[]).unwrap_err().code,
            "INVALID_LEVEL"
        );
        assert_eq!(
            check_level_allowed(&tc2.pool.levels, imax_oob, &[]).unwrap_err().code,
            "INVALID_LEVEL"
        );
        assert_eq!(
            check_level_allowed(&tc2.pool.levels, cyc_succ, &[]).unwrap_err().code,
            "INVALID_LEVEL"
        );
    }

    #[test]
    fn p3_bidirectional_check_type_and_infer_only_cache_isolation() {
        let mut arena = GlobalArena::new();
        let l0 = LevelId::ZERO;
        let l1 = arena.intern_level(LevelNode::Succ(l0));
        let sort0 = arena.intern_sort(l0);
        let sort1 = arena.intern_sort(l1);
        let n_nat = arena.intern_name_str(NameId::ANONYMOUS, "Nat");
        let n_zero = arena.intern_name_str(n_nat, "zero");
        let n_bool = arena.intern_name_str(NameId::ANONYMOUS, "Bool");
        let n_true = arena.intern_name_str(n_bool, "true");
        let n_f = arena.intern_name_str(NameId::ANONYMOUS, "f");
        let n_x = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let n_y = arena.intern_name_str(NameId::ANONYMOUS, "y");

        let nat_c = arena.intern_const(n_nat, &[]);
        let zero_c = arena.intern_const(n_zero, &[]);
        let bool_c = arena.intern_const(n_bool, &[]);
        let true_c = arena.intern_const(n_true, &[]);
        let b0 = arena.intern_bvar(0);
        let nat_to_nat = arena.intern_forall(n_x, nat_c, nat_c, BinderInfo::Default);
        let bool_to_nat = arena.intern_forall(n_x, bool_c, nat_c, BinderInfo::Default);

        arena.push_decl(Decl::Axiom {
            name: n_nat,
            level_params: Box::new([]),
            ty: sort1,
            is_unsafe: false,
        });
        arena.push_decl(Decl::Axiom {
            name: n_zero,
            level_params: Box::new([]),
            ty: nat_c,
            is_unsafe: false,
        });
        arena.push_decl(Decl::Axiom {
            name: n_bool,
            level_params: Box::new([]),
            ty: sort1,
            is_unsafe: false,
        });
        arena.push_decl(Decl::Axiom {
            name: n_true,
            level_params: Box::new([]),
            ty: bool_c,
            is_unsafe: false,
        });
        arena.push_decl(Decl::Axiom {
            name: n_f,
            level_params: Box::new([]),
            ty: nat_to_nat,
            is_unsafe: false,
        });

        let mut env = KernelEnv::new(&arena);
        for (i, d) in arena.decls.iter().enumerate() {
            env.registered
                .insert(d.name(), crate::types::DeclId(i as u32));
        }
        let mut tc = TcState::new(&arena);

        // 1. Valid lambda checks bidirectionally (both identical domain and let-wrapped body).
        let id_nat = tc.pool.mk_lam(n_x, nat_c, b0, BinderInfo::Default);
        check_type(&env, &mut tc, id_nat, nat_to_nat).expect("id_nat : Nat -> Nat");
        assert!(
            tc.scratch.checked_binders.get(&id_nat.0).is_some(),
            "checked_binders must record verified lambda"
        );
        // Re-checking against a mismatched expected type MUST fail (never falsely hit cache!).
        let err = check_type(&env, &mut tc, id_nat, bool_to_nat)
            .expect_err("id_nat must fail against Bool -> Nat");
        assert_eq!(err.code, "TYPE_MISMATCH");

        // 2. Lambda with ill-typed non-Sort domain (`fun x : Nat.zero => x`) MUST fail even
        // when checked bidirectionally against `Nat -> Nat`.
        let bad_dom_lam = tc.pool.mk_lam(n_x, zero_c, b0, BinderInfo::Default);
        let err_dom = check_type(&env, &mut tc, bad_dom_lam, nat_to_nat)
            .expect_err("non-Sort lambda domain must be rejected");
        assert_eq!(err_dom.code, "TYPE_EXPECTED");

        // 3. Nested `LetE` + `Lam` checked bidirectionally: bad let value must be rejected.
        let inner_lam = tc.pool.mk_lam(n_x, nat_c, b0, BinderInfo::Default);
        let good_let_lam = tc.pool.mk_let(n_y, nat_c, zero_c, inner_lam, false);
        check_type(&env, &mut tc, good_let_lam, nat_to_nat).expect("let y := 0; fun x => x");
        let bad_let_lam = tc.pool.mk_let(n_y, nat_c, true_c, inner_lam, false);
        let err_let = check_type(&env, &mut tc, bad_let_lam, nat_to_nat)
            .expect_err("bad let value must fail bidirectional check");
        assert_eq!(err_let.code, "LET_TYPE_MISMATCH");

        // 4. `infer_type_only` caches into `infer_only_cache`, NEVER `infer_cache`, and NEVER
        // lets full `infer_type` accept an ill-typed application `f Bool.true`.
        let f_c = tc.pool.mk_const(n_f, &[]);
        let bad_app = tc.pool.mk_app(f_c, true_c);
        let only_ty = infer_type_only(&env, &mut tc, bad_app).expect("infer_type_only skips arg eq");
        assert_eq!(only_ty, nat_c);
        assert!(tc.scratch.infer_only_cache.get(&bad_app.0).is_some());
        assert!(tc.scratch.infer_cache.get(&bad_app.0).is_none());
        let err_app = infer_type(&env, &mut tc, bad_app)
            .expect_err("full infer_type must still reject bad_app after infer_type_only");
        assert_eq!(err_app.code, "APP_TYPE_MISMATCH");
        let _ = sort0;
    }
}
