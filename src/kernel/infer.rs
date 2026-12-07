//! Bidirectional Type Inference with Monotonic Session Caching.
//! OWNER: Role 2 (`nbe-defeq`).

use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::arena::intern::GlobalArena;
use crate::kernel::expr_pool::ExprPool;
use crate::kernel::inductive::{self, ProjOracle};
use crate::kernel::level::LevelPool;
use crate::kernel::{defeq, whnf, ExprStore, KernelEnv, TcState};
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
            return Ok(false);
        }
    }
    let sort_ty = infer_type(env, tc, ty)?;
    let lvl = ensure_sort(env, tc, sort_ty)?;
    Ok(tc.pool.levels.is_zero(lvl))
}

/// Concrete `inductive::ProjOracle` implementation backed by `KernelEnv` + `TcState`.
struct EnvProjOracle<'a, 'b, 'c> {
    env: &'a KernelEnv<'c>,
    tc: &'b mut TcState<'c>,
    error: Option<KernelError>,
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
        is_prop(self.env, self.tc, ty)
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
        if param_args.is_empty() {
            Ok(cur)
        } else {
            let rev_params: Vec<ExprId> = param_args.iter().copied().rev().collect();
            Ok(self.tc.pool.instantiate_bvars(cur, &rev_params))
        }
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

/// Check that every `LevelNode::Param(p)` reachable in `root` is in `allowed`.
fn check_level_allowed(
    pool: &LevelPool<'_>,
    root: LevelId,
    allowed: &[NameId],
) -> Result<(), KernelError> {
    if root == LevelId::ZERO || !pool.has_param(root) {
        return Ok(());
    }
    let mut stack = vec![root];
    let mut visited = FxHashSet::default();
    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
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
            LevelNode::Succ(a) => stack.push(a),
            LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                stack.push(a);
                if a != b {
                    stack.push(b);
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
    let res = infer_type_iter(env, tc, e);
    if res.is_err() {
        tc.local_ctx.pop_to(entry_ctx_len);
    } else if let Ok(ty) = res {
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
    res
}

struct LamBinderRec {
    name: NameId,
    info: BinderInfo,
    raw_dom: ExprId,
    fv: FVarId,
}

struct LetBinderRec {
    name: NameId,
    inst_ty: ExprId,
    inst_val: ExprId,
    non_dep: bool,
    fv: FVarId,
}

enum InferFrame {
    AppArg {
        orig_e: ExprId,
        arg: ExprId,
    },
    AppFinish {
        orig_e: ExprId,
        arg: ExprId,
        dom: ExprId,
        body: ExprId,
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
        binders: Vec<LamBinderRec>,
        fvars_fwd: Vec<ExprId>,
        cur_name: NameId,
        cur_info: BinderInfo,
        cur_raw_dom: ExprId,
        cur_inst_dom: ExprId,
        cur_body: ExprId,
    },
    LamBody {
        orig_e: ExprId,
        saved_ctx_len: usize,
        binders: Vec<LamBinderRec>,
    },
    ForallDomain {
        orig_e: ExprId,
        saved_ctx_len: usize,
        u_levels: Vec<LevelId>,
        fvars_fwd: Vec<ExprId>,
        cur_info: BinderInfo,
        cur_inst_dom: ExprId,
        cur_body: ExprId,
    },
    ForallBody {
        orig_e: ExprId,
        saved_ctx_len: usize,
        u_levels: Vec<LevelId>,
    },
    LetTy {
        orig_e: ExprId,
        saved_ctx_len: usize,
        binders: Vec<LetBinderRec>,
        fvars_fwd: Vec<ExprId>,
        cur_name: NameId,
        cur_inst_ty: ExprId,
        cur_raw_val: ExprId,
        cur_raw_body: ExprId,
        cur_non_dep: bool,
    },
    LetVal {
        orig_e: ExprId,
        saved_ctx_len: usize,
        binders: Vec<LetBinderRec>,
        fvars_fwd: Vec<ExprId>,
        cur_name: NameId,
        cur_inst_ty: ExprId,
        cur_inst_val: ExprId,
        cur_raw_body: ExprId,
        cur_non_dep: bool,
    },
    LetBody {
        orig_e: ExprId,
        saved_ctx_len: usize,
        binders: Vec<LetBinderRec>,
    },
}

enum InferState {
    Enter(ExprId),
    Return(ExprId),
}

fn infer_type_iter<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    root_e: ExprId,
) -> Result<ExprId, KernelError> {
    let mut stack: Vec<InferFrame> = Vec::new();
    let mut state = InferState::Enter(root_e);

    loop {
        match state {
            InferState::Enter(e) => {
                let hot = tc.pool.get_expr(e).ok_or_else(|| {
                    KernelError::new("INVALID_EXPR", format!("ExprId({}) out of bounds", e.0))
                })?;
                if hot.loose_bvar_range != 0 {
                    return Err(KernelError::new(
                        "LOOSE_BVAR",
                        format!("loose BVar in expression (range={})", hot.loose_bvar_range),
                    ));
                }
                if let Some(&cached) = tc.scratch.infer_cache.get(&e.0) {
                    state = InferState::Return(ExprId(cached));
                    continue;
                }
                if let Some(sc) = env.session_cache {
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

                let clean = tc.pool.strip_mdata(e);
                if clean != e {
                    if let Some(&cached) = tc.scratch.infer_cache.get(&clean.0) {
                        tc.scratch.infer_cache.insert(e.0, cached);
                        state = InferState::Return(ExprId(cached));
                        continue;
                    }
                }
                let chot = tc.pool.get_expr(clean).ok_or_else(|| {
                    KernelError::new("INVALID_EXPR", format!("ExprId({}) out of bounds", clean.0))
                })?;
                if chot.loose_bvar_range != 0 {
                    return Err(KernelError::new("LOOSE_BVAR", "loose BVar in expression"));
                }

                match chot.tag {
                    ExprTag::MData => unreachable!("strip_mdata stripped MData"),
                    ExprTag::BVar => {
                        return Err(KernelError::new(
                            "LOOSE_BVAR",
                            format!("unexpected loose BVar #{}", chot.a),
                        ));
                    }
                    ExprTag::FVar => {
                        let fv = FVarId(chot.a);
                        let decl = tc.local_ctx.get(fv).ok_or_else(|| {
                            KernelError::new(
                                "UNKNOWN_FVAR",
                                format!("unknown local FVar({})", fv.0),
                            )
                        })?;
                        let ty = decl.ty;
                        tc.scratch.infer_cache.insert(e.0, ty.0);
                        state = InferState::Return(ty);
                    }
                    ExprTag::Sort => {
                        let lvl = LevelId(chot.a);
                        check_level_allowed(&tc.pool.levels, lvl, &tc.allowed_level_params)?;
                        let succ_l = tc.pool.levels.mk_succ(lvl);
                        let ty = tc.pool.mk_sort(succ_l);
                        tc.scratch.infer_cache.insert(e.0, ty.0);
                        state = InferState::Return(ty);
                    }
                    ExprTag::LitNat => {
                        let Some(nat_name) = env.well_known.nat else {
                            return Err(KernelError::new(
                                "UNKNOWN_CONST",
                                "Nat must be declared before Nat literals",
                            ));
                        };
                        if !env.is_registered(tc.decl_cutoff, nat_name) {
                            return Err(KernelError::new(
                                "UNKNOWN_CONST",
                                "Nat must be registered before Nat literals",
                            ));
                        }
                        let ty = tc.pool.mk_const(nat_name, &[]);
                        tc.scratch.infer_cache.insert(e.0, ty.0);
                        state = InferState::Return(ty);
                    }
                    ExprTag::LitStr => {
                        let Some(str_name) = env.well_known.string else {
                            return Err(KernelError::new(
                                "UNKNOWN_CONST",
                                "String must be declared before String literals",
                            ));
                        };
                        if !env.is_registered(tc.decl_cutoff, str_name) {
                            return Err(KernelError::new(
                                "UNKNOWN_CONST",
                                "String must be registered before String literals",
                            ));
                        }
                        let ty = tc.pool.mk_const(str_name, &[]);
                        tc.scratch.infer_cache.insert(e.0, ty.0);
                        state = InferState::Return(ty);
                    }
                    ExprTag::Const => {
                        let name = NameId(chot.a);
                        let (lps, raw_ty): (Vec<NameId>, ExprId) =
                            if let Some(did) = env.get_registered(tc.decl_cutoff, name) {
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
                                    } => (level_params.to_vec(), *ty),
                                    Decl::Inductive(i) => (i.level_params.to_vec(), i.ty),
                                    Decl::Constructor(c) => (c.level_params.to_vec(), c.ty),
                                    Decl::Recursor(r) => (r.level_params.to_vec(), r.ty),
                                }
                            } else if let Some(ind) = tc.temp_inds.get(&name) {
                                (ind.level_params.to_vec(), ind.ty)
                            } else {
                                return Err(KernelError::new(
                                    "UNKNOWN_CONST",
                                    format!("unknown constant {}", env.arena.format_name(name)),
                                ));
                            };

                        let ls = tc
                            .pool
                            .get_const_levels(clean)
                            .ok_or_else(|| {
                                KernelError::new("INVALID_EXPR", "invalid Const level slice")
                            })?
                            .to_vec();
                        if ls.len() != lps.len() {
                            return Err(KernelError::new(
                                "CONST_LEVEL_ARITY",
                                format!(
                                    "constant {} expects {} universe args, got {}",
                                    env.arena.format_name(name),
                                    lps.len(),
                                    ls.len()
                                ),
                            ));
                        }
                        for &l in &ls {
                            check_level_allowed(&tc.pool.levels, l, &tc.allowed_level_params)?;
                        }
                        let ty = tc.pool.subst_levels(raw_ty, &lps, &ls);
                        tc.scratch.infer_cache.insert(e.0, ty.0);
                        state = InferState::Return(ty);
                    }
                    ExprTag::App => {
                        // Walk left-nested App spine iteratively so deep chains never overflow stack.
                        let mut cur = clean;
                        let mut cur_e = e;
                        loop {
                            let h = tc.pool.get_expr(cur).ok_or_else(|| {
                                KernelError::new("INVALID_EXPR", "App head out of bounds")
                            })?;
                            if h.tag == ExprTag::App {
                                stack.push(InferFrame::AppArg {
                                    orig_e: cur_e,
                                    arg: ExprId(h.b),
                                });
                                cur_e = ExprId(h.a);
                                cur = tc.pool.strip_mdata(cur_e);
                                if let Some(&cached_fn) = tc.scratch.infer_cache.get(&cur_e.0) {
                                    state = InferState::Return(ExprId(cached_fn));
                                    break;
                                }
                            } else {
                                state = InferState::Enter(cur_e);
                                break;
                            }
                        }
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
                        stack.push(InferFrame::LamDomain {
                            orig_e: e,
                            saved_ctx_len,
                            binders: Vec::new(),
                            fvars_fwd: Vec::new(),
                            cur_name: cb.name,
                            cur_info: cb.info,
                            cur_raw_dom: dom,
                            cur_inst_dom: dom,
                            cur_body: body,
                        });
                        state = InferState::Enter(dom);
                    }
                    ExprTag::ForallE => {
                        let cb = tc.pool.get_binder(clean).unwrap_or(ColdBinder {
                            name: NameId::ANONYMOUS,
                            info: BinderInfo::Default,
                        });
                        let dom = ExprId(chot.a);
                        let body = ExprId(chot.b);
                        let saved_ctx_len = tc.local_ctx.len();
                        stack.push(InferFrame::ForallDomain {
                            orig_e: e,
                            saved_ctx_len,
                            u_levels: Vec::new(),
                            fvars_fwd: Vec::new(),
                            cur_info: cb.info,
                            cur_inst_dom: dom,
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
                        stack.push(InferFrame::LetTy {
                            orig_e: e,
                            saved_ctx_len,
                            binders: Vec::new(),
                            fvars_fwd: Vec::new(),
                            cur_name: NameId::ANONYMOUS,
                            cur_inst_ty: ty,
                            cur_raw_val: val,
                            cur_raw_body: body,
                            cur_non_dep: non_dep,
                        });
                        state = InferState::Enter(ty);
                    }
                }
            }

            InferState::Return(ret_ty) => {
                let Some(frame) = stack.pop() else {
                    return Ok(ret_ty);
                };
                match frame {
                    InferFrame::AppArg { orig_e, arg } => {
                        let clean_ret = tc.pool.strip_mdata(ret_ty);
                        let w_fn_ty = match tc.pool.get_expr(clean_ret) {
                            Some(h) if h.tag == ExprTag::ForallE => clean_ret,
                            _ => {
                                let fn_ty_w = whnf::whnf(env, tc, ret_ty)?;
                                tc.pool.strip_mdata(fn_ty_w)
                            }
                        };
                        let fn_hot = tc.pool.get_expr(w_fn_ty).ok_or_else(|| {
                            KernelError::new("INVALID_EXPR", "App fn_ty out of bounds")
                        })?;
                        if fn_hot.tag != ExprTag::ForallE {
                            return Err(KernelError::new(
                                "FUNCTION_EXPECTED",
                                format!(
                                    "expected ForallE in App, got {} (app={}, arg={})",
                                    fmt_expr_summary(env, &tc.pool, w_fn_ty),
                                    fmt_expr_summary(env, &tc.pool, orig_e),
                                    fmt_expr_summary(env, &tc.pool, arg),
                                ),
                            ));
                        }
                        let dom = ExprId(fn_hot.a);
                        let body = ExprId(fn_hot.b);
                        stack.push(InferFrame::AppFinish {
                            orig_e,
                            arg,
                            dom,
                            body,
                        });
                        state = InferState::Enter(arg);
                    }

                    InferFrame::AppFinish {
                        orig_e,
                        arg,
                        dom,
                        body,
                    } => {
                        if !defeq::is_def_eq(env, tc, ret_ty, dom)? {
                            return Err(KernelError::new(
                                "APP_TYPE_MISMATCH",
                                format!(
                                    "argument type ({}) is not definitionally equal to domain type ({}) on app={}",
                                    fmt_expr_summary(env, &tc.pool, ret_ty),
                                    fmt_expr_summary(env, &tc.pool, dom),
                                    fmt_expr_summary(env, &tc.pool, orig_e),
                                ),
                            ));
                        }
                        let res_ty = tc.pool.instantiate_bvar0(body, arg);
                        tc.scratch.infer_cache.insert(orig_e.0, res_ty.0);
                        state = InferState::Return(res_ty);
                    }

                    InferFrame::ProjFinish {
                        orig_e,
                        struct_name,
                        field_idx,
                        struct_expr,
                    } => {
                        let struct_expr_ty = ret_ty;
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
                        };
                        let check = inductive::validate_proj_safety(
                            env.arena,
                            &mut oracle,
                            struct_name,
                            field_idx,
                            struct_expr,
                            struct_expr_ty,
                            ind_meta,
                            ctor,
                        );
                        let oracle_err = oracle.error.take();
                        if let Some(err) = oracle_err {
                            return Err(err);
                        }
                        let check = check.map_err(KernelError::from)?;
                        tc.scratch.infer_cache.insert(orig_e.0, check.field_type.0);
                        state = InferState::Return(check.field_type);
                    }

                    InferFrame::LamDomain {
                        orig_e,
                        saved_ctx_len,
                        mut binders,
                        mut fvars_fwd,
                        cur_name,
                        cur_info,
                        cur_raw_dom,
                        cur_inst_dom,
                        cur_body,
                    } => {
                        let _ = ensure_sort(env, tc, ret_ty)?;
                        let fv = tc.local_ctx.push_local(cur_inst_dom, cur_info);
                        let fv_expr = tc.pool.mk_fvar(fv);
                        binders.push(LamBinderRec {
                            name: cur_name,
                            info: cur_info,
                            raw_dom: cur_raw_dom,
                            fv,
                        });
                        fvars_fwd.push(fv_expr);

                        // Continue peeling consecutive `Lam`s in this telescope.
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
                            let inst_dom = instantiate_with_fwd_fvars(&mut tc.pool, raw_dom, &fvars_fwd);
                            let body = ExprId(next_hot.b);
                            stack.push(InferFrame::LamDomain {
                                orig_e,
                                saved_ctx_len,
                                binders,
                                fvars_fwd,
                                cur_name: cb.name,
                                cur_info: cb.info,
                                cur_raw_dom: raw_dom,
                                cur_inst_dom: inst_dom,
                                cur_body: body,
                            });
                            state = InferState::Enter(inst_dom);
                        } else {
                            let inst_body = instantiate_with_fwd_fvars(&mut tc.pool, cur_body, &fvars_fwd);
                            stack.push(InferFrame::LamBody {
                                orig_e,
                                saved_ctx_len,
                                binders,
                            });
                            state = InferState::Enter(inst_body);
                        }
                    }

                    InferFrame::LamBody {
                        orig_e,
                        saved_ctx_len,
                        binders,
                    } => {
                        tc.local_ctx.pop_to(saved_ctx_len);
                        let fvs: Vec<FVarId> = binders.iter().map(|b| b.fv).collect();
                        let mut acc = abstract_fvar_telescope(&mut tc.pool, ret_ty, &fvs);
                        for b in binders.iter().rev() {
                            acc = tc.pool.mk_forall(b.name, b.raw_dom, acc, b.info);
                        }
                        tc.scratch.infer_cache.insert(orig_e.0, acc.0);
                        state = InferState::Return(acc);
                    }

                    InferFrame::ForallDomain {
                        orig_e,
                        saved_ctx_len,
                        mut u_levels,
                        mut fvars_fwd,
                        cur_info,
                        cur_inst_dom,
                        cur_body,
                    } => {
                        let u = ensure_sort(env, tc, ret_ty)?;
                        u_levels.push(u);
                        let fv = tc.local_ctx.push_local(cur_inst_dom, cur_info);
                        let fv_expr = tc.pool.mk_fvar(fv);
                        fvars_fwd.push(fv_expr);

                        // Continue peeling consecutive `ForallE`s in this telescope.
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
                            let inst_dom = instantiate_with_fwd_fvars(&mut tc.pool, raw_dom, &fvars_fwd);
                            let body = ExprId(next_hot.b);
                            stack.push(InferFrame::ForallDomain {
                                orig_e,
                                saved_ctx_len,
                                u_levels,
                                fvars_fwd,
                                cur_info: cb.info,
                                cur_inst_dom: inst_dom,
                                cur_body: body,
                            });
                            state = InferState::Enter(inst_dom);
                        } else {
                            let inst_body = instantiate_with_fwd_fvars(&mut tc.pool, cur_body, &fvars_fwd);
                            stack.push(InferFrame::ForallBody {
                                orig_e,
                                saved_ctx_len,
                                u_levels,
                            });
                            state = InferState::Enter(inst_body);
                        }
                    }

                    InferFrame::ForallBody {
                        orig_e,
                        saved_ctx_len,
                        u_levels,
                    } => {
                        tc.local_ctx.pop_to(saved_ctx_len);
                        let mut acc = ensure_sort(env, tc, ret_ty)?;
                        for &u in u_levels.iter().rev() {
                            acc = tc.pool.levels.mk_imax(u, acc);
                        }
                        let res = tc.pool.mk_sort(acc);
                        tc.scratch.infer_cache.insert(orig_e.0, res.0);
                        state = InferState::Return(res);
                    }

                    InferFrame::LetTy {
                        orig_e,
                        saved_ctx_len,
                        binders,
                        fvars_fwd,
                        cur_name,
                        cur_inst_ty,
                        cur_raw_val,
                        cur_raw_body,
                        cur_non_dep,
                    } => {
                        let _ = ensure_sort(env, tc, ret_ty)?;
                        let cur_inst_val =
                            instantiate_with_fwd_fvars(&mut tc.pool, cur_raw_val, &fvars_fwd);
                        stack.push(InferFrame::LetVal {
                            orig_e,
                            saved_ctx_len,
                            binders,
                            fvars_fwd,
                            cur_name,
                            cur_inst_ty,
                            cur_inst_val,
                            cur_raw_body,
                            cur_non_dep,
                        });
                        state = InferState::Enter(cur_inst_val);
                    }

                    InferFrame::LetVal {
                        orig_e,
                        saved_ctx_len,
                        mut binders,
                        mut fvars_fwd,
                        cur_name,
                        cur_inst_ty,
                        cur_inst_val,
                        cur_raw_body,
                        cur_non_dep,
                    } => {
                        if !defeq::is_def_eq(env, tc, ret_ty, cur_inst_ty)? {
                            return Err(KernelError::new(
                                "LET_TYPE_MISMATCH",
                                "let value type is not definitionally equal to declared type",
                            ));
                        }
                        let fv =
                            tc.local_ctx
                                .push_let(cur_inst_ty, cur_inst_val, BinderInfo::Default);
                        binders.push(LetBinderRec {
                            name: cur_name,
                            inst_ty: cur_inst_ty,
                            inst_val: cur_inst_val,
                            non_dep: cur_non_dep,
                            fv,
                        });
                        fvars_fwd.push(tc.pool.mk_fvar(fv));

                        let next_clean = tc.pool.strip_mdata(cur_raw_body);
                        let next_hot = tc.pool.get_expr(next_clean).ok_or_else(|| {
                            KernelError::new("INVALID_EXPR", "LetE body out of bounds")
                        })?;
                        if next_hot.tag == ExprTag::LetE {
                            let next_raw_ty = ExprId(next_hot.a);
                            let next_inst_ty =
                                instantiate_with_fwd_fvars(&mut tc.pool, next_raw_ty, &fvars_fwd);
                            let next_raw_val = ExprId(next_hot.b);
                            let next_raw_body = ExprId(next_hot.c);
                            let next_non_dep = (next_hot.flags & expr_flags::NON_DEP_LET) != 0;
                            stack.push(InferFrame::LetTy {
                                orig_e,
                                saved_ctx_len,
                                binders,
                                fvars_fwd,
                                cur_name: NameId::ANONYMOUS,
                                cur_inst_ty: next_inst_ty,
                                cur_raw_val: next_raw_val,
                                cur_raw_body: next_raw_body,
                                cur_non_dep: next_non_dep,
                            });
                            state = InferState::Enter(next_inst_ty);
                        } else {
                            let inst_body =
                                instantiate_with_fwd_fvars(&mut tc.pool, cur_raw_body, &fvars_fwd);
                            stack.push(InferFrame::LetBody {
                                orig_e,
                                saved_ctx_len,
                                binders,
                            });
                            state = InferState::Enter(inst_body);
                        }
                    }

                    InferFrame::LetBody {
                        orig_e,
                        saved_ctx_len,
                        binders,
                    } => {
                        tc.local_ctx.pop_to(saved_ctx_len);
                        let mut acc = ret_ty;
                        let has_fvar = tc
                            .pool
                            .get_expr(acc)
                            .is_some_and(|h| (h.flags & expr_flags::HAS_FVAR) != 0);
                        if has_fvar {
                            let mut present_fvs = collect_present_fvars(&tc.pool, acc);
                            for b in binders.iter().rev() {
                                if !present_fvs.contains(&b.fv) {
                                    continue;
                                }
                                let abs = tc.pool.abstract_fvar(acc, b.fv);
                                if abs != acc {
                                    acc = tc.pool.mk_let(
                                        b.name,
                                        b.inst_ty,
                                        b.inst_val,
                                        abs,
                                        b.non_dep,
                                    );
                                    collect_present_fvars_into(&tc.pool, b.inst_ty, &mut present_fvs);
                                    collect_present_fvars_into(&tc.pool, b.inst_val, &mut present_fvs);
                                }
                            }
                        }
                        tc.scratch.infer_cache.insert(orig_e.0, acc.0);
                        state = InferState::Return(acc);
                    }
                }
            }
        }
    }
}

fn collect_present_fvars(pool: &ExprPool<'_>, root: ExprId) -> FxHashSet<FVarId> {
    let mut set = FxHashSet::default();
    collect_present_fvars_into(pool, root, &mut set);
    set
}

fn collect_present_fvars_into(
    pool: &ExprPool<'_>,
    root: ExprId,
    out: &mut FxHashSet<FVarId>,
) {
    let Some(rhot) = pool.get_expr(root) else {
        return;
    };
    if (rhot.flags & expr_flags::HAS_FVAR) == 0 {
        return;
    }
    let mut visited = FxHashSet::default();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(hot) = pool.get_expr(id) else {
            continue;
        };
        if (hot.flags & expr_flags::HAS_FVAR) == 0 {
            continue;
        }
        match hot.tag {
            ExprTag::FVar => {
                out.insert(FVarId(hot.a));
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
                other => format!("{other:?}(args={nargs})"),
            };
        }
    }
    format!("DeepApp(args>={nargs})")
}

/// Abstract a telescope of `FVarId`s `[fv_0, ..., fv_{k-1}]` (`fv_0` = outermost, `fv_{k-1}` = innermost)
/// into `BVar(depth + k - 1 - i)` in a single iterative DAG-memoized traversal.
fn abstract_fvar_telescope(pool: &mut ExprPool<'_>, expr: ExprId, fvars: &[FVarId]) -> ExprId {
    if fvars.is_empty() {
        return expr;
    }
    if fvars.len() == 1 {
        return pool.abstract_fvar(expr, fvars[0]);
    }
    let root_hot = match pool.get_expr(expr) {
        Some(h) => h,
        None => return expr,
    };
    if (root_hot.flags & expr_flags::HAS_FVAR) == 0 {
        return expr;
    }

    let k = fvars.len() as u32;
    let mut map: FxHashMap<FVarId, u32> = FxHashMap::with_capacity_and_hasher(fvars.len(), Default::default());
    for (i, &fv) in fvars.iter().enumerate() {
        map.insert(fv, k - 1 - (i as u32));
    }

    if root_hot.tag == ExprTag::FVar {
        return match map.get(&FVarId(root_hot.a)) {
            Some(&rel) => pool.mk_bvar(rel),
            None => expr,
        };
    }

    enum Task {
        Enter(ExprId, u32),
        Finish {
            orig: ExprId,
            depth: u32,
            hot: ExprHot,
        },
    }

    let mut memo: FxHashMap<(ExprId, u32), ExprId> = FxHashMap::default();
    let mut stack = vec![Task::Enter(expr, 0)];

    while let Some(task) = stack.pop() {
        match task {
            Task::Enter(id, depth) => {
                if memo.contains_key(&(id, depth)) {
                    continue;
                }
                let hot = pool.get_expr(id).expect("ExprId out of bounds");
                if (hot.flags & expr_flags::HAS_FVAR) == 0 {
                    memo.insert((id, depth), id);
                    continue;
                }
                match hot.tag {
                    ExprTag::FVar => {
                        let res = match map.get(&FVarId(hot.a)) {
                            Some(&rel) => pool.mk_bvar(depth + rel),
                            None => id,
                        };
                        memo.insert((id, depth), res);
                    }
                    ExprTag::BVar | ExprTag::Sort | ExprTag::Const | ExprTag::LitNat
                    | ExprTag::LitStr => {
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
                            let non_dep = (hot.flags & expr_flags::NON_DEP_LET) != 0;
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

    memo[&(expr, 0)]
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::intern::GlobalArena;
    use crate::types::LevelNode;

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

        // Registered Nat & String: LitNat : Nat, LitStr : String
        let arena = finalize_arena(
            arena,
            vec![
                Decl::Axiom { name: n_nat, level_params: Box::new([]), ty: sort1, is_unsafe: false },
                Decl::Axiom { name: n_str, level_params: Box::new([]), ty: sort1, is_unsafe: false },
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
}
