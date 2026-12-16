use super::*;

#[inline]
pub(crate) fn compute_env_len(tc: &TcState<'_>, env: EnvId) -> u32 {
    if env == EMPTY_ENV {
        0
    } else {
        tc.nbe.get_env(env).len
    }
}

#[inline]
pub(super) fn push_env_capped_to_val_buf(
    tc: &mut TcState<'_>,
    mut env: EnvId,
    cap: usize,
) -> ValSliceRef {
    if env == EMPTY_ENV || cap == 0 {
        return EMPTY_VAL_SLICE;
    }
    let start = u32::try_from(tc.scratch.val_buf.len()).expect("ScratchArena::val_buf overflow");
    let mut pushed = 0usize;
    while env != EMPTY_ENV && pushed < cap {
        let node = *tc.nbe.get_env(env);
        tc.scratch.val_buf.push(node.val);
        env = node.prev;
        pushed += 1;
    }
    let len = u32::try_from(pushed).expect("ValSliceRef length overflow");
    if len == 0 {
        EMPTY_VAL_SLICE
    } else {
        ValSliceRef { start, len }
    }
}

// ============================================================================
// Iterative Readback (`NbeVal` -> `ExprId`, zero OS stack recursion)
// ============================================================================

#[derive(Copy, Clone, Debug)]
pub(super) enum RbHead {
    Fixed(ExprId),
    Proj {
        struct_name: NameId,
        field_idx: u32,
        struct_val: ValId,
    },
}

#[derive(Copy, Clone, Debug)]
pub(super) enum RbTask {
    Enter(ValId),
    FinishApp {
        val_id: ValId,
        head: RbHead,
        spine_vals: ValSliceRef,
    },
    FinishClosure {
        val_id: ValId,
        expr: ExprId,
        env_vals: ValSliceRef,
        lsubst: LevelSubstId,
    },
}

#[derive(Debug)]
pub(crate) struct ReadbackScratch {
    stack: Vec<RbTask>,
    memo: FxHashMap<ValId, ExprId>,
}

impl ReadbackScratch {
    pub(crate) fn new() -> Self {
        Self {
            stack: Vec::with_capacity(64),
            memo: FxHashMap::default(),
        }
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        self.stack.clear();
        self.memo.clear();
    }

    pub(crate) fn shrink_if_bloated(&mut self) {
        if self.stack.capacity() > 16_384 {
            self.stack.clear();
            self.stack.shrink_to(1_024);
        }
        if self.memo.capacity() > 8_192 {
            self.memo = FxHashMap::default();
        }
    }
}

/// Maximum number of weak `ValId -> ExprId` entries retained across
/// `try_canonical_readback_pair` calls between GC cycles. Once reached,
/// uncached pairs bail out cleanly instead of clearing and thrashing on
/// giant closure DAGs.
pub(crate) const CANONICAL_READBACK_MEMO_CAP: usize = 65_536;

/// Per-call stack-pop budget for bounded canonical readback so adversarial
/// wide-fanout DAGs cannot stall even before `memo_cap` is reached.
const CANONICAL_READBACK_MAX_STEPS: usize = 262_144;

/// Reify related closures without repeatedly traversing their shared environments.
/// Memoized expressions remain definitionally equal after in-place thunk forcing;
/// callers must clear this weak handle memo on GC and at the end of the session.
///
/// Returns `Ok(None)` without discarding previously completed entries when reifying
/// `(v1, v2)` would exceed `memo_cap` or the per-call traversal step budget.
pub(crate) fn try_canonical_readback_pair(
    tc: &mut TcState<'_>,
    v1: ValId,
    v2: ValId,
    rs: &mut ReadbackScratch,
    memo_cap: usize,
) -> Result<Option<(ExprId, ExprId)>, KernelError> {
    if let (Some(&e1), Some(&e2)) = (rs.memo.get(&v1), rs.memo.get(&v2)) {
        return Ok(Some((e1, e2)));
    }
    if rs.memo.len() >= memo_cap {
        return Ok(None);
    }
    let mark = tc.scratch.val_buf.len();
    let mut steps_left = CANONICAL_READBACK_MAX_STEPS;
    let res = match readback_val_inner_bounded(tc, v1, rs, Some((memo_cap, &mut steps_left))) {
        Ok(Some(e1)) => match readback_val_inner_bounded(
            tc,
            v2,
            rs,
            Some((memo_cap, &mut steps_left)),
        ) {
            Ok(Some(e2)) => Ok(Some((e1, e2))),
            Ok(None) => Ok(None),
            Err(err) => Err(err),
        },
        Ok(None) => Ok(None),
        Err(err) => Err(err),
    };
    rs.stack.clear();
    tc.scratch.val_buf.truncate(mark);
    res
}

pub(super) fn readback_val<'a>(
    _env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    root_val: ValId,
) -> Result<ExprId, KernelError> {
    match *tc.nbe.get_val(root_val) {
        NbeVal::Sort(lvl) => return Ok(tc.pool.mk_sort(lvl)),
        NbeVal::LitNatSmall(n) => return Ok(tc.pool.mk_nat_u64(n)),
        NbeVal::LitNatBig(idx) => {
            return Ok(tc.pool.mk_nat_big(&tc.scratch.big_nats[idx as usize]));
        }
        NbeVal::LitStr(expr) => return Ok(expr),
        NbeVal::ConstLazy {
            name,
            levels,
            spine,
        }
        | NbeVal::MemoConst {
            name,
            levels,
            spine,
            ..
        } if spine == EMPTY_SPINE => {
            let ls_view = tc.scratch.nbe_levels.get_levels(levels);
            return Ok(tc.pool.mk_const(name, ls_view.as_slice()));
        }
        NbeVal::NeutralFVar { fvar, spine } if spine == EMPTY_SPINE => {
            return Ok(tc.pool.mk_fvar(fvar));
        }
        NbeVal::NeutralBVar { idx, spine } if spine == EMPTY_SPINE => {
            return Ok(tc.pool.mk_bvar(idx));
        }
        NbeVal::Lam {
            expr, env, lsubst, ..
        }
        | NbeVal::Pi { expr, env, lsubst }
            if env == EMPTY_ENV && lsubst.is_empty() =>
        {
            return Ok(expr);
        }
        NbeVal::Lam { .. } | NbeVal::Pi { .. } | NbeVal::ConstLazy { .. } | NbeVal::MemoConst { .. } | NbeVal::NeutralFVar { .. } | NbeVal::NeutralBVar { .. } | NbeVal::NeutralProj { .. } | NbeVal::Thunk { .. } => {}
    }

    let val_mark = tc.scratch.val_buf.len();
    let mut rs = tc.scratch.take_rb_scratch();
    let res = readback_val_inner(tc, root_val, &mut rs);
    tc.scratch.return_rb_scratch(rs);
    tc.scratch.val_buf.truncate(val_mark);
    res
}

#[inline]
pub(super) fn is_trivial_readback_atom(val: &NbeVal) -> bool {
    matches!(
        *val,
        NbeVal::Sort(_)
            | NbeVal::LitNatSmall(_)
            | NbeVal::LitNatBig(_)
            | NbeVal::LitStr(_)
            | NbeVal::ConstLazy {
                spine: EMPTY_SPINE,
                ..
            }
            | NbeVal::MemoConst {
                spine: EMPTY_SPINE,
                ..
            }
            | NbeVal::NeutralFVar {
                spine: EMPTY_SPINE,
                ..
            }
            | NbeVal::NeutralBVar {
                spine: EMPTY_SPINE,
                ..
            }
    )
}

#[cold]
#[inline(never)]
pub(super) fn readback_val_with_closed_harvest<'a>(
    tc: &mut TcState<'a>,
    root_val: ValId,
    closed_memo: &GenMap<DeltaKey, ValId>,
) -> Result<ExprId, KernelError> {
    let val_mark = tc.scratch.val_buf.len();
    let mut rs = tc.scratch.take_rb_scratch();
    let res = match readback_val_inner(tc, root_val, &mut rs) {
        Ok(res) => {
            let mut harvested = 0usize;
            for (&key, &vid) in closed_memo.entries_current() {
                if key.mode != DeltaMode::Full {
                    continue;
                }
                if !matches!(
                    *tc.nbe.get_val(vid),
                    NbeVal::ConstLazy { .. } | NbeVal::MemoConst { .. }
                ) {
                    continue;
                }
                let expr = ExprId(key.id);
                if tc.scratch.whnf_cache.contains_key(&expr.0) {
                    continue;
                }
                let Some(hot) = tc.pool.get_expr(expr) else {
                    continue;
                };
                if hot.tag != ExprTag::App
                    || hot.loose_bvar_range != 0
                    || (hot.flags & (expr_flags::HAS_LEVEL_PARAM | expr_flags::HAS_FVAR)) != 0
                {
                    continue;
                }
                if let Some(res_e) = try_readback_shallow_from_memo(tc, vid, &rs.memo) {
                    if res_e != expr {
                        tc.scratch.whnf_cache.insert(expr.0, res_e.0);
                        harvested += 1;
                        if harvested >= 4_096 {
                            break;
                        }
                    }
                }
            }
            Ok(res)
        }
        Err(err) => Err(err),
    };
    tc.scratch.return_rb_scratch(rs);
    tc.scratch.val_buf.truncate(val_mark);
    res
}

/// Zero-recursion O(1) materialization of `vid` when `vid` itself or all of its immediate
/// `ConstLazy`/`MemoConst` spine arguments are already present in `memo` (or trivial atoms).
pub(super) fn try_readback_shallow_from_memo<'a>(
    tc: &mut TcState<'a>,
    vid: ValId,
    memo: &FxHashMap<ValId, ExprId>,
) -> Option<ExprId> {
    if let Some(&e) = memo.get(&vid) {
        return Some(e);
    }
    match *tc.nbe.get_val(vid) {
        NbeVal::Sort(lvl) => Some(tc.pool.mk_sort(lvl)),
        NbeVal::LitNatSmall(n) => Some(tc.pool.mk_nat_u64(n)),
        NbeVal::LitStr(expr) => Some(expr),
        NbeVal::ConstLazy {
            name,
            levels,
            spine,
        }
        | NbeVal::MemoConst {
            name,
            levels,
            spine,
            ..
        } => {
            if spine == EMPTY_SPINE {
                let ls_view = tc.scratch.nbe_levels.get_levels(levels);
                return Some(tc.pool.mk_const(name, ls_view.as_slice()));
            }
            let sp_mark = tc.scratch.val_buf.len();
            let mut cur = spine;
            let mut all_ready = true;
            while cur != EMPTY_SPINE {
                let node = *tc.nbe.get_spine(cur);
                let arg = node.arg;
                let ready = memo.contains_key(&arg)
                    || matches!(
                        *tc.nbe.get_val(arg),
                        NbeVal::Sort(_)
                            | NbeVal::LitNatSmall(_)
                            | NbeVal::LitStr(_)
                            | NbeVal::ConstLazy {
                                spine: EMPTY_SPINE,
                                ..
                            }
                            | NbeVal::MemoConst {
                                spine: EMPTY_SPINE,
                                ..
                            }
                            | NbeVal::Thunk {
                                env: EMPTY_ENV,
                                lsubst: EMPTY_LEVEL_SUBST,
                                ..
                            }
                    );
                if !ready {
                    all_ready = false;
                    break;
                }
                tc.scratch.val_buf.push(arg);
                cur = node.prev;
            }
            if !all_ready {
                tc.scratch.val_buf.truncate(sp_mark);
                return None;
            }
            let ls_view = tc.scratch.nbe_levels.get_levels(levels);
            let mut acc = tc.pool.mk_const(name, ls_view.as_slice());
            let sp_end = tc.scratch.val_buf.len();
            for i in sp_mark..sp_end {
                let arg = tc.scratch.val_buf[i];
                let arg_e = if let Some(&e) = memo.get(&arg) {
                    e
                } else {
                    match *tc.nbe.get_val(arg) {
                        NbeVal::Sort(lvl) => tc.pool.mk_sort(lvl),
                        NbeVal::LitNatSmall(n) => tc.pool.mk_nat_u64(n),
                        NbeVal::LitStr(expr) => expr,
                        NbeVal::ConstLazy {
                            name: cn,
                            levels: cl,
                            spine: EMPTY_SPINE,
                        }
                        | NbeVal::MemoConst {
                            name: cn,
                            levels: cl,
                            spine: EMPTY_SPINE,
                            ..
                        } => {
                            let cl_view = tc.scratch.nbe_levels.get_levels(cl);
                            tc.pool.mk_const(cn, cl_view.as_slice())
                        }
                        NbeVal::Thunk {
                            expr,
                            env: EMPTY_ENV,
                            lsubst: EMPTY_LEVEL_SUBST,
                            ..
                        } => expr,
                        NbeVal::Lam { .. } | NbeVal::Pi { .. } | NbeVal::ConstLazy { .. } | NbeVal::MemoConst { .. } | NbeVal::NeutralFVar { .. } | NbeVal::NeutralBVar { .. } | NbeVal::NeutralProj { .. } | NbeVal::LitNatBig(_) | NbeVal::Thunk { .. } => unreachable!("verified ready above"),
                    }
                };
                acc = tc.pool.mk_app(acc, arg_e);
            }
            tc.scratch.val_buf.truncate(sp_mark);
            Some(acc)
        }
        NbeVal::Lam { .. } | NbeVal::Pi { .. } | NbeVal::NeutralFVar { .. } | NbeVal::NeutralBVar { .. } | NbeVal::NeutralProj { .. } | NbeVal::LitNatBig(_) | NbeVal::Thunk { .. } => None,
    }
}

pub(super) fn readback_val_inner<'a>(
    tc: &mut TcState<'a>,
    root_val: ValId,
    rs: &mut ReadbackScratch,
) -> Result<ExprId, KernelError> {
    match readback_val_inner_bounded(tc, root_val, rs, None)? {
        Some(expr) => Ok(expr),
        None => unreachable!("unbounded readback cannot exhaust budget"),
    }
}

fn readback_val_inner_bounded<'a>(
    tc: &mut TcState<'a>,
    root_val: ValId,
    rs: &mut ReadbackScratch,
    mut budget: Option<(usize, &mut usize)>,
) -> Result<Option<ExprId>, KernelError> {
    if let Some(&e) = rs.memo.get(&root_val) {
        return Ok(Some(e));
    }
    let stack = &mut rs.stack;
    let memo = &mut rs.memo;
    stack.clear();
    stack.push(RbTask::Enter(root_val));

    while let Some(task) = stack.pop() {
        if let Some((memo_cap, ref mut steps_left)) = budget {
            if **steps_left == 0 || memo.len() >= memo_cap {
                stack.clear();
                return Ok(None);
            }
            **steps_left -= 1;
        }
        match task {
            RbTask::Enter(vid) => {
                if memo.contains_key(&vid) {
                    continue;
                }
                match *tc.nbe.get_val(vid) {
                    NbeVal::Sort(lvl) => {
                        let e = tc.pool.mk_sort(lvl);
                        memo.insert(vid, e);
                    }
                    NbeVal::LitNatSmall(n) => {
                        let e = tc.pool.mk_nat_u64(n);
                        memo.insert(vid, e);
                    }
                    NbeVal::LitNatBig(idx) => {
                        let e = tc.pool.mk_nat_big(&tc.scratch.big_nats[idx as usize]);
                        memo.insert(vid, e);
                    }
                    NbeVal::LitStr(expr) => {
                        memo.insert(vid, expr);
                    }
                    NbeVal::ConstLazy {
                        name,
                        levels,
                        spine,
                    }
                    | NbeVal::MemoConst {
                        name,
                        levels,
                        spine,
                        ..
                    } => {
                        let ls_view = tc.scratch.nbe_levels.get_levels(levels);
                        let head_e = tc.pool.mk_const(name, ls_view.as_slice());
                        if spine == EMPTY_SPINE {
                            memo.insert(vid, head_e);
                        } else {
                            let spine_vals = push_spine_to_val_buf(tc, spine);
                            stack.push(RbTask::FinishApp {
                                val_id: vid,
                                head: RbHead::Fixed(head_e),
                                spine_vals,
                            });
                            for &sv in get_val_slice(&tc.scratch.val_buf, spine_vals).iter().rev() {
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
                            let spine_vals = push_spine_to_val_buf(tc, spine);
                            stack.push(RbTask::FinishApp {
                                val_id: vid,
                                head: RbHead::Fixed(head_e),
                                spine_vals,
                            });
                            for &sv in get_val_slice(&tc.scratch.val_buf, spine_vals).iter().rev() {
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
                            let spine_vals = push_spine_to_val_buf(tc, spine);
                            stack.push(RbTask::FinishApp {
                                val_id: vid,
                                head: RbHead::Fixed(head_e),
                                spine_vals,
                            });
                            for &sv in get_val_slice(&tc.scratch.val_buf, spine_vals).iter().rev() {
                                if !memo.contains_key(&sv) {
                                    stack.push(RbTask::Enter(sv));
                                }
                            }
                        }
                    }
                    NbeVal::NeutralProj { struct_name, field_idx, pair } => {
                        let NbeSpine { arg: struct_val, prev: spine } = *tc.nbe.get_spine(pair);
                        let spine_vals = push_spine_to_val_buf(tc, spine);
                        stack.push(RbTask::FinishApp {
                            val_id: vid,
                            head: RbHead::Proj {
                                struct_name,
                                field_idx,
                                struct_val,
                            },
                            spine_vals,
                        });
                        for &sv in get_val_slice(&tc.scratch.val_buf, spine_vals).iter().rev() {
                            if !memo.contains_key(&sv) {
                                stack.push(RbTask::Enter(sv));
                            }
                        }
                        if !memo.contains_key(&struct_val) {
                            stack.push(RbTask::Enter(struct_val));
                        }
                    }
                    value @ (NbeVal::Lam { expr, env, lsubst }
                    | NbeVal::Pi { expr, env, lsubst }
                    | NbeVal::Thunk { expr, env, lsubst, .. }) => {
                        let hot = tc.pool.get_expr(expr).ok_or_else(|| {
                            KernelError::new("INVALID_EXPR", format!("ExprId({}) out of bounds", expr.0))
                        })?;
                        if !matches!(value, NbeVal::Thunk { .. }) {
                            let tag = if matches!(value, NbeVal::Lam { .. }) {
                                ExprTag::Lam
                            } else {
                                ExprTag::ForallE
                            };
                            if hot.tag != tag
                                || tc.pool.get_expr(ExprId(hot.a)).is_none()
                                || tc.pool.get_expr(ExprId(hot.b)).is_none()
                            {
                                return Err(KernelError::new(
                                    "INVALID_EXPR",
                                    "invalid binder or child in closure readback",
                                ));
                            }
                        }
                        // The root range includes the domain and discounts the
                        // innermost variable of the body. Saturation means the
                        // exact range is unknown, so keep the full chain.
                        let needed = match hot.loose_bvar_range {
                            u16::MAX => usize::MAX,
                            n => n as usize,
                        };
                        let env_vals = push_env_capped_to_val_buf(tc, env, needed);
                        if env_vals.len == 0 {
                            let e1 = subst_expr_with_id(
                                &mut tc.pool,
                                &tc.scratch.nbe_levels,
                                expr,
                                lsubst,
                            );
                            memo.insert(vid, e1);
                        } else {
                            stack.push(RbTask::FinishClosure {
                                val_id: vid,
                                expr,
                                env_vals,
                                lsubst,
                            });
                            // Schedule only known live entries, keeping the full
                            // slice for de Bruijn indexing and partial environments.
                            // For long environments, a previous full substitution can
                            // supply the exact mask beyond the arena's low 14 bits.
                            use crate::arena::intern::expr_uses;
                            let values = get_val_slice(&tc.scratch.val_buf, env_vals);
                            let uses = tc.pool.arena().get_expr_uses(expr);
                            let slots = if uses & expr_uses::HIGH == 0 && values.len() <= 14 {
                                Some(u32::from(uses & ((1u16 << values.len()) - 1)))
                            } else {
                                tc.pool.closure_slots(expr, values.len())
                            };
                            if let Some(mut mask) = slots {
                                while mask != 0 {
                                    let i = mask.ilog2();
                                    let ev = values[i as usize];
                                    if !memo.contains_key(&ev) {
                                        stack.push(RbTask::Enter(ev));
                                    }
                                    mask ^= 1 << i;
                                }
                            } else {
                                for &ev in values.iter().rev() {
                                    if !memo.contains_key(&ev) {
                                        stack.push(RbTask::Enter(ev));
                                    }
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
                let s_start = spine_vals.start as usize;
                let s_end = s_start + spine_vals.len as usize;
                for i in s_start..s_end {
                    let sv = tc.scratch.val_buf[i];
                    let ae = memo[&sv];
                    acc = tc.pool.mk_app(acc, ae);
                }
                pop_val_slice(&mut tc.scratch.val_buf, spine_vals);
                memo.insert(val_id, acc);
            }

            RbTask::FinishClosure {
                val_id,
                expr,
                env_vals,
                lsubst,
            } => {
                let values = get_val_slice(&tc.scratch.val_buf, env_vals);
                // Do both substitutions on the original syntax. Captured
                // arguments can be lifted, but never receive these levels.
                let resolve = |i: usize| memo.get(&values[i]).copied();
                let res = if lsubst.is_empty()
                    || tc.pool.get_expr(expr).is_some_and(|h| {
                        h.flags & expr_flags::HAS_LEVEL_PARAM == 0
                    })
                {
                    tc.pool.try_instantiate_from(expr, values.len(), resolve)
                } else {
                    let store = &tc.scratch.nbe_levels;
                    let (lp, la) = store.get_subst(lsubst);
                    let args = store.get_levels(la);
                    with_name_slice_from_levels(store, lp, |params| {
                        tc.pool.try_instantiate_closure(
                            expr, values.len(), resolve, params, args.as_slice(),
                        )
                    })
                }
                .ok_or_else(|| {
                    KernelError::new("INVALID_EXPR", "out-of-bounds ExprId in closure readback")
                });
                pop_val_slice(&mut tc.scratch.val_buf, env_vals);
                memo.insert(val_id, res?);
            }
        }
    }

    Ok(Some(memo[&root_val]))
}

pub(super) fn subst_expr_with_id(
    pool: &mut ExprPool<'_>,
    store: &NbeLevelStore,
    expr: ExprId,
    lsubst: LevelSubstId,
) -> ExprId {
    if lsubst.is_empty() {
        return expr;
    }
    if pool
        .get_expr(expr)
        .is_some_and(|h| (h.flags & expr_flags::HAS_LEVEL_PARAM) == 0)
    {
        return expr;
    }
    let (lp, la) = store.get_subst(lsubst);
    let a_view = store.get_levels(la);
    let a_slice = a_view.as_slice();
    with_name_slice_from_levels(store, lp, |params| pool.subst_levels(expr, params, a_slice))
}

// ============================================================================
// Shared Crate-Internal Helpers for `defeq.rs` / `infer.rs`
// ============================================================================

/// Iteratively unwrap an `App` spine (stripping `MData`), appending `[a_0, ..., a_{k-1}]` to `out`
/// and returning `head`. Truncates `out` back to its prior length on error.
pub(crate) fn unwrap_app_spine_into(
    pool: &ExprPool<'_>,
    root: ExprId,
    out: &mut Vec<ExprId>,
) -> Result<ExprId, KernelError> {
    let mark = out.len();
    let mut cur = pool.strip_mdata(root);
    let max_steps = pool.arena().expr_hot.len() + pool.scratch_len() + 4;
    for _ in 0..max_steps {
        let Some(hot) = pool.get_expr(cur) else {
            out.truncate(mark);
            return Err(KernelError::new(
                "INVALID_EXPR",
                format!("ExprId({}) out of bounds", cur.0),
            ));
        };
        if hot.tag == ExprTag::App {
            out.push(ExprId(hot.b));
            cur = pool.strip_mdata(ExprId(hot.a));
        } else {
            out[mark..].reverse();
            return Ok(cur);
        }
    }
    out.truncate(mark);
    Err(KernelError::new("INVALID_EXPR", "cyclic App spine"))
}

/// Expand a `LitStr` expression by Unicode scalar values (`str::chars()`) into:
/// `String.ofList (List.cons.{0} Char (Char.ofNat (LitNat codepoint)) ... (List.nil.{0} Char))`.
///
/// Validates companion declaration types (`Char.ofNat : Nat -> Char`, `String.ofList`/`String.mk : List.{0} Char -> String`,
/// and canonical `List.nil`/`List.cons`/`Char` inductive metadata) before synthesizing the expansion so a forged
/// declaration cannot inject an ill-typed term during WHNF/defeq reduction.
pub(crate) fn expand_lit_str<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    str_expr: ExprId,
) -> Option<ExprId> {
    let s = tc.pool.get_str(str_expr)?;
    let codepoints: Vec<u32> = s.chars().map(|c| c as u32).collect();

    let nat_n = env.well_known.nat?;
    let str_n = env.well_known.string?;
    let list_n = env.well_known.list?;
    let char_n = env.well_known.char_?;
    let char_of_nat_n = env.well_known.char_of_nat?;
    let list_nil_n = env.well_known.list_nil?;
    let list_cons_n = env.well_known.list_cons?;

    let is_const_no_lvls = |pool: &crate::kernel::expr_pool::ExprPool<'_>, e: ExprId, n: NameId| {
        matches!(
            pool.get_expr(pool.strip_mdata(e)),
            Some(h) if h.tag == ExprTag::Const && NameId(h.a) == n && h.c == 0
        )
    };

    // Validate `Char`, `List.nil`, `List.cons`, and `Char.ofNat : Nat -> Char`.
    let char_ok = env
        .get_registered(tc.decl_cutoff, char_n)
        .is_some_and(|d| match env.arena.get_decl(d) {
            Decl::Inductive(ci) => {
                !ci.is_unsafe
                    && ci.level_params.is_empty()
                    && ci.num_params == 0
                    && ci.num_indices == 0
                    && ci.ctors.len() == 1
            }
            Decl::Axiom {
                level_params,
                is_unsafe,
                ..
            } => !*is_unsafe && level_params.is_empty(),
            Decl::Definition { .. }
            | Decl::Theorem { .. }
            | Decl::Opaque { .. }
            | Decl::Quot { .. }
            | Decl::Constructor(_)
            | Decl::Recursor(_) => false,
        });
    let nil_ok = env
        .get_registered(tc.decl_cutoff, list_nil_n)
        .is_some_and(|d| match env.arena.get_decl(d) {
            Decl::Constructor(c) => {
                !c.is_unsafe && c.indep_ind == list_n && c.num_params == 1 && c.num_fields == 0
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
            | Decl::Inductive(_)
            | Decl::Recursor(_) => false,
        });
    let cons_ok = env
        .get_registered(tc.decl_cutoff, list_cons_n)
        .is_some_and(|d| match env.arena.get_decl(d) {
            Decl::Constructor(c) => {
                !c.is_unsafe && c.indep_ind == list_n && c.num_params == 1 && c.num_fields == 2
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
            | Decl::Inductive(_)
            | Decl::Recursor(_) => false,
        });
    let decl_ty = |d: &Decl| -> ExprId {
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
    };
    let char_of_nat_ok = env
        .get_registered(tc.decl_cutoff, char_of_nat_n)
        .is_some_and(|d| {
            let ty = tc.pool.strip_mdata(decl_ty(env.arena.get_decl(d)));
            tc.pool
                .get_expr(ty)
                .filter(|h| h.tag == ExprTag::ForallE)
                .is_some_and(|fh| {
                    is_const_no_lvls(&tc.pool, ExprId(fh.a), nat_n)
                        && is_const_no_lvls(&tc.pool, ExprId(fh.b), char_n)
                })
        });
    if !char_ok || !nil_ok || !cons_ok || !char_of_nat_ok {
        return None;
    }

    let check_str_ctor_ty =
        |pool: &mut crate::kernel::expr_pool::ExprPool<'_>, did: crate::types::DeclId| -> bool {
            let ty = pool.strip_mdata(decl_ty(env.arena.get_decl(did)));
        let Some(fh) = pool.get_expr(ty).filter(|h| h.tag == ExprTag::ForallE) else {
            return false;
        };
        if !is_const_no_lvls(pool, ExprId(fh.b), str_n) {
            return false;
        }
        let dom = pool.strip_mdata(ExprId(fh.a));
        let Some(ah) = pool.get_expr(dom).filter(|h| h.tag == ExprTag::App) else {
            return false;
        };
        let lhead = pool.strip_mdata(ExprId(ah.a));
        let list_ok = matches!(
            pool.get_expr(lhead),
            Some(lh) if lh.tag == ExprTag::Const && NameId(lh.a) == list_n && lh.c == 1
        ) && pool
            .get_const_levels(lhead)
            .and_then(|ls| ls.first().copied())
            .is_some_and(|lvl| pool.levels.is_zero(lvl));
        list_ok && is_const_no_lvls(pool, ExprId(ah.b), char_n)
    };

    let str_ctor_fn = match env.well_known.string_of_list {
        Some(n)
            if env
                .get_registered(tc.decl_cutoff, n)
                .is_some_and(|did| check_str_ctor_ty(&mut tc.pool, did)) =>
        {
            n
        }
        _ => match env.well_known.string_mk {
            Some(n)
                if env
                    .get_registered(tc.decl_cutoff, n)
                    .is_some_and(|did| check_str_ctor_ty(&mut tc.pool, did)) =>
            {
                n
            }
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
