use super::*;

pub(super) fn try_lit_nat_val_vs_val(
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
        NbeVal::Sort(_) | NbeVal::Lam { .. } | NbeVal::Pi { .. } | NbeVal::ConstLazy { .. } | NbeVal::MemoConst { .. } | NbeVal::NeutralFVar { .. } | NbeVal::NeutralBVar { .. } | NbeVal::NeutralProj { .. } | NbeVal::LitStr(_) | NbeVal::Thunk { .. } => return None,
    }
    let mut peeled = false;
    while let NbeVal::ConstLazy {
        name,
        levels,
        spine,
    } = *tc.nbe.get_val(other)
    {
        if levels == whnf::EMPTY_LEVEL_SLICE
            && spine == EMPTY_SPINE
            && Some(name) == env.well_known.nat_zero
            && env.is_registered(tc.decl_cutoff, name)
        {
            let is_zero = match small {
                Some(n) => n == 0,
                None => false,
            };
            return Some(DefEqValState::Return(is_zero));
        }
        if levels == whnf::EMPTY_LEVEL_SLICE
            && spine != EMPTY_SPINE
            && Some(name) == env.well_known.nat_succ
            && env.is_registered(tc.decl_cutoff, name)
        {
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
            let b = big?;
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

pub(super) fn enter_lam_eta_val<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    lam_copy: NbeVal,
    other_val: ValId,
    stack: &mut Vec<DefEqValFrame>,
) -> Result<DefEqValState, KernelError> {
    let NbeVal::Lam {
        expr: lam_expr,
        env: env1,
        lsubst: ls1,
    } = lam_copy
    else {
        return Ok(DefEqValState::Return(false));
    };
    let Some(lhot) = tc.pool.get_expr(lam_expr) else {
        return Ok(DefEqValState::Return(false));
    };
    if lhot.tag != ExprTag::Lam {
        return Ok(DefEqValState::Return(false));
    }
    let body1 = ExprId(lhot.b);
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
    let dom1_val = whnf::intern_thunk_with_env(env, tc, dom1_raw, env1, env1_len, ls1)?;
    let dom2_val = whnf::intern_expr_to_val(env, tc, dom2_expr)?;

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
        let lhs = match whnf::intern_thunk_with_env(env, tc, body1, next_env, env1_len + 1, ls1) {
            Ok(v) => v,
            Err(e) => {
                tc.local_ctx.pop_to(saved_len);
                return Err(e);
            }
        };
        let rhs = match whnf::apply_val_to_arg_intern(tc, other_val, fv_val) {
            Some(v) => v,
            None => {
                let fv_e = tc.pool.mk_fvar(fv);
                let app = tc.pool.mk_app(other_expr, fv_e);
                match whnf::intern_expr_to_val(env, tc, app) {
                    Ok(v) => v,
                    Err(e) => {
                        tc.local_ctx.pop_to(saved_len);
                        return Err(e);
                    }
                }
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
pub(super) fn check_struct_ctor_val(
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

#[inline]
fn same_literal_val(tc: &TcState<'_>, a: ValId, b: ValId) -> bool {
    if a == b {
        return true;
    }
    match *tc.nbe.get_val(a) {
        NbeVal::ConstLazy {
            name: n1,
            levels: l1,
            spine: s1,
        } if s1 == EMPTY_SPINE => matches!(
            *tc.nbe.get_val(b),
            NbeVal::ConstLazy {
                name: n2,
                levels: l2,
                spine: s2,
            } if s2 == EMPTY_SPINE && n1 == n2 && l1 == l2
        ),
        NbeVal::NeutralFVar { fvar: f1, spine: s1 } if s1 == EMPTY_SPINE => matches!(
            *tc.nbe.get_val(b),
            NbeVal::NeutralFVar { fvar: f2, spine: s2 } if s2 == EMPTY_SPINE && f1 == f2
        ),
        NbeVal::Sort(_)
        | NbeVal::Lam { .. }
        | NbeVal::Pi { .. }
        | NbeVal::ConstLazy { .. }
        | NbeVal::MemoConst { .. }
        | NbeVal::NeutralFVar { .. }
        | NbeVal::NeutralBVar { .. }
        | NbeVal::NeutralProj { .. }
        | NbeVal::LitNatSmall(_)
        | NbeVal::LitNatBig(_)
        | NbeVal::LitStr(_)
        | NbeVal::Thunk { .. } => false,
    }
}

fn thunk_target_matches_val(
    tc: &TcState<'_>,
    raw_target: ExprId,
    thunk_env: EnvId,
    thunk_lsubst: whnf::LevelSubstId,
    other_val: ValId,
) -> bool {
    let target = tc.pool.strip_mdata(raw_target);
    let Some(h) = tc.pool.get_expr(target) else {
        return false;
    };
    match h.tag {
        ExprTag::BVar => {
            let mut rem = h.a;
            let mut cur_env = thunk_env;
            while rem > 0 && cur_env != EMPTY_ENV {
                cur_env = tc.nbe.get_env(cur_env).prev;
                rem -= 1;
            }
            cur_env != EMPTY_ENV && same_literal_val(tc, tc.nbe.get_env(cur_env).val, other_val)
        }
        ExprTag::FVar => matches!(
            *tc.nbe.get_val(other_val),
            NbeVal::NeutralFVar { fvar, spine } if spine == EMPTY_SPINE && fvar == FVarId(h.a)
        ),
        ExprTag::Const => {
            let NbeVal::ConstLazy {
                name,
                levels,
                spine,
            } = *tc.nbe.get_val(other_val)
            else {
                return false;
            };
            if spine != EMPTY_SPINE || name != NameId(h.a) {
                return false;
            }
            if h.c == 0 {
                return levels == whnf::EMPTY_LEVEL_SLICE;
            }
            thunk_lsubst == whnf::EMPTY_LEVEL_SUBST
                && tc.pool.get_const_levels(target)
                    == Some(tc.scratch.nbe_levels.get_levels(levels).as_slice())
        }
        ExprTag::Sort
        | ExprTag::App
        | ExprTag::Lam
        | ExprTag::ForallE
        | ExprTag::LetE
        | ExprTag::LitNat
        | ExprTag::LitStr
        | ExprTag::Proj
        | ExprTag::MData => false,
    }
}

/// Checks whether a `Safe` definition `name` is a 1-step projection wrapper
/// `fun x_0 ... x_{arity-1} => Proj(ind_name, expected_idx, #bvar_idx)`.
fn proj_wrapper_target_bvar(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    name: NameId,
    ind_name: NameId,
    expected_idx: u32,
) -> Option<(u32, u32)> {
    let did = env.get_registered(tc.decl_cutoff, name)?;
    let Decl::Definition {
        val: def_val,
        safety: DefinitionSafety::Safe,
        ..
    } = env.arena.get_decl(did)
    else {
        return None;
    };
    let mut body = tc.pool.strip_mdata(*def_val);
    let mut arity = 0u32;
    while arity < 16 {
        let h = tc.pool.get_expr(body)?;
        if h.tag == ExprTag::Lam {
            body = tc.pool.strip_mdata(ExprId(h.b));
            arity += 1;
        } else {
            break;
        }
    }
    let ph = tc.pool.get_expr(body)?;
    if ph.tag != ExprTag::Proj || NameId(ph.a) != ind_name || ph.b != expected_idx {
        return None;
    }
    let bh = tc.pool.get_expr(tc.pool.strip_mdata(ExprId(ph.c)))?;
    if bh.tag != ExprTag::BVar || bh.a >= arity {
        return None;
    }
    Some((arity, bh.a))
}

/// Checks whether a single field value `field_val` is syntactically `ind_name.expected_idx(other_val)`
/// (either a direct `NeutralProj`, an unforced `Thunk`, or a 1-step projection definition wrapper),
/// without unfolding `other_val`.
fn field_is_literal_proj_of(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    field_val: ValId,
    ind_name: NameId,
    expected_idx: u32,
    other_val: ValId,
) -> bool {
    match *tc.nbe.get_val(field_val) {
        NbeVal::NeutralProj {
            struct_name,
            field_idx,
            pair,
        } => {
            if struct_name == ind_name && field_idx == expected_idx {
                let node = *tc.nbe.get_spine(pair);
                return node.prev == EMPTY_SPINE && same_literal_val(tc, node.arg, other_val);
            }
            false
        }
        NbeVal::ConstLazy { name, spine, .. } if spine != EMPTY_SPINE => {
            let Some((arity, bvar_idx)) =
                proj_wrapper_target_bvar(env, tc, name, ind_name, expected_idx)
            else {
                return false;
            };
            let target_pos = arity - 1 - bvar_idx;
            let mut cur_sp = spine;
            let mut pos = 0u32;
            let mut found = None;
            while cur_sp != EMPTY_SPINE {
                let node = *tc.nbe.get_spine(cur_sp);
                if pos == target_pos {
                    found = Some(node.arg);
                }
                pos += 1;
                if pos > arity {
                    return false;
                }
                cur_sp = node.prev;
            }
            pos == arity && found.is_some_and(|v| same_literal_val(tc, v, other_val))
        }
        NbeVal::Thunk {
            expr,
            env: thunk_env,
            lsubst: thunk_lsubst,
            ..
        } => {
            let clean = tc.pool.strip_mdata(expr);
            let Some(h) = tc.pool.get_expr(clean) else {
                return false;
            };
            match h.tag {
                ExprTag::Proj => {
                    NameId(h.a) == ind_name
                        && h.b == expected_idx
                        && thunk_target_matches_val(
                            tc,
                            ExprId(h.c),
                            thunk_env,
                            thunk_lsubst,
                            other_val,
                        )
                }
                ExprTag::App => {
                    let mut args_rev = [ExprId(0); 16];
                    let mut n = 0usize;
                    let mut cur = clean;
                    while let Some(ch) = tc.pool.get_expr(cur) {
                        if ch.tag == ExprTag::App {
                            if n >= 16 {
                                return false;
                            }
                            args_rev[n] = ExprId(ch.b);
                            n += 1;
                            cur = tc.pool.strip_mdata(ExprId(ch.a));
                        } else {
                            break;
                        }
                    }
                    let Some(hh) = tc.pool.get_expr(cur) else {
                        return false;
                    };
                    if hh.tag != ExprTag::Const {
                        return false;
                    }
                    let Some((arity, bvar_idx)) =
                        proj_wrapper_target_bvar(env, tc, NameId(hh.a), ind_name, expected_idx)
                    else {
                        return false;
                    };
                    if arity as usize != n {
                        return false;
                    }
                    thunk_target_matches_val(
                        tc,
                        args_rev[bvar_idx as usize],
                        thunk_env,
                        thunk_lsubst,
                        other_val,
                    )
                }
                ExprTag::BVar
                | ExprTag::FVar
                | ExprTag::Sort
                | ExprTag::Const
                | ExprTag::Lam
                | ExprTag::ForallE
                | ExprTag::LetE
                | ExprTag::LitNat
                | ExprTag::LitStr
                | ExprTag::MData => false,
            }
        }
        NbeVal::Sort(_)
        | NbeVal::Lam { .. }
        | NbeVal::Pi { .. }
        | NbeVal::ConstLazy { .. }
        | NbeVal::MemoConst { .. }
        | NbeVal::NeutralFVar { .. }
        | NbeVal::NeutralBVar { .. }
        | NbeVal::LitNatSmall(_)
        | NbeVal::LitNatBig(_)
        | NbeVal::LitStr(_) => false,
    }
}

/// Pre-unfold literal Structure-Eta: recognizes `{ x.0, x.1, ... } == x` BEFORE unfolding `x`.
pub(super) fn try_literal_eta_val<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    cur1: ValId,
    cur2: ValId,
) -> Result<bool, KernelError> {
    let (ctor_val, ind_name, ctor_spine, other_val) =
        if let Some((i1, sp1)) = check_struct_ctor_val(env, tc, cur1) {
            if delta_priority_val(env, tc, cur2).is_none() {
                return Ok(false);
            }
            (cur1, i1, sp1, cur2)
        } else if let Some((i2, sp2)) = check_struct_ctor_val(env, tc, cur2) {
            if delta_priority_val(env, tc, cur1).is_none() {
                return Ok(false);
            }
            (cur2, i2, sp2, cur1)
        } else {
            return Ok(false);
        };

    let Some(ind_meta) = env.get_ind_meta(tc.decl_cutoff, ind_name) else {
        return Ok(false);
    };
    let np = ind_meta.structure_eta.num_params as usize;
    let nf = ind_meta.structure_eta.num_fields as usize;
    if nf == 0 {
        return Ok(false);
    }

    let v_mark = tc.scratch.val_buf.len();
    let len = unwrap_val_spine_into(tc, ctor_spine);
    if len != np + nf {
        tc.scratch.val_buf.truncate(v_mark);
        return Ok(false);
    }
    let mut all_match = true;
    for i in 0..nf {
        let f_val = tc.scratch.val_buf[v_mark + np + i];
        if !field_is_literal_proj_of(env, tc, f_val, ind_name, i as u32, other_val) {
            all_match = false;
            break;
        }
    }
    tc.scratch.val_buf.truncate(v_mark);
    if !all_match {
        return Ok(false);
    }

    // Verify types agree and `structure_eta` is allowed at this universe instantiation.
    let (Some(ty_c), Some(ty_o)) = (
        infer_val_type_fast(env, tc, ctor_val, 0)?,
        infer_val_type_fast(env, tc, other_val, 0)?,
    ) else {
        return Ok(false);
    };
    let ty_cw = whnf::eval_val_to_whnf(env, tc, ty_c, DeltaMode::Full, None, None)?;
    let ty_ow = whnf::eval_val_to_whnf(env, tc, ty_o, DeltaMode::Full, None, None)?;
    if ty_cw != ty_ow {
        return Ok(false);
    }
    let NbeVal::ConstLazy {
        name: ty_name,
        levels: ty_ls,
        spine: ty_sp,
    } = *tc.nbe.get_val(ty_cw)
    else {
        return Ok(false);
    };
    if ty_name != ind_name
        || whnf::compute_spine_len(tc, ty_sp) != ind_meta.num_params
        || ty_ls.len(&tc.scratch.nbe_levels) != ind_meta.level_params.len()
    {
        return Ok(false);
    }
    let inst_is_prop = ind_result_level_is_zero(env, tc, ind_meta, ty_ls);
    Ok(ind_meta.structure_eta.can_apply_at_runtime(inst_is_prop))
}

#[inline]
pub(super) fn ind_result_level_is_zero(
    env: &KernelEnv<'_>,
    tc: &mut TcState<'_>,
    ind_meta: &crate::kernel::inductive::InductiveMetadata,
    levels: LevelSliceId,
) -> bool {
    let res_l = env.resolve_persisted_level(&mut tc.pool.levels, ind_meta.result_level);
    if ind_meta.level_params.is_empty() {
        return tc.pool.levels.is_zero(res_l);
    }
    let lp = tc
        .scratch
        .nbe_levels
        .intern_names_as_levels(&ind_meta.level_params);
    let lsubst = tc.scratch.nbe_levels.intern_subst(lp, levels);
    let inst_l = whnf::subst_level_with_id(&mut tc.pool, &tc.scratch.nbe_levels, res_l, lsubst);
    tc.pool.levels.is_zero(inst_l)
}

pub(super) fn enter_structure_eta_val<'a>(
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
        let Some(ind_meta) = env.get_ind_meta(tc.decl_cutoff, ind_name) else {
            return Ok(None);
        };
        if let Some(ty1_v) = infer_val_type_fast(env, tc, cur1, 0)? {
            let ty1_vw = whnf::eval_val_to_whnf(env, tc, ty1_v, DeltaMode::Full, None, None)?;
            let NbeVal::ConstLazy {
                name: ty_name,
                levels: ty_ls,
                spine: ty_sp,
            } = *tc.nbe.get_val(ty1_vw)
            else {
                return Ok(None);
            };
            if ty_name != ind_name
                || whnf::compute_spine_len(tc, ty_sp) != ind_meta.num_params
                || ty_ls.len(&tc.scratch.nbe_levels) != ind_meta.level_params.len()
            {
                return Ok(None);
            }
            let inst_is_prop = ind_result_level_is_zero(env, tc, ind_meta, ty_ls);
            if !ind_meta.structure_eta.can_apply_at_runtime(inst_is_prop) {
                return Ok(None);
            }
            let np = ind_meta.structure_eta.num_params as usize;
            let nf = ind_meta.structure_eta.num_fields as usize;
            let v_mark = tc.scratch.val_buf.len();
            let _ = unwrap_val_spine_into(tc, ctor_spine);
            let rhs_mark = tc.scratch.val_buf.len();
            for i in 0..nf {
                let p_val = whnf::alloc_projection(tc, ind_name, i as u32, non_ctor, EMPTY_SPINE, true);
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
            let ty2_vw = if let Some(ty2_v) = infer_val_type_fast(env, tc, cur2, 0)? {
                whnf::eval_val_to_whnf(env, tc, ty2_v, DeltaMode::Full, None, None)?
            } else {
                let cur2_e = whnf::readback_val_public(env, tc, cur2)?;
                let ty2 = infer::infer_type_only(env, tc, cur2_e)?;
                let ty2_w = whnf::whnf(env, tc, ty2)?;
                let ty2_whnf = tc.pool.strip_mdata(ty2_w);
                whnf::intern_expr_to_val(env, tc, ty2_whnf)?
            };
            if ty1_vw == ty2_vw {
                return Ok(Some(enter_val_and_list_buf(
                    pairs,
                    &mut tc.scratch.defeq_val_pair_buf,
                    stack,
                )));
            }
            stack.push(DefEqValFrame::StructEtaType { pairs });
            return Ok(Some(DefEqValState::CheckPair {
                v1: ty1_vw,
                v2: ty2_vw,
            }));
        }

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
            let p_val = whnf::alloc_projection(tc, ind_name, i as u32, non_ctor, EMPTY_SPINE, true);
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
            let ty1_v = whnf::intern_expr_to_val(env, tc, ty1_whnf)?;
            let ty2_v = whnf::intern_expr_to_val(env, tc, ty2_whnf)?;
            stack.push(DefEqValFrame::StructEtaType { pairs });
            return Ok(Some(DefEqValState::CheckPair {
                v1: ty1_v,
                v2: ty2_v,
            }));
        }
    }

    // Unit-like (`is_unit_like == true`) 0-field structures:
    // Zero-readback fast pruning before falling back to `readback_val_public` + `infer_type`.
    match *tc.nbe.get_val(cur1) {
        NbeVal::Sort(_)
        | NbeVal::Lam { .. }
        | NbeVal::Pi { .. }
        | NbeVal::LitNatSmall(_)
        | NbeVal::LitNatBig(_)
        | NbeVal::LitStr(_) => return Ok(None),
        NbeVal::ConstLazy { name, spine, .. } | NbeVal::MemoConst { name, spine, .. } => {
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
        NbeVal::NeutralFVar { .. } | NbeVal::NeutralBVar { .. } | NbeVal::NeutralProj { .. } | NbeVal::Thunk { .. } => {}
    }

    if let Some(ty1_v) = infer_val_type_fast(env, tc, cur1, 0)? {
        let ty1_vw = whnf::eval_val_to_whnf(env, tc, ty1_v, DeltaMode::Full, None, None)?;
        let NbeVal::ConstLazy {
            name: ind_name,
            levels: ind_ls,
            spine: ind_sp,
        } = *tc.nbe.get_val(ty1_vw)
        else {
            return Ok(None);
        };
        let Some(ind_meta) = env.get_ind_meta(tc.decl_cutoff, ind_name) else {
            return Ok(None);
        };
        if !ind_meta.structure_eta.is_unit_like
            || !ind_meta.structure_eta.eligible
            || ind_ls.len(&tc.scratch.nbe_levels) != ind_meta.level_params.len()
            || whnf::compute_spine_len(tc, ind_sp) != ind_meta.num_params
        {
            return Ok(None);
        }
        let inst_is_prop = ind_result_level_is_zero(env, tc, ind_meta, ind_ls);
        if !ind_meta.structure_eta.can_apply_at_runtime(inst_is_prop) {
            return Ok(None);
        }
        let ty2_vw = if let Some(ty2_v) = infer_val_type_fast(env, tc, cur2, 0)? {
            whnf::eval_val_to_whnf(env, tc, ty2_v, DeltaMode::Full, None, None)?
        } else {
            let cur2_e = whnf::readback_val_public(env, tc, cur2)?;
            let ty2 = infer::infer_type_only(env, tc, cur2_e)?;
            let ty2_w = whnf::whnf(env, tc, ty2)?;
            let ty2_whnf = tc.pool.strip_mdata(ty2_w);
            whnf::intern_expr_to_val(env, tc, ty2_whnf)?
        };
        return Ok(Some(DefEqValState::CheckPair {
            v1: ty1_vw,
            v2: ty2_vw,
        }));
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
                        Decl::Definition { .. } | Decl::Theorem { .. } | Decl::Quot { .. } | Decl::Recursor(_) => {}
                    }
                }
            }
            ExprTag::BVar | ExprTag::App | ExprTag::Lam | ExprTag::LetE | ExprTag::LitNat | ExprTag::LitStr | ExprTag::Proj | ExprTag::MData | ExprTag::FVar => {}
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
    let ty1_v = whnf::intern_expr_to_val(env, tc, ty1_whnf)?;
    let ty2_v = whnf::intern_expr_to_val(env, tc, ty2_whnf)?;
    Ok(Some(DefEqValState::CheckPair {
        v1: ty1_v,
        v2: ty2_v,
    }))
}
