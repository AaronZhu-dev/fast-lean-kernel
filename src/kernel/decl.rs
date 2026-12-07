//! Top-level Declaration Checker & Arena Entry Points.
//! OWNER: Role 3 (`inductive-spec`) + Role 0 (`lead`) integration.

use crate::arena::intern::GlobalArena;
use crate::kernel::expr_pool::ExprStore;
use crate::kernel::inductive::{self, InductiveBlockRef};
use crate::kernel::quot;
use crate::kernel::{defeq, infer, whnf, KernelEnv, TcState};
use crate::types::{
    ConstructorInfo, Decl, DeclId, DefinitionSafety, ExprId, ExprTag, InductiveInfo, KernelError,
    KernelOutcome, NameId, RecursorInfo,
};
use memmap2::Mmap;
use rustc_hash::FxHashSet;
use std::fs::File;

pub fn check_file(path: &str) -> KernelOutcome {
    let file = match File::open(path) {
        Ok(f) => f,
        Err(e) => return KernelOutcome::Declined(format!("cannot open {path}: {e}")),
    };
    let meta = match file.metadata() {
        Ok(m) => m,
        Err(e) => return KernelOutcome::Declined(format!("metadata error {path}: {e}")),
    };
    if meta.len() == 0 {
        return KernelOutcome::Rejected(KernelError::new("EMPTY_INPUT", "empty file"));
    }
    // SAFETY: read-only memory mapping of immutable input file during process lifetime.
    let mmap = match unsafe { Mmap::map(&file) } {
        Ok(m) => m,
        Err(e) => return KernelOutcome::Declined(format!("mmap error {path}: {e}")),
    };
    check_ndjson_bytes(&mmap)
}

pub fn check_ndjson_bytes(bytes: &[u8]) -> KernelOutcome {
    if bytes
        .iter()
        .all(|&b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
    {
        return KernelOutcome::Rejected(KernelError::new("EMPTY_INPUT", "empty ndjson input"));
    }
    match crate::parse::ndjson::parse_ndjson(bytes) {
        Ok(arena) => check_arena(&arena),
        Err(e) if e.code == "UNIMPLEMENTED" => KernelOutcome::Declined(e.detail),
        Err(e) => KernelOutcome::Rejected(e),
    }
}

pub fn check_arena(arena: &GlobalArena) -> KernelOutcome {
    let mut env = KernelEnv::new(arena);
    let mut tc = TcState::new(arena);
    let mut block_idx = 0usize;
    let mut decl_idx = 0usize;

    while decl_idx < arena.decls.len() {
        // Check if an atomic `inductive` block starts at `decl_idx`.
        if let Some(span) = arena.inductive_blocks.get(block_idx).copied() {
            if span.types_start as usize == decl_idx {
                match check_inductive_span(&mut env, &mut tc, span) {
                    Ok(()) => {
                        decl_idx = span.recs_end as usize;
                        block_idx += 1;
                        continue;
                    }
                    Err(e) if e.code == "UNIMPLEMENTED" => return KernelOutcome::Declined(e.detail),
                    Err(mut e) => {
                        let ind_name = match &arena.decls[span.types_start as usize] {
                            Decl::Inductive(ind) => quot::name_to_string(arena, ind.name),
                            _ => format!("ind_block@{}", span.types_start),
                        };
                        prefix_decl_name(&mut e, &ind_name);
                        return KernelOutcome::Rejected(e);
                    }
                }
            } else if (span.types_start as usize) < decl_idx {
                return KernelOutcome::Rejected(KernelError::new(
                    "INVALID_IND_BLOCK_SPAN",
                    "inductive block span out of order",
                ));
            }
        }

        let decl_id = DeclId(decl_idx as u32);
        match &arena.decls[decl_idx] {
            Decl::Axiom {
                name,
                level_params,
                ty,
                is_unsafe,
            } => {
                if env.well_known.is_decline_axiom(*name) {
                    return KernelOutcome::Declined(format!(
                        "unsupported compiler axiom: {}",
                        quot::name_to_string(arena, *name)
                    ));
                }
                if *is_unsafe {
                    return KernelOutcome::Rejected(KernelError::new(
                        "UNSAFE_AXIOM",
                        format!("unsafe axiom: {}", quot::name_to_string(arena, *name)),
                    ));
                }
                if let Err(mut e) = check_common_header(arena, &env, *name, level_params, &[*ty]) {
                    prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                    return KernelOutcome::Rejected(e);
                }
                tc.reset_for_decl(&env, level_params);
                match infer_and_ensure_sort(&env, &mut tc, *ty) {
                    Ok(()) => {
                        env.registered.insert(*name, decl_id);
                    }
                    Err(e) if e.code == "UNIMPLEMENTED" => return KernelOutcome::Declined(e.detail),
                    Err(mut e) => {
                        prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                        return KernelOutcome::Rejected(e);
                    }
                }
            }
            Decl::Definition {
                name,
                level_params,
                ty,
                val,
                hints: _,
                safety,
                all: _,
            } => {
                if *safety != DefinitionSafety::Safe {
                    return KernelOutcome::Rejected(KernelError::new(
                        "UNSAFE_DEF",
                        format!(
                            "non-safe definition {} ({safety:?})",
                            quot::name_to_string(arena, *name)
                        ),
                    ));
                }
                if let Err(mut e) =
                    check_common_header(arena, &env, *name, level_params, &[*ty, *val])
                {
                    prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                    return KernelOutcome::Rejected(e);
                }
                tc.reset_for_decl(&env, level_params);
                match check_typed_value(&env, &mut tc, *name, *ty, *val, false) {
                    Ok(()) => {
                        env.registered.insert(*name, decl_id);
                    }
                    Err(e) if e.code == "UNIMPLEMENTED" => return KernelOutcome::Declined(e.detail),
                    Err(mut e) => {
                        prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                        return KernelOutcome::Rejected(e);
                    }
                }
            }
            Decl::Opaque {
                name,
                level_params,
                ty,
                val,
                is_unsafe,
                all: _,
            } => {
                if *is_unsafe {
                    return KernelOutcome::Rejected(KernelError::new(
                        "UNSAFE_OPAQUE",
                        format!("unsafe opaque: {}", quot::name_to_string(arena, *name)),
                    ));
                }
                if let Err(mut e) =
                    check_common_header(arena, &env, *name, level_params, &[*ty, *val])
                {
                    prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                    return KernelOutcome::Rejected(e);
                }
                tc.reset_for_decl(&env, level_params);
                match check_typed_value(&env, &mut tc, *name, *ty, *val, false) {
                    Ok(()) => {
                        env.registered.insert(*name, decl_id);
                    }
                    Err(e) if e.code == "UNIMPLEMENTED" => return KernelOutcome::Declined(e.detail),
                    Err(mut e) => {
                        prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                        return KernelOutcome::Rejected(e);
                    }
                }
            }
            Decl::Theorem {
                name,
                level_params,
                ty,
                val,
                all: _,
            } => {
                if let Err(mut e) =
                    check_common_header(arena, &env, *name, level_params, &[*ty, *val])
                {
                    prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                    return KernelOutcome::Rejected(e);
                }
                tc.reset_for_decl(&env, level_params);
                match check_typed_value(&env, &mut tc, *name, *ty, *val, true) {
                    Ok(()) => {
                        env.registered.insert(*name, decl_id);
                    }
                    Err(e) if e.code == "UNIMPLEMENTED" => return KernelOutcome::Declined(e.detail),
                    Err(mut e) => {
                        prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                        return KernelOutcome::Rejected(e);
                    }
                }
            }
            Decl::Quot {
                name,
                level_params,
                ty,
                kind,
            } => {
                if let Err(mut e) = check_common_header(arena, &env, *name, level_params, &[*ty]) {
                    prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                    return KernelOutcome::Rejected(e);
                }
                if let Err(mut e) =
                    quot::validate_quot_decl(arena, *name, level_params, *ty, *kind, &mut env.quot_state)
                {
                    prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                    return KernelOutcome::Rejected(e);
                }
                tc.reset_for_decl(&env, level_params);
                match infer_and_ensure_sort(&env, &mut tc, *ty) {
                    Ok(()) => {
                        env.registered.insert(*name, decl_id);
                    }
                    Err(e) if e.code == "UNIMPLEMENTED" => return KernelOutcome::Declined(e.detail),
                    Err(mut e) => {
                        prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                        return KernelOutcome::Rejected(e);
                    }
                }
            }
            Decl::Inductive(_) | Decl::Constructor(_) | Decl::Recursor(_) => {
                return KernelOutcome::Rejected(KernelError::new(
                    "ORPHAN_IND_DECL",
                    "inductive/constructor/recursor declaration outside inductive block",
                ));
            }
        }
        decl_idx += 1;
    }

    if block_idx != arena.inductive_blocks.len() {
        return KernelOutcome::Rejected(KernelError::new(
            "INVALID_IND_BLOCK_SPAN",
            "unconsumed inductive block spans",
        ));
    }

    KernelOutcome::Accepted
}

#[inline]
fn prefix_decl_name(err: &mut KernelError, name: &str) {
    let tag = format!("[decl={name}] ");
    if !err.detail.starts_with(&tag) {
        err.detail = format!("{tag}{}", err.detail);
    }
}

fn check_common_header(
    arena: &GlobalArena,
    env: &KernelEnv<'_>,
    name: NameId,
    level_params: &[NameId],
    exprs: &[ExprId],
) -> Result<(), KernelError> {
    if env.registered.contains_key(&name) {
        return Err(KernelError::new(
            "DUP_DECL",
            format!("duplicate declaration: {}", quot::name_to_string(arena, name)),
        ));
    }
    let mut seen_lps = FxHashSet::default();
    for &lp in level_params {
        if !seen_lps.insert(lp) {
            return Err(KernelError::new(
                "DUP_LEVEL_PARAM",
                format!(
                    "duplicate level parameter {} in {}",
                    quot::name_to_string(arena, lp),
                    quot::name_to_string(arena, name)
                ),
            ));
        }
    }
    for &e in exprs {
        let Some(hot) = arena.expr_hot.get(e.0 as usize) else {
            return Err(KernelError::new(
                "INVALID_EXPR",
                format!(
                    "ExprId({}) out of bounds in {}",
                    e.0,
                    quot::name_to_string(arena, name)
                ),
            ));
        };
        if hot.loose_bvar_range != 0 {
            return Err(KernelError::new(
                "LOOSE_BVAR",
                format!(
                    "expression in {} contains loose BVar (range={})",
                    quot::name_to_string(arena, name),
                    hot.loose_bvar_range
                ),
            ));
        }
        inductive::check_expr_level_params_closed(arena, e, level_params)?;
    }
    Ok(())
}

fn infer_and_ensure_sort<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    ty: ExprId,
) -> Result<(), KernelError> {
    let sort_ty = infer::infer_type(env, tc, ty)?;
    let _ = infer::ensure_sort(env, tc, sort_ty)?;
    Ok(())
}

fn describe_whnf_head<'a>(env: &KernelEnv<'a>, tc: &mut TcState<'a>, e: ExprId) -> String {
    let w = whnf::whnf(env, tc, e).unwrap_or(e);
    let w = tc.pool.strip_mdata(w);
    let mut cur = w;
    let mut nargs = 0usize;
    while let Some(hot) = tc.pool.get_expr(cur) {
        if hot.tag == ExprTag::App {
            nargs += 1;
            cur = tc.pool.strip_mdata(ExprId(hot.a));
        } else {
            return match hot.tag {
                ExprTag::Const => format!(
                    "Const({}, args={nargs})",
                    quot::name_to_string(env.arena, NameId(hot.a))
                ),
                ExprTag::Sort => format!("Sort({:?}, args={nargs})", tc.pool.get_level(crate::types::LevelId(hot.a))),
                ExprTag::BVar => format!("BVar(#{}, args={nargs})", hot.a),
                ExprTag::FVar => format!("FVar({}, args={nargs})", hot.a),
                ExprTag::Proj => format!(
                    "Proj({}, #{}, args={nargs})",
                    quot::name_to_string(env.arena, NameId(hot.a)),
                    hot.b
                ),
                other => format!("{other:?}(args={nargs})"),
            };
        }
    }
    format!("OOB({})", cur.0)
}

fn check_typed_value<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    name: NameId,
    ty: ExprId,
    val: ExprId,
    require_prop: bool,
) -> Result<(), KernelError> {
    if require_prop {
        if !infer::is_prop(env, tc, ty)? {
            return Err(KernelError::new(
                "NON_PROP_THEOREM",
                format!(
                    "theorem {} type is not a Prop (Sort 0)",
                    quot::name_to_string(env.arena, name)
                ),
            ));
        }
    } else {
        infer_and_ensure_sort(env, tc, ty)?;
    }
    let val_ty = infer::infer_type(env, tc, val)?;
    if !defeq::is_def_eq(env, tc, val_ty, ty)? {
        let lhs_head = describe_whnf_head(env, tc, val_ty);
        let rhs_head = describe_whnf_head(env, tc, ty);
        return Err(KernelError::new(
            "TYPE_MISMATCH",
            format!(
                "declaration {} value type ({lhs_head}) is not definitionally equal to declared type ({rhs_head})",
                quot::name_to_string(env.arena, name)
            ),
        ));
    }
    Ok(())
}

fn check_inductive_span<'a>(
    env: &mut KernelEnv<'a>,
    tc: &mut TcState<'a>,
    span: crate::arena::intern::InductiveBlockSpan,
) -> Result<(), KernelError> {
    let arena = env.arena;
    if !(span.types_start <= span.types_end
        && span.types_end == span.ctors_start
        && span.ctors_start <= span.ctors_end
        && span.ctors_end == span.recs_start
        && span.recs_start <= span.recs_end
        && (span.recs_end as usize) <= arena.decls.len())
    {
        return Err(KernelError::new(
            "INVALID_IND_BLOCK_SPAN",
            "malformed inductive block slice bounds",
        ));
    }

    let mut types: Vec<InductiveInfo> =
        Vec::with_capacity((span.types_end - span.types_start) as usize);
    for idx in span.types_start..span.types_end {
        match &arena.decls[idx as usize] {
            Decl::Inductive(info) => {
                if info.is_unsafe {
                    return Err(KernelError::new(
                        "UNSAFE_IND",
                        format!("unsafe inductive: {}", quot::name_to_string(arena, info.name)),
                    ));
                }
                types.push(info.clone());
            }
            _ => {
                return Err(KernelError::new(
                    "INVALID_IND_BLOCK_SPAN",
                    "expected Inductive decl in types slice",
                ));
            }
        }
    }

    let mut ctors: Vec<ConstructorInfo> =
        Vec::with_capacity((span.ctors_end - span.ctors_start) as usize);
    for idx in span.ctors_start..span.ctors_end {
        match &arena.decls[idx as usize] {
            Decl::Constructor(info) => {
                if info.is_unsafe {
                    return Err(KernelError::new(
                        "UNSAFE_CTOR",
                        format!(
                            "unsafe constructor: {}",
                            quot::name_to_string(arena, info.name)
                        ),
                    ));
                }
                ctors.push(info.clone());
            }
            _ => {
                return Err(KernelError::new(
                    "INVALID_IND_BLOCK_SPAN",
                    "expected Constructor decl in ctors slice",
                ));
            }
        }
    }

    let mut recs: Vec<RecursorInfo> =
        Vec::with_capacity((span.recs_end - span.recs_start) as usize);
    for idx in span.recs_start..span.recs_end {
        match &arena.decls[idx as usize] {
            Decl::Recursor(info) => {
                if info.is_unsafe {
                    return Err(KernelError::new(
                        "UNSAFE_REC",
                        format!(
                            "unsafe recursor: {}",
                            quot::name_to_string(arena, info.name)
                        ),
                    ));
                }
                recs.push(info.clone());
            }
            _ => {
                return Err(KernelError::new(
                    "INVALID_IND_BLOCK_SPAN",
                    "expected Recursor decl in recs slice",
                ));
            }
        }
    }

    let block_ref = InductiveBlockRef {
        types: &types,
        ctors: &ctors,
        recs: &recs,
    };

    let summary = inductive::check_inductive_block(env, tc, &block_ref)?;

    // Special prerequisite for `Eq` (`quot::validate_eq_prereq`).
    if types.len() == 1 && quot::name_matches_str_path(arena, types[0].name, &["Eq"]) {
        if env.quot_state.eq_name.is_some() {
            return Err(KernelError::new("DUP_DECL", "duplicate Eq inductive"));
        }
        quot::validate_eq_prereq(arena, &types[0])?;
        env.quot_state.eq_name = Some(types[0].name);
    }

    // Register ONLY after all checks pass!
    for (idx, ind) in types.iter().enumerate() {
        let decl_id = DeclId(span.types_start + idx as u32);
        env.registered.insert(ind.name, decl_id);
        env.ind_metas
            .insert(ind.name, summary.ind_metas[idx].clone());
        env.external_views
            .insert(ind.name, summary.external_views[idx].clone());
    }
    for (idx, ctor) in ctors.into_iter().enumerate() {
        let decl_id = DeclId(span.ctors_start + idx as u32);
        env.registered.insert(ctor.name, decl_id);
        env.ctors.insert(ctor.name, ctor);
    }
    for (idx, rec) in recs.into_iter().enumerate() {
        let decl_id = DeclId(span.recs_start + idx as u32);
        env.registered.insert(rec.name, decl_id);
        env.recs.insert(rec.name, rec);
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{LevelId, LevelNode, ReducibilityHints};

    #[test]
    fn unsafe_and_partial_defs_return_rejected_exit_1() {
        // Mirrors `bad/tutorial/140_falseFromUnsafe.ndjson` and `141_falseFromPartial.ndjson`
        for safety in [DefinitionSafety::Unsafe, DefinitionSafety::Partial] {
            let mut arena = GlobalArena::new();
            let bad_n = arena.intern_name_str(NameId::ANONYMOUS, "badDef");
            let prop = arena.intern_sort(LevelId::ZERO);
            arena.push_decl(Decl::Definition {
                name: bad_n,
                level_params: Box::new([]),
                ty: prop,
                val: prop,
                hints: ReducibilityHints::Opaque,
                safety,
                all: Box::new([bad_n]),
            });
            let outcome = check_arena(&arena);
            assert!(
                matches!(outcome, KernelOutcome::Rejected(_)),
                "DefinitionSafety::{safety:?} must be Rejected (exit 1), got {outcome:?}"
            );
        }
    }

    #[test]
    fn unsafe_axiom_and_unsafe_inductive_return_rejected_exit_1() {
        let mut arena = GlobalArena::new();
        let ax_n = arena.intern_name_str(NameId::ANONYMOUS, "badAx");
        let prop = arena.intern_sort(LevelId::ZERO);
        arena.push_decl(Decl::Axiom {
            name: ax_n,
            level_params: Box::new([]),
            ty: prop,
            is_unsafe: true,
        });
        assert!(matches!(check_arena(&arena), KernelOutcome::Rejected(_)));

        let mut arena2 = GlobalArena::new();
        let ind_n = arena2.intern_name_str(NameId::ANONYMOUS, "BadInd");
        let prop2 = arena2.intern_sort(LevelId::ZERO);
        arena2.push_inductive_block(
            vec![InductiveInfo {
                name: ind_n,
                level_params: Box::new([]),
                ty: prop2,
                num_params: 0,
                num_indices: 0,
                all: Box::new([ind_n]),
                ctors: Box::new([]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: true,
                is_reflexive: false,
            }],
            vec![],
            vec![],
        );
        assert!(matches!(check_arena(&arena2), KernelOutcome::Rejected(_)));
    }

    #[test]
    fn decline_axioms_return_declined_exit_2() {
        for ax_path in [
            &["Lean", "trustCompiler"][..],
            &["Lean", "ofReduceBool"][..],
            &["Lean", "ofReduceNat"][..],
        ] {
            let mut arena = GlobalArena::new();
            let mut cur = NameId::ANONYMOUS;
            for &seg in ax_path {
                cur = arena.intern_name_str(cur, seg);
            }
            let prop = arena.intern_sort(LevelId::ZERO);
            arena.push_decl(Decl::Axiom {
                name: cur,
                level_params: Box::new([]),
                ty: prop,
                is_unsafe: false,
            });
            let outcome = check_arena(&arena);
            assert!(
                matches!(outcome, KernelOutcome::Declined(_)),
                "compiler axiom {ax_path:?} must be Declined (exit 2), got {outcome:?}"
            );
        }
    }

    #[test]
    fn common_header_rejects_dup_level_params_loose_bvar_and_undeclared_level() {
        // 1. Duplicate level param (`019_tut06_bad01`)
        let mut arena = GlobalArena::new();
        let u = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let f = arena.intern_name_str(NameId::ANONYMOUS, "f");
        let prop = arena.intern_sort(LevelId::ZERO);
        arena.push_decl(Decl::Definition {
            name: f,
            level_params: Box::new([u, u]),
            ty: prop,
            val: prop,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: Box::new([f]),
        });
        assert!(matches!(check_arena(&arena), KernelOutcome::Rejected(_)));

        // 2. Loose BVar in value (`bugs/loose-bvar-value`)
        let mut arena2 = GlobalArena::new();
        let f2 = arena2.intern_name_str(NameId::ANONYMOUS, "f2");
        let prop2 = arena2.intern_sort(LevelId::ZERO);
        let b0 = arena2.intern_bvar(0);
        arena2.push_decl(Decl::Definition {
            name: f2,
            level_params: Box::new([]),
            ty: prop2,
            val: b0,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: Box::new([f2]),
        });
        assert!(matches!(check_arena(&arena2), KernelOutcome::Rejected(_)));

        // 3. Undeclared universe param
        let mut arena3 = GlobalArena::new();
        let u3 = arena3.intern_name_str(NameId::ANONYMOUS, "u");
        let lu3 = arena3.intern_level(LevelNode::Param(u3));
        let sort_u3 = arena3.intern_sort(lu3);
        let f3 = arena3.intern_name_str(NameId::ANONYMOUS, "f3");
        arena3.push_decl(Decl::Axiom {
            name: f3,
            level_params: Box::new([]),
            ty: sort_u3,
            is_unsafe: false,
        });
        assert!(matches!(check_arena(&arena3), KernelOutcome::Rejected(_)));
    }

    #[test]
    fn ndjson_empty_and_parse_errors_rejected() {
        assert!(matches!(
            check_ndjson_bytes(b""),
            KernelOutcome::Rejected(_)
        ));
        assert!(matches!(
            check_ndjson_bytes(b"{not valid json}\n"),
            KernelOutcome::Rejected(_)
        ));
    }

    #[test]
    fn poisoned_out_param_and_opt_param_cannot_forge_recursor_or_prove_false() {
        use crate::types::{BinderInfo, InductiveInfo, RecursorInfo, RecursorRule};

        // 1. Poisoned `outParam.{u} (α : Sort u) : Sort u := ∀ (p : Prop), p → p`
        //    Then `inductive Evil : Prop | mk : outParam.{0} False → Evil`
        //    claiming `Evil.rec : (motive : Evil → Prop) → (∀ (a : False), motive (Evil.mk a)) → ∀ (t : Evil), motive t`.
        let mut arena = GlobalArena::new();
        let u = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(u));
        let sort_u = arena.intern_sort(lu);
        let sort0 = arena.intern_sort(LevelId::ZERO);

        let false_n = arena.intern_name_str(NameId::ANONYMOUS, "False");
        let false_rec_n = arena.intern_name_str(false_n, "rec");
        let false_c = arena.intern_const(false_n, &[]);
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);
        let b2 = arena.intern_bvar(2);

        // Minimal `False`
        let false_rec_ty = {
            let mot_dom = arena.intern_forall(NameId::ANONYMOUS, false_c, sort_u, BinderInfo::Default);
            let ret = arena.intern_app(b1, b0);
            let t_pi = arena.intern_forall(NameId::ANONYMOUS, false_c, ret, BinderInfo::Default);
            arena.intern_forall(NameId::ANONYMOUS, mot_dom, t_pi, BinderInfo::Default)
        };
        arena.push_inductive_block(
            vec![InductiveInfo {
                name: false_n,
                level_params: Box::new([]),
                ty: sort0,
                num_params: 0,
                num_indices: 0,
                all: Box::new([false_n]),
                ctors: Box::new([]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![],
            vec![RecursorInfo {
                name: false_rec_n,
                level_params: Box::new([u]),
                ty: false_rec_ty,
                all: Box::new([false_n]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 0,
                rules: Box::new([]),
                k: false,
                is_unsafe: false,
            }],
        );

        // `def outParam.{u} (α : Sort u) : Sort u := ∀ (p : Prop), p → p`
        let out_n = arena.intern_name_str(NameId::ANONYMOUS, "outParam");
        let out_ty = arena.intern_forall(NameId::ANONYMOUS, sort_u, sort_u, BinderInfo::Default);
        let id_prop = {
            let p_arrow_p = arena.intern_forall(NameId::ANONYMOUS, b0, b1, BinderInfo::Default);
            let all_p = arena.intern_forall(NameId::ANONYMOUS, sort0, p_arrow_p, BinderInfo::Default);
            arena.intern_lam(NameId::ANONYMOUS, sort_u, all_p, BinderInfo::Default)
        };
        arena.push_decl(Decl::Definition {
            name: out_n,
            level_params: Box::new([u]),
            ty: out_ty,
            val: id_prop,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: Box::new([out_n]),
        });

        // `Evil : Prop | mk : outParam.{0} False → Evil` with forged `Evil.rec` expecting `False → ...`
        let evil_n = arena.intern_name_str(NameId::ANONYMOUS, "Evil");
        let evil_mk = arena.intern_name_str(evil_n, "mk");
        let evil_rec = arena.intern_name_str(evil_n, "rec");
        let evil_c = arena.intern_const(evil_n, &[]);
        let evil_mk_c = arena.intern_const(evil_mk, &[]);
        let out_0_c = arena.intern_const(out_n, &[LevelId::ZERO]);
        let out_false = arena.intern_app(out_0_c, false_c);
        let evil_mk_ty = arena.intern_forall(NameId::ANONYMOUS, out_false, evil_c, BinderInfo::Default);

        // Forged `Evil.rec.{u} : ∀ (motive : Evil → Sort u), (∀ (a : False), motive (Evil.mk a)) → ∀ (t : Evil), motive t`
        let forged_rec_ty = {
            let mot_dom = arena.intern_forall(NameId::ANONYMOUS, evil_c, sort_u, BinderInfo::Default);
            let mk_b0 = arena.intern_app(evil_mk_c, b0);
            let mot_mk = arena.intern_app(b1, mk_b0);
            let forged_minor = arena.intern_forall(NameId::ANONYMOUS, false_c, mot_mk, BinderInfo::Default);
            let t_ret = arena.intern_app(b2, b0);
            let t_pi = arena.intern_forall(NameId::ANONYMOUS, evil_c, t_ret, BinderInfo::Default);
            let s_pi = arena.intern_forall(NameId::ANONYMOUS, forged_minor, t_pi, BinderInfo::Default);
            arena.intern_forall(NameId::ANONYMOUS, mot_dom, s_pi, BinderInfo::Default)
        };
        let forged_rhs = {
            let mot_dom = arena.intern_forall(NameId::ANONYMOUS, evil_c, sort_u, BinderInfo::Default);
            let mk_b0 = arena.intern_app(evil_mk_c, b0);
            let mot_mk = arena.intern_app(b1, mk_b0);
            let forged_minor = arena.intern_forall(NameId::ANONYMOUS, false_c, mot_mk, BinderInfo::Default);
            let body = arena.intern_app(b1, b0);
            let l_a = arena.intern_lam(NameId::ANONYMOUS, false_c, body, BinderInfo::Default);
            let l_min = arena.intern_lam(NameId::ANONYMOUS, forged_minor, l_a, BinderInfo::Default);
            arena.intern_lam(NameId::ANONYMOUS, mot_dom, l_min, BinderInfo::Default)
        };
        arena.push_inductive_block(
            vec![InductiveInfo {
                name: evil_n,
                level_params: Box::new([]),
                ty: sort0,
                num_params: 0,
                num_indices: 0,
                all: Box::new([evil_n]),
                ctors: Box::new([evil_mk]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: evil_mk,
                level_params: Box::new([]),
                ty: evil_mk_ty,
                indep_ind: evil_n,
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: evil_rec,
                level_params: Box::new([u]),
                ty: forged_rec_ty,
                all: Box::new([evil_n]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: evil_mk,
                    nfields: 1,
                    rhs: forged_rhs,
                }]),
                k: false,
                is_unsafe: false,
            }],
        );

        let outcome = check_arena(&arena);
        assert!(
            matches!(outcome, KernelOutcome::Rejected(_)),
            "poisoned outParam must NOT strip `outParam False` into `False`, got {outcome:?}"
        );

        // 2. Poisoned `optParam.{u} (α : Sort u) (_ : α) : Sort u := ∀ (p : Prop), p → p`
        let mut arena2 = GlobalArena::new();
        let u2 = arena2.intern_name_str(NameId::ANONYMOUS, "u");
        let lu2 = arena2.intern_level(LevelNode::Param(u2));
        let sort_u2 = arena2.intern_sort(lu2);
        let sort0_2 = arena2.intern_sort(LevelId::ZERO);
        let b0_2 = arena2.intern_bvar(0);
        let b1_2 = arena2.intern_bvar(1);

        let false_n2 = arena2.intern_name_str(NameId::ANONYMOUS, "False");
        let false_rec_n2 = arena2.intern_name_str(false_n2, "rec");
        let false_c2 = arena2.intern_const(false_n2, &[]);
        let false_rec_ty2 = {
            let mot_dom = arena2.intern_forall(NameId::ANONYMOUS, false_c2, sort_u2, BinderInfo::Default);
            let ret = arena2.intern_app(b1_2, b0_2);
            let t_pi = arena2.intern_forall(NameId::ANONYMOUS, false_c2, ret, BinderInfo::Default);
            arena2.intern_forall(NameId::ANONYMOUS, mot_dom, t_pi, BinderInfo::Default)
        };
        arena2.push_inductive_block(
            vec![InductiveInfo {
                name: false_n2,
                level_params: Box::new([]),
                ty: sort0_2,
                num_params: 0,
                num_indices: 0,
                all: Box::new([false_n2]),
                ctors: Box::new([]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![],
            vec![RecursorInfo {
                name: false_rec_n2,
                level_params: Box::new([u2]),
                ty: false_rec_ty2,
                all: Box::new([false_n2]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 0,
                rules: Box::new([]),
                k: false,
                is_unsafe: false,
            }],
        );

        let opt_n = arena2.intern_name_str(NameId::ANONYMOUS, "optParam");
        let opt_ty = {
            let d1 = arena2.intern_forall(NameId::ANONYMOUS, b0_2, sort_u2, BinderInfo::Default);
            arena2.intern_forall(NameId::ANONYMOUS, sort_u2, d1, BinderInfo::Default)
        };
        let opt_bad_val = {
            let p_arrow_p = arena2.intern_forall(NameId::ANONYMOUS, b0_2, b1_2, BinderInfo::Default);
            let all_p = arena2.intern_forall(NameId::ANONYMOUS, sort0_2, p_arrow_p, BinderInfo::Default);
            let l1 = arena2.intern_lam(NameId::ANONYMOUS, b0_2, all_p, BinderInfo::Default);
            arena2.intern_lam(NameId::ANONYMOUS, sort_u2, l1, BinderInfo::Default)
        };
        arena2.push_decl(Decl::Definition {
            name: opt_n,
            level_params: Box::new([u2]),
            ty: opt_ty,
            val: opt_bad_val,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: Box::new([opt_n]),
        });

        let true_n2 = arena2.intern_name_str(NameId::ANONYMOUS, "True");
        let true_intro2 = arena2.intern_name_str(true_n2, "intro");
        let true_rec2 = arena2.intern_name_str(true_n2, "rec");
        let true_c2 = arena2.intern_const(true_n2, &[]);
        let true_intro_c2 = arena2.intern_const(true_intro2, &[]);
        let true_rec_ty2 = {
            let mot_dom = arena2.intern_forall(NameId::ANONYMOUS, true_c2, sort_u2, BinderInfo::Default);
            let m_intro = arena2.intern_app(b0_2, true_intro_c2);
            let ret = arena2.intern_app(b1_2, b0_2);
            let t_pi = arena2.intern_forall(NameId::ANONYMOUS, true_c2, ret, BinderInfo::Default);
            let s_pi = arena2.intern_forall(NameId::ANONYMOUS, m_intro, t_pi, BinderInfo::Default);
            arena2.intern_forall(NameId::ANONYMOUS, mot_dom, s_pi, BinderInfo::Default)
        };
        let true_rhs2 = {
            let mot_dom = arena2.intern_forall(NameId::ANONYMOUS, true_c2, sort_u2, BinderInfo::Default);
            let m_intro = arena2.intern_app(b0_2, true_intro_c2);
            let l_m = arena2.intern_lam(NameId::ANONYMOUS, m_intro, b0_2, BinderInfo::Default);
            arena2.intern_lam(NameId::ANONYMOUS, mot_dom, l_m, BinderInfo::Default)
        };
        arena2.push_inductive_block(
            vec![InductiveInfo {
                name: true_n2,
                level_params: Box::new([]),
                ty: sort0_2,
                num_params: 0,
                num_indices: 0,
                all: Box::new([true_n2]),
                ctors: Box::new([true_intro2]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: true_intro2,
                level_params: Box::new([]),
                ty: true_c2,
                indep_ind: true_n2,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: true_rec2,
                level_params: Box::new([u2]),
                ty: true_rec_ty2,
                all: Box::new([true_n2]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: true_intro2,
                    nfields: 0,
                    rhs: true_rhs2,
                }]),
                k: false,
                is_unsafe: false,
            }],
        );

        let opt_false = {
            let t = arena2.intern_const(opt_n, &[LevelId::ZERO]);
            let t = arena2.intern_app(t, true_c2);
            arena2.intern_app(t, true_intro_c2)
        };
        let evil2_n = arena2.intern_name_str(NameId::ANONYMOUS, "EvilOpt");
        let evil2_mk = arena2.intern_name_str(evil2_n, "mk");
        let evil2_rec = arena2.intern_name_str(evil2_n, "rec");
        let evil2_c = arena2.intern_const(evil2_n, &[]);
        let evil2_mk_c = arena2.intern_const(evil2_mk, &[]);
        let evil2_mk_ty = arena2.intern_forall(NameId::ANONYMOUS, opt_false, evil2_c, BinderInfo::Default);
        let b2_2 = arena2.intern_bvar(2);
        let forged_rec_ty2 = {
            let mot_dom = arena2.intern_forall(NameId::ANONYMOUS, evil2_c, sort_u2, BinderInfo::Default);
            let mk_b0 = arena2.intern_app(evil2_mk_c, b0_2);
            let mot_mk = arena2.intern_app(b1_2, mk_b0);
            let forged_minor = arena2.intern_forall(NameId::ANONYMOUS, true_c2, mot_mk, BinderInfo::Default);
            let t_ret = arena2.intern_app(b2_2, b0_2);
            let t_pi = arena2.intern_forall(NameId::ANONYMOUS, evil2_c, t_ret, BinderInfo::Default);
            let s_pi = arena2.intern_forall(NameId::ANONYMOUS, forged_minor, t_pi, BinderInfo::Default);
            arena2.intern_forall(NameId::ANONYMOUS, mot_dom, s_pi, BinderInfo::Default)
        };
        let forged_rhs2 = {
            let mot_dom = arena2.intern_forall(NameId::ANONYMOUS, evil2_c, sort_u2, BinderInfo::Default);
            let mk_b0 = arena2.intern_app(evil2_mk_c, b0_2);
            let mot_mk = arena2.intern_app(b1_2, mk_b0);
            let forged_minor = arena2.intern_forall(NameId::ANONYMOUS, true_c2, mot_mk, BinderInfo::Default);
            let body = arena2.intern_app(b1_2, b0_2);
            let l_a = arena2.intern_lam(NameId::ANONYMOUS, true_c2, body, BinderInfo::Default);
            let l_min = arena2.intern_lam(NameId::ANONYMOUS, forged_minor, l_a, BinderInfo::Default);
            arena2.intern_lam(NameId::ANONYMOUS, mot_dom, l_min, BinderInfo::Default)
        };
        arena2.push_inductive_block(
            vec![InductiveInfo {
                name: evil2_n,
                level_params: Box::new([]),
                ty: sort0_2,
                num_params: 0,
                num_indices: 0,
                all: Box::new([evil2_n]),
                ctors: Box::new([evil2_mk]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: evil2_mk,
                level_params: Box::new([]),
                ty: evil2_mk_ty,
                indep_ind: evil2_n,
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: evil2_rec,
                level_params: Box::new([u2]),
                ty: forged_rec_ty2,
                all: Box::new([evil2_n]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: evil2_mk,
                    nfields: 1,
                    rhs: forged_rhs2,
                }]),
                k: false,
                is_unsafe: false,
            }],
        );

        let outcome2 = check_arena(&arena2);
        assert!(
            matches!(outcome2, KernelOutcome::Rejected(_)),
            "poisoned optParam must NOT strip `optParam True True.intro` into `True`, got {outcome2:?}"
        );

        // 3. Genuine `def outParam.{u} (α : Sort u) : Sort u := α` MUST still verify & accept!
        let mut arena3 = GlobalArena::new();
        let u3 = arena3.intern_name_str(NameId::ANONYMOUS, "u");
        let lu3 = arena3.intern_level(LevelNode::Param(u3));
        let sort_u3 = arena3.intern_sort(lu3);
        let sort0_3 = arena3.intern_sort(LevelId::ZERO);
        let b0_3 = arena3.intern_bvar(0);
        let b1_3 = arena3.intern_bvar(1);
        let b2_3 = arena3.intern_bvar(2);

        let false_n3 = arena3.intern_name_str(NameId::ANONYMOUS, "False");
        let false_rec_n3 = arena3.intern_name_str(false_n3, "rec");
        let false_c3 = arena3.intern_const(false_n3, &[]);
        let false_rec_ty3 = {
            let mot_dom = arena3.intern_forall(NameId::ANONYMOUS, false_c3, sort_u3, BinderInfo::Default);
            let ret = arena3.intern_app(b1_3, b0_3);
            let t_pi = arena3.intern_forall(NameId::ANONYMOUS, false_c3, ret, BinderInfo::Default);
            arena3.intern_forall(NameId::ANONYMOUS, mot_dom, t_pi, BinderInfo::Default)
        };
        arena3.push_inductive_block(
            vec![InductiveInfo {
                name: false_n3,
                level_params: Box::new([]),
                ty: sort0_3,
                num_params: 0,
                num_indices: 0,
                all: Box::new([false_n3]),
                ctors: Box::new([]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![],
            vec![RecursorInfo {
                name: false_rec_n3,
                level_params: Box::new([u3]),
                ty: false_rec_ty3,
                all: Box::new([false_n3]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 0,
                rules: Box::new([]),
                k: false,
                is_unsafe: false,
            }],
        );

        let out_n3 = arena3.intern_name_str(NameId::ANONYMOUS, "outParam");
        let out_ty3 = arena3.intern_forall(NameId::ANONYMOUS, sort_u3, sort_u3, BinderInfo::Default);
        let out_val3 = arena3.intern_lam(NameId::ANONYMOUS, sort_u3, b0_3, BinderInfo::Default);
        arena3.push_decl(Decl::Definition {
            name: out_n3,
            level_params: Box::new([u3]),
            ty: out_ty3,
            val: out_val3,
            hints: ReducibilityHints::Regular(0),
            safety: DefinitionSafety::Safe,
            all: Box::new([out_n3]),
        });

        let good_n3 = arena3.intern_name_str(NameId::ANONYMOUS, "Good");
        let good_mk3 = arena3.intern_name_str(good_n3, "mk");
        let good_rec3 = arena3.intern_name_str(good_n3, "rec");
        let good_c3 = arena3.intern_const(good_n3, &[]);
        let good_mk_c3 = arena3.intern_const(good_mk3, &[]);
        let out_0_c3 = arena3.intern_const(out_n3, &[LevelId::ZERO]);
        let out_false3 = arena3.intern_app(out_0_c3, false_c3);
        let good_mk_ty3 = arena3.intern_forall(NameId::ANONYMOUS, out_false3, good_c3, BinderInfo::Default);
        let good_rec_ty3 = {
            let mot_dom = arena3.intern_forall(NameId::ANONYMOUS, good_c3, sort_u3, BinderInfo::Default);
            let mk_b0 = arena3.intern_app(good_mk_c3, b0_3);
            let mot_mk = arena3.intern_app(b1_3, mk_b0);
            let minor = arena3.intern_forall(NameId::ANONYMOUS, false_c3, mot_mk, BinderInfo::Default);
            let t_ret = arena3.intern_app(b2_3, b0_3);
            let t_pi = arena3.intern_forall(NameId::ANONYMOUS, good_c3, t_ret, BinderInfo::Default);
            let s_pi = arena3.intern_forall(NameId::ANONYMOUS, minor, t_pi, BinderInfo::Default);
            arena3.intern_forall(NameId::ANONYMOUS, mot_dom, s_pi, BinderInfo::Default)
        };
        let good_rhs3 = {
            let mot_dom = arena3.intern_forall(NameId::ANONYMOUS, good_c3, sort_u3, BinderInfo::Default);
            let mk_b0 = arena3.intern_app(good_mk_c3, b0_3);
            let mot_mk = arena3.intern_app(b1_3, mk_b0);
            let minor = arena3.intern_forall(NameId::ANONYMOUS, false_c3, mot_mk, BinderInfo::Default);
            let body = arena3.intern_app(b1_3, b0_3);
            let l_a = arena3.intern_lam(NameId::ANONYMOUS, false_c3, body, BinderInfo::Default);
            let l_min = arena3.intern_lam(NameId::ANONYMOUS, minor, l_a, BinderInfo::Default);
            arena3.intern_lam(NameId::ANONYMOUS, mot_dom, l_min, BinderInfo::Default)
        };
        arena3.push_inductive_block(
            vec![InductiveInfo {
                name: good_n3,
                level_params: Box::new([]),
                ty: sort0_3,
                num_params: 0,
                num_indices: 0,
                all: Box::new([good_n3]),
                ctors: Box::new([good_mk3]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: good_mk3,
                level_params: Box::new([]),
                ty: good_mk_ty3,
                indep_ind: good_n3,
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: good_rec3,
                level_params: Box::new([u3]),
                ty: good_rec_ty3,
                all: Box::new([good_n3]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: good_mk3,
                    nfields: 1,
                    rhs: good_rhs3,
                }]),
                k: false,
                is_unsafe: false,
            }],
        );

        let outcome3 = check_arena(&arena3);
        assert!(
            matches!(outcome3, KernelOutcome::Accepted),
            "genuine identity outParam must be verified & stripped in recursor synthesis, got {outcome3:?}"
        );
    }
}
