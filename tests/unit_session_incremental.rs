use fast_lean_kernel::{
    arena::intern::{ExprInput, GlobalArena},
    kernel::{
        builtins_pin::verify_builtins,
        decl::{topo_sort_arena_range, topo_sort_olean_arena, CheckConfig},
        CheckPolicy, V2Session,
    },
    parse::{
        olean_loader::{LoadOptions, OleanSearchPath},
        olean_private::load_module_closure_with_private,
    },
    types::{
        BinderInfo, Decl, DeclId, DefinitionSafety, KernelOutcome, LevelId, NameId,
        ReducibilityHints,
    },
};

#[test]
fn incremental_session_retains_base_cache_across_delta_rollbacks() {
    let mut arena = GlobalArena::new();
    let n_p = arena.intern_name_str(NameId::ANONYMOUS, "BaseP");
    let n_x = arena.intern_name_str(NameId::ANONYMOUS, "x");
    let n_id = arena.intern_name_str(NameId::ANONYMOUS, "base_id");
    let n_base_thm = arena.intern_name_str(NameId::ANONYMOUS, "base_thm");

    let e_prop = arena.intern_expr(ExprInput::Sort(LevelId::ZERO));
    let e_b0 = arena.intern_expr(ExprInput::BVar(0));
    let e_p = arena.intern_expr(ExprInput::Const {
        name: n_p,
        levels: &[],
    });
    let e_imp = arena.intern_expr(ExprInput::ForallE {
        binder_name: n_x,
        domain_ty: e_p,
        body: e_p,
        binder_info: BinderInfo::Default,
    });
    let e_lam = arena.intern_expr(ExprInput::Lam {
        binder_name: n_x,
        domain_ty: e_p,
        body: e_b0,
        binder_info: BinderInfo::Default,
    });
    let e_id = arena.intern_expr(ExprInput::Const {
        name: n_id,
        levels: &[],
    });
    let e_app = arena.intern_expr(ExprInput::App {
        fn_id: e_id,
        arg_id: e_b0,
    });
    let e_proof = arena.intern_expr(ExprInput::Lam {
        binder_name: n_x,
        domain_ty: e_p,
        body: e_app,
        binder_info: BinderInfo::Default,
    });

    arena.push_decl(Decl::Axiom {
        name: n_p,
        level_params: Box::default(),
        ty: e_prop,
        is_unsafe: false,
    });
    arena.push_decl(Decl::Definition {
        name: n_id,
        level_params: Box::default(),
        ty: e_imp,
        val: e_lam,
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
        all: vec![n_id].into(),
    });
    arena.push_decl(Decl::Theorem {
        name: n_base_thm,
        level_params: Box::default(),
        ty: e_imp,
        val: e_proof,
        all: vec![n_base_thm].into(),
    });

    let base_ckpt = arena.checkpoint();
    let cfg = CheckConfig {
        num_threads: 2,
        policy: CheckPolicy::OleanLibrary,
        cache_shard_limit: 64,
    };
    let (session_res, base_stats) = V2Session::from_arena(&arena, cfg);
    let mut session = session_res.expect("base arena must verify");
    assert_eq!(base_stats.total_decls, 3);
    assert_eq!(session.verified_decl_len(), 3);

    for round in 0..5u64 {
        let thm_name = arena.intern_name_str(NameId::ANONYMOUS, &format!("delta_thm_{round}"));
        if round % 2 == 0 {
            arena.push_decl(Decl::Theorem {
                name: thm_name,
                level_params: Box::default(),
                ty: e_imp,
                val: e_proof,
                all: vec![thm_name].into(),
            });
            let (outcome, delta_stats) = session.check_delta(&arena, 2, &[], &[]);
            assert!(
                matches!(outcome, KernelOutcome::Accepted),
                "round {round} expected Accepted, got {outcome:?}"
            );
            assert_eq!(delta_stats.total_decls, 1);
        } else {
            arena.push_decl(Decl::Theorem {
                name: thm_name,
                level_params: Box::default(),
                ty: e_imp,
                val: e_prop,
                all: vec![thm_name].into(),
            });
            let (outcome, _) = session.check_delta(&arena, 2, &[], &[]);
            assert!(
                matches!(outcome, KernelOutcome::Rejected(_)),
                "round {round} expected Rejected, got {outcome:?}"
            );
        }

        session.rollback_delta();
        arena.rollback(base_ckpt);
        assert_eq!(arena.checkpoint(), base_ckpt);
    }
}

#[test]
fn incremental_session_rejects_different_arena_with_same_length() {
    let build_single_axiom_arena = |ax_name: &str| {
        let mut a = GlobalArena::new();
        let n = a.intern_name_str(NameId::ANONYMOUS, ax_name);
        let prop = a.intern_expr(ExprInput::Sort(LevelId::ZERO));
        a.push_decl(Decl::Axiom {
            name: n,
            level_params: Box::default(),
            ty: prop,
            is_unsafe: false,
        });
        a
    };

    let arena_a = build_single_axiom_arena("AxA");
    let arena_b = build_single_axiom_arena("AxB");
    assert_eq!(arena_a.decls.len(), arena_b.decls.len());
    assert_ne!(arena_a.arena_id(), arena_b.arena_id());

    let cfg = CheckConfig {
        num_threads: 1,
        policy: CheckPolicy::OleanLibrary,
        cache_shard_limit: 16,
    };
    let (session_res, _) = V2Session::from_arena(&arena_a, cfg);
    let mut session = session_res.expect("base arena_a verifies");
    assert_eq!(session.arena_id(), Some(arena_a.arena_id()));

    let (outcome, _) = session.check_delta(&arena_b, 1, &[], &[]);
    match outcome {
        KernelOutcome::Rejected(err) => assert_eq!(err.code, "ARENA_MISMATCH"),
        other => panic!("expected Rejected(ARENA_MISMATCH), got {other:?}"),
    }
}

#[test]
fn incremental_compiler_partials_keep_signature_and_body_visibility_isolated() {
    let mut arena = GlobalArena::new();
    let n_p = arena.intern_name_str(NameId::ANONYMOUS, "P");
    let n_x = arena.intern_name_str(NameId::ANONYMOUS, "x");
    let n_base_parent = arena.intern_name_str(NameId::ANONYMOUS, "BaseImpl");
    let n_base_rec = arena.intern_name_str(n_base_parent, "_unsafe_rec");

    let e_prop = arena.intern_expr(ExprInput::Sort(LevelId::ZERO));
    let e_b0 = arena.intern_expr(ExprInput::BVar(0));
    let e_p = arena.intern_expr(ExprInput::Const {
        name: n_p,
        levels: &[],
    });
    let e_p_to_p = arena.intern_expr(ExprInput::ForallE {
        binder_name: n_x,
        domain_ty: e_p,
        body: e_p,
        binder_info: BinderInfo::Default,
    });
    let e_base_rec = arena.intern_expr(ExprInput::Const {
        name: n_base_rec,
        levels: &[],
    });
    let e_base_rec_app = arena.intern_expr(ExprInput::App {
        fn_id: e_base_rec,
        arg_id: e_b0,
    });
    let e_base_rec_val = arena.intern_expr(ExprInput::Lam {
        binder_name: n_x,
        domain_ty: e_p,
        body: e_base_rec_app,
        binder_info: BinderInfo::Default,
    });

    arena.push_decl(Decl::Axiom {
        name: n_p,
        level_params: Box::default(),
        ty: e_prop,
        is_unsafe: false,
    });
    arena.push_decl(Decl::Definition {
        name: n_base_rec,
        level_params: Box::default(),
        ty: e_p_to_p,
        val: e_base_rec_val,
        hints: ReducibilityHints::Opaque,
        safety: DefinitionSafety::Partial,
        all: vec![n_base_rec].into(),
    });

    let base_ckpt = arena.checkpoint();
    let cfg = CheckConfig {
        num_threads: 2,
        policy: CheckPolicy::OleanLibrary,
        cache_shard_limit: 32,
    };
    let (session_res, _) = V2Session::from_arena(&arena, cfg);
    let mut session = session_res.expect("base with compiler partial verifies");

    // 1. Phase 2 (body): delta compiler partial body referencing base compiler partial MUST pass.
    let n_delta_parent = arena.intern_name_str(NameId::ANONYMOUS, "DeltaImpl");
    let n_delta_rec = arena.intern_name_str(n_delta_parent, "_unsafe_rec");
    arena.push_decl(Decl::Definition {
        name: n_delta_rec,
        level_params: Box::default(),
        ty: e_p_to_p,
        val: e_base_rec_val,
        hints: ReducibilityHints::Opaque,
        safety: DefinitionSafety::Partial,
        all: vec![n_delta_rec].into(),
    });
    let (ok_delta, _) = session.check_delta(&arena, 2, &[], &[]);
    assert!(
        matches!(ok_delta, KernelOutcome::Accepted),
        "delta compiler partial calling base compiler partial should be accepted, got {ok_delta:?}"
    );
    session.rollback_delta();
    arena.rollback(base_ckpt);

    // 2. Logical decl referencing base compiler partial MUST still be rejected.
    let n_bad_thm = arena.intern_name_str(NameId::ANONYMOUS, "BadLogical");
    arena.push_decl(Decl::Theorem {
        name: n_bad_thm,
        level_params: Box::default(),
        ty: e_p_to_p,
        val: e_base_rec_val,
        all: vec![n_bad_thm].into(),
    });
    let (rej_logical, _) = session.check_delta(&arena, 2, &[], &[]);
    assert!(
        matches!(rej_logical, KernelOutcome::Rejected(_)),
        "logical decl must not see base compiler partial, got {rej_logical:?}"
    );
    session.rollback_delta();
    arena.rollback(base_ckpt);

    // 3. Compiler-only signature referencing another compiler implementation.
    let n_pred = arena.intern_name_str(NameId::ANONYMOUS, "Pred");
    let e_pred_ty = arena.intern_expr(ExprInput::ForallE {
        binder_name: n_x,
        domain_ty: e_p_to_p,
        body: e_prop,
        binder_info: BinderInfo::Default,
    });
    let e_pred = arena.intern_expr(ExprInput::Const {
        name: n_pred,
        levels: &[],
    });
    let e_bad_sig_ty = arena.intern_expr(ExprInput::App {
        fn_id: e_pred,
        arg_id: e_base_rec,
    });
    let n_bad_sig_parent = arena.intern_name_str(NameId::ANONYMOUS, "BadSig");
    let n_bad_sig_rec = arena.intern_name_str(n_bad_sig_parent, "_unsafe_rec");
    let e_bad_sig_const = arena.intern_expr(ExprInput::Const {
        name: n_bad_sig_rec,
        levels: &[],
    });
    arena.push_decl(Decl::Axiom {
        name: n_pred,
        level_params: Box::default(),
        ty: e_pred_ty,
        is_unsafe: false,
    });
    arena.push_decl(Decl::Definition {
        name: n_bad_sig_rec,
        level_params: Box::default(),
        ty: e_bad_sig_ty,
        val: e_bad_sig_const,
        hints: ReducibilityHints::Opaque,
        safety: DefinitionSafety::Partial,
        all: vec![n_bad_sig_rec].into(),
    });
    let (ok_sig, _) = session.check_delta(&arena, 2, &[], &[]);
    assert!(
        matches!(ok_sig, KernelOutcome::Accepted),
        "compiler-only signature referencing base implementation should verify, got {ok_sig:?}"
    );
    session.rollback_delta();

    let signatures_ckpt = arena.checkpoint();
    let n_escape = arena.intern_name_str(NameId::ANONYMOUS, "CompilerSignatureEscape");
    let e_id_p = arena.intern_expr(ExprInput::Lam {
        binder_name: n_x,
        domain_ty: e_p,
        body: e_b0,
        binder_info: BinderInfo::Default,
    });
    arena.push_decl(Decl::Theorem {
        name: n_escape,
        level_params: Box::default(),
        ty: e_p_to_p,
        val: e_id_p,
        all: vec![n_escape].into(),
    });
    let e_escape_val = arena.intern_expr(ExprInput::LetE {
        binder_name: n_x,
        ty: e_bad_sig_ty,
        value: e_bad_sig_const,
        body: e_id_p,
        non_dep: false,
    });
    let extra = Decl::Theorem {
        name: n_escape,
        level_params: Box::default(),
        ty: e_p_to_p,
        val: e_escape_val,
        all: vec![n_escape].into(),
    };
    let (rej_extra, _) = session.check_delta(&arena, 2, &[extra], &[]);
    assert!(
        matches!(rej_extra, KernelOutcome::Rejected(ref err) if err.code == "UNKNOWN_CONST"),
        "post-compiler logical checking must not see compiler signatures, got {rej_extra:?}"
    );
    session.rollback_delta();
    arena.rollback(signatures_ckpt);

    for safety in [DefinitionSafety::Safe, DefinitionSafety::Partial] {
        let n_escape = arena.intern_name_str(NameId::ANONYMOUS, "LogicalHeaderEscape");
        arena.push_decl(Decl::Definition {
            name: n_escape,
            level_params: Box::default(),
            ty: e_bad_sig_ty,
            val: e_prop,
            hints: ReducibilityHints::Opaque,
            safety,
            all: vec![n_escape].into(),
        });
        let (rej_header, _) = session.check_delta(&arena, 2, &[], &[]);
        assert!(
            matches!(rej_header, KernelOutcome::Rejected(ref err) if err.code == "UNKNOWN_CONST"),
            "{safety:?} logical signature must not see compiler partials, got {rej_header:?}"
        );
        session.rollback_delta();
        arena.rollback(signatures_ckpt);
    }
    arena.rollback(base_ckpt);
}

#[test]
fn topo_sort_arena_range_reorders_out_of_order_delta_without_touching_base() {
    let mut arena = GlobalArena::new();
    let n_p = arena.intern_name_str(NameId::ANONYMOUS, "BaseP");
    let n_x = arena.intern_name_str(NameId::ANONYMOUS, "x");
    let e_prop = arena.intern_expr(ExprInput::Sort(LevelId::ZERO));
    let e_b0 = arena.intern_expr(ExprInput::BVar(0));
    let e_p = arena.intern_expr(ExprInput::Const {
        name: n_p,
        levels: &[],
    });
    let e_imp = arena.intern_expr(ExprInput::ForallE {
        binder_name: n_x,
        domain_ty: e_p,
        body: e_p,
        binder_info: BinderInfo::Default,
    });
    arena.push_decl(Decl::Axiom {
        name: n_p,
        level_params: Box::default(),
        ty: e_prop,
        is_unsafe: false,
    });

    let base_ckpt = arena.checkpoint();
    let cfg = CheckConfig {
        num_threads: 2,
        policy: CheckPolicy::OleanLibrary,
        cache_shard_limit: 32,
    };
    let (session_res, _) = V2Session::from_arena(&arena, cfg);
    let mut session = session_res.expect("base verifies");

    let n_thm = arena.intern_name_str(NameId::ANONYMOUS, "delta_thm");
    let n_helper = arena.intern_name_str(NameId::ANONYMOUS, "delta_helper");
    let e_helper = arena.intern_expr(ExprInput::Const {
        name: n_helper,
        levels: &[],
    });
    let e_app = arena.intern_expr(ExprInput::App {
        fn_id: e_helper,
        arg_id: e_b0,
    });
    let e_thm_val = arena.intern_expr(ExprInput::Lam {
        binder_name: n_x,
        domain_ty: e_p,
        body: e_app,
        binder_info: BinderInfo::Default,
    });
    let e_helper_val = arena.intern_expr(ExprInput::Lam {
        binder_name: n_x,
        domain_ty: e_p,
        body: e_b0,
        binder_info: BinderInfo::Default,
    });

    arena.push_decl(Decl::Theorem {
        name: n_thm,
        level_params: Box::default(),
        ty: e_imp,
        val: e_thm_val,
        all: vec![n_thm].into(),
    });
    arena.push_decl(Decl::Definition {
        name: n_helper,
        level_params: Box::default(),
        ty: e_imp,
        val: e_helper_val,
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
        all: vec![n_helper].into(),
    });

    topo_sort_arena_range(&mut arena, base_ckpt.decls_len).expect("delta topo sort");
    assert_eq!(arena.decls[0].name(), n_p);
    assert_eq!(arena.decls[1].name(), n_helper);
    assert_eq!(arena.decls[2].name(), n_thm);
    assert_eq!(arena.get_decl_id(n_helper), Some(DeclId(1)));
    assert_eq!(arena.get_decl_id(n_thm), Some(DeclId(2)));

    let (outcome, _) = session.check_delta(&arena, 2, &[], &[]);
    assert!(
        matches!(outcome, KernelOutcome::Accepted),
        "reordered delta should be accepted, got {outcome:?}"
    );
    session.rollback_delta();
    arena.rollback(base_ckpt);
    assert_eq!(arena.checkpoint(), base_ckpt);
}

#[test]
fn verify_builtins_accepts_real_lean4_prelude_if_present() {
    let Some(lp_os) = std::env::var_os("LEAN_INIT_LIB") else {
        return;
    };
    let lp = std::path::PathBuf::from(lp_os);
    if !lp.join("Init").join("Prelude.olean").exists() {
        return;
    }
    let search = OleanSearchPath::new([&lp]);
    let (mut arena, _) = load_module_closure_with_private(
        &search,
        &["Init.Prelude"],
        LoadOptions::default(),
        2,
    )
    .unwrap();
    topo_sort_olean_arena(&mut arena).unwrap();
    let report = verify_builtins(&arena).expect("real Lean 4 Init.Prelude must pass");
    assert!(report.verified_count >= 30);
}
