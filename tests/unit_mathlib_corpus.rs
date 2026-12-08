#![forbid(unsafe_code)]

use fast_lean_kernel::arena::intern::GlobalArena;
use fast_lean_kernel::parse::olean_loader::{load_module_closure, LoadOptions, OleanSearchPath};
use fast_lean_kernel::sched::{DeclDag, WeightedSchedule};
use fast_lean_kernel::types::{Decl, DefinitionSafety, ExprId, LevelId, NameId, ReducibilityHints};
use std::collections::HashSet;
use std::env;
use std::fs;
use std::path::PathBuf;

#[derive(Clone, Copy, Debug, Default, PartialEq)]
struct ExprProfile {
    theorem_only: usize,
    theorem_reachable: usize,
    retained_reachable: usize,
    total_exprs: usize,
}

impl ExprProfile {
    fn theorem_only_ratio(self) -> f64 {
        if self.total_exprs == 0 {
            0.0
        } else {
            self.theorem_only as f64 / self.total_exprs as f64
        }
    }
}

fn roots(decl: &Decl) -> Vec<ExprId> {
    match decl {
        Decl::Axiom { ty, .. } | Decl::Quot { ty, .. } => vec![*ty],
        Decl::Definition { ty, val, .. }
        | Decl::Theorem { ty, val, .. }
        | Decl::Opaque { ty, val, .. } => vec![*ty, *val],
        Decl::Inductive(info) => vec![info.ty],
        Decl::Constructor(info) => vec![info.ty],
        Decl::Recursor(info) => std::iter::once(info.ty)
            .chain(info.rules.iter().map(|rule| rule.rhs))
            .collect(),
    }
}

fn reachable(arena: &GlobalArena, start: impl IntoIterator<Item = ExprId>) -> HashSet<ExprId> {
    let mut seen = HashSet::new();
    let mut stack: Vec<_> = start.into_iter().collect();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let expr = arena.get_expr(id);
        use fast_lean_kernel::types::ExprTag::*;
        match expr.tag {
            App | Lam | ForallE => stack.extend([ExprId(expr.a), ExprId(expr.b)]),
            LetE => stack.extend([ExprId(expr.a), ExprId(expr.b), ExprId(expr.c)]),
            Proj => stack.push(ExprId(expr.c)),
            MData => stack.push(ExprId(expr.a)),
            _ => {}
        }
    }
    seen
}

fn profile(arena: &GlobalArena) -> ExprProfile {
    let theorem_roots = arena.decls.iter().filter_map(|decl| match decl {
        Decl::Theorem { ty: _, val, .. } => Some(*val),
        _ => None,
    });
    let theorem = reachable(arena, theorem_roots);
    let retained = reachable(
        arena,
        arena.decls.iter().flat_map(|decl| match decl {
            Decl::Theorem { ty, .. } => vec![*ty],
            _ => roots(decl),
        }),
    );
    ExprProfile {
        theorem_only: theorem.difference(&retained).count(),
        theorem_reachable: theorem.len(),
        retained_reachable: retained.len(),
        total_exprs: arena.num_exprs(),
    }
}

fn empty_decl(arena: &mut GlobalArena, idx: u32) {
    let name = arena.intern_name_str(NameId::ANONYMOUS, &format!("d{idx}"));
    let ty = arena.intern_sort(LevelId::ZERO);
    arena.push_decl(Decl::Axiom {
        name,
        level_params: Box::new([]),
        ty,
        is_unsafe: false,
    });
}

#[test]
fn theorem_only_ratio_includes_retained_and_unreachable_expressions() {
    let mut arena = GlobalArena::new();
    let name = arena.intern_name_str(NameId::ANONYMOUS, "t");
    let ty = arena.intern_sort(LevelId::ZERO);
    let proof = arena.intern_bvar(0);
    arena.push_decl(Decl::Theorem {
        name,
        level_params: Box::new([]),
        ty,
        val: proof,
        all: Box::new([]),
    });
    let p = profile(&arena);
    assert_eq!(p.theorem_only, 1);
    assert_eq!(p.retained_reachable, 1);
    assert_eq!(p.total_exprs, 2);
    assert_eq!(p.theorem_only_ratio(), 0.5);
    arena.intern_bvar(99);
    assert_eq!(profile(&arena).theorem_only_ratio(), 1.0 / 3.0);
}

#[test]
fn theorem_expression_shared_with_own_type_is_not_exclusive() {
    let mut arena = GlobalArena::new();
    let name = arena.intern_name_str(NameId::ANONYMOUS, "shared");
    let ty = arena.intern_sort(LevelId::ZERO);
    arena.push_decl(Decl::Theorem {
        name,
        level_params: Box::new([]),
        ty,
        val: ty,
        all: Box::new([]),
    });
    assert_eq!(profile(&arena).theorem_only, 0);
    assert_eq!(profile(&arena).theorem_only_ratio(), 0.0);
}

#[test]
fn theorem_proof_child_shared_with_another_type_is_retained() {
    let mut arena = GlobalArena::new();
    let ty = arena.intern_sort(LevelId::ZERO);
    let shared = arena.intern_bvar(0);
    let proof = arena.intern_app(ty, shared);
    let other_proof = arena.intern_bvar(1);
    for (label, ty, val) in [("first", ty, proof), ("second", shared, other_proof)] {
        let name = arena.intern_name_str(NameId::ANONYMOUS, label);
        arena.push_decl(Decl::Theorem {
            name,
            level_params: Box::new([]),
            ty,
            val,
            all: Box::new([]),
        });
    }
    let result = profile(&arena);
    assert_eq!(result.theorem_reachable, 4);
    assert_eq!(result.retained_reachable, 2);
    assert_eq!(result.theorem_only, 2);
    assert_eq!(result.theorem_only_ratio(), 0.5);
}

#[test]
fn theorem_expression_shared_with_definition_is_not_exclusive() {
    let mut arena = GlobalArena::new();
    let ty = arena.intern_sort(LevelId::ZERO);
    let val = arena.intern_bvar(0);
    for (label, theorem) in [("thm", true), ("def", false)] {
        let name = arena.intern_name_str(NameId::ANONYMOUS, label);
        if theorem {
            arena.push_decl(Decl::Theorem {
                name,
                level_params: Box::new([]),
                ty,
                val,
                all: Box::new([]),
            });
        } else {
            arena.push_decl(Decl::Definition {
                name,
                level_params: Box::new([]),
                ty,
                val,
                hints: ReducibilityHints::Opaque,
                safety: DefinitionSafety::Safe,
                all: Box::new([]),
            });
        }
    }
    assert_eq!(profile(&arena).theorem_only, 0);
}

#[test]
fn wide_dag_has_parallel_roots_and_finite_schedule() {
    let mut arena = GlobalArena::new();
    for i in 0..32 {
        empty_decl(&mut arena, i);
    }
    let dag = DeclDag::from_arena(&arena);
    let stats = dag.stats();
    let schedule = WeightedSchedule::from_arena(&arena, &dag).stats();
    assert_eq!(stats.nodes, 32);
    assert_eq!(stats.max_width, 32);
    assert_eq!(stats.critical_path, 1);
    assert_eq!(schedule.total_weight, 32);
    assert_eq!(schedule.max_node_weight, 1);
    assert_eq!(schedule.weighted_critical_path, 1);
    assert_eq!(schedule.ideal_weighted_speedup, 32.0);
}

#[test]
fn chain_dag_critical_path_equals_node_count() {
    let mut arena = GlobalArena::new();
    let ty = arena.intern_sort(LevelId::ZERO);
    let mut previous = None;
    for i in 0..12 {
        let name = arena.intern_name_str(NameId::ANONYMOUS, &format!("c{i}"));
        let val = if let Some(dep) = previous {
            arena.intern_const(dep, &[])
        } else {
            arena.intern_bvar(i)
        };
        let id = arena.push_decl(Decl::Definition {
            name,
            level_params: Box::new([]),
            ty,
            val,
            hints: ReducibilityHints::Opaque,
            safety: DefinitionSafety::Safe,
            all: Box::new([]),
        });
        previous = Some(arena.get_decl(id).name());
    }
    let dag = DeclDag::from_arena(&arena);
    assert_eq!(dag.stats().critical_path, dag.stats().nodes);
    assert_eq!(dag.stats().max_width, 1);
    let schedule = WeightedSchedule::from_arena(&arena, &dag).stats();
    assert_eq!(schedule.total_weight, 24);
    assert_eq!(schedule.max_node_weight, 2);
    assert_eq!(schedule.weighted_critical_path, schedule.total_weight);
    assert_eq!(schedule.ideal_weighted_speedup, 1.0);
}

#[test]
fn inductive_block_is_one_atomic_dag_node() {
    use fast_lean_kernel::types::{ConstructorInfo, InductiveInfo};
    let mut arena = GlobalArena::new();
    let base = arena.intern_name_str(NameId::ANONYMOUS, "Base");
    let ind = arena.intern_name_str(NameId::ANONYMOUS, "Choice");
    let ctor = arena.intern_name_str(ind, "left");
    let ty = arena.intern_sort(LevelId::ZERO);
    arena.push_decl(Decl::Axiom {
        name: base,
        level_params: Box::new([]),
        ty,
        is_unsafe: false,
    });
    let ind_ty = arena.intern_const(base, &[]);
    let ctor_ty = arena.intern_const(ind, &[]);
    arena.push_inductive_block(
        vec![InductiveInfo {
            name: ind,
            level_params: Box::new([]),
            ty: ind_ty,
            num_params: 0,
            num_indices: 0,
            all: vec![ind].into(),
            ctors: vec![ctor].into(),
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }],
        vec![ConstructorInfo {
            name: ctor,
            level_params: Box::new([]),
            ty: ctor_ty,
            indep_ind: ind,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }],
        vec![],
    );
    empty_decl(&mut arena, 99);
    let dag = DeclDag::from_arena(&arena);
    assert_eq!(dag.stats().nodes, 3);
    assert_eq!(dag.nodes()[1].declarations, 1..3);
    assert_eq!(dag.nodes()[1].predecessors, vec![0]);
    assert_eq!(dag.stats().edges, 1);
    assert_eq!(dag.stats().max_width, 2);
    assert_eq!(dag.stats().critical_path, 2);
    let schedule = WeightedSchedule::from_arena(&arena, &dag);
    assert_eq!(schedule.weights(), &[1, 2, 1]);
    let stats = schedule.stats();
    assert_eq!(stats.total_weight, 4);
    assert_eq!(stats.max_node_weight, 2);
    assert_eq!(stats.weighted_critical_path, 3);
    assert_eq!(stats.ideal_weighted_speedup, 4.0 / 3.0);
}

#[test]
fn empty_dag_schedule_has_finite_zero_speedup() {
    let arena = GlobalArena::new();
    let dag = DeclDag::from_arena(&arena);
    let stats = WeightedSchedule::from_arena(&arena, &dag).stats();
    assert_eq!(stats.total_weight, 0);
    assert_eq!(stats.weighted_critical_path, 0);
    assert_eq!(stats.max_node_weight, 0);
    assert_eq!(stats.ideal_weighted_speedup, 0.0);
    assert!(stats.ideal_weighted_speedup.is_finite());
}

#[test]
fn json_report_contains_complete_finite_empty_profile() {
    let arena = GlobalArena::new();
    assert_eq!(
        report_json(&arena, 0),
        concat!(
            r#"{"modules":0,"declarations":0,"declaration_kinds":{"theorem_or_opaque":0,"definition":0,"axiom":0,"inductive":0,"ctor":0,"rec":0},"#,
            r#""expr_ids":0,"theorem_reachable_expr_ids":0,"theorem_only_expr_ids":0,"theorem_only_expr_ratio":0,"#,
            r#""dag":{"nodes":0,"edges":0,"max_width":0,"critical_path":0,"ideal_weighted_speedup":0},"top_heavy":[]}"#,
        ),
    );
}

#[test]
fn json_report_contains_complete_finite_nonempty_profile() {
    let mut arena = GlobalArena::new();
    empty_decl(&mut arena, 0);
    let name = arena.intern_name_str(NameId::ANONYMOUS, "theorem");
    let ty = arena.intern_sort(LevelId::ZERO);
    let val = arena.intern_bvar(0);
    arena.push_decl(Decl::Theorem {
        name,
        level_params: Box::new([]),
        ty,
        val,
        all: Box::new([]),
    });
    assert_eq!(
        report_json(&arena, 3),
        concat!(
            r#"{"modules":3,"declarations":2,"declaration_kinds":{"theorem_or_opaque":1,"definition":0,"axiom":1,"inductive":0,"ctor":0,"rec":0},"#,
            r#""expr_ids":2,"theorem_reachable_expr_ids":1,"theorem_only_expr_ids":1,"theorem_only_expr_ratio":0.5,"#,
            r#""dag":{"nodes":2,"edges":0,"max_width":2,"critical_path":1,"ideal_weighted_speedup":1.5},"#,
            r#""top_heavy":[{"weight":2,"decl_start":1,"decl_end":2},{"weight":1,"decl_start":0,"decl_end":1}]}"#,
        ),
    );
}

#[test]
#[ignore = "loads local Lean Olean corpus; run explicitly for profiling"]
fn profile_local_mathlib_corpus() {
    let roots: Vec<PathBuf> = env::var("FLK_CORPUS_ROOTS")
        .ok()
        .map(|v| env::split_paths(&v).collect())
        .unwrap_or_else(|| {
            [
                "/root/AI4S/workspace/toolchain/lib/lean",
                "/root/AI4S/workspace/goldbach-proofs/.lake/packages/mathlib/.lake/build/lib/lean",
                "/root/AI4S/workspace/goldbach-proofs/.lake/build/lib/lean",
            ]
            .into_iter()
            .map(PathBuf::from)
            .filter(|p| p.is_dir())
            .collect()
        });
    assert!(
        !roots.is_empty(),
        "local corpus missing: set FLK_CORPUS_ROOTS to Olean roots"
    );
    let modules = env::var("FLK_CORPUS_MODULE").unwrap_or_else(|_| "Init,Mathlib.Init".into());
    let entries: Vec<_> = modules
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    let (arena, summary) = load_module_closure(
        &OleanSearchPath::new(roots),
        &entries,
        LoadOptions::default(),
    )
    .unwrap_or_else(|e| panic!("corpus load failed: {}: {}", e.code, e.detail));
    let json = report_json(&arena, summary.modules);
    if let Ok(path) = env::var("FLK_CORPUS_JSON_OUT") {
        fs::write(path, &json).expect("write corpus report");
    }
    println!("{json}");
}

fn report_json(arena: &GlobalArena, modules: usize) -> String {
    let dag = DeclDag::from_arena(arena);
    let sched = WeightedSchedule::from_arena(arena, &dag).stats();
    let p = profile(arena);
    let mut kinds = [0usize; 6];
    for decl in &arena.decls {
        let slot = match decl {
            Decl::Theorem { .. } | Decl::Opaque { .. } => 0,
            Decl::Definition { .. } => 1,
            Decl::Axiom { .. } | Decl::Quot { .. } => 2,
            Decl::Inductive(_) => 3,
            Decl::Constructor(_) => 4,
            Decl::Recursor(_) => 5,
        };
        kinds[slot] += 1;
    }
    let mut heavy: Vec<_> = dag
        .nodes()
        .iter()
        .enumerate()
        .map(|(i, n)| (dag.weights()[i], n.declarations.start, n.declarations.end))
        .collect();
    heavy.sort_by_key(|x| std::cmp::Reverse(x.0));
    let heavy_json = heavy
        .iter()
        .take(20)
        .map(|(w, s, e)| format!("{{\"weight\":{w},\"decl_start\":{s},\"decl_end\":{e}}}"))
        .collect::<Vec<_>>()
        .join(",");
    format!("{{\"modules\":{},\"declarations\":{},\"declaration_kinds\":{{\"theorem_or_opaque\":{},\"definition\":{},\"axiom\":{},\"inductive\":{},\"ctor\":{},\"rec\":{}}},\"expr_ids\":{},\"theorem_reachable_expr_ids\":{},\"theorem_only_expr_ids\":{},\"theorem_only_expr_ratio\":{},\"dag\":{{\"nodes\":{},\"edges\":{},\"max_width\":{},\"critical_path\":{},\"ideal_weighted_speedup\":{}}},\"top_heavy\":[{}]}}", modules, arena.num_decls(), kinds[0], kinds[1], kinds[2], kinds[3], kinds[4], kinds[5], arena.num_exprs(), p.theorem_reachable, p.theorem_only, p.theorem_only_ratio(), dag.stats().nodes, dag.stats().edges, dag.stats().max_width, dag.stats().critical_path, sched.ideal_weighted_speedup, heavy_json)
}
