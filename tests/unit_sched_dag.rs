use fast_lean_kernel::{
    arena::intern::GlobalArena,
    sched::{DagStats, DeclDag, DuplicateName, ParallelDagExecutor},
    types::*,
};
use std::sync::atomic::{AtomicUsize, Ordering};
fn name(a: &mut GlobalArena, index: u64) -> NameId {
    a.intern_name_num(NameId::ANONYMOUS, index)
}
fn axiom(a: &mut GlobalArena, name: NameId, ty: ExprId) {
    a.push_decl(Decl::Axiom {
        name,
        level_params: Box::default(),
        ty,
        is_unsafe: false,
    });
}
fn theorem(a: &mut GlobalArena, name: NameId, ty: ExprId, val: ExprId) {
    a.push_decl(Decl::Theorem {
        name,
        level_params: Box::default(),
        ty,
        val,
        all: Box::default(),
    });
}
#[test]
fn block_value_rule_projection_and_duplicate_dependencies() {
    let mut a = GlobalArena::new();
    let [base, def, ind, ctor, rec, thm, external] =
        std::array::from_fn(|i| name(&mut a, i as u64));
    let sort = a.intern_sort(LevelId::ZERO);
    let b = a.intern_const(base, &[]);
    let d = a.intern_const(def, &[]);
    let self_ref = a.intern_const(ctor, &[]);
    let rhs = a.intern_app(d, self_ref);
    let proj = a.intern_proj(ind, 0, sort);
    let ext = a.intern_const(external, &[]);
    axiom(&mut a, base, sort);
    a.push_decl(Decl::Definition {
        name: def,
        level_params: Box::default(),
        ty: sort,
        val: b,
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
        all: Box::default(),
    });
    a.push_inductive_block(
        vec![InductiveInfo {
            name: ind,
            level_params: Box::default(),
            ty: sort,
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
            level_params: Box::default(),
            ty: b,
            indep_ind: ind,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }],
        vec![RecursorInfo {
            name: rec,
            level_params: Box::default(),
            ty: sort,
            all: vec![ind].into(),
            num_params: 0,
            num_indices: 0,
            num_motives: 0,
            num_minors: 0,
            rules: vec![RecursorRule {
                ctor,
                nfields: 0,
                rhs,
            }]
            .into(),
            k: false,
            is_unsafe: false,
        }],
    );
    theorem(&mut a, thm, ext, proj);
    axiom(&mut a, base, sort);
    let dag = DeclDag::from_arena(&a);
    let expected: &[&[usize]] = &[&[], &[0], &[0, 1], &[2], &[]];
    for (node, parents) in dag.nodes().iter().zip(expected) {
        assert_eq!(&node.predecessors, parents);
    }
    assert_eq!(dag.nodes()[2].declarations, 2..5);
    assert_eq!(
        dag.duplicates(),
        &[DuplicateName {
            name: base,
            first: DeclId(0),
            repeated: DeclId(6)
        }]
    );
    assert_eq!(
        dag.stats(),
        DagStats {
            nodes: 5,
            edges: 4,
            levels: 4,
            max_width: 2,
            critical_path: 4
        }
    );
    assert_eq!(
        dag.nodes().iter().map(|n| n.height).collect::<Vec<_>>(),
        [4, 3, 2, 1, 1]
    );
}
#[derive(Clone, Copy, Debug)]
enum Shape {
    Chain,
    Fan,
    Random,
}
fn build(shape: Shape, n: usize) -> DeclDag {
    let mut a = GlobalArena::new();
    let sort = a.intern_sort(LevelId::ZERO);
    let mut refs = Vec::with_capacity(n);
    let mut seed = 82156679u64;
    for i in 0..n {
        let mut body = sort;
        match shape {
            Shape::Chain if i > 0 => body = refs[i - 1],
            Shape::Fan if i == n - 1 => {
                for &leaf in &refs[1..] {
                    body = a.intern_app(body, leaf)
                }
            }
            Shape::Fan if i > 0 => body = refs[0],
            Shape::Random if i > 0 => {
                for _ in 0..3 {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                    let p = (seed >> 32) as usize % i;
                    body = a.intern_app(body, refs[p]);
                }
            }
            _ => {}
        }
        let k = name(&mut a, i as u64);
        theorem(&mut a, k, sort, body);
        refs.push(a.intern_const(k, &[]));
    }
    DeclDag::from_arena(&a)
}
#[test]
fn ten_thousand_nodes_complete_once_after_all_predecessors() {
    for shape in [Shape::Chain, Shape::Fan, Shape::Random] {
        let dag = build(shape, 10_000);
        match shape {
            Shape::Chain => {
                assert_eq!(dag.stats().critical_path, 10_000);
                assert_eq!(dag.stats().edges, 9999);
            }
            Shape::Fan => {
                assert_eq!(dag.stats().max_width, 9998);
                assert_eq!(dag.stats().edges, 19996);
            }
            Shape::Random => assert!(dag.stats().edges > 20_000),
        }
        for threads in [1, 4, 8] {
            let visits: Vec<_> = (0..dag.stats().nodes)
                .map(|_| AtomicUsize::new(0))
                .collect();
            let start = std::time::Instant::now();
            ParallelDagExecutor::new(threads)
                .execute::<()>(&dag, |i, node| {
                    for &p in &node.predecessors {
                        assert_eq!(visits[p].load(Ordering::Relaxed), 1)
                    }
                    assert_eq!(visits[i].fetch_add(1, Ordering::Relaxed), 0);
                    Ok(())
                })
                .unwrap();
            eprintln!("{shape:?}, {threads} threads: {:?}", start.elapsed());
            assert!(visits.iter().all(|c| c.load(Ordering::Relaxed) == 1));
        }
    }
}
#[test]
fn failure_cancels_dependents_and_executor_can_run_again() {
    let dag = build(Shape::Fan, 10_000);
    for threads in [1, 4, 8] {
        let executor = ParallelDagExecutor::new(threads);
        let calls = AtomicUsize::new(0);
        let result = executor.execute(&dag, |i, _| {
            calls.fetch_add(1, Ordering::Relaxed);
            Err(i)
        });
        assert_eq!(result, Err(0));
        assert_eq!(calls.load(Ordering::Relaxed), 1);
        let result = executor.execute(&dag, |i, _| {
            assert_ne!(i, 9999);
            if i == 1 {
                Err(i)
            } else {
                Ok(())
            }
        });
        assert_eq!(result, Err(1));
        executor.execute::<()>(&dag, |_, _| Ok(())).unwrap();
    }
}
#[test]
fn one_worker_prioritizes_longer_ready_branch() {
    let mut a = GlobalArena::new();
    let sort = a.intern_sort(LevelId::ZERO);
    let names: Vec<_> = (0..4).map(|i| name(&mut a, i)).collect();
    axiom(&mut a, names[0], sort);
    let root = a.intern_const(names[0], &[]);
    for &n in &names[1..3] {
        axiom(&mut a, n, root)
    }
    let dep = a.intern_const(names[2], &[]);
    axiom(&mut a, names[3], dep);
    let dag = DeclDag::from_arena(&a);
    let index = AtomicUsize::new(0);
    ParallelDagExecutor::new(1)
        .execute::<()>(&dag, |i, _| {
            assert_eq!(i, [0, 2, 3, 1][index.fetch_add(1, Ordering::Relaxed)]);
            Ok(())
        })
        .unwrap();
}
