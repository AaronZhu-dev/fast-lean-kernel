//! Parallel DAG Kernel Integration & Soundness Tests (M3 Demo 2.0).
//!
//! Covers:
//! 1. 1 vs 4 vs 8 thread equivalence on rich valid arenas (inductives, nested inductives,
//!    `outParam`, `Eq`, `Quot` + `Quot.lift` reduction, `Nat` + `LitNat`, `Bool` + `Nat.beq`,
//!    `String` + `LitStr`, wide parallel theorem fan-out).
//! 2. Adversarial soundness under 1, 4, and 8 threads: self-reference (`014_selfProof`-style),
//!    forward reference under concurrent race, duplicate declaration names, `unsafe`/`partial`
//!    in `StrictArena`, `Lean.trustCompiler` / `ofReduceBool` / `ofReduceNat` (`Declined`),
//!    ill-typed / non-Prop theorems, `Quot` before `Eq` under concurrent race, orphan inductives.
//! 3. `CheckPolicy::OleanLibrary` semantics: `Partial` typechecked & opaque (never unfolded),
//!    `Unsafe` skipped & invisible to safe decls, `trust_axioms` counted & typechecked,
//!    bad safe theorems still `Rejected`.

use fast_lean_kernel::arena::intern::GlobalArena;
use fast_lean_kernel::kernel::decl::{
    check_arena, check_arena_parallel, check_arena_with_config, CheckConfig,
};
use fast_lean_kernel::kernel::CheckPolicy;
use fast_lean_kernel::types::{
    BinderInfo, ConstructorInfo, Decl, DefinitionSafety, ExprId, InductiveInfo, KernelOutcome,
    LevelId, LevelNode, NameId, QuotKind, RecursorInfo, RecursorRule, ReducibilityHints,
};

struct Builder {
    arena: GlobalArena,
}

impl Builder {
    fn new() -> Self {
        Self {
            arena: GlobalArena::new(),
        }
    }

    fn name(&mut self, path: &[&str]) -> NameId {
        let mut cur = NameId::ANONYMOUS;
        for &seg in path {
            cur = self.arena.intern_name_str(cur, seg);
        }
        cur
    }

    fn l_param(&mut self, n: NameId) -> LevelId {
        self.arena.intern_level(LevelNode::Param(n))
    }

    fn l_succ(&mut self, l: LevelId) -> LevelId {
        self.arena.intern_level(LevelNode::Succ(l))
    }

    fn sort(&mut self, l: LevelId) -> ExprId {
        self.arena.intern_sort(l)
    }

    fn prop(&mut self) -> ExprId {
        self.sort(LevelId::ZERO)
    }

    fn type0(&mut self) -> ExprId {
        let l1 = self.l_succ(LevelId::ZERO);
        self.sort(l1)
    }

    fn bvar(&mut self, idx: u32) -> ExprId {
        self.arena.intern_bvar(idx)
    }

    fn cnst(&mut self, n: NameId, ls: &[LevelId]) -> ExprId {
        self.arena.intern_const(n, ls)
    }

    fn app(&mut self, f: ExprId, args: &[ExprId]) -> ExprId {
        let mut cur = f;
        for &a in args {
            cur = self.arena.intern_app(cur, a);
        }
        cur
    }

    fn pi(&mut self, doms: &[ExprId], body: ExprId) -> ExprId {
        let mut cur = body;
        for &d in doms.iter().rev() {
            cur = self
                .arena
                .intern_forall(NameId::ANONYMOUS, d, cur, BinderInfo::Default);
        }
        cur
    }

    fn lam(&mut self, doms: &[ExprId], body: ExprId) -> ExprId {
        let mut cur = body;
        for &d in doms.iter().rev() {
            cur = self
                .arena
                .intern_lam(NameId::ANONYMOUS, d, cur, BinderInfo::Default);
        }
        cur
    }

    fn add_false(&mut self) -> NameId {
        let false_n = self.name(&["False"]);
        let false_rec = self.name(&["False", "rec"]);
        let u = self.name(&["u"]);
        let lu = self.l_param(u);
        let sort_u = self.sort(lu);
        let prop = self.prop();
        let fc = self.cnst(false_n, &[]);
        let b0 = self.bvar(0);
        let b1 = self.bvar(1);
        let mot = self.pi(&[fc], sort_u);
        let ret = self.app(b1, &[b0]);
        let rec_ty = self.pi(&[mot, fc], ret);
        self.arena.push_inductive_block(
            vec![InductiveInfo {
                name: false_n,
                level_params: Box::new([]),
                ty: prop,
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
                name: false_rec,
                level_params: Box::new([u]),
                ty: rec_ty,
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
        false_n
    }

    fn add_true(&mut self) -> (NameId, NameId) {
        let true_n = self.name(&["True"]);
        let intro_n = self.name(&["True", "intro"]);
        let rec_n = self.name(&["True", "rec"]);
        let u = self.name(&["u"]);
        let lu = self.l_param(u);
        let sort_u = self.sort(lu);
        let prop = self.prop();
        let tc = self.cnst(true_n, &[]);
        let ic = self.cnst(intro_n, &[]);
        let b0 = self.bvar(0);
        let b2 = self.bvar(2);
        let mot_ty = self.pi(&[tc], sort_u);
        let minor_ty = self.app(b0, &[ic]);
        let ret = self.app(b2, &[b0]);
        let rec_ty = self.pi(&[mot_ty, minor_ty, tc], ret);
        let rhs = self.lam(&[mot_ty, minor_ty], b0);
        self.arena.push_inductive_block(
            vec![InductiveInfo {
                name: true_n,
                level_params: Box::new([]),
                ty: prop,
                num_params: 0,
                num_indices: 0,
                all: Box::new([true_n]),
                ctors: Box::new([intro_n]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: intro_n,
                level_params: Box::new([]),
                ty: tc,
                indep_ind: true_n,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: rec_n,
                level_params: Box::new([u]),
                ty: rec_ty,
                all: Box::new([true_n]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: intro_n,
                    nfields: 0,
                    rhs,
                }]),
                k: true,
                is_unsafe: false,
            }],
        );
        (true_n, intro_n)
    }

    fn add_eq(&mut self) -> (NameId, NameId) {
        let eq_n = self.name(&["Eq"]);
        let refl_n = self.name(&["Eq", "refl"]);
        let rec_n = self.name(&["Eq", "rec"]);
        let u = self.name(&["u"]);
        let u1 = self.name(&["u_1"]);
        let lu = self.l_param(u);
        let lu1 = self.l_param(u1);
        let sort_u = self.sort(lu);
        let sort_u1 = self.sort(lu1);
        let prop = self.prop();
        let b0 = self.bvar(0);
        let b1 = self.bvar(1);
        let b2 = self.bvar(2);
        let b3 = self.bvar(3);
        let b4 = self.bvar(4);
        let b5 = self.bvar(5);

        let eq_u = self.cnst(eq_n, &[lu]);
        let refl_u = self.cnst(refl_n, &[lu]);

        // Eq.{u} : ∀ (α : Sort u) (a : #0) (b : #1), Prop
        let eq_ty = self.pi(&[sort_u, b0, b1], prop);
        // Eq.refl.{u} : ∀ (α : Sort u) (a : #0), Eq.{u} #1 #0 #0
        let refl_ret = self.app(eq_u, &[b1, b0, b0]);
        let refl_ty = self.pi(&[sort_u, b0], refl_ret);

        // Eq.rec.{u_1, u} :
        //   ∀ (α : Sort u) (a : #0)
        //     (motive : ∀ (b : #1) (_ : Eq.{u} #2 #1 #0), Sort u_1)
        //     (minor : #0 #1 (Eq.refl.{u} #2 #1))
        //     (b : #3) (t : Eq.{u} #4 #3 #0),
        //     #3 #1 #0
        let eq_in_mot = self.app(eq_u, &[b2, b1, b0]);
        let mot_ty = self.pi(&[b1, eq_in_mot], sort_u1);
        let refl_in_minor = self.app(refl_u, &[b2, b1]);
        let minor_ty = self.app(b0, &[b1, refl_in_minor]);
        let eq_major = self.app(eq_u, &[b4, b3, b0]);
        let rec_ret = self.app(b3, &[b1, b0]);
        let rec_ty = self.pi(&[sort_u, b0, mot_ty, minor_ty, b3, eq_major], rec_ret);
        let _ = b5;
        let rhs = self.lam(&[sort_u, b0, mot_ty, minor_ty], b0);

        self.arena.push_inductive_block(
            vec![InductiveInfo {
                name: eq_n,
                level_params: Box::new([u]),
                ty: eq_ty,
                num_params: 2,
                num_indices: 1,
                all: Box::new([eq_n]),
                ctors: Box::new([refl_n]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: refl_n,
                level_params: Box::new([u]),
                ty: refl_ty,
                indep_ind: eq_n,
                cidx: 0,
                num_params: 2,
                num_fields: 0,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: rec_n,
                level_params: Box::new([u1, u]),
                ty: rec_ty,
                all: Box::new([eq_n]),
                num_params: 2,
                num_indices: 1,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: refl_n,
                    nfields: 0,
                    rhs,
                }]),
                k: true,
                is_unsafe: false,
            }],
        );
        (eq_n, refl_n)
    }

    fn add_quot_suite(&mut self, eq_n: NameId) -> (NameId, NameId, NameId, NameId) {
        let q_n = self.name(&["Quot"]);
        let mk_n = self.name(&["Quot", "mk"]);
        let lift_n = self.name(&["Quot", "lift"]);
        let ind_n = self.name(&["Quot", "ind"]);
        let u = self.name(&["u"]);
        let v = self.name(&["v"]);
        let lu = self.l_param(u);
        let lv = self.l_param(v);
        let sort_u = self.sort(lu);
        let sort_v = self.sort(lv);
        let prop = self.prop();
        let b0 = self.bvar(0);
        let b1 = self.bvar(1);
        let b2 = self.bvar(2);
        let b3 = self.bvar(3);
        let b4 = self.bvar(4);

        let rel = self.pi(&[b0, b1], prop);
        let qc = self.cnst(q_n, &[lu]);
        let mkc = self.cnst(mk_n, &[lu]);
        let eqv = self.cnst(eq_n, &[lv]);

        // Quot
        let q_ty = self.pi(&[sort_u, rel], sort_u);
        self.arena.push_decl(Decl::Quot {
            name: q_n,
            level_params: Box::new([u]),
            ty: q_ty,
            kind: QuotKind::Type,
        });

        // Quot.mk
        let q_2_1 = self.app(qc, &[b2, b1]);
        let mk_ty = self.pi(&[sort_u, rel, b1], q_2_1);
        self.arena.push_decl(Decl::Quot {
            name: mk_n,
            level_params: Box::new([u]),
            ty: mk_ty,
            kind: QuotKind::Ctor,
        });

        // Quot.lift
        let f_ty = self.pi(&[b2], b1);
        let r_ab = self.app(b4, &[b1, b0]);
        let fa = self.app(b3, &[b2]);
        let fb = self.app(b3, &[b1]);
        let eq_fafb = self.app(eqv, &[b4, fa, fb]);
        let h_ty = self.pi(&[b3, b4, r_ab], eq_fafb);
        let q_4_3 = self.app(qc, &[b4, b3]);
        let lift_ty = self.pi(&[sort_u, rel, sort_v, f_ty, h_ty, q_4_3], b3);
        self.arena.push_decl(Decl::Quot {
            name: lift_n,
            level_params: Box::new([u, v]),
            ty: lift_ty,
            kind: QuotKind::Lift,
        });

        // Quot.ind
        let q_1_0 = self.app(qc, &[b1, b0]);
        let beta_ty = self.pi(&[q_1_0], prop);
        let qmk_320 = self.app(mkc, &[b3, b2, b0]);
        let beta_qmk = self.app(b1, &[qmk_320]);
        let ind_mk_ty = self.pi(&[b2], beta_qmk);
        let q_3_2 = self.app(qc, &[b3, b2]);
        let ind_ret = self.app(b2, &[b0]);
        let ind_ty = self.pi(&[sort_u, rel, beta_ty, ind_mk_ty, q_3_2], ind_ret);
        self.arena.push_decl(Decl::Quot {
            name: ind_n,
            level_params: Box::new([u]),
            ty: ind_ty,
            kind: QuotKind::Ind,
        });

        (q_n, mk_n, lift_n, ind_n)
    }

    fn add_bool(&mut self) -> (NameId, NameId, NameId) {
        let bool_n = self.name(&["Bool"]);
        let false_n = self.name(&["Bool", "false"]);
        let true_n = self.name(&["Bool", "true"]);
        let rec_n = self.name(&["Bool", "rec"]);
        let u = self.name(&["u"]);
        let lu = self.l_param(u);
        let sort_u = self.sort(lu);
        let type0 = self.type0();
        let bc = self.cnst(bool_n, &[]);
        let fc = self.cnst(false_n, &[]);
        let tc = self.cnst(true_n, &[]);
        let b0 = self.bvar(0);
        let b1 = self.bvar(1);
        let b3 = self.bvar(3);

        let mot = self.pi(&[bc], sort_u);
        let m_false = self.app(b0, &[fc]);
        let m_true = self.app(b1, &[tc]);
        let ret = self.app(b3, &[b0]);
        let rec_ty = self.pi(&[mot, m_false, m_true, bc], ret);
        let rhs_false = self.lam(&[mot, m_false, m_true], b1);
        let rhs_true = self.lam(&[mot, m_false, m_true], b0);

        self.arena.push_inductive_block(
            vec![InductiveInfo {
                name: bool_n,
                level_params: Box::new([]),
                ty: type0,
                num_params: 0,
                num_indices: 0,
                all: Box::new([bool_n]),
                ctors: Box::new([false_n, true_n]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![
                ConstructorInfo {
                    name: false_n,
                    level_params: Box::new([]),
                    ty: bc,
                    indep_ind: bool_n,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                },
                ConstructorInfo {
                    name: true_n,
                    level_params: Box::new([]),
                    ty: bc,
                    indep_ind: bool_n,
                    cidx: 1,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                },
            ],
            vec![RecursorInfo {
                name: rec_n,
                level_params: Box::new([u]),
                ty: rec_ty,
                all: Box::new([bool_n]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 2,
                rules: Box::new([
                    RecursorRule {
                        ctor: false_n,
                        nfields: 0,
                        rhs: rhs_false,
                    },
                    RecursorRule {
                        ctor: true_n,
                        nfields: 0,
                        rhs: rhs_true,
                    },
                ]),
                k: false,
                is_unsafe: false,
            }],
        );
        (bool_n, false_n, true_n)
    }

    fn add_nat(&mut self) -> (NameId, NameId, NameId, NameId) {
        let nat_n = self.name(&["Nat"]);
        let zero_n = self.name(&["Nat", "zero"]);
        let succ_n = self.name(&["Nat", "succ"]);
        let rec_n = self.name(&["Nat", "rec"]);
        let u = self.name(&["u"]);
        let lu = self.l_param(u);
        let sort_u = self.sort(lu);
        let type0 = self.type0();
        let nc = self.cnst(nat_n, &[]);
        let zc = self.cnst(zero_n, &[]);
        let sc = self.cnst(succ_n, &[]);
        let rec_c = self.cnst(rec_n, &[lu]);
        let b0 = self.bvar(0);
        let b1 = self.bvar(1);
        let b2 = self.bvar(2);
        let b3 = self.bvar(3);

        let succ_ty = self.pi(&[nc], nc);
        let mot = self.pi(&[nc], sort_u);
        let m_zero = self.app(b0, &[zc]);
        let ih_ty = self.app(b2, &[b0]);
        let succ_b1 = self.app(sc, &[b1]);
        let m_succ_ret = self.app(b3, &[succ_b1]);
        let m_succ = self.pi(&[nc, ih_ty], m_succ_ret);
        let rec_ret = self.app(b3, &[b0]);
        let rec_ty = self.pi(&[mot, m_zero, m_succ, nc], rec_ret);

        let rhs_zero = self.lam(&[mot, m_zero, m_succ], b1);
        let rec_call = self.app(rec_c, &[b3, b2, b1, b0]);
        let rhs_succ_body = self.app(b1, &[b0, rec_call]);
        let rhs_succ = self.lam(&[mot, m_zero, m_succ, nc], rhs_succ_body);

        self.arena.push_inductive_block(
            vec![InductiveInfo {
                name: nat_n,
                level_params: Box::new([]),
                ty: type0,
                num_params: 0,
                num_indices: 0,
                all: Box::new([nat_n]),
                ctors: Box::new([zero_n, succ_n]),
                num_nested: 0,
                is_rec: true,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![
                ConstructorInfo {
                    name: zero_n,
                    level_params: Box::new([]),
                    ty: nc,
                    indep_ind: nat_n,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                },
                ConstructorInfo {
                    name: succ_n,
                    level_params: Box::new([]),
                    ty: succ_ty,
                    indep_ind: nat_n,
                    cidx: 1,
                    num_params: 0,
                    num_fields: 1,
                    is_unsafe: false,
                },
            ],
            vec![RecursorInfo {
                name: rec_n,
                level_params: Box::new([u]),
                ty: rec_ty,
                all: Box::new([nat_n]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 2,
                rules: Box::new([
                    RecursorRule {
                        ctor: zero_n,
                        nfields: 0,
                        rhs: rhs_zero,
                    },
                    RecursorRule {
                        ctor: succ_n,
                        nfields: 1,
                        rhs: rhs_succ,
                    },
                ]),
                k: false,
                is_unsafe: false,
            }],
        );
        (nat_n, zero_n, succ_n, rec_n)
    }

    fn add_out_param(&mut self) -> NameId {
        let out_n = self.name(&["outParam"]);
        let u = self.name(&["u"]);
        let lu = self.l_param(u);
        let sort_u = self.sort(lu);
        let b0 = self.bvar(0);
        let ty = self.pi(&[sort_u], sort_u);
        let val = self.lam(&[sort_u], b0);
        self.arena.push_decl(Decl::Definition {
            name: out_n,
            level_params: Box::new([u]),
            ty,
            val,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: Box::new([out_n]),
        });
        out_n
    }

    /// Polymorphic `Box.{u} (α : Type u) : Type u | mk (val : α) : Box.{u} α` (non-recursive).
    fn add_box_inductive(&mut self) -> (NameId, NameId) {
        let box_n = self.name(&["Box"]);
        let mk_n = self.name(&["Box", "mk"]);
        let rec_n = self.name(&["Box", "rec"]);
        let u = self.name(&["u"]);
        let u1 = self.name(&["u_1"]);
        let lu = self.l_param(u);
        let lu1 = self.l_param(u1);
        let type_u = self.l_succ(lu);
        let sort_type_u = self.sort(type_u);
        let sort_u1 = self.sort(lu1);
        let box_u = self.cnst(box_n, &[lu]);
        let mk_u = self.cnst(mk_n, &[lu]);
        let b0 = self.bvar(0);
        let b1 = self.bvar(1);
        let b2 = self.bvar(2);
        let b3 = self.bvar(3);

        let ind_ty = self.pi(&[sort_type_u], sort_type_u);
        let box_b1 = self.app(box_u, &[b1]);
        let mk_ty = self.pi(&[sort_type_u, b0], box_b1);

        let box_b0 = self.app(box_u, &[b0]);
        let mot_ty = self.pi(&[box_b0], sort_u1);
        let mk_app = self.app(mk_u, &[b2, b0]);
        let minor_ret = self.app(b1, &[mk_app]);
        let minor_ty = self.pi(&[b1], minor_ret);
        let box_b2 = self.app(box_u, &[b2]);
        let rec_ret = self.app(b2, &[b0]);
        let rec_ty = self.pi(&[sort_type_u, mot_ty, minor_ty, box_b2], rec_ret);

        let rhs_body = self.app(b1, &[b0]);
        let rhs = self.lam(&[sort_type_u, mot_ty, minor_ty, b2], rhs_body);
        let _ = b3;

        self.arena.push_inductive_block(
            vec![InductiveInfo {
                name: box_n,
                level_params: Box::new([u]),
                ty: ind_ty,
                num_params: 1,
                num_indices: 0,
                all: Box::new([box_n]),
                ctors: Box::new([mk_n]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: mk_n,
                level_params: Box::new([u]),
                ty: mk_ty,
                indep_ind: box_n,
                cidx: 0,
                num_params: 1,
                num_fields: 1,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: rec_n,
                level_params: Box::new([u1, u]),
                ty: rec_ty,
                all: Box::new([box_n]),
                num_params: 1,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: mk_n,
                    nfields: 1,
                    rhs,
                }]),
                k: false,
                is_unsafe: false,
            }],
        );
        (box_n, mk_n)
    }

    /// Nested inductive: `Rose : Type 0 | leaf : Nat → Rose | node : Box.{0} Rose → Rose`
    /// Exercises nested expansion, `persist_level`, `get_ind_meta`, `get_external_view`, `get_ctor`.
    fn add_nested_rose(&mut self, nat_n: NameId, box_n: NameId, box_mk: NameId) -> (NameId, NameId, NameId, NameId) {
        let rose_n = self.name(&["Rose"]);
        let leaf_n = self.name(&["Rose", "leaf"]);
        let node_n = self.name(&["Rose", "node"]);
        let rec_n = self.name(&["Rose", "rec"]);
        let u1 = self.name(&["u_1"]);
        let lu1 = self.l_param(u1);
        let sort_u1 = self.sort(lu1);
        let type0 = self.type0();

        let nat_c = self.cnst(nat_n, &[]);
        let rose_c = self.cnst(rose_n, &[]);
        let leaf_c = self.cnst(leaf_n, &[]);
        let node_c = self.cnst(node_n, &[]);
        let box0_c = self.cnst(box_n, &[LevelId::ZERO]);
        let box_mk0_c = self.cnst(box_mk, &[LevelId::ZERO]);
        let box_rose = self.app(box0_c, &[rose_c]);
        let rec_c = self.cnst(rec_n, &[lu1]);
        let rec1_n = self.name(&["Rose", "rec_1"]);
        let rec1_c = self.cnst(rec1_n, &[lu1]);

        let b0 = self.bvar(0);
        let b1 = self.bvar(1);
        let b2 = self.bvar(2);
        let b3 = self.bvar(3);
        let b4 = self.bvar(4);
        let b5 = self.bvar(5);

        let leaf_ty = self.pi(&[nat_c], rose_c);
        let node_ty = self.pi(&[box_rose], rose_c);

        // Motives:
        //   motive_1 : Rose → Sort u_1        (at depth 0 -> bvar shifts)
        //   motive_2 : Box.{0} Rose → Sort u_1
        // Minors (order: leaf, node, Box.mk):
        //   m_leaf : ∀ (n : Nat), motive_1 (Rose.leaf n)
        //   m_node : ∀ (a : Box.{0} Rose), motive_2 a → motive_1 (Rose.node a)
        //   m_bmk  : ∀ (val : Rose), motive_1 val → motive_2 (Box.mk.{0} Rose val)
        // Major for Rose.rec: (t : Rose) → motive_1 t
        // Major for Rose.rec_1: (t : Box.{0} Rose) → motive_2 t
        let mot1 = self.pi(&[rose_c], sort_u1);
        let mot2 = self.pi(&[box_rose], sort_u1);

        // Under [mot1(#1), mot2(#0)]:
        let leaf_b0 = self.app(leaf_c, &[b0]);
        let m_leaf_ret = self.app(b2, &[leaf_b0]);
        let m_leaf = self.pi(&[nat_c], m_leaf_ret);

        // Under [mot1(#2), mot2(#1), m_leaf(#0)]:
        let m_node_ih = self.app(b2, &[b0]);
        let node_b1 = self.app(node_c, &[b1]);
        let m_node_ret = self.app(b4, &[node_b1]);
        let m_node = self.pi(&[box_rose, m_node_ih], m_node_ret);

        // Under [mot1(#3), mot2(#2), m_leaf(#1), m_node(#0)]:
        let m_bmk_ih = self.app(b4, &[b0]);
        let bmk_b1 = self.app(box_mk0_c, &[rose_c, b1]);
        let m_bmk_ret = self.app(b4, &[bmk_b1]);
        let m_bmk = self.pi(&[rose_c, m_bmk_ih], m_bmk_ret);

        // Rose.rec type: under [mot1(#4), mot2(#3), m_leaf(#2), m_node(#1), m_bmk(#0), t(#0 -> shifts +1)]
        let rec_ret = self.app(b5, &[b0]);
        let rec_ty = self.pi(&[mot1, mot2, m_leaf, m_node, m_bmk, rose_c], rec_ret);

        // Rose.rec rules:
        // leaf: fun mot1 mot2 m_leaf m_node m_bmk n => m_leaf n  (m_leaf is #3, n is #0)
        let rhs_leaf_body = self.app(b3, &[b0]);
        let rhs_leaf = self.lam(&[mot1, mot2, m_leaf, m_node, m_bmk, nat_c], rhs_leaf_body);

        // node: fun mot1 mot2 m_leaf m_node m_bmk a => m_node a (Rose.rec_1 mot1 mot2 m_leaf m_node m_bmk a)
        // vars: mot1=#5, mot2=#4, m_leaf=#3, m_node=#2, m_bmk=#1, a=#0
        let rec1_call = self.app(rec1_c, &[b5, b4, b3, b2, b1, b0]);
        let rhs_node_body = self.app(b2, &[b0, rec1_call]);
        let rhs_node = self.lam(&[mot1, mot2, m_leaf, m_node, m_bmk, box_rose], rhs_node_body);

        // Rose.rec_1 type & rule:
        // under [mot1(#4), mot2(#3), m_leaf(#2), m_node(#1), m_bmk(#0), t:Box Rose(#0)] -> mot2(#4) #0
        let rec1_ret = self.app(b4, &[b0]);
        let rec1_ty = self.pi(&[mot1, mot2, m_leaf, m_node, m_bmk, box_rose], rec1_ret);
        // Box.mk rule: fun mot1 mot2 m_leaf m_node m_bmk val => m_bmk val (Rose.rec mot1 mot2 m_leaf m_node m_bmk val)
        let rec_call = self.app(rec_c, &[b5, b4, b3, b2, b1, b0]);
        let rhs_bmk_body = self.app(b1, &[b0, rec_call]);
        let rhs_bmk = self.lam(&[mot1, mot2, m_leaf, m_node, m_bmk, rose_c], rhs_bmk_body);

        self.arena.push_inductive_block(
            vec![InductiveInfo {
                name: rose_n,
                level_params: Box::new([]),
                ty: type0,
                num_params: 0,
                num_indices: 0,
                all: Box::new([rose_n]),
                ctors: Box::new([leaf_n, node_n]),
                num_nested: 1,
                is_rec: true,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![
                ConstructorInfo {
                    name: leaf_n,
                    level_params: Box::new([]),
                    ty: leaf_ty,
                    indep_ind: rose_n,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 1,
                    is_unsafe: false,
                },
                ConstructorInfo {
                    name: node_n,
                    level_params: Box::new([]),
                    ty: node_ty,
                    indep_ind: rose_n,
                    cidx: 1,
                    num_params: 0,
                    num_fields: 1,
                    is_unsafe: false,
                },
            ],
            vec![
                RecursorInfo {
                    name: rec_n,
                    level_params: Box::new([u1]),
                    ty: rec_ty,
                    all: Box::new([rose_n]),
                    num_params: 0,
                    num_indices: 0,
                    num_motives: 2,
                    num_minors: 3,
                    rules: Box::new([
                        RecursorRule {
                            ctor: leaf_n,
                            nfields: 1,
                            rhs: rhs_leaf,
                        },
                        RecursorRule {
                            ctor: node_n,
                            nfields: 1,
                            rhs: rhs_node,
                        },
                    ]),
                    k: false,
                    is_unsafe: false,
                },
                RecursorInfo {
                    name: rec1_n,
                    level_params: Box::new([u1]),
                    ty: rec1_ty,
                    all: Box::new([rose_n]),
                    num_params: 0,
                    num_indices: 0,
                    num_motives: 2,
                    num_minors: 3,
                    rules: Box::new([RecursorRule {
                        ctor: box_mk,
                        nfields: 1,
                        rhs: rhs_bmk,
                    }]),
                    k: false,
                    is_unsafe: false,
                },
            ],
        );
        (rose_n, leaf_n, node_n, rec_n)
    }

    fn add_string_prereqs(&mut self, nat_n: NameId) -> (NameId, NameId, NameId, NameId, NameId, NameId) {
        let type0 = self.type0();
        let nat_c = self.cnst(nat_n, &[]);

        // Minimal Char + Char.ofNat
        let char_n = self.name(&["Char"]);
        let char_of_nat = self.name(&["Char", "ofNat"]);
        self.arena.push_decl(Decl::Axiom {
            name: char_n,
            level_params: Box::new([]),
            ty: type0,
            is_unsafe: false,
        });
        let char_c = self.cnst(char_n, &[]);
        let of_nat_ty = self.pi(&[nat_c], char_c);
        self.arena.push_decl(Decl::Axiom {
            name: char_of_nat,
            level_params: Box::new([]),
            ty: of_nat_ty,
            is_unsafe: false,
        });

        // Minimal List.{u}, List.nil.{u}, List.cons.{u}
        let u = self.name(&["u"]);
        let lu = self.l_param(u);
        let type_u = self.l_succ(lu);
        let sort_type_u = self.sort(type_u);
        let list_n = self.name(&["List"]);
        let nil_n = self.name(&["List", "nil"]);
        let cons_n = self.name(&["List", "cons"]);
        let list_ty = self.pi(&[sort_type_u], sort_type_u);
        self.arena.push_decl(Decl::Axiom {
            name: list_n,
            level_params: Box::new([u]),
            ty: list_ty,
            is_unsafe: false,
        });
        let list_u = self.cnst(list_n, &[lu]);
        let b0 = self.bvar(0);
        let b1 = self.bvar(1);
        let b2 = self.bvar(2);
        let list_b0 = self.app(list_u, &[b0]);
        let nil_ty = self.pi(&[sort_type_u], list_b0);
        self.arena.push_decl(Decl::Axiom {
            name: nil_n,
            level_params: Box::new([u]),
            ty: nil_ty,
            is_unsafe: false,
        });
        let list_b1 = self.app(list_u, &[b1]);
        let list_b2 = self.app(list_u, &[b2]);
        let cons_ty = self.pi(&[sort_type_u, b0, list_b1], list_b2);
        self.arena.push_decl(Decl::Axiom {
            name: cons_n,
            level_params: Box::new([u]),
            ty: cons_ty,
            is_unsafe: false,
        });

        // String + String.ofList
        let str_n = self.name(&["String"]);
        let str_of_list = self.name(&["String", "ofList"]);
        self.arena.push_decl(Decl::Axiom {
            name: str_n,
            level_params: Box::new([]),
            ty: type0,
            is_unsafe: false,
        });
        let str_c = self.cnst(str_n, &[]);
        let list0 = self.cnst(list_n, &[LevelId::ZERO]);
        let list_char = self.app(list0, &[char_c]);
        let str_of_list_ty = self.pi(&[list_char], str_c);
        self.arena.push_decl(Decl::Axiom {
            name: str_of_list,
            level_params: Box::new([]),
            ty: str_of_list_ty,
            is_unsafe: false,
        });

        (str_n, str_of_list, list_n, nil_n, cons_n, char_of_nat)
    }

    fn finish(self) -> GlobalArena {
        self.arena
    }
}

/// Builds a rich valid arena containing inductives, nested inductives, `outParam`,
/// `Eq`, `Quot` + `Quot.lift` beta-reduction, `Nat` + `LitNat`, `Bool`, `String` + `LitStr`,
/// and a wide fan-out of 64 independent definitions and theorems.
fn build_rich_valid_arena() -> GlobalArena {
    let mut b = Builder::new();
    let _false_n = b.add_false();
    let (_true_n, _true_intro) = b.add_true();
    let (eq_n, eq_refl) = b.add_eq();
    let (quot_n, quot_mk, quot_lift, _quot_ind) = b.add_quot_suite(eq_n);
    let (_bool_n, _bool_false, _bool_true) = b.add_bool();
    let (nat_n, nat_zero, nat_succ, _nat_rec) = b.add_nat();
    let out_param = b.add_out_param();
    let (box_n, box_mk) = b.add_box_inductive();
    let (rose_n, rose_leaf, rose_node, _rose_rec) = b.add_nested_rose(nat_n, box_n, box_mk);
    let (str_n, str_of_list, _list_n, list_nil, list_cons, char_of_nat) =
        b.add_string_prereqs(nat_n);

    // An inductive using `outParam` to exercise `verify_identity_annotation` under parallel cutoffs.
    {
        let tag_n = b.name(&["Tagged"]);
        let tag_mk = b.name(&["Tagged", "mk"]);
        let tag_rec = b.name(&["Tagged", "rec"]);
        let u = b.name(&["u"]);
        let lu = b.l_param(u);
        let sort_u = b.sort(lu);
        let type0 = b.type0();
        let l1 = b.l_succ(LevelId::ZERO);
        let out_1 = b.cnst(out_param, &[l1]);
        let nat_c = b.cnst(nat_n, &[]);
        let out_nat = b.app(out_1, &[nat_c]);
        let tag_c = b.cnst(tag_n, &[]);
        let tag_mk_c = b.cnst(tag_mk, &[]);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let b2 = b.bvar(2);

        let mk_ty = b.pi(&[out_nat], tag_c);
        let mot = b.pi(&[tag_c], sort_u);
        let mk_b0 = b.app(tag_mk_c, &[b0]);
        let minor_ret = b.app(b1, &[mk_b0]);
        // Synthesized recursor strips `outParam`, so minor binder domain is `Nat`!
        let minor = b.pi(&[nat_c], minor_ret);
        let rec_ret = b.app(b2, &[b0]);
        let rec_ty = b.pi(&[mot, minor, tag_c], rec_ret);
        let rhs_body = b.app(b1, &[b0]);
        let rhs = b.lam(&[mot, minor, nat_c], rhs_body);
        b.arena.push_inductive_block(
            vec![InductiveInfo {
                name: tag_n,
                level_params: Box::new([]),
                ty: type0,
                num_params: 0,
                num_indices: 0,
                all: Box::new([tag_n]),
                ctors: Box::new([tag_mk]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: tag_mk,
                level_params: Box::new([]),
                ty: mk_ty,
                indep_ind: tag_n,
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: tag_rec,
                level_params: Box::new([u]),
                ty: rec_ty,
                all: Box::new([tag_n]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: tag_mk,
                    nfields: 1,
                    rhs,
                }]),
                k: false,
                is_unsafe: false,
            }],
        );
    }

    let l1 = b.l_succ(LevelId::ZERO);
    let eq1 = b.cnst(eq_n, &[l1]);
    let refl1 = b.cnst(eq_refl, &[l1]);
    let nat_c = b.cnst(nat_n, &[]);
    let zero_c = b.cnst(nat_zero, &[]);
    let succ_c = b.cnst(nat_succ, &[]);
    let str_c = b.cnst(str_n, &[]);
    let char_n = b.name(&["Char"]);
    let char_c = b.cnst(char_n, &[]);

    // 1. LitNat def + theorem (`2 = succ (succ zero)`)
    let lit2 = b.arena.intern_nat_u64(2);
    let s0 = b.app(succ_c, &[zero_c]);
    let s1 = b.app(succ_c, &[s0]);
    let nat_lit_thm = b.name(&["lit_nat_eq"]);
    let nat_lit_ty = b.app(eq1, &[nat_c, lit2, s1]);
    let nat_lit_val = b.app(refl1, &[nat_c, lit2]);
    b.arena.push_decl(Decl::Theorem {
        name: nat_lit_thm,
        level_params: Box::new([]),
        ty: nat_lit_ty,
        val: nat_lit_val,
        all: Box::new([nat_lit_thm]),
    });

    // 2. LitStr def + theorem (`"hi" = String.ofList [Char.ofNat 104, Char.ofNat 105]`)
    let lit_hi = b.arena.intern_str("hi");
    let lit_104 = b.arena.intern_nat_u64(104);
    let lit_105 = b.arena.intern_nat_u64(105);
    let of_nat_c = b.cnst(char_of_nat, &[]);
    let c_h = b.app(of_nat_c, &[lit_104]);
    let c_i = b.app(of_nat_c, &[lit_105]);
    let nil0 = b.cnst(list_nil, &[LevelId::ZERO]);
    let cons0 = b.cnst(list_cons, &[LevelId::ZERO]);
    let nil_char = b.app(nil0, &[char_c]);
    let lst1 = b.app(cons0, &[char_c, c_i, nil_char]);
    let lst2 = b.app(cons0, &[char_c, c_h, lst1]);
    let of_list_c = b.cnst(str_of_list, &[]);
    let hi_expanded = b.app(of_list_c, &[lst2]);
    let str_lit_thm = b.name(&["lit_str_eq"]);
    let str_lit_ty = b.app(eq1, &[str_c, lit_hi, hi_expanded]);
    let str_lit_val = b.app(refl1, &[str_c, lit_hi]);
    b.arena.push_decl(Decl::Theorem {
        name: str_lit_thm,
        level_params: Box::new([]),
        ty: str_lit_ty,
        val: str_lit_val,
        all: Box::new([str_lit_thm]),
    });

    // 3. Quot.lift reduction theorem:
    //    `Quot.lift (fun x => x) (fun a b h => h) (Quot.mk Eq 7) = 7`
    {
        let b0 = b.bvar(0);
        let eq_nat = b.app(eq1, &[nat_c]);
        let id_nat = b.lam(&[nat_c], b0);
        let b1 = b.bvar(1);
        let b2 = b.bvar(2);
        let h_rel = b.app(eq1, &[nat_c, b1, b0]);
        let h_proof = b.lam(&[nat_c, nat_c, h_rel], b0);
        let _ = b2;
        let qmk1 = b.cnst(quot_mk, &[l1]);
        let qlift11 = b.cnst(quot_lift, &[l1, l1]);
        let lit7 = b.arena.intern_nat_u64(7);
        let q7 = b.app(qmk1, &[nat_c, eq_nat, lit7]);
        let lifted = b.app(qlift11, &[nat_c, eq_nat, nat_c, id_nat, h_proof, q7]);
        let thm_n = b.name(&["quot_lift_beta"]);
        let thm_ty = b.app(eq1, &[nat_c, lifted, lit7]);
        let thm_val = b.app(refl1, &[nat_c, lit7]);
        let _ = quot_n;
        b.arena.push_decl(Decl::Theorem {
            name: thm_n,
            level_params: Box::new([]),
            ty: thm_ty,
            val: thm_val,
            all: Box::new([thm_n]),
        });
    }

    // 4. Nested inductive value + theorem
    {
        let rose_c = b.cnst(rose_n, &[]);
        let leaf_c = b.cnst(rose_leaf, &[]);
        let node_c = b.cnst(rose_node, &[]);
        let box_mk0 = b.cnst(box_mk, &[LevelId::ZERO]);
        let lit3 = b.arena.intern_nat_u64(3);
        let r0 = b.app(leaf_c, &[lit3]);
        let br0 = b.app(box_mk0, &[rose_c, r0]);
        let r1 = b.app(node_c, &[br0]);
        let def_n = b.name(&["sample_rose"]);
        b.arena.push_decl(Decl::Definition {
            name: def_n,
            level_params: Box::new([]),
            ty: rose_c,
            val: r1,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: Box::new([def_n]),
        });
    }

    // 5. Wide fan-out of 64 independent defs + theorems to saturate 4 & 8 worker threads.
    for i in 0u64..64 {
        let def_name = b.name(&["Fan", &format!("d_{i}")]);
        let lit = b.arena.intern_nat_u64(i);
        let val = b.app(succ_c, &[lit]);
        b.arena.push_decl(Decl::Definition {
            name: def_name,
            level_params: Box::new([]),
            ty: nat_c,
            val,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: Box::new([def_name]),
        });

        let thm_name = b.name(&["Fan", &format!("t_{i}")]);
        let dc = b.cnst(def_name, &[]);
        let lit_next = b.arena.intern_nat_u64(i + 1);
        let thm_ty = b.app(eq1, &[nat_c, dc, lit_next]);
        let thm_val = b.app(refl1, &[nat_c, lit_next]);
        b.arena.push_decl(Decl::Theorem {
            name: thm_name,
            level_params: Box::new([]),
            ty: thm_ty,
            val: thm_val,
            all: Box::new([thm_name]),
        });
    }

    b.finish()
}

#[test]
fn valid_rich_arena_equivalent_across_1_4_8_threads() {
    let arena = build_rich_valid_arena();

    // Sequential fast path
    let seq = check_arena(&arena);
    assert!(
        matches!(seq, KernelOutcome::Accepted),
        "rich arena must be Accepted sequentially, got {seq:?}"
    );

    for threads in [1usize, 4, 8] {
        let (outcome, stats) = check_arena_with_config(
            &arena,
            CheckConfig {
                num_threads: threads,
                policy: CheckPolicy::StrictArena,
                cache_shard_limit: 4096,
            },
        );
        assert!(
            matches!(outcome, KernelOutcome::Accepted),
            "rich arena must be Accepted on {threads} thread(s), got {outcome:?}"
        );
        assert_eq!(stats.total_decls, arena.decls.len());
        assert_eq!(stats.safe_checked, arena.decls.len());
        assert_eq!(stats.unsafe_skipped, 0);
        assert_eq!(stats.trust_axioms, 0);
        assert_eq!(stats.inductive_blocks, 8);
        if threads > 1 {
            assert!(stats.dag_nodes > 0);
            assert!(stats.dag_edges > 0);
            assert!(stats.ideal_weighted_speedup > 1.0);
        }
    }

    // Convenience helper
    assert!(matches!(
        check_arena_parallel(&arena, 4),
        KernelOutcome::Accepted
    ));
    assert!(matches!(
        check_arena_parallel(&arena, 8),
        KernelOutcome::Accepted
    ));
}

#[test]
fn adversarial_self_reference_rejected_parallel() {
    // Mirrors `014_selfProof`: `theorem loop : False := loop`
    let mut b = Builder::new();
    let false_n = b.add_false();
    let false_c = b.cnst(false_n, &[]);
    let loop_n = b.name(&["loop"]);
    let loop_c = b.cnst(loop_n, &[]);
    b.arena.push_decl(Decl::Theorem {
        name: loop_n,
        level_params: Box::new([]),
        ty: false_c,
        val: loop_c,
        all: Box::new([loop_n]),
    });
    let arena = b.finish();

    for threads in [1usize, 4, 8] {
        let outcome = check_arena_parallel(&arena, threads);
        assert!(
            matches!(outcome, KernelOutcome::Rejected(ref e) if e.code == "UNKNOWN_CONST"),
            "self-reference must be Rejected(UNKNOWN_CONST) on {threads} threads, got {outcome:?}"
        );
    }
}

#[test]
fn adversarial_forward_reference_rejected_under_concurrent_race() {
    // Place `use_future` BEFORE `future_proof`, surrounded by independent valid work so
    // parallel workers may visit `future_proof` concurrently — prefix cutoff MUST still reject.
    let mut b = Builder::new();
    let false_n = b.add_false();
    let false_c = b.cnst(false_n, &[]);
    let prop = b.prop();

    for i in 0..16 {
        let ax = b.name(&["PadBefore", &format!("p{i}")]);
        b.arena.push_decl(Decl::Axiom {
            name: ax,
            level_params: Box::new([]),
            ty: prop,
            is_unsafe: false,
        });
    }

    let future_n = b.name(&["future_proof"]);
    let future_c = b.cnst(future_n, &[]);
    let use_future_n = b.name(&["use_future"]);
    b.arena.push_decl(Decl::Theorem {
        name: use_future_n,
        level_params: Box::new([]),
        ty: false_c,
        val: future_c,
        all: Box::new([use_future_n]),
    });

    for i in 0..16 {
        let ax = b.name(&["PadMid", &format!("m{i}")]);
        b.arena.push_decl(Decl::Axiom {
            name: ax,
            level_params: Box::new([]),
            ty: prop,
            is_unsafe: false,
        });
    }

    b.arena.push_decl(Decl::Axiom {
        name: future_n,
        level_params: Box::new([]),
        ty: false_c,
        is_unsafe: false,
    });

    let arena = b.finish();
    for threads in [1usize, 4, 8] {
        let outcome = check_arena_parallel(&arena, threads);
        assert!(
            matches!(outcome, KernelOutcome::Rejected(ref e) if e.code == "UNKNOWN_CONST"),
            "forward reference must be Rejected(UNKNOWN_CONST) on {threads} threads, got {outcome:?}"
        );
    }
}

#[test]
fn adversarial_duplicate_name_and_decline_precedence() {
    // Case 1: duplicate declaration name -> Rejected(DUP_DECL)
    let mut b = Builder::new();
    let p = b.name(&["P"]);
    let prop = b.prop();
    b.arena.push_decl(Decl::Axiom {
        name: p,
        level_params: Box::new([]),
        ty: prop,
        is_unsafe: false,
    });
    b.arena.push_decl(Decl::Axiom {
        name: p,
        level_params: Box::new([]),
        ty: prop,
        is_unsafe: false,
    });
    let dup_arena = b.finish();

    for threads in [1usize, 4, 8] {
        let outcome = check_arena_parallel(&dup_arena, threads);
        assert!(
            matches!(outcome, KernelOutcome::Rejected(ref e) if e.code == "DUP_DECL"),
            "duplicate decl must be Rejected(DUP_DECL) on {threads} threads, got {outcome:?}"
        );
    }

    // Case 2: `Lean.trustCompiler` BEFORE duplicate in `StrictArena` -> Declined (matches sequential)
    let mut b2 = Builder::new();
    let tc_n = b2.name(&["Lean", "trustCompiler"]);
    let p2 = b2.name(&["P"]);
    let prop2 = b2.prop();
    b2.arena.push_decl(Decl::Axiom {
        name: tc_n,
        level_params: Box::new([]),
        ty: prop2,
        is_unsafe: false,
    });
    b2.arena.push_decl(Decl::Axiom {
        name: p2,
        level_params: Box::new([]),
        ty: prop2,
        is_unsafe: false,
    });
    b2.arena.push_decl(Decl::Axiom {
        name: p2,
        level_params: Box::new([]),
        ty: prop2,
        is_unsafe: false,
    });
    let tc_before_dup = b2.finish();

    for threads in [1usize, 4, 8] {
        let outcome = check_arena_parallel(&tc_before_dup, threads);
        assert!(
            matches!(outcome, KernelOutcome::Declined(_)),
            "trustCompiler before duplicate must be Declined on {threads} threads, got {outcome:?}"
        );
    }
}

#[test]
fn adversarial_unsafe_partial_and_trust_axioms_strict_arena() {
    // Unsafe / Partial defs, unsafe axiom, unsafe opaque, unsafe inductive -> Rejected in StrictArena
    for safety in [DefinitionSafety::Unsafe, DefinitionSafety::Partial] {
        let mut b = Builder::new();
        let d = b.name(&["badDef"]);
        let prop = b.prop();
        b.arena.push_decl(Decl::Definition {
            name: d,
            level_params: Box::new([]),
            ty: prop,
            val: prop,
            hints: ReducibilityHints::Opaque,
            safety,
            all: Box::new([d]),
        });
        let arena = b.finish();
        for threads in [1usize, 4, 8] {
            assert!(
                matches!(check_arena_parallel(&arena, threads), KernelOutcome::Rejected(_)),
                "{safety:?} def must be Rejected in StrictArena on {threads} threads"
            );
        }
    }

    // Unsafe axiom
    {
        let mut b = Builder::new();
        let ax = b.name(&["badAx"]);
        let prop = b.prop();
        b.arena.push_decl(Decl::Axiom {
            name: ax,
            level_params: Box::new([]),
            ty: prop,
            is_unsafe: true,
        });
        let arena = b.finish();
        for threads in [1usize, 4, 8] {
            assert!(matches!(
                check_arena_parallel(&arena, threads),
                KernelOutcome::Rejected(_)
            ));
        }
    }

    // Unsafe inductive
    {
        let mut b = Builder::new();
        let ind_n = b.name(&["UnsafeInd"]);
        let prop = b.prop();
        b.arena.push_inductive_block(
            vec![InductiveInfo {
                name: ind_n,
                level_params: Box::new([]),
                ty: prop,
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
        let arena = b.finish();
        for threads in [1usize, 4, 8] {
            assert!(matches!(
                check_arena_parallel(&arena, threads),
                KernelOutcome::Rejected(_)
            ));
        }
    }

    // Compiler trust axioms -> Declined in StrictArena
    for ax_path in [
        &["Lean", "trustCompiler"][..],
        &["Lean", "ofReduceBool"][..],
        &["Lean", "ofReduceNat"][..],
    ] {
        let mut b = Builder::new();
        let ax = b.name(ax_path);
        let prop = b.prop();
        b.arena.push_decl(Decl::Axiom {
            name: ax,
            level_params: Box::new([]),
            ty: prop,
            is_unsafe: false,
        });
        let arena = b.finish();
        for threads in [1usize, 4, 8] {
            let outcome = check_arena_parallel(&arena, threads);
            assert!(
                matches!(outcome, KernelOutcome::Declined(_)),
                "{ax_path:?} must be Declined on {threads} threads, got {outcome:?}"
            );
        }
    }
}

#[test]
fn adversarial_ill_typed_and_non_prop_theorems_rejected_parallel() {
    // 1. Ill-typed theorem: `theorem bad : False := True.intro`
    let mut b = Builder::new();
    let false_n = b.add_false();
    let (_true_n, true_intro) = b.add_true();
    let false_c = b.cnst(false_n, &[]);
    let intro_c = b.cnst(true_intro, &[]);
    let bad_n = b.name(&["bad_thm"]);
    b.arena.push_decl(Decl::Theorem {
        name: bad_n,
        level_params: Box::new([]),
        ty: false_c,
        val: intro_c,
        all: Box::new([bad_n]),
    });
    let bad_arena = b.finish();

    for threads in [1usize, 4, 8] {
        let outcome = check_arena_parallel(&bad_arena, threads);
        assert!(
            matches!(outcome, KernelOutcome::Rejected(ref e) if e.code == "TYPE_MISMATCH"),
            "ill-typed theorem must be Rejected(TYPE_MISMATCH) on {threads} threads, got {outcome:?}"
        );
    }

    // 2. Non-Prop theorem: `theorem not_prop : Nat := Nat.zero`
    let mut b2 = Builder::new();
    let (nat_n, nat_zero, _, _) = b2.add_nat();
    let nat_c = b2.cnst(nat_n, &[]);
    let zero_c = b2.cnst(nat_zero, &[]);
    let np_n = b2.name(&["not_prop"]);
    b2.arena.push_decl(Decl::Theorem {
        name: np_n,
        level_params: Box::new([]),
        ty: nat_c,
        val: zero_c,
        all: Box::new([np_n]),
    });
    let np_arena = b2.finish();

    for threads in [1usize, 4, 8] {
        let outcome = check_arena_parallel(&np_arena, threads);
        assert!(
            matches!(outcome, KernelOutcome::Rejected(ref e) if e.code == "NON_PROP_THEOREM"),
            "non-Prop theorem must be Rejected(NON_PROP_THEOREM) on {threads} threads, got {outcome:?}"
        );
    }
}

#[test]
fn adversarial_quot_before_eq_rejected_even_when_eq_follows_later() {
    let mut b = Builder::new();
    let u = b.name(&["u"]);
    let lu = b.l_param(u);
    let sort_u = b.sort(lu);
    let prop = b.prop();
    let b0 = b.bvar(0);
    let b1 = b.bvar(1);
    let rel = b.pi(&[b0, b1], prop);
    let q_n = b.name(&["Quot"]);
    let q_ty = b.pi(&[sort_u, rel], sort_u);

    // Put `Quot` BEFORE `Eq`, then add `Eq` afterwards so concurrent threads race on both.
    b.arena.push_decl(Decl::Quot {
        name: q_n,
        level_params: Box::new([u]),
        ty: q_ty,
        kind: QuotKind::Type,
    });
    let _ = b.add_eq();
    let arena = b.finish();

    for threads in [1usize, 4, 8] {
        let outcome = check_arena_parallel(&arena, threads);
        assert!(
            matches!(outcome, KernelOutcome::Rejected(ref e) if e.code == "QUOT_MISSING_EQ"),
            "Quot before Eq must be Rejected(QUOT_MISSING_EQ) on {threads} threads, got {outcome:?}"
        );
    }
}

struct OleanFixture {
    arena: GlobalArena,
    eq1: ExprId,
    refl1: ExprId,
    nat_c: ExprId,
    zero_c: ExprId,
    false_c: ExprId,
    intro_c: ExprId,
    p_nat_c: ExprId,
    u_def: NameId,
}

fn build_olean_policy_fixture() -> OleanFixture {
    // Valid OleanLibrary arena with:
    // - Eq, Nat, True, False
    // - trustCompiler + ofReduceBool + ofReduceNat (all 3 counted in trust_axioms)
    // - unsafe axiom, unsafe def, unsafe opaque, unsafe inductive (all skipped & counted)
    // - partial def `p_nat : Nat := Nat.zero` (typechecked, accepted, usable by type, opaque)
    // - safe theorem `Eq p_nat p_nat := Eq.refl p_nat` (Accepted!)
    let mut b = Builder::new();
    let false_n = b.add_false();
    let (_true_n, true_intro) = b.add_true();
    let (eq_n, eq_refl) = b.add_eq();
    let (nat_n, nat_zero, _, _) = b.add_nat();

    let prop = b.prop();
    let nat_c = b.cnst(nat_n, &[]);
    let zero_c = b.cnst(nat_zero, &[]);
    let false_c = b.cnst(false_n, &[]);
    let intro_c = b.cnst(true_intro, &[]);
    let l1 = b.l_succ(LevelId::ZERO);
    let eq1 = b.cnst(eq_n, &[l1]);
    let refl1 = b.cnst(eq_refl, &[l1]);

    // 3 compiler-trust axioms (valid Sort types)
    for path in [
        &["Lean", "trustCompiler"][..],
        &["Lean", "ofReduceBool"][..],
        &["Lean", "ofReduceNat"][..],
    ] {
        let ax = b.name(path);
        b.arena.push_decl(Decl::Axiom {
            name: ax,
            level_params: Box::new([]),
            ty: prop,
            is_unsafe: false,
        });
    }

    // 4 unsafe declarations (axiom + def + opaque + 1-decl inductive block)
    let u_ax = b.name(&["unsafe_ax"]);
    b.arena.push_decl(Decl::Axiom {
        name: u_ax,
        level_params: Box::new([]),
        ty: false_c,
        is_unsafe: true,
    });
    let u_def = b.name(&["unsafe_def"]);
    b.arena.push_decl(Decl::Definition {
        name: u_def,
        level_params: Box::new([]),
        ty: false_c,
        val: intro_c, // intentionally bogus body — skipped!
        hints: ReducibilityHints::Opaque,
        safety: DefinitionSafety::Unsafe,
        all: Box::new([u_def]),
    });
    let u_opq = b.name(&["unsafe_opq"]);
    b.arena.push_decl(Decl::Opaque {
        name: u_opq,
        level_params: Box::new([]),
        ty: false_c,
        val: intro_c,
        is_unsafe: true,
        all: Box::new([u_opq]),
    });
    let u_ind = b.name(&["UnsafeInd"]);
    b.arena.push_inductive_block(
        vec![InductiveInfo {
            name: u_ind,
            level_params: Box::new([]),
            ty: prop,
            num_params: 0,
            num_indices: 0,
            all: Box::new([u_ind]),
            ctors: Box::new([]),
            num_nested: 0,
            is_rec: false,
            is_unsafe: true,
            is_reflexive: false,
        }],
        vec![],
        vec![],
    );

    // Partial def `p_nat : Nat := Nat.zero` (kernel must verify `ty : Sort`, ignore body, never unfold)
    let p_nat = b.name(&["p_nat"]);
    b.arena.push_decl(Decl::Definition {
        name: p_nat,
        level_params: Box::new([]),
        ty: nat_c,
        val: zero_c,
        hints: ReducibilityHints::Abbrev, // even with Abbrev hint, Partial MUST NOT unfold!
        safety: DefinitionSafety::Partial,
        all: Box::new([p_nat]),
    });
    let p_nat_c = b.cnst(p_nat, &[]);

    // Safe theorem using `p_nat` by reflexivity (does not unfold `p_nat`) -> Accepted
    let ok_thm = b.name(&["p_nat_refl"]);
    let ok_ty = b.app(eq1, &[nat_c, p_nat_c, p_nat_c]);
    let ok_val = b.app(refl1, &[nat_c, p_nat_c]);
    b.arena.push_decl(Decl::Theorem {
        name: ok_thm,
        level_params: Box::new([]),
        ty: ok_ty,
        val: ok_val,
        all: Box::new([ok_thm]),
    });

    OleanFixture {
        arena: b.finish(),
        eq1,
        refl1,
        nat_c,
        zero_c,
        false_c,
        intro_c,
        p_nat_c,
        u_def,
    }
}

#[test]
fn olean_library_policy_partial_opaque_unsafe_skipped_and_trust_axioms() {
    // 1. Valid OleanLibrary fixture
    let base = build_olean_policy_fixture();
    for threads in [1usize, 4, 8] {
        let (outcome, stats) = check_arena_with_config(
            &base.arena,
            CheckConfig {
                num_threads: threads,
                policy: CheckPolicy::OleanLibrary,
                cache_shard_limit: 4096,
            },
        );
        assert!(
            matches!(outcome, KernelOutcome::Accepted),
            "valid OleanLibrary arena must be Accepted on {threads} threads, got {outcome:?}"
        );
        assert_eq!(stats.trust_axioms, 3);
        assert_eq!(stats.unsafe_skipped, 4);
        assert_eq!(
            stats.safe_checked + stats.unsafe_skipped,
            base.arena.decls.len()
        );
    }

    // 2. Partial def MUST remain opaque (attempting to unfold `p_nat = Nat.zero` MUST be Rejected!)
    {
        let mut f = build_olean_policy_fixture();
        let unfold_thm = f
            .arena
            .intern_name_str(NameId::ANONYMOUS, "unfold_partial_bad");
        let ty = f.arena.intern_app(f.eq1, f.nat_c);
        let ty = f.arena.intern_app(ty, f.p_nat_c);
        let ty = f.arena.intern_app(ty, f.zero_c);
        let val = f.arena.intern_app(f.refl1, f.nat_c);
        let val = f.arena.intern_app(val, f.zero_c);
        f.arena.push_decl(Decl::Theorem {
            name: unfold_thm,
            level_params: Box::new([]),
            ty,
            val,
            all: Box::new([unfold_thm]),
        });
        for threads in [1usize, 4, 8] {
            let (outcome, _) = check_arena_with_config(
                &f.arena,
                CheckConfig {
                    num_threads: threads,
                    policy: CheckPolicy::OleanLibrary,
                    cache_shard_limit: 4096,
                },
            );
            assert!(
                matches!(outcome, KernelOutcome::Rejected(ref e) if e.code == "TYPE_MISMATCH"),
                "unfolding Partial def must be Rejected(TYPE_MISMATCH) on {threads} threads, got {outcome:?}"
            );
        }
    }

    // 3. Partial def with ill-typed declared `ty` MUST be Rejected!
    {
        let mut f = build_olean_policy_fixture();
        let bad_p = f.arena.intern_name_str(NameId::ANONYMOUS, "bad_partial_ty");
        f.arena.push_decl(Decl::Definition {
            name: bad_p,
            level_params: Box::new([]),
            ty: f.zero_c, // Nat.zero is NOT a Sort!
            val: f.zero_c,
            hints: ReducibilityHints::Opaque,
            safety: DefinitionSafety::Partial,
            all: Box::new([bad_p]),
        });
        for threads in [1usize, 4, 8] {
            let (outcome, _) = check_arena_with_config(
                &f.arena,
                CheckConfig {
                    num_threads: threads,
                    policy: CheckPolicy::OleanLibrary,
                    cache_shard_limit: 4096,
                },
            );
            assert!(
                matches!(outcome, KernelOutcome::Rejected(_)),
                "Partial def with non-Sort type must be Rejected on {threads} threads, got {outcome:?}"
            );
        }
    }

    // 4. Safe theorem referencing an `unsafe` def MUST be Rejected (`unsafe` stays invisible!)
    {
        let mut f = build_olean_policy_fixture();
        let u_def_c = f.arena.intern_const(f.u_def, &[]);
        let boom = f
            .arena
            .intern_name_str(NameId::ANONYMOUS, "boom_from_unsafe");
        f.arena.push_decl(Decl::Theorem {
            name: boom,
            level_params: Box::new([]),
            ty: f.false_c,
            val: u_def_c,
            all: Box::new([boom]),
        });
        for threads in [1usize, 4, 8] {
            let (outcome, _) = check_arena_with_config(
                &f.arena,
                CheckConfig {
                    num_threads: threads,
                    policy: CheckPolicy::OleanLibrary,
                    cache_shard_limit: 4096,
                },
            );
            assert!(
                matches!(outcome, KernelOutcome::Rejected(ref e) if e.code == "UNKNOWN_CONST"),
                "safe theorem using unsafe def must be Rejected(UNKNOWN_CONST) on {threads} threads, got {outcome:?}"
            );
        }
    }

    // 5. Bad safe theorem in `OleanLibrary` mode is still Rejected!
    {
        let mut f = build_olean_policy_fixture();
        let bad_safe = f.arena.intern_name_str(NameId::ANONYMOUS, "bad_safe_thm");
        f.arena.push_decl(Decl::Theorem {
            name: bad_safe,
            level_params: Box::new([]),
            ty: f.false_c,
            val: f.intro_c,
            all: Box::new([bad_safe]),
        });
        for threads in [1usize, 4, 8] {
            let (outcome, _) = check_arena_with_config(
                &f.arena,
                CheckConfig {
                    num_threads: threads,
                    policy: CheckPolicy::OleanLibrary,
                    cache_shard_limit: 4096,
                },
            );
            assert!(
                matches!(outcome, KernelOutcome::Rejected(ref e) if e.code == "TYPE_MISMATCH"),
                "bad safe theorem must still be Rejected in OleanLibrary on {threads} threads, got {outcome:?}"
            );
        }
    }
}

#[test]
fn topo_sort_olean_auto_param_and_inductive_avoids_artificial_cycle() {
    // Reproduces the `Init.Core` topological-sort hazard:
    // `autoParam` (a Definition depending on `Unit`) and `Unit.unit_alias` appear BEFORE `Unit`
    // in raw `.olean` SMap order, while a later inductive `TaggedAuto` actually uses `autoParam`.
    // `topo_sort_olean_arena` MUST NOT add an unconditional `Unit -> autoParam` edge (which would
    // form a cycle and stall Kahn's algorithm, leaving `Unit.unit_alias` before `Unit`).
    let mut b = Builder::new();
    let unit_n = b.name(&["Unit"]);
    let unit_ctor_n = b.name(&["Unit", "unit"]);
    let unit_rec_n = b.name(&["Unit", "rec"]);
    let auto_n = b.name(&["autoParam"]);
    let alias_n = b.name(&["Unit", "unit_alias"]);

    let u = b.name(&["u"]);
    let lu = b.l_param(u);
    let sort_u = b.sort(lu);
    let type0 = b.type0();
    let unit_c = b.cnst(unit_n, &[]);
    let unit_ctor_c = b.cnst(unit_ctor_n, &[]);
    let b0 = b.bvar(0);
    let b1 = b.bvar(1);
    let b2 = b.bvar(2);

    // 1. Place `autoParam.{u} (α : Sort u) (_ : Unit) : Sort u := α` FIRST (depends on `Unit`!)
    let auto_ty = b.pi(&[sort_u, unit_c], sort_u);
    let auto_val = b.lam(&[sort_u, unit_c], b1);
    b.arena.push_decl(Decl::Definition {
        name: auto_n,
        level_params: Box::new([u]),
        ty: auto_ty,
        val: auto_val,
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
        all: Box::new([auto_n]),
    });

    // 2. Place `Unit.unit_alias : Unit := Unit.unit` SECOND (depends on `Unit`!)
    b.arena.push_decl(Decl::Definition {
        name: alias_n,
        level_params: Box::new([]),
        ty: unit_c,
        val: unit_ctor_c,
        hints: ReducibilityHints::Regular(0),
        safety: DefinitionSafety::Safe,
        all: Box::new([alias_n]),
    });

    // 3. Place `inductive Unit : Type 0 | unit : Unit` THIRD (after both `autoParam` and `Unit.unit_alias`!)
    {
        let mot = b.pi(&[unit_c], sort_u);
        let minor_ret = b.app(b0, &[unit_ctor_c]);
        let rec_ret = b.app(b2, &[b0]);
        let rec_ty = b.pi(&[mot, minor_ret, unit_c], rec_ret);
        let rhs = b.lam(&[mot, minor_ret], b0);
        b.arena.push_inductive_block(
            vec![InductiveInfo {
                name: unit_n,
                level_params: Box::new([]),
                ty: type0,
                num_params: 0,
                num_indices: 0,
                all: Box::new([unit_n]),
                ctors: Box::new([unit_ctor_n]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: unit_ctor_n,
                level_params: Box::new([]),
                ty: unit_c,
                indep_ind: unit_n,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: unit_rec_n,
                level_params: Box::new([u]),
                ty: rec_ty,
                all: Box::new([unit_n]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: unit_ctor_n,
                    nfields: 0,
                    rhs,
                }]),
                k: false,
                is_unsafe: false,
            }],
        );
    }

    // 4. Place `TaggedAuto : Type 0 | mk : autoParam.{1} Unit Unit.unit → TaggedAuto` FOURTH
    {
        let tag_n = b.name(&["TaggedAuto"]);
        let tag_mk = b.name(&["TaggedAuto", "mk"]);
        let tag_rec = b.name(&["TaggedAuto", "rec"]);
        let l1 = b.l_succ(LevelId::ZERO);
        let auto_1 = b.cnst(auto_n, &[l1]);
        let auto_unit = b.app(auto_1, &[unit_c, unit_ctor_c]);
        let tag_c = b.cnst(tag_n, &[]);
        let tag_mk_c = b.cnst(tag_mk, &[]);

        let mk_ty = b.pi(&[auto_unit], tag_c);
        let mot = b.pi(&[tag_c], sort_u);
        let mk_b0 = b.app(tag_mk_c, &[b0]);
        let minor_ret = b.app(b1, &[mk_b0]);
        let minor = b.pi(&[unit_c], minor_ret);
        let rec_ret = b.app(b2, &[b0]);
        let rec_ty = b.pi(&[mot, minor, tag_c], rec_ret);
        let rhs_body = b.app(b1, &[b0]);
        let rhs = b.lam(&[mot, minor, unit_c], rhs_body);
        b.arena.push_inductive_block(
            vec![InductiveInfo {
                name: tag_n,
                level_params: Box::new([]),
                ty: type0,
                num_params: 0,
                num_indices: 0,
                all: Box::new([tag_n]),
                ctors: Box::new([tag_mk]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: tag_mk,
                level_params: Box::new([]),
                ty: mk_ty,
                indep_ind: tag_n,
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: tag_rec,
                level_params: Box::new([u]),
                ty: rec_ty,
                all: Box::new([tag_n]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: tag_mk,
                    nfields: 1,
                    rhs,
                }]),
                k: false,
                is_unsafe: false,
            }],
        );
    }

    let mut arena = b.finish();

    // Unsorted arena must fail because `autoParam` and `Unit.unit_alias` precede `Unit`.
    let pre_sort = check_arena_with_config(
        &arena,
        CheckConfig {
            num_threads: 1,
            policy: CheckPolicy::OleanLibrary,
            cache_shard_limit: 4096,
        },
    )
    .0;
    assert!(
        matches!(pre_sort, KernelOutcome::Rejected(ref e) if e.code == "UNKNOWN_CONST"),
        "unsorted arena must fail with UNKNOWN_CONST before topo_sort, got {pre_sort:?}"
    );

    fast_lean_kernel::kernel::decl::topo_sort_olean_arena(&mut arena)
        .expect("topo_sort_olean_arena must succeed");

    // Verify `Unit` now precedes both `autoParam` and `Unit.unit_alias`.
    assert!(
        arena.decl_by_name[&unit_n].0 < arena.decl_by_name[&auto_n].0,
        "Unit must precede autoParam after topo_sort"
    );
    assert!(
        arena.decl_by_name[&unit_n].0 < arena.decl_by_name[&alias_n].0,
        "Unit must precede Unit.unit_alias after topo_sort"
    );

    for threads in [1usize, 4, 8] {
        let (outcome, stats) = check_arena_with_config(
            &arena,
            CheckConfig {
                num_threads: threads,
                policy: CheckPolicy::OleanLibrary,
                cache_shard_limit: 4096,
            },
        );
        assert!(
            matches!(outcome, KernelOutcome::Accepted),
            "topo-sorted autoParam + Unit arena must be Accepted on {threads} thread(s), got {outcome:?}"
        );
        assert_eq!(stats.unsafe_skipped, 0);
        assert_eq!(stats.safe_checked, arena.decls.len());
    }
}

#[test]
fn topo_sort_olean_truly_cyclic_arena_still_rejected() {
    // 1. Mutual cycle between two safe definitions: `cyc_a : Prop := cyc_b` and `cyc_b : Prop := cyc_a`
    {
        let mut b = Builder::new();
        let prop = b.prop();
        let a_n = b.name(&["cyc_a"]);
        let b_n = b.name(&["cyc_b"]);
        let a_c = b.cnst(a_n, &[]);
        let b_c = b.cnst(b_n, &[]);
        b.arena.push_decl(Decl::Definition {
            name: a_n,
            level_params: Box::new([]),
            ty: prop,
            val: b_c,
            hints: ReducibilityHints::Opaque,
            safety: DefinitionSafety::Safe,
            all: Box::new([a_n]),
        });
        b.arena.push_decl(Decl::Definition {
            name: b_n,
            level_params: Box::new([]),
            ty: prop,
            val: a_c,
            hints: ReducibilityHints::Opaque,
            safety: DefinitionSafety::Safe,
            all: Box::new([b_n]),
        });
        let mut arena = b.finish();
        fast_lean_kernel::kernel::decl::topo_sort_olean_arena(&mut arena)
            .expect("topo_sort_olean_arena returns Ok and leaves cycle check to kernel");

        for threads in [1usize, 4, 8] {
            let (outcome, _) = check_arena_with_config(
                &arena,
                CheckConfig {
                    num_threads: threads,
                    policy: CheckPolicy::OleanLibrary,
                    cache_shard_limit: 4096,
                },
            );
            assert!(
                matches!(outcome, KernelOutcome::Rejected(ref e) if e.code == "UNKNOWN_CONST"),
                "truly cyclic mutual defs must be Rejected(UNKNOWN_CONST) on {threads} threads, got {outcome:?}"
            );
        }
    }

    // 2. Real cycle involving an inductive block and `autoParam`:
    //    `autoParam` references `EvilCyc`, AND `EvilCyc.mk`'s field uses `autoParam`!
    {
        let mut b = Builder::new();
        let u = b.name(&["u"]);
        let lu = b.l_param(u);
        let sort_u = b.sort(lu);
        let type0 = b.type0();
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let b2 = b.bvar(2);

        let auto_n = b.name(&["autoParam"]);
        let evil_n = b.name(&["EvilCyc"]);
        let evil_mk = b.name(&["EvilCyc", "mk"]);
        let evil_rec = b.name(&["EvilCyc", "rec"]);
        let evil_c = b.cnst(evil_n, &[]);
        let evil_mk_c = b.cnst(evil_mk, &[]);

        // `autoParam` depends on `EvilCyc`
        let auto_ty = b.pi(&[sort_u, evil_c], sort_u);
        let auto_val = b.lam(&[sort_u, evil_c], b1);
        b.arena.push_decl(Decl::Definition {
            name: auto_n,
            level_params: Box::new([u]),
            ty: auto_ty,
            val: auto_val,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: Box::new([auto_n]),
        });

        // `EvilCyc` ALSO references `autoParam` -> true cycle!
        let l1 = b.l_succ(LevelId::ZERO);
        let auto_1 = b.cnst(auto_n, &[l1]);
        let dummy_val = b.app(auto_1, &[type0, evil_c]);
        let mk_ty = b.pi(&[dummy_val], evil_c);
        let mot = b.pi(&[evil_c], sort_u);
        let mk_b0 = b.app(evil_mk_c, &[b0]);
        let minor_ret = b.app(b1, &[mk_b0]);
        let minor = b.pi(&[type0], minor_ret);
        let rec_ret = b.app(b2, &[b0]);
        let rec_ty = b.pi(&[mot, minor, evil_c], rec_ret);
        let rhs_body = b.app(b1, &[b0]);
        let rhs = b.lam(&[mot, minor, type0], rhs_body);
        b.arena.push_inductive_block(
            vec![InductiveInfo {
                name: evil_n,
                level_params: Box::new([]),
                ty: type0,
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
                ty: mk_ty,
                indep_ind: evil_n,
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: evil_rec,
                level_params: Box::new([u]),
                ty: rec_ty,
                all: Box::new([evil_n]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: evil_mk,
                    nfields: 1,
                    rhs,
                }]),
                k: false,
                is_unsafe: false,
            }],
        );

        let mut arena = b.finish();
        fast_lean_kernel::kernel::decl::topo_sort_olean_arena(&mut arena)
            .expect("topo_sort_olean_arena returns Ok");

        for threads in [1usize, 4, 8] {
            let (outcome, _) = check_arena_with_config(
                &arena,
                CheckConfig {
                    num_threads: threads,
                    policy: CheckPolicy::OleanLibrary,
                    cache_shard_limit: 4096,
                },
            );
            assert!(
                matches!(outcome, KernelOutcome::Rejected(ref e) if e.code == "UNKNOWN_CONST"),
                "true inductive/autoParam cycle must be Rejected(UNKNOWN_CONST) on {threads} threads, got {outcome:?}"
            );
        }
    }

    // 3. Self-referential theorem (`loop : False := loop`) after `topo_sort_olean_arena`
    {
        let mut b = Builder::new();
        let false_n = b.add_false();
        let false_c = b.cnst(false_n, &[]);
        let loop_n = b.name(&["loop"]);
        let loop_c = b.cnst(loop_n, &[]);
        b.arena.push_decl(Decl::Theorem {
            name: loop_n,
            level_params: Box::new([]),
            ty: false_c,
            val: loop_c,
            all: Box::new([loop_n]),
        });
        let mut arena = b.finish();
        fast_lean_kernel::kernel::decl::topo_sort_olean_arena(&mut arena).unwrap();
        for threads in [1usize, 4, 8] {
            let (outcome, _) = check_arena_with_config(
                &arena,
                CheckConfig {
                    num_threads: threads,
                    policy: CheckPolicy::OleanLibrary,
                    cache_shard_limit: 4096,
                },
            );
            assert!(
                matches!(outcome, KernelOutcome::Rejected(ref e) if e.code == "UNKNOWN_CONST"),
                "self-referential theorem must be Rejected(UNKNOWN_CONST) on {threads} threads, got {outcome:?}"
            );
        }
    }
}

#[test]
fn strict_arena_vs_olean_library_same_arena_and_mixed_unsafe_block() {
    // 1. Same arena with `Lean.trustCompiler`, `Partial` def, and safe-marked `Inductive` +
    //    `is_unsafe: true` constructor: StrictArena rejects/declines, OleanLibrary accepts & skips.
    let mut b = Builder::new();
    let (_nat_n, nat_zero, _, _) = b.add_nat();
    let nat_c = b.cnst(_nat_n, &[]);
    let zero_c = b.cnst(nat_zero, &[]);
    let prop = b.prop();

    let tc_n = b.name(&["Lean", "trustCompiler"]);
    b.arena.push_decl(Decl::Axiom {
        name: tc_n,
        level_params: Box::new([]),
        ty: prop,
        is_unsafe: false,
    });

    let p_n = b.name(&["p_def"]);
    b.arena.push_decl(Decl::Definition {
        name: p_n,
        level_params: Box::new([]),
        ty: nat_c,
        val: zero_c,
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Partial,
        all: Box::new([p_n]),
    });

    // Safe-looking InductiveInfo with an unsafe ConstructorInfo inside the same block!
    let mix_ind = b.name(&["MixUnsafeInd"]);
    let mix_ctor = b.name(&["MixUnsafeInd", "mk"]);
    let mix_ind_c = b.cnst(mix_ind, &[]);
    b.arena.push_inductive_block(
        vec![InductiveInfo {
            name: mix_ind,
            level_params: Box::new([]),
            ty: prop,
            num_params: 0,
            num_indices: 0,
            all: Box::new([mix_ind]),
            ctors: Box::new([mix_ctor]),
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }],
        vec![ConstructorInfo {
            name: mix_ctor,
            level_params: Box::new([]),
            ty: mix_ind_c,
            indep_ind: mix_ind,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: true,
        }],
        vec![],
    );

    let arena = b.finish();
    for threads in [1usize, 4, 8] {
        let (strict_out, _) = check_arena_with_config(
            &arena,
            CheckConfig {
                num_threads: threads,
                policy: CheckPolicy::StrictArena,
                cache_shard_limit: 4096,
            },
        );
        assert!(
            !matches!(strict_out, KernelOutcome::Accepted),
            "StrictArena must never Accept trustCompiler/partial/unsafe on {threads} threads, got {strict_out:?}"
        );

        let (olean_out, stats) = check_arena_with_config(
            &arena,
            CheckConfig {
                num_threads: threads,
                policy: CheckPolicy::OleanLibrary,
                cache_shard_limit: 4096,
            },
        );
        assert!(
            matches!(olean_out, KernelOutcome::Accepted),
            "OleanLibrary must Accept valid trustCompiler/partial/skipped-unsafe on {threads} threads, got {olean_out:?}"
        );
        assert_eq!(stats.trust_axioms, 1);
        assert_eq!(stats.unsafe_skipped, 2);
    }

    // 2. Safe theorem trying to reference the skipped `MixUnsafeInd` MUST be Rejected(UNKNOWN_CONST)!
    let mut b2 = Builder::new();
    let mix_ind2 = b2.name(&["MixUnsafeInd"]);
    let mix_ctor2 = b2.name(&["MixUnsafeInd", "mk"]);
    let mix_ind2_c = b2.cnst(mix_ind2, &[]);
    let mix_ctor2_c = b2.cnst(mix_ctor2, &[]);
    let prop2 = b2.prop();
    b2.arena.push_inductive_block(
        vec![InductiveInfo {
            name: mix_ind2,
            level_params: Box::new([]),
            ty: prop2,
            num_params: 0,
            num_indices: 0,
            all: Box::new([mix_ind2]),
            ctors: Box::new([mix_ctor2]),
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }],
        vec![ConstructorInfo {
            name: mix_ctor2,
            level_params: Box::new([]),
            ty: mix_ind2_c,
            indep_ind: mix_ind2,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: true,
        }],
        vec![],
    );
    let leak_thm = b2.name(&["leak_mix"]);
    b2.arena.push_decl(Decl::Theorem {
        name: leak_thm,
        level_params: Box::new([]),
        ty: mix_ind2_c,
        val: mix_ctor2_c,
        all: Box::new([leak_thm]),
    });
    let leak_arena = b2.finish();
    for threads in [1usize, 4, 8] {
        let (out, _) = check_arena_with_config(
            &leak_arena,
            CheckConfig {
                num_threads: threads,
                policy: CheckPolicy::OleanLibrary,
                cache_shard_limit: 4096,
            },
        );
        assert!(
            matches!(out, KernelOutcome::Rejected(ref e) if e.code == "UNKNOWN_CONST"),
            "safe theorem referencing partially-unsafe inductive block must be Rejected(UNKNOWN_CONST) on {threads} threads, got {out:?}"
        );
    }
}

#[test]
fn shrink_if_bloated_across_consecutive_declarations_remains_sound() {
    use fast_lean_kernel::kernel::inductive::{check_inductive_block, InductiveBlockRef};
    use fast_lean_kernel::kernel::{defeq, infer, whnf, ExprStore, KernelEnv, TcState};

    let mut b = Builder::new();
    let false_n = b.add_false();
    let (_true_n, true_intro) = b.add_true();
    let (eq_n, eq_refl) = b.add_eq();
    let (nat_n, nat_zero, nat_succ, _nat_rec) = b.add_nat();
    let (box_n, box_mk) = b.add_box_inductive();

    let false_c = b.cnst(false_n, &[]);
    let true_c = b.cnst(_true_n, &[]);
    let intro_c = b.cnst(true_intro, &[]);
    let nat_c = b.cnst(nat_n, &[]);
    let zero_c = b.cnst(nat_zero, &[]);
    let succ_c = b.cnst(nat_succ, &[]);
    let l1 = b.l_succ(LevelId::ZERO);
    let eq1 = b.cnst(eq_n, &[l1]);
    let refl1 = b.cnst(eq_refl, &[l1]);
    let box_rec_n = b.name(&["Box", "rec"]);
    let box_mk_0 = b.cnst(box_mk, &[LevelId::ZERO]);
    let box_0 = b.cnst(box_n, &[LevelId::ZERO]);
    let box_rec_10 = b.cnst(box_rec_n, &[l1, LevelId::ZERO]);
    let prop = b.prop();

    let arena = b.finish();
    let mut env = KernelEnv::new(&arena);
    let mut tc = TcState::new(&arena);

    // Check `False`, `True`, `Eq`, `Nat`, `Box` (persisting `Box`'s `result_level` into `env.persistent_levels`).
    for (idx, span) in arena.inductive_blocks.iter().enumerate() {
        tc.reset_for_decl(&env, &[]);
        let types: Vec<_> = (span.types_start..span.types_end)
            .map(|i| match &arena.decls[i as usize] {
                Decl::Inductive(info) => info.clone(),
                _ => unreachable!(),
            })
            .collect();
        let ctors: Vec<_> = (span.ctors_start..span.ctors_end)
            .map(|i| match &arena.decls[i as usize] {
                Decl::Constructor(info) => info.clone(),
                _ => unreachable!(),
            })
            .collect();
        let recs: Vec<_> = (span.recs_start..span.recs_end)
            .map(|i| match &arena.decls[i as usize] {
                Decl::Recursor(info) => info.clone(),
                _ => unreachable!(),
            })
            .collect();
        let block_ref = InductiveBlockRef {
            types: &types,
            ctors: &ctors,
            recs: &recs,
        };
        let mut summary = check_inductive_block(&env, &mut tc, &block_ref)
            .unwrap_or_else(|e| panic!("inductive block {idx} failed: {e:?}"));
        let persisted = env.persist_level(&tc.pool.levels, summary.raw_result_level);
        for meta in &mut summary.ind_metas {
            meta.result_level = persisted;
        }
        for (i, ind) in types.iter().enumerate() {
            env.registered.insert(
                ind.name,
                fast_lean_kernel::types::DeclId(span.types_start + i as u32),
            );
            env.ind_metas.insert(ind.name, summary.ind_metas[i].clone());
            env.external_views
                .insert(ind.name, summary.external_views[i].clone());
        }
        for (i, ctor) in ctors.into_iter().enumerate() {
            env.registered.insert(
                ctor.name,
                fast_lean_kernel::types::DeclId(span.ctors_start + i as u32),
            );
            env.ctors.insert(ctor.name, ctor);
        }
        for (i, rec) in recs.into_iter().enumerate() {
            env.registered.insert(
                rec.name,
                fast_lean_kernel::types::DeclId(span.recs_start + i as u32),
            );
            env.recs.insert(rec.name, rec);
        }
    }

    // Extreme declaration #1: bloat ALL pools (`ExprPool`, `ScratchInternTable`, `LevelPool`,
    // `LocalCtx`, `ScratchArena` buffers & `GenMap` caches, and `TypedBumpArena` NbE buffers)
    // past their `shrink_if_bloated()` thresholds, and seed stale cache entries.
    tc.reset_for_decl(&env, &[]);
    for i in 0..70_000u32 {
        let e = tc.pool.mk_bvar(i + 100);
        tc.scratch.expr_buf.push(e);
        tc.scratch.whnf_cache.insert(e.0, true_c.0);
        tc.scratch.infer_cache.insert(e.0, false_c.0);
        tc.scratch.defeq_cache.insert((e.0, false_c.0), true);
        let n_val = tc.nbe.alloc_val(whnf::NbeVal::Sort(LevelId::ZERO));
        tc.nbe.alloc_env(whnf::NbeEnvFrame {
            val: n_val,
            prev: fast_lean_kernel::types::EnvId(u32::MAX),
            len: i + 1,
            ..Default::default()
        });
        tc.nbe.alloc_spine(whnf::NbeSpine {
            arg: n_val,
            prev: fast_lean_kernel::types::SpineId(u32::MAX),
        });
    }
    // Also seed a poison key `(true_c.0, false_c.0) -> true` before reset!
    tc.scratch.defeq_cache.insert((true_c.0, false_c.0), true);
    tc.scratch.defeq_cache.insert((false_c.0, true_c.0), true);
    tc.scratch.whnf_cache.insert(false_c.0, true_c.0);
    tc.scratch.infer_cache.insert(intro_c.0, false_c.0);

    let mut cur_lvl = LevelId::ZERO;
    for i in 0..17_000u32 {
        cur_lvl = tc.pool.levels.mk_succ(cur_lvl);
        tc.scratch.level_buf.push(cur_lvl);
        tc.scratch.bytes.push((i & 0xff) as u8);
        let fv = tc.local_ctx.push_local(nat_c, BinderInfo::Default);
        let fv_e = tc.pool.mk_fvar(fv);
        let v = tc.nbe.alloc_val(whnf::NbeVal::NeutralFVar {
            fvar: fv,
            spine: fast_lean_kernel::types::SpineId(u32::MAX),
        });
        tc.scratch.val_buf.push(v);
        let _ = fv_e;
    }
    let fvar_id_before_shrink = tc.local_ctx.next_fvar_id();
    assert!(fvar_id_before_shrink >= 17_000);
    assert!(tc.pool.scratch_len() > 65_536);
    assert!(tc.scratch.defeq_cache.capacity() > (1 << 17));
    assert!(tc.scratch.whnf_cache.capacity() > (1 << 17));
    assert!(tc.scratch.infer_cache.capacity() > (1 << 17));

    // Trigger `reset_for_decl` -> `shrink_if_bloated()` across every component!
    tc.reset_for_decl(&env, &[]);

    assert_eq!(tc.pool.scratch_len(), 0);
    assert!(tc.local_ctx.is_empty());
    assert_eq!(
        tc.local_ctx.next_fvar_id(),
        fvar_id_before_shrink,
        "LocalCtx FVarId monotonicity MUST survive shrink_if_bloated"
    );
    assert!(tc.scratch.defeq_cache.capacity() <= (1 << 14));
    assert!(tc.scratch.whnf_cache.capacity() <= (1 << 13));
    assert!(tc.scratch.infer_cache.capacity() <= (1 << 14));
    assert_eq!(tc.scratch.defeq_cache.get(&(true_c.0, false_c.0)), None);
    assert_eq!(tc.scratch.whnf_cache.get(&false_c.0), None);
    assert_eq!(tc.scratch.infer_cache.get(&intro_c.0), None);

    // Consecutive declaration #2 (post-shrink): polymorphic inductive `Box.rec` reduction + `Eq`
    // verifies `persistent_levels`, `ExprPool`, `LevelPool`, `GenMap`, and `TypedBumpArena` all re-grow cleanly.
    {
        let box_nat = tc.pool.mk_app(box_0, nat_c);
        let boxed_zero = tc.pool.mk_app(box_mk_0, nat_c);
        let boxed_zero = tc.pool.mk_app(boxed_zero, zero_c);
        let mot = tc
            .pool
            .mk_lam(NameId::ANONYMOUS, box_nat, nat_c, BinderInfo::Default);
        let b0 = tc.pool.mk_bvar(0);
        let minor = tc.pool.mk_lam(NameId::ANONYMOUS, nat_c, b0, BinderInfo::Default);
        let rec_app = tc.pool.mk_app(box_rec_10, nat_c);
        let rec_app = tc.pool.mk_app(rec_app, mot);
        let rec_app = tc.pool.mk_app(rec_app, minor);
        let rec_app = tc.pool.mk_app(rec_app, boxed_zero);
        let ty = infer::infer_type(&env, &mut tc, rec_app).expect("infer Box.rec post-shrink");
        assert!(defeq::is_def_eq(&env, &mut tc, ty, nat_c).unwrap());
        let w = whnf::whnf(&env, &mut tc, rec_app).expect("whnf Box.rec post-shrink");
        let w_hot = tc.pool.get_expr(tc.pool.strip_mdata(w)).unwrap();
        assert_eq!(w_hot.tag, fast_lean_kernel::types::ExprTag::Const);
        assert_eq!(
            fast_lean_kernel::types::NameId(w_hot.a),
            nat_zero,
            "Box.rec must reduce to Nat.zero post-shrink"
        );
        assert!(defeq::is_def_eq(&env, &mut tc, w, zero_c).unwrap());
        assert!(defeq::is_def_eq(&env, &mut tc, rec_app, zero_c).unwrap());
    }

    // Consecutive declaration #3 (post-shrink): open term under fresh `LocalCtx` binders
    // and soundness negative checks (must NOT reuse pre-shrink poisoned cache or confuse FVars).
    tc.reset_for_decl(&env, &[]);
    {
        let fv1 = tc.local_ctx.push_local(nat_c, BinderInfo::Default);
        let fv2 = tc.local_ctx.push_local(nat_c, BinderInfo::Default);
        assert!(fv1.0 >= fvar_id_before_shrink && fv2.0 > fv1.0);
        let fv1_e = tc.pool.mk_fvar(fv1);
        let fv2_e = tc.pool.mk_fvar(fv2);
        let s1 = tc.pool.mk_app(succ_c, fv1_e);
        let s2 = tc.pool.mk_app(succ_c, fv2_e);
        assert!(
            !defeq::is_def_eq(&env, &mut tc, s1, s2).unwrap(),
            "distinct post-shrink FVars must NOT be defeq"
        );
        assert!(
            !defeq::is_def_eq(&env, &mut tc, true_c, false_c).unwrap(),
            "True and False must NOT be defeq post-shrink"
        );
        let intro_ty = infer::infer_type(&env, &mut tc, intro_c).unwrap();
        assert!(defeq::is_def_eq(&env, &mut tc, intro_ty, true_c).unwrap());
        assert!(!defeq::is_def_eq(&env, &mut tc, intro_ty, false_c).unwrap());
    }

    // Consecutive declaration #4 (post-shrink): valid `Eq.refl` + invalid `Eq.refl` after re-shrink.
    tc.reset_for_decl(&env, &[]);
    {
        let eq_1 = tc.pool.mk_app(eq1, nat_c);
        let eq_1 = tc.pool.mk_app(eq_1, zero_c);
        let eq_1 = tc.pool.mk_app(eq_1, zero_c);
        let refl_zero = tc.pool.mk_app(refl1, nat_c);
        let refl_zero = tc.pool.mk_app(refl_zero, zero_c);
        let refl_ty = infer::infer_type(&env, &mut tc, refl_zero).unwrap();
        assert!(defeq::is_def_eq(&env, &mut tc, refl_ty, eq_1).unwrap());

        let one_c = tc.pool.mk_app(succ_c, zero_c);
        let bad_eq = tc.pool.mk_app(eq1, nat_c);
        let bad_eq = tc.pool.mk_app(bad_eq, one_c);
        let bad_eq = tc.pool.mk_app(bad_eq, zero_c);
        assert!(!defeq::is_def_eq(&env, &mut tc, refl_ty, bad_eq).unwrap());
        let _ = prop;
    }
}
