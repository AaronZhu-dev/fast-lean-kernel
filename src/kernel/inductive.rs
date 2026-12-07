//! Inductive, Mutual Inductive, Nested Inductive Strict Positivity,
//! Large Elimination, K-like, Recursor Metadata & Primitive Projection Safety Verification.
//! OWNER: Role 3 (`inductive-spec`).
//!
//! Design Specification: `docs/audits/INDUCTIVE_DESIGN_SPEC.md`.
//! Strictly aligns with `lean4/src/kernel/inductive.cpp` and `lean4/src/kernel/type_checker.cpp`.
//!
//! Soundness-First Invariants:
//! 1. Zero-trust on exported metadata (`all`, `is_rec`, `is_reflexive`, `num_nested`, `num_fields`, `k`).
//! 2. All traversals use explicit heap stacks (zero OS stack overflow on deep terms).
//! 3. Strict positivity applies WHNF to field types & Pi bodies, NEVER to Pi domains (blocking `057_indNegReducible`),
//!    and NEVER to the outer constructor return type (blocking `056_reduceCtorType`).
//! 4. Large elimination checks `level_is_not_zero` (blocking `large-elim-param` on `Sort u`) and
//!    exact subsingleton elimination (including bare index-field exemption for `076` vs `077`).
//! 5. `.proj` safety checks structure eligibility + instantiated `Prop` protection along the entire
//!    dependent telescope (matching `089`–`094`, `proj-of-imax-prop`, `proj-of-param-prop`,
//!    `proj-of-stuck-prop`, `proj-of-subst-prop`, `nested-unused-param`).
//! 6. Recursor type & rule RHS verification uses `expr_strict_alpha_eq` (ZERO proof irrelevance!).

use crate::arena::intern::GlobalArena;
use crate::kernel::quot::name_to_string;
use crate::types::{
    ConstructorInfo, ExprId, ExprTag, InductiveInfo, KernelError, LevelId, LevelNode, NameId,
    RecursorInfo,
};
use rustc_hash::{FxHashMap, FxHashSet};
use std::fmt;

// ============================================================================
// Core Verified Data Structures
// ============================================================================

/// Structure-eta eligibility metadata consumed by Role 2 (`defeq.rs`).
///
/// An inductive type `I` supports structure-eta (`e ≡ I.mk params (e.0) ... (e.{k-1})`)
/// ONLY when:
/// - Single inductive in block (`all.len() == 1`) and non-nested (`num_nested == 0`)
/// - Exactly one constructor (`ctors.len() == 1`)
/// - Zero indices (`num_indices == 0`) — blocks `111_indexedUnitEta`, `113_indexedStructEta`
/// - Non-recursive (`!is_rec`) — blocks `125_accRecNoEta`
/// - Not statically `Prop` (`!level_is_zero(result_level)`) — and at runtime, `!is_prop(instantiated_ty)`!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructureEtaInfo {
    pub eligible: bool,
    pub ctor_name: Option<NameId>,
    pub num_params: u32,
    pub num_fields: u32,
    /// `true` for 0-field eligible structures (e.g. `Unit`, `PUnit` when not in `Prop`).
    pub is_unit_like: bool,
}

impl StructureEtaInfo {
    /// Runtime guard for Role 2 (`defeq.rs`): structure-eta MUST NOT fire when the
    /// instantiated structure type lives in `Prop` (proof irrelevance handles `Prop`,
    /// and synthesizing `.proj` on a `Prop` structure with non-`Prop` fields is unsound).
    #[inline]
    pub fn can_apply_at_runtime(&self, instantiated_is_prop: bool) -> bool {
        self.eligible && !instantiated_is_prop
    }
}

/// Kernel-verified metadata for an accepted inductive type.
/// All boolean flags (`is_rec`, `is_reflexive`, `is_prop`, `can_elim_to_type`, `is_k`)
/// are independently computed by the kernel and verified against exported fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveMetadata {
    pub name: NameId,
    pub level_params: Box<[NameId]>,
    pub all: Box<[NameId]>,
    pub ctors: Box<[NameId]>,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_nested: u32,
    /// Result universe extracted via `whnf` after peeling `num_params + num_indices` binders.
    pub result_level: LevelId,
    pub is_rec: bool,
    pub is_reflexive: bool,
    /// `true` iff `level_is_zero(result_level)` (strictly `Prop` for all universe assignments).
    pub is_prop: bool,
    /// `true` iff large elimination into arbitrary `Sort u_elim` is sound (`!elim_only_at_zero`).
    pub can_elim_to_type: bool,
    /// `true` iff K-like reduction is sound on the primary recursor (`is_k_target`).
    pub is_k: bool,
    pub is_unsafe: bool,
    pub structure_eta: StructureEtaInfo,
}

/// Atomic view of a Lean 4 `{"inductive": {"types", "ctors", "recs"}}` declaration block.
#[derive(Clone, Copy, Debug)]
pub struct InductiveBlockRef<'a> {
    pub types: &'a [InductiveInfo],
    pub ctors: &'a [ConstructorInfo],
    pub recs: &'a [RecursorInfo],
}

/// Read-only view of a previously validated external inductive type, used when
/// checking nested inductive occurrences (`List (Tree α)`, `Array Syntax`, etc.).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternalInductiveView {
    pub name: NameId,
    pub level_params: Box<[NameId]>,
    pub num_params: u32,
    pub num_indices: u32,
    pub is_unsafe: bool,
    /// Optional per-parameter strict-positivity summary: `positive_params[i]` is `true`
    /// iff parameter `i` only occurs strictly positively in all constructors of this external type.
    /// `None` forces conservative rejection unless full nested-block expansion is run.
    pub positive_params: Option<Box<[bool]>>,
}

/// Per-field summary used to determine subsingleton / large elimination (`can_elim_to_type`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldElimInfo {
    /// `true` iff `whnf(infer_type(field_ty)) == Sort(l)` with `level_is_zero(l)`.
    pub is_prop: bool,
    /// `true` iff this field's BVar appears **directly as a bare syntactic argument**
    /// in one of the constructor return type's index arguments (matching `076` vs `077`).
    pub appears_directly_as_index: bool,
}

/// Per-constructor field summary for `can_elim_to_type`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorElimSummary {
    pub fields: Box<[FieldElimInfo]>,
}

/// Result of checking a single constructor field's strict positivity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PositivityOutcome {
    /// Field does not mention any inductive type in the current mutual block.
    NonRecursive,
    /// Direct or reflexive recursive occurrence of `target ∈ all_inds`.
    Recursive {
        target: NameId,
        /// `true` iff the recursive occurrence is beneath at least one `ForallE` binder.
        reflexive: bool,
    },
    /// Nested recursive occurrence inside an external inductive `outer_ind`.
    NestedRecursive {
        outer_ind: NameId,
        nested_param_args: Box<[ExprId]>,
        reflexive: bool,
    },
}

/// Analysis record for a single constructor field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorFieldAnalysis {
    pub field_idx: u32,
    pub field_ty: ExprId,
    pub outcome: PositivityOutcome,
    /// `true` iff this field's BVar appears bare in at least one index argument of ctor's return type.
    pub appears_directly_as_index: bool,
}

/// Complete syntactic & strict-positivity analysis of one constructor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorAnalysis {
    pub ctor_name: NameId,
    pub indep_ind: NameId,
    pub num_fields: u32,
    pub is_rec: bool,
    pub is_reflexive: bool,
    pub fields: Vec<CtorFieldAnalysis>,
    pub index_args: Vec<ExprId>,
}

/// Shared context for positivity checking of a mutual inductive block.
#[derive(Clone, Debug)]
pub struct InductiveCheckCtx<'a> {
    pub all_inds: &'a [NameId],
    pub num_indices_by_ind: &'a FxHashMap<NameId, u32>,
    pub level_params: &'a [NameId],
    pub num_params: u32,
    pub is_unsafe: bool,
}

/// Structured error returned by inductive block / strict positivity / recursor checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PositivityError {
    EmptyInductiveBlock,
    DuplicateName(NameId),
    NameAlreadyDeclared(NameId),
    ForgedOrMismatchedAll {
        decl: NameId,
        expected: Box<[NameId]>,
        actual: Box<[NameId]>,
    },
    DuplicateLevelParam {
        decl: NameId,
        param: NameId,
    },
    UndeclaredLevelParam {
        decl: NameId,
        param: NameId,
    },
    LevelParamsMismatch {
        decl: NameId,
    },
    ParamCountMismatch {
        decl: NameId,
        expected: u32,
        actual: u32,
    },
    NonSortResult {
        ind: NameId,
        expr: ExprId,
    },
    CtorUnknownInductive {
        ctor: NameId,
        indep_ind: NameId,
    },
    CtorListMismatch {
        ind: NameId,
    },
    CtorIndexMismatch {
        ctor: NameId,
        expected: u32,
        actual: u32,
    },
    CtorTooFewParams {
        ctor: NameId,
        expected: u32,
        actual: u32,
    },
    CtorFieldCountMismatch {
        ctor: NameId,
        expected: u32,
        actual: u32,
    },
    CtorResultWrongHead {
        ctor: NameId,
        expected: NameId,
        actual: Option<NameId>,
    },
    CtorResultWrongLevels {
        ctor: NameId,
    },
    CtorResultWrongArity {
        ctor: NameId,
        expected: usize,
        actual: usize,
    },
    CtorResultWrongParam {
        ctor: NameId,
        param_pos: u32,
    },
    InductiveInIndex {
        ctor: NameId,
        expr: ExprId,
    },
    NegativeOccurrence {
        ctor: NameId,
        expr: ExprId,
    },
    NonPositiveOccurrence {
        ctor: NameId,
        expr: ExprId,
    },
    NestedInductiveInvalid {
        ctor: NameId,
        outer_ind: NameId,
        detail: String,
    },
    NestedParamDependsOnLocal {
        ctor: NameId,
        outer_ind: NameId,
        param_pos: usize,
    },
    UniverseConstraintViolation {
        ctor: NameId,
        field_idx: u32,
        field_level: LevelId,
        ind_level: LevelId,
    },
    MetadataMismatch {
        decl: NameId,
        field: &'static str,
        expected: String,
        actual: String,
    },
    RecursorCountMismatch {
        expected: usize,
        actual: usize,
    },
    RecursorUnexpectedOrMissing {
        name: NameId,
    },
    RecursorRuleMismatch {
        rec: NameId,
        ctor: NameId,
        detail: String,
    },
    InvalidArenaRef(String),
}

impl fmt::Display for PositivityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for PositivityError {}

impl From<PositivityError> for KernelError {
    fn from(err: PositivityError) -> Self {
        let code = match &err {
            PositivityError::ForgedOrMismatchedAll { .. } => "IND_FORGED_ALL",
            PositivityError::DuplicateName(_) | PositivityError::NameAlreadyDeclared(_) => {
                "IND_DUP_NAME"
            }
            PositivityError::DuplicateLevelParam { .. }
            | PositivityError::UndeclaredLevelParam { .. } => "IND_BAD_LEVEL_PARAM",
            PositivityError::NegativeOccurrence { .. } => "IND_NEGATIVE_OCC",
            PositivityError::NonPositiveOccurrence { .. } => "IND_NON_POSITIVE_OCC",
            PositivityError::InductiveInIndex { .. } => "IND_OCC_IN_INDEX",
            PositivityError::NestedInductiveInvalid { .. }
            | PositivityError::NestedParamDependsOnLocal { .. } => "IND_BAD_NESTED",
            PositivityError::UniverseConstraintViolation { .. } => "IND_UNIVERSE_TOO_HIGH",
            PositivityError::MetadataMismatch { .. }
            | PositivityError::RecursorCountMismatch { .. }
            | PositivityError::RecursorUnexpectedOrMissing { .. }
            | PositivityError::RecursorRuleMismatch { .. } => "IND_BAD_RECURSOR",
            _ => "IND_INVALID",
        };
        KernelError::new(code, err.to_string())
    }
}

/// Structured error returned by `.proj` safety validation (`validate_proj_safety`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProjError {
    UnknownInductive(NameId),
    NotStructureMutual(NameId),
    NotStructureCtorCount { ind: NameId, ctors: usize },
    NotStructureHasIndices { ind: NameId, num_indices: u32 },
    NotStructureRecursiveOrNested { ind: NameId, is_rec: bool, num_nested: u32 },
    FieldOutOfRange { ind: NameId, field_idx: u32, num_fields: u32 },
    StructTypeMismatch { expected_ind: NameId, actual_head: Option<NameId> },
    StructTypeLevelArityMismatch { ind: NameId, expected: usize, actual: usize },
    StructTypeParamArityMismatch { ind: NameId, expected: u32, actual: usize },
    PropProjNonPropField { ind: NameId, field_idx: u32 },
    PropProjDependsOnNonPropField { ind: NameId, target_field: u32, dep_field: u32 },
    CtorTelescopeTooShort { ind: NameId, ctor: NameId, required: u32 },
    OracleError(String),
}

impl fmt::Display for ProjError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for ProjError {}

impl From<ProjError> for KernelError {
    fn from(err: ProjError) -> Self {
        let code = match &err {
            ProjError::PropProjNonPropField { .. }
            | ProjError::PropProjDependsOnNonPropField { .. } => "PROJ_PROP_FORBIDDEN",
            ProjError::FieldOutOfRange { .. } => "PROJ_OUT_OF_RANGE",
            ProjError::NotStructureMutual(_)
            | ProjError::NotStructureCtorCount { .. }
            | ProjError::NotStructureHasIndices { .. }
            | ProjError::NotStructureRecursiveOrNested { .. } => "PROJ_NOT_STRUCTURE",
            _ => "PROJ_INVALID",
        };
        KernelError::new(code, err.to_string())
    }
}

/// Verified outcome of `validate_proj_safety`, returning the inferred field type and
/// audit information about any earlier dependent fields verified along the telescope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProjSafetyCheck {
    pub struct_name: NameId,
    pub ctor_name: NameId,
    pub field_idx: u32,
    pub is_prop_struct: bool,
    pub field_type: ExprId,
    /// Indices `j < field_idx` whose bindings were referenced by the remaining telescope
    /// (all verified safe under `Prop` rules).
    pub dependent_prior_fields: Vec<u32>,
}

// ============================================================================
// Callback Traits for Role 2 (`whnf` / `defeq` / `infer` / `level`) Integration
// ============================================================================

/// Callback interface needed by inductive positivity & universe checking from Role 2.
pub trait InductiveOracle {
    /// Weak-head normal form reduction (used ONLY on field types and Pi bodies, NEVER on Pi domains
    /// or outer constructor spines).
    fn whnf(&mut self, expr: ExprId) -> ExprId;

    /// Lookup an already-validated external inductive type for nested inductive checking.
    fn lookup_external_inductive(&self, name: NameId) -> Option<ExternalInductiveView>;

    /// Universe inequality `lhs <= rhs` (with `imax` parameter case-splitting in Role 2 `level.rs`).
    fn is_level_leq(&self, arena: &GlobalArena, lhs: LevelId, rhs: LevelId) -> bool {
        level_struct_eq(arena, lhs, rhs) || level_is_zero(arena, lhs)
    }
}

/// Callback interface needed by `.proj` safety checking (`validate_proj_safety`) from Role 2.
pub trait ProjOracle {
    /// Weak-head normal form reduction (must reduce `delta`, `beta`, `zeta`, `iota`, and K-like
    /// so `proj-of-stuck-prop` and `proj-of-subst-prop` resolve their true `Sort`!).
    fn whnf(&mut self, expr: ExprId) -> ExprId;

    /// Returns `true` iff `whnf(infer_type(ty))` is `Sort(l)` with `level_is_zero(l)`.
    fn is_prop_type(&mut self, ty: ExprId) -> Result<bool, KernelError>;

    /// Instantiates `ctor_ty` with universe args `inst_levels` and `param_args`, returning
    /// the remaining field telescope (`ForallE(f_0, ForallE(f_1, ...))`).
    fn instantiate_ctor_fields(
        &mut self,
        ctor_ty: ExprId,
        level_params: &[NameId],
        inst_levels: &[LevelId],
        param_args: &[ExprId],
    ) -> Result<ExprId, KernelError>;

    /// Substitutes de Bruijn `#0` in `body` with `Proj(struct_name, field_idx, struct_expr)`.
    fn subst_bvar0_with_proj(
        &mut self,
        body: ExprId,
        struct_name: NameId,
        field_idx: u32,
        struct_expr: ExprId,
    ) -> Result<ExprId, KernelError>;

    /// Lowers all loose bvars `> 0` in `body` by 1 (valid only when `!has_loose_bvar(body, 0)`).
    fn lower_bvar0(&mut self, body: ExprId) -> Result<ExprId, KernelError>;
}

/// Pure syntactic oracle (no delta/beta reduction) useful for standalone unit testing.
#[derive(Default)]
pub struct SyntacticOracle {
    pub externals: FxHashMap<NameId, ExternalInductiveView>,
}

impl InductiveOracle for SyntacticOracle {
    fn whnf(&mut self, expr: ExprId) -> ExprId {
        expr
    }

    fn lookup_external_inductive(&self, name: NameId) -> Option<ExternalInductiveView> {
        self.externals.get(&name).cloned()
    }
}

// ============================================================================
// Pure Universe Level Predicates (Explicit-Stack, Zero OS Stack Overflow)
// ============================================================================

/// Returns `true` iff `l` evaluates to `0` (`Prop`) for **all** universe parameter assignments.
/// Correctly handles `Zero`, `Max(0, 0)`, and `IMax(a, 0)` (blocking `proj-of-imax-prop`!).
/// Returns `false` for `Param(u)` (because `u` can be `>= 1`) and `Succ(_)`.
pub fn level_is_zero(arena: &GlobalArena, root: LevelId) -> bool {
    let mut stack = vec![root];
    let mut steps = 0usize;
    let max_steps = arena.levels.len().saturating_mul(2).saturating_add(4);
    while let Some(l) = stack.pop() {
        steps += 1;
        if steps > max_steps {
            return false;
        }
        match arena.levels.get(l.0 as usize) {
            Some(LevelNode::Zero) => {}
            Some(LevelNode::Max(a, b)) => {
                stack.push(*a);
                stack.push(*b);
            }
            Some(LevelNode::IMax(_, b)) => {
                stack.push(*b);
            }
            Some(LevelNode::Succ(_)) | Some(LevelNode::Param(_)) | None => return false,
        }
    }
    true
}

/// Returns `true` iff `l` is strictly `> 0` (`Type _`) for **all** universe parameter assignments.
/// Crucially returns `false` for `Param(u)` (because `u` may be instantiated to `0`!),
/// blocking `bad/bugs/large-elim-param.ndjson` (`MyBool.{u} : Sort u` with 2 constructors)!
pub fn level_is_not_zero(arena: &GlobalArena, root: LevelId) -> bool {
    let mut stack = vec![root];
    let mut steps = 0usize;
    let max_steps = arena.levels.len().saturating_mul(2).saturating_add(4);
    while let Some(l) = stack.pop() {
        steps += 1;
        if steps > max_steps {
            return false;
        }
        match arena.levels.get(l.0 as usize) {
            Some(LevelNode::Succ(_)) => return true,
            Some(LevelNode::Max(a, b)) => {
                // `max a b > 0` iff `a > 0 || b > 0`
                stack.push(*a);
                stack.push(*b);
            }
            Some(LevelNode::IMax(_, b)) => {
                // `imax a b > 0` iff `b > 0` (when `b = 0`, `imax a 0 = 0`)
                stack.push(*b);
            }
            Some(LevelNode::Zero) | Some(LevelNode::Param(_)) | None => {}
        }
    }
    false
}

/// Exact structural equality of two universe level expressions (explicit stack).
pub fn level_struct_eq(arena: &GlobalArena, a: LevelId, b: LevelId) -> bool {
    let mut stack = vec![(a, b)];
    let mut steps = 0usize;
    let max_steps = arena.levels.len().saturating_mul(4).saturating_add(8);
    while let Some((x, y)) = stack.pop() {
        if x == y {
            continue;
        }
        steps += 1;
        if steps > max_steps {
            return false;
        }
        match (arena.levels.get(x.0 as usize), arena.levels.get(y.0 as usize)) {
            (Some(LevelNode::Zero), Some(LevelNode::Zero)) => {}
            (Some(LevelNode::Succ(x1)), Some(LevelNode::Succ(y1))) => stack.push((*x1, *y1)),
            (Some(LevelNode::Max(x1, x2)), Some(LevelNode::Max(y1, y2)))
            | (Some(LevelNode::IMax(x1, x2)), Some(LevelNode::IMax(y1, y2))) => {
                stack.push((*x1, *y1));
                stack.push((*x2, *y2));
            }
            (Some(LevelNode::Param(p1)), Some(LevelNode::Param(p2))) if p1 == p2 => {}
            _ => return false,
        }
    }
    true
}

/// Verifies every `LevelNode::Param(p)` reachable in `root` is present in `allowed`.
/// Blocks `bad/other/inductive-undeclared-universe.ndjson`.
pub fn check_level_params_closed(
    arena: &GlobalArena,
    root: LevelId,
    allowed: &[NameId],
) -> Result<(), NameId> {
    let mut stack = vec![root];
    let mut visited = FxHashSet::default();
    while let Some(l) = stack.pop() {
        if !visited.insert(l) {
            continue;
        }
        match arena.levels.get(l.0 as usize) {
            Some(LevelNode::Zero) | None => {}
            Some(LevelNode::Succ(inner)) => stack.push(*inner),
            Some(LevelNode::Max(a, b)) | Some(LevelNode::IMax(a, b)) => {
                stack.push(*a);
                stack.push(*b);
            }
            Some(LevelNode::Param(p)) => {
                if !allowed.contains(p) {
                    return Err(*p);
                }
            }
        }
    }
    Ok(())
}

/// Verifies every universe parameter referenced anywhere inside `root` (in `Sort` or `Const`)
/// is declared in `allowed`. Explicit-stack traversal with DAG memoization.
pub fn check_expr_level_params_closed(
    arena: &GlobalArena,
    root: ExprId,
    allowed: &[NameId],
) -> Result<(), PositivityError> {
    let mut stack = vec![root];
    let mut visited = FxHashSet::default();
    while let Some(e) = stack.pop() {
        if !visited.insert(e) {
            continue;
        }
        let Some(node) = arena.expr_hot.get(e.0 as usize) else {
            return Err(PositivityError::InvalidArenaRef(format!(
                "ExprId({}) out of bounds",
                e.0
            )));
        };
        match node.tag {
            ExprTag::Sort => {
                if let Err(p) = check_level_params_closed(arena, LevelId(node.a), allowed) {
                    return Err(PositivityError::UndeclaredLevelParam {
                        decl: NameId::ANONYMOUS,
                        param: p,
                    });
                }
            }
            ExprTag::Const => {
                let start = node.b as usize;
                let end = start.saturating_add(node.c as usize);
                let Some(slice) = arena.cold_levels.get(start..end) else {
                    return Err(PositivityError::InvalidArenaRef(format!(
                        "cold_levels slice {start}..{end} out of bounds"
                    )));
                };
                for &lvl in slice {
                    if let Err(p) = check_level_params_closed(arena, lvl, allowed) {
                        return Err(PositivityError::UndeclaredLevelParam {
                            decl: NameId(node.a),
                            param: p,
                        });
                    }
                }
            }
            ExprTag::App | ExprTag::Lam | ExprTag::ForallE => {
                stack.push(ExprId(node.a));
                stack.push(ExprId(node.b));
            }
            ExprTag::LetE => {
                stack.push(ExprId(node.a));
                stack.push(ExprId(node.b));
                stack.push(ExprId(node.c));
            }
            ExprTag::Proj => stack.push(ExprId(node.c)),
            ExprTag::MData => stack.push(ExprId(node.a)),
            ExprTag::BVar | ExprTag::LitNat | ExprTag::LitStr => {}
        }
    }
    Ok(())
}

// ============================================================================
// Syntactic Expression Utilities (Explicit-Stack, Zero OS Stack Overflow)
// ============================================================================

/// Strips transparent `ExprTag::MData` wrappers (cycle-guarded).
pub fn strip_mdata(arena: &GlobalArena, mut e: ExprId) -> Result<ExprId, PositivityError> {
    let limit = arena.expr_hot.len().saturating_add(1);
    for _ in 0..limit {
        let Some(node) = arena.expr_hot.get(e.0 as usize) else {
            return Err(PositivityError::InvalidArenaRef(format!(
                "ExprId({}) out of bounds",
                e.0
            )));
        };
        if node.tag == ExprTag::MData {
            e = ExprId(node.a);
        } else {
            return Ok(e);
        }
    }
    Err(PositivityError::InvalidArenaRef("cyclic MData chain".into()))
}

/// Unwraps an application spine `(((head a_0) a_1) ... a_{k-1})` (stripping `MData`),
/// returning `(head, [a_0, ..., a_{k-1}])`.
pub fn unwrap_app_spine(
    arena: &GlobalArena,
    root: ExprId,
) -> Result<(ExprId, Vec<ExprId>), PositivityError> {
    let mut cur = strip_mdata(arena, root)?;
    let mut args = Vec::new();
    let limit = arena.expr_hot.len().saturating_add(1);
    for _ in 0..limit {
        let Some(node) = arena.expr_hot.get(cur.0 as usize) else {
            return Err(PositivityError::InvalidArenaRef(format!(
                "ExprId({}) out of bounds",
                cur.0
            )));
        };
        if node.tag == ExprTag::App {
            args.push(ExprId(node.b));
            cur = strip_mdata(arena, ExprId(node.a))?;
        } else {
            args.reverse();
            return Ok((cur, args));
        }
    }
    Err(PositivityError::InvalidArenaRef("cyclic App spine".into()))
}

/// Syntactic occurrence check: returns `true` iff any `Const(name, _)` with `name ∈ targets`
/// occurs anywhere in `root`.
///
/// **CRITICAL**: NEVER performs `whnf`! This intentionally matches `lean4/src/kernel/inductive.cpp::has_ind_occ`,
/// ensuring reducible negative occurrences like `bad/tutorial/057_indNegReducible.ndjson`
/// (`∀ (_ : constType aType indNegReducible), indNegReducible`) are strictly REJECTED!
pub fn has_const_occ(arena: &GlobalArena, root: ExprId, targets: &[NameId]) -> bool {
    if targets.is_empty() {
        return false;
    }
    let mut stack = vec![root];
    let mut visited = FxHashSet::default();
    while let Some(e) = stack.pop() {
        if !visited.insert(e) {
            continue;
        }
        let Some(node) = arena.expr_hot.get(e.0 as usize) else {
            continue;
        };
        match node.tag {
            ExprTag::Const => {
                if targets.contains(&NameId(node.a)) {
                    return true;
                }
            }
            ExprTag::App | ExprTag::Lam | ExprTag::ForallE => {
                stack.push(ExprId(node.a));
                stack.push(ExprId(node.b));
            }
            ExprTag::LetE => {
                stack.push(ExprId(node.a));
                stack.push(ExprId(node.b));
                stack.push(ExprId(node.c));
            }
            ExprTag::Proj => {
                if targets.contains(&NameId(node.a)) {
                    return true;
                }
                stack.push(ExprId(node.c));
            }
            ExprTag::MData => stack.push(ExprId(node.a)),
            ExprTag::BVar | ExprTag::Sort | ExprTag::LitNat | ExprTag::LitStr => {}
        }
    }
    false
}

/// Returns `true` iff de Bruijn index `target_idx` occurs free in `root` (explicit stack).
/// Properly increments binder depth under `Lam`, `ForallE`, and `LetE` bodies.
///
/// Used by `validate_proj_safety` to implement Lean 4's exact dependent-telescope rule:
/// - Allows `good/tutorial/091_projProp3` (earlier non-Prop field NOT referenced by remaining telescope)
/// - Rejects `bad/tutorial/093_projProp5` and `bad/tutorial/094_projProp6` (earlier non-Prop field
///   referenced anywhere in remaining telescope!).
pub fn has_loose_bvar(arena: &GlobalArena, root: ExprId, target_idx: u32) -> bool {
    let mut stack = vec![(root, 0u32)];
    let mut visited = FxHashSet::default();
    while let Some((e, depth)) = stack.pop() {
        if !visited.insert((e, depth)) {
            continue;
        }
        let Some(node) = arena.expr_hot.get(e.0 as usize) else {
            continue;
        };
        match node.tag {
            ExprTag::BVar => {
                if let Some(want) = target_idx.checked_add(depth) {
                    if node.a == want {
                        return true;
                    }
                }
            }
            ExprTag::App => {
                stack.push((ExprId(node.a), depth));
                stack.push((ExprId(node.b), depth));
            }
            ExprTag::Lam | ExprTag::ForallE => {
                stack.push((ExprId(node.a), depth));
                if let Some(next_d) = depth.checked_add(1) {
                    stack.push((ExprId(node.b), next_d));
                }
            }
            ExprTag::LetE => {
                stack.push((ExprId(node.a), depth));
                stack.push((ExprId(node.b), depth));
                if let Some(next_d) = depth.checked_add(1) {
                    stack.push((ExprId(node.c), next_d));
                }
            }
            ExprTag::Proj => stack.push((ExprId(node.c), depth)),
            ExprTag::MData => stack.push((ExprId(node.a), depth)),
            ExprTag::Sort | ExprTag::Const | ExprTag::LitNat | ExprTag::LitStr => {}
        }
    }
    false
}

/// Checks that every loose BVar in `root` falls in `[min_allowed, max_exclusive)` (i.e., only
/// references the outer inductive's `num_params` parameter binders, never local fields or inner `∀`s).
fn all_loose_bvars_in_param_range(
    arena: &GlobalArena,
    root: ExprId,
    min_allowed: u32,
    max_exclusive: u32,
) -> bool {
    let mut stack = vec![(root, 0u32)];
    let mut visited = FxHashSet::default();
    while let Some((e, depth)) = stack.pop() {
        if !visited.insert((e, depth)) {
            continue;
        }
        let Some(node) = arena.expr_hot.get(e.0 as usize) else {
            return false;
        };
        match node.tag {
            ExprTag::BVar => {
                if node.a >= depth {
                    let free_idx = node.a - depth;
                    if free_idx < min_allowed || free_idx >= max_exclusive {
                        return false;
                    }
                }
            }
            ExprTag::App => {
                stack.push((ExprId(node.a), depth));
                stack.push((ExprId(node.b), depth));
            }
            ExprTag::Lam | ExprTag::ForallE => {
                stack.push((ExprId(node.a), depth));
                match depth.checked_add(1) {
                    Some(nd) => stack.push((ExprId(node.b), nd)),
                    None => return false,
                }
            }
            ExprTag::LetE => {
                stack.push((ExprId(node.a), depth));
                stack.push((ExprId(node.b), depth));
                match depth.checked_add(1) {
                    Some(nd) => stack.push((ExprId(node.c), nd)),
                    None => return false,
                }
            }
            ExprTag::Proj => stack.push((ExprId(node.c), depth)),
            ExprTag::MData => stack.push((ExprId(node.a), depth)),
            ExprTag::Sort | ExprTag::Const | ExprTag::LitNat | ExprTag::LitStr => {}
        }
    }
    true
}

/// Strict structural alpha-equivalence comparator (strips `MData`, ignores binder names and
/// `BinderInfo`, performs **ZERO** beta/zeta/delta/iota/proof-irrelevance reductions!).
///
/// **CRITICAL SECURITY ROLE**: Used to compare exported `RecursorInfo.ty` and `RecursorRule.rhs`
/// against kernel-synthesized recursors, completely defeating proof-irrelevance poisoning attacks:
/// - `bad/bugs/rec-type-proof-irrel.ndjson`
/// - `bad/bugs/rec-rule-proof-irrel.ndjson`
/// - `bad/bugs/rec-rule-proof-irrel-nested.ndjson`
/// - `bad/bugs/rec-rule-wrong-arg.ndjson`
/// - `bad/bugs/unit-rec-rule.ndjson`
/// - `bad/bugs/nat-rec-rules.ndjson`
/// - `bad/bugs/nested-name-capture.ndjson`
pub fn expr_strict_alpha_eq(arena: &GlobalArena, a: ExprId, b: ExprId) -> bool {
    let mut stack = vec![(a, b)];
    let mut visited = FxHashSet::default();
    while let Some((e1, e2)) = stack.pop() {
        let Ok(e1) = strip_mdata(arena, e1) else {
            return false;
        };
        let Ok(e2) = strip_mdata(arena, e2) else {
            return false;
        };
        if e1 == e2 {
            continue;
        }
        if !visited.insert((e1, e2)) {
            continue;
        }
        let (Some(n1), Some(n2)) = (
            arena.expr_hot.get(e1.0 as usize),
            arena.expr_hot.get(e2.0 as usize),
        ) else {
            return false;
        };
        if n1.tag != n2.tag {
            return false;
        }
        match n1.tag {
            ExprTag::BVar => {
                if n1.a != n2.a {
                    return false;
                }
            }
            ExprTag::Sort => {
                if !level_struct_eq(arena, LevelId(n1.a), LevelId(n2.a)) {
                    return false;
                }
            }
            ExprTag::Const => {
                if n1.a != n2.a || n1.c != n2.c {
                    return false;
                }
                let s1 = n1.b as usize;
                let s2 = n2.b as usize;
                let len = n1.c as usize;
                let (Some(ls1), Some(ls2)) = (
                    arena.cold_levels.get(s1..s1.saturating_add(len)),
                    arena.cold_levels.get(s2..s2.saturating_add(len)),
                ) else {
                    return false;
                };
                for (&l1, &l2) in ls1.iter().zip(ls2.iter()) {
                    if !level_struct_eq(arena, l1, l2) {
                        return false;
                    }
                }
            }
            ExprTag::App | ExprTag::Lam | ExprTag::ForallE => {
                // Deliberately ignore `n1.c` / `n2.c` (`ColdBinder`: binder name & BinderInfo).
                stack.push((ExprId(n1.a), ExprId(n2.a)));
                stack.push((ExprId(n1.b), ExprId(n2.b)));
            }
            ExprTag::LetE => {
                stack.push((ExprId(n1.a), ExprId(n2.a)));
                stack.push((ExprId(n1.b), ExprId(n2.b)));
                stack.push((ExprId(n1.c), ExprId(n2.c)));
            }
            ExprTag::LitNat => {
                if n1.c == 0 && n2.c == 0 {
                    if n1.a != n2.a || n1.b != n2.b {
                        return false;
                    }
                } else if n1.c > 0 && n2.c > 0 {
                    let (Some(b1), Some(b2)) = (
                        arena.cold_bignats.get((n1.c - 1) as usize),
                        arena.cold_bignats.get((n2.c - 1) as usize),
                    ) else {
                        return false;
                    };
                    if b1 != b2 {
                        return false;
                    }
                } else {
                    return false;
                }
            }
            ExprTag::LitStr => {
                let (Some(s1), Some(s2)) = (
                    arena.cold_strings.get(n1.a as usize),
                    arena.cold_strings.get(n2.a as usize),
                ) else {
                    return false;
                };
                if s1 != s2 {
                    return false;
                }
            }
            ExprTag::Proj => {
                if n1.a != n2.a || n1.b != n2.b {
                    return false;
                }
                stack.push((ExprId(n1.c), ExprId(n2.c)));
            }
            ExprTag::MData => unreachable!("MData already stripped"),
        }
    }
    true
}

// ============================================================================
// Block Integrity & `all` Anti-Forgery Validation (§1)
// ============================================================================

/// Validates structural integrity, namespace freshness/uniqueness, `all` consistency,
/// level parameter distinctness & closure, and constructor grouping of an atomic inductive block.
///
/// Directly blocks:
/// - `bad/bugs/inductive-forged-all.ndjson`
/// - `bad/bugs/inductive-split-all.ndjson`
/// - `bad/bugs/orphan-rec.ndjson`
/// - `bad/other/orphan-ctor.ndjson`
/// - `bad/other/inductive-undeclared-universe.ndjson`
/// - `bad/tutorial/048_inductLevelParam.ndjson`
/// - `bad/tutorial/133..139` (duplicate ind/ctor/rec names)
pub fn validate_inductive_block_structure(
    arena: &GlobalArena,
    block: &InductiveBlockRef<'_>,
    is_declared: impl Fn(NameId) -> bool,
) -> Result<(), PositivityError> {
    if block.types.is_empty() {
        return Err(PositivityError::EmptyInductiveBlock);
    }

    let block_names: Box<[NameId]> = block.types.iter().map(|t| t.name).collect();
    let expected_lps = &block.types[0].level_params;
    let expected_num_params = block.types[0].num_params;

    // 1. Check level_params uniqueness on the block's first type.
    check_no_dup_level_params(block.types[0].name, expected_lps)?;

    let mut seen_names = FxHashSet::default();
    let mut ind_map: FxHashMap<NameId, &InductiveInfo> = FxHashMap::default();

    // 2. Validate every InductiveInfo in `types`.
    for ind in block.types {
        if is_declared(ind.name) {
            return Err(PositivityError::NameAlreadyDeclared(ind.name));
        }
        if !seen_names.insert(ind.name) {
            return Err(PositivityError::DuplicateName(ind.name));
        }
        if ind.all.as_ref() != block_names.as_ref() {
            return Err(PositivityError::ForgedOrMismatchedAll {
                decl: ind.name,
                expected: block_names.clone(),
                actual: ind.all.clone(),
            });
        }
        if ind.level_params.as_ref() != expected_lps.as_ref() {
            return Err(PositivityError::LevelParamsMismatch { decl: ind.name });
        }
        if ind.num_params != expected_num_params {
            return Err(PositivityError::ParamCountMismatch {
                decl: ind.name,
                expected: expected_num_params,
                actual: ind.num_params,
            });
        }
        check_expr_level_params_closed(arena, ind.ty, &ind.level_params).map_err(|e| match e {
            PositivityError::UndeclaredLevelParam { param, .. } => {
                PositivityError::UndeclaredLevelParam {
                    decl: ind.name,
                    param,
                }
            }
            other => other,
        })?;
        ind_map.insert(ind.name, ind);
    }

    // 3. Validate every ConstructorInfo in `ctors` and match per-type ctor sequences & cidx.
    let mut ctors_by_ind: FxHashMap<NameId, Vec<NameId>> = FxHashMap::default();
    for ctor in block.ctors {
        if is_declared(ctor.name) {
            return Err(PositivityError::NameAlreadyDeclared(ctor.name));
        }
        if !seen_names.insert(ctor.name) {
            return Err(PositivityError::DuplicateName(ctor.name));
        }
        let Some(&parent_ind) = ind_map.get(&ctor.indep_ind) else {
            return Err(PositivityError::CtorUnknownInductive {
                ctor: ctor.name,
                indep_ind: ctor.indep_ind,
            });
        };
        if ctor.level_params.as_ref() != parent_ind.level_params.as_ref() {
            return Err(PositivityError::LevelParamsMismatch { decl: ctor.name });
        }
        if ctor.num_params != parent_ind.num_params {
            return Err(PositivityError::ParamCountMismatch {
                decl: ctor.name,
                expected: parent_ind.num_params,
                actual: ctor.num_params,
            });
        }
        let list = ctors_by_ind.entry(ctor.indep_ind).or_default();
        let expected_cidx = list.len() as u32;
        if ctor.cidx != expected_cidx {
            return Err(PositivityError::CtorIndexMismatch {
                ctor: ctor.name,
                expected: expected_cidx,
                actual: ctor.cidx,
            });
        }
        list.push(ctor.name);
        check_expr_level_params_closed(arena, ctor.ty, &ctor.level_params).map_err(|e| match e {
            PositivityError::UndeclaredLevelParam { param, .. } => {
                PositivityError::UndeclaredLevelParam {
                    decl: ctor.name,
                    param,
                }
            }
            other => other,
        })?;
    }

    for ind in block.types {
        let actual = ctors_by_ind.get(&ind.name).map(Vec::as_slice).unwrap_or(&[]);
        if ind.ctors.as_ref() != actual {
            return Err(PositivityError::CtorListMismatch { ind: ind.name });
        }
    }

    // 4. Validate every RecursorInfo in `recs` (freshness, uniqueness, `all`, level closure).
    for rec in block.recs {
        if is_declared(rec.name) {
            return Err(PositivityError::NameAlreadyDeclared(rec.name));
        }
        if !seen_names.insert(rec.name) {
            return Err(PositivityError::DuplicateName(rec.name));
        }
        if rec.all.as_ref() != block_names.as_ref() {
            return Err(PositivityError::ForgedOrMismatchedAll {
                decl: rec.name,
                expected: block_names.clone(),
                actual: rec.all.clone(),
            });
        }
        check_no_dup_level_params(rec.name, &rec.level_params)?;
        check_expr_level_params_closed(arena, rec.ty, &rec.level_params).map_err(|e| match e {
            PositivityError::UndeclaredLevelParam { param, .. } => {
                PositivityError::UndeclaredLevelParam {
                    decl: rec.name,
                    param,
                }
            }
            other => other,
        })?;
        for rule in &rec.rules {
            check_expr_level_params_closed(arena, rule.rhs, &rec.level_params).map_err(
                |e| match e {
                    PositivityError::UndeclaredLevelParam { param, .. } => {
                        PositivityError::UndeclaredLevelParam {
                            decl: rec.name,
                            param,
                        }
                    }
                    other => other,
                },
            )?;
        }
    }

    Ok(())
}

fn check_no_dup_level_params(decl: NameId, lps: &[NameId]) -> Result<(), PositivityError> {
    let mut seen = FxHashSet::default();
    for &p in lps {
        if !seen.insert(p) {
            return Err(PositivityError::DuplicateLevelParam { decl, param: p });
        }
    }
    Ok(())
}

// ============================================================================
// Strict Positivity Checker (Mutual + Reflexive + Nested) (§3, §4)
// ============================================================================

/// Checks that `expr` is a valid application `I.{u_0, ...} p_0 ... p_{n-1} idx_0 ... idx_{m-1}`:
/// - Head is `Const(h, ls)` where `h == expected_head` (if `Some`, for ctor return type!)
///   or `h ∈ ctx.all_inds` (if `None`, for recursive field).
/// - `ls` matches `ctx.level_params` in exact order (`LevelNode::Param(u_i)`).
/// - Total args == `ctx.num_params + num_indices(h)`.
/// - First `ctx.num_params` args are the exact parameter BVars `#(param_depth - 1 - j)`.
/// - Remaining index args syntactically contain NO constant from `ctx.all_inds`!
pub fn check_valid_ind_app(
    arena: &GlobalArena,
    expr: ExprId,
    ctx: &InductiveCheckCtx<'_>,
    ctor_name: NameId,
    expected_head: Option<NameId>,
    param_depth: u32,
) -> Result<(NameId, Vec<ExprId>), PositivityError> {
    let (head, args) = unwrap_app_spine(arena, expr)?;
    let Some(hnode) = arena.expr_hot.get(head.0 as usize) else {
        return Err(PositivityError::InvalidArenaRef(format!(
            "ExprId({}) out of bounds",
            head.0
        )));
    };
    if hnode.tag != ExprTag::Const {
        return match expected_head {
            Some(exp) => Err(PositivityError::CtorResultWrongHead {
                ctor: ctor_name,
                expected: exp,
                actual: None,
            }),
            None => Err(PositivityError::NonPositiveOccurrence {
                ctor: ctor_name,
                expr,
            }),
        };
    }

    let head_name = NameId(hnode.a);
    match expected_head {
        Some(exp) if head_name != exp => {
            return Err(PositivityError::CtorResultWrongHead {
                ctor: ctor_name,
                expected: exp,
                actual: Some(head_name),
            });
        }
        None if !ctx.all_inds.contains(&head_name) => {
            return Err(PositivityError::NonPositiveOccurrence {
                ctor: ctor_name,
                expr,
            });
        }
        _ => {}
    }

    // Check universe arguments match `ctx.level_params` in exact order.
    let start = hnode.b as usize;
    let len = hnode.c as usize;
    let Some(ls) = arena.cold_levels.get(start..start.saturating_add(len)) else {
        return Err(PositivityError::InvalidArenaRef("cold_levels out of bounds".into()));
    };
    if ls.len() != ctx.level_params.len() {
        return Err(PositivityError::CtorResultWrongLevels { ctor: ctor_name });
    }
    for (&lvl, &expected_p) in ls.iter().zip(ctx.level_params.iter()) {
        match arena.levels.get(lvl.0 as usize) {
            Some(LevelNode::Param(p)) if *p == expected_p => {}
            _ => return Err(PositivityError::CtorResultWrongLevels { ctor: ctor_name }),
        }
    }

    // Check total arity: `num_params + num_indices(head_name)`.
    let num_indices = ctx.num_indices_by_ind.get(&head_name).copied().unwrap_or(0);
    let expected_arity = (ctx.num_params as usize).saturating_add(num_indices as usize);
    if args.len() != expected_arity {
        return Err(PositivityError::CtorResultWrongArity {
            ctor: ctor_name,
            expected: expected_arity,
            actual: args.len(),
        });
    }

    // Check first `num_params` arguments are exact parameter BVars `#(param_depth - 1 - j)`.
    if param_depth < ctx.num_params {
        return Err(PositivityError::CtorTooFewParams {
            ctor: ctor_name,
            expected: ctx.num_params,
            actual: param_depth,
        });
    }
    for j in 0..ctx.num_params {
        let want_bvar = param_depth - 1 - j;
        let arg = strip_mdata(arena, args[j as usize])?;
        let Some(anode) = arena.expr_hot.get(arg.0 as usize) else {
            return Err(PositivityError::InvalidArenaRef("arg out of bounds".into()));
        };
        if anode.tag != ExprTag::BVar || anode.a != want_bvar {
            return Err(PositivityError::CtorResultWrongParam {
                ctor: ctor_name,
                param_pos: j,
            });
        }
    }

    // Check index arguments do NOT syntactically contain any inductive from `ctx.all_inds`.
    let index_args = args[ctx.num_params as usize..].to_vec();
    for &idx_arg in &index_args {
        if has_const_occ(arena, idx_arg, ctx.all_inds) {
            return Err(PositivityError::InductiveInIndex {
                ctor: ctor_name,
                expr: idx_arg,
            });
        }
    }

    Ok((head_name, index_args))
}

/// Checks strict positivity of a single constructor field type `arg_ty` (explicit loop over `ForallE`).
///
/// Exact Lean 4 `inductive.cpp::check_positivity` semantics:
/// 1. `t = strip_mdata(oracle.whnf(cur))` (allows `055`/`119`/`120` reducible positive occurrences).
/// 2. If `!has_const_occ(t, all_inds)` => `NonRecursive`.
/// 3. If `t` is `ForallE(dom, body)`:
///    - **WITHOUT calling `whnf` on `dom`**: if `has_const_occ(dom, all_inds)` => `NegativeOccurrence`!
///      (Blocks `054_indNeg`, `057_indNegReducible`, `117_reflOccLeft`, `inductive-split-all`!)
///    - Advance into `body` with `depth += 1`, `under_forall = true`.
/// 4. Otherwise:
///    - If head is in `all_inds`: validate via `check_valid_ind_app` (blocks `118_reflOccInIndex`!).
///    - Else try nested inductive occurrence via `oracle.lookup_external_inductive`:
///      - External inductive must exist and respect safety (`!outer.is_unsafe || ctx.is_unsafe`),
///      - Exact level & arg arity,
///      - NO `all_inds` occurrence in `outer`'s index args,
///      - Every param arg of `outer` depends ONLY on outer block's `num_params` params (no local fields/∀s!),
///      - Every param position containing `all_inds` must be strictly positive in `outer`!
///    - Otherwise => `NonPositiveOccurrence` (blocks stuck recursors like `rec-missing-ih`!).
pub fn check_arg_positivity<O: InductiveOracle>(
    arena: &GlobalArena,
    oracle: &mut O,
    arg_ty: ExprId,
    ctx: &InductiveCheckCtx<'_>,
    ctor_name: NameId,
    initial_param_depth: u32,
) -> Result<PositivityOutcome, PositivityError> {
    let mut cur = arg_ty;
    let mut depth = initial_param_depth;
    let mut under_forall = false;
    let limit = arena.expr_hot.len().saturating_add(1);

    for _ in 0..limit {
        let t = strip_mdata(arena, oracle.whnf(cur))?;
        if !has_const_occ(arena, t, ctx.all_inds) {
            return Ok(PositivityOutcome::NonRecursive);
        }
        let Some(node) = arena.expr_hot.get(t.0 as usize) else {
            return Err(PositivityError::InvalidArenaRef(format!(
                "ExprId({}) out of bounds",
                t.0
            )));
        };
        if node.tag == ExprTag::ForallE {
            let dom = ExprId(node.a);
            let body = ExprId(node.b);
            // CRITICAL: Syntactic check on `dom` WITHOUT calling `whnf` (blocks `057_indNegReducible`!).
            if has_const_occ(arena, dom, ctx.all_inds) {
                return Err(PositivityError::NegativeOccurrence {
                    ctor: ctor_name,
                    expr: dom,
                });
            }
            cur = body;
            depth = depth.saturating_add(1);
            under_forall = true;
            continue;
        }

        // Not a ForallE and contains an occurrence of `ctx.all_inds`.
        let (head, args) = unwrap_app_spine(arena, t)?;
        let Some(hnode) = arena.expr_hot.get(head.0 as usize) else {
            return Err(PositivityError::InvalidArenaRef("head out of bounds".into()));
        };
        if hnode.tag != ExprTag::Const {
            return Err(PositivityError::NonPositiveOccurrence {
                ctor: ctor_name,
                expr: t,
            });
        }
        let head_name = NameId(hnode.a);

        // Case A: Direct / mutual recursive occurrence (`head_name ∈ ctx.all_inds`).
        if ctx.all_inds.contains(&head_name) {
            let (target, _) = check_valid_ind_app(arena, t, ctx, ctor_name, None, depth)?;
            return Ok(PositivityOutcome::Recursive {
                target,
                reflexive: under_forall,
            });
        }

        // Case B: Nested inductive occurrence (`head_name` is an external inductive in env).
        let Some(outer) = oracle.lookup_external_inductive(head_name) else {
            return Err(PositivityError::NonPositiveOccurrence {
                ctor: ctor_name,
                expr: t,
            });
        };
        if outer.is_unsafe && !ctx.is_unsafe {
            return Err(PositivityError::NestedInductiveInvalid {
                ctor: ctor_name,
                outer_ind: head_name,
                detail: "safe inductive cannot nest inside unsafe inductive".into(),
            });
        }
        if hnode.c as usize != outer.level_params.len() {
            return Err(PositivityError::NestedInductiveInvalid {
                ctor: ctor_name,
                outer_ind: head_name,
                detail: format!(
                    "expected {} universe args, got {}",
                    outer.level_params.len(),
                    hnode.c
                ),
            });
        }
        let expected_arity = (outer.num_params as usize).saturating_add(outer.num_indices as usize);
        if args.len() != expected_arity {
            return Err(PositivityError::NestedInductiveInvalid {
                ctor: ctor_name,
                outer_ind: head_name,
                detail: format!("expected {expected_arity} args, got {}", args.len()),
            });
        }

        // Indices of the external nested inductive MUST NOT mention `ctx.all_inds`.
        for &idx_arg in &args[outer.num_params as usize..] {
            if has_const_occ(arena, idx_arg, ctx.all_inds) {
                return Err(PositivityError::InductiveInIndex {
                    ctor: ctor_name,
                    expr: idx_arg,
                });
            }
        }

        // Nested parameter arguments may ONLY depend on the outer inductive's `num_params` params
        // (indices `[depth - ctx.num_params, depth)`), never on local fields or inner `∀` binders!
        let min_param_bvar = depth.saturating_sub(ctx.num_params);
        let param_args = &args[..outer.num_params as usize];
        let mut any_rec_param = false;
        for (p_idx, &p_arg) in param_args.iter().enumerate() {
            if !all_loose_bvars_in_param_range(arena, p_arg, min_param_bvar, depth) {
                return Err(PositivityError::NestedParamDependsOnLocal {
                    ctor: ctor_name,
                    outer_ind: head_name,
                    param_pos: p_idx,
                });
            }
            if has_const_occ(arena, p_arg, ctx.all_inds) {
                any_rec_param = true;
                // Check positive-param certificate if provided; conservative reject if negative/unknown.
                match &outer.positive_params {
                    Some(flags) if flags.get(p_idx).copied().unwrap_or(false) => {
                        // Also verify the nested arg itself is strictly positive in `ctx.all_inds`!
                        check_arg_positivity(arena, oracle, p_arg, ctx, ctor_name, depth)?;
                    }
                    Some(_) => {
                        return Err(PositivityError::NestedInductiveInvalid {
                            ctor: ctor_name,
                            outer_ind: head_name,
                            detail: format!(
                                "external inductive {} uses param #{p_idx} non-positively",
                                name_to_string(arena, head_name)
                            ),
                        });
                    }
                    None => {
                        return Err(PositivityError::NestedInductiveInvalid {
                            ctor: ctor_name,
                            outer_ind: head_name,
                            detail: format!(
                                "missing positivity summary / expansion for external inductive {}",
                                name_to_string(arena, head_name)
                            ),
                        });
                    }
                }
            }
        }
        if !any_rec_param {
            return Err(PositivityError::NonPositiveOccurrence {
                ctor: ctor_name,
                expr: t,
            });
        }
        return Ok(PositivityOutcome::NestedRecursive {
            outer_ind: head_name,
            nested_param_args: param_args.to_vec().into_boxed_slice(),
            reflexive: under_forall,
        });
    }

    Err(PositivityError::InvalidArenaRef(
        "exceeded traversal bound in check_arg_positivity".into(),
    ))
}

/// Checks a single constructor's syntactic telescope, field count, return type, and strict positivity.
///
/// **CRITICAL**: Peels the constructor telescope **syntactically** (no outer `whnf`), matching
/// Lean 4 `inductive.cpp::check_intro_rules` and blocking `bad/tutorial/056_reduceCtorType.mk.ndjson`
/// and `bad/bugs/ctor-num-fields.ndjson`.
pub fn check_ctor_positivity<O: InductiveOracle>(
    arena: &GlobalArena,
    oracle: &mut O,
    ctor: &ConstructorInfo,
    ctx: &InductiveCheckCtx<'_>,
) -> Result<CtorAnalysis, PositivityError> {
    // 1. Peel `ctx.num_params` syntactic `ForallE` binders for parameters.
    let mut cur = strip_mdata(arena, ctor.ty)?;
    for p in 0..ctx.num_params {
        let Some(node) = arena.expr_hot.get(cur.0 as usize) else {
            return Err(PositivityError::InvalidArenaRef("ctor param out of bounds".into()));
        };
        if node.tag != ExprTag::ForallE {
            return Err(PositivityError::CtorTooFewParams {
                ctor: ctor.name,
                expected: ctx.num_params,
                actual: p,
            });
        }
        cur = strip_mdata(arena, ExprId(node.b))?;
    }

    // 2. Peel remaining syntactic `ForallE` binders as constructor fields.
    let mut field_types = Vec::new();
    let limit = arena.expr_hot.len().saturating_add(1);
    for _ in 0..limit {
        let Some(node) = arena.expr_hot.get(cur.0 as usize) else {
            return Err(PositivityError::InvalidArenaRef("ctor field out of bounds".into()));
        };
        if node.tag == ExprTag::ForallE {
            field_types.push(ExprId(node.a));
            cur = strip_mdata(arena, ExprId(node.b))?;
        } else {
            break;
        }
    }

    let true_num_fields = field_types.len() as u32;
    if true_num_fields != ctor.num_fields {
        return Err(PositivityError::CtorFieldCountMismatch {
            ctor: ctor.name,
            expected: true_num_fields,
            actual: ctor.num_fields,
        });
    }

    // 3. Validate constructor return type syntactically (NO outer `whnf`!).
    let ret_depth = ctx.num_params.saturating_add(true_num_fields);
    let (_head, index_args) =
        check_valid_ind_app(arena, cur, ctx, ctor.name, Some(ctor.indep_ind), ret_depth)?;

    // Record which field BVars (`0 .. true_num_fields`) appear bare as an index argument
    // (required for exact subsingleton large-elim check: `good/076` vs `good/077`).
    let mut bare_index_bvars = FxHashSet::default();
    for &idx_arg in &index_args {
        let clean = strip_mdata(arena, idx_arg)?;
        if let Some(anode) = arena.expr_hot.get(clean.0 as usize) {
            if anode.tag == ExprTag::BVar && anode.a < true_num_fields {
                bare_index_bvars.insert(anode.a);
            }
        }
    }

    // 4. Check strict positivity of every field.
    let mut is_rec = false;
    let mut is_reflexive = false;
    let mut fields = Vec::with_capacity(field_types.len());
    for (idx, &fty) in field_types.iter().enumerate() {
        let field_depth = ctx.num_params.saturating_add(idx as u32);
        let outcome = check_arg_positivity(arena, oracle, fty, ctx, ctor.name, field_depth)?;
        match &outcome {
            PositivityOutcome::NonRecursive => {}
            PositivityOutcome::Recursive { reflexive, .. }
            | PositivityOutcome::NestedRecursive { reflexive, .. } => {
                is_rec = true;
                if *reflexive {
                    is_reflexive = true;
                }
            }
        }
        // At return type depth, field `idx` has de Bruijn index `true_num_fields - 1 - idx`.
        let field_bvar_at_ret = true_num_fields - 1 - (idx as u32);
        fields.push(CtorFieldAnalysis {
            field_idx: idx as u32,
            field_ty: fty,
            outcome,
            appears_directly_as_index: bare_index_bvars.contains(&field_bvar_at_ret),
        });
    }

    Ok(CtorAnalysis {
        ctor_name: ctor.name,
        indep_ind: ctor.indep_ind,
        num_fields: true_num_fields,
        is_rec,
        is_reflexive,
        fields,
        index_args,
    })
}

/// Checks universe constraint for a single constructor field type's universe `field_level`
/// against the inductive type's result universe `ind_level` (§2.2).
///
/// - If `level_is_zero(ind_level)` (`Prop`): ALWAYS permitted (impredicativity of `Prop`).
/// - Otherwise (including `Param(u)`!): requires `oracle.is_level_leq(field_level, ind_level)`.
///   Blocks `bad/tutorial/061_typeWithTooHighTypeField.mk.ndjson`.
pub fn check_field_universe_constraint<O: InductiveOracle>(
    arena: &GlobalArena,
    oracle: &O,
    ctor_name: NameId,
    field_idx: u32,
    field_level: LevelId,
    ind_level: LevelId,
) -> Result<(), PositivityError> {
    if level_is_zero(arena, ind_level) {
        return Ok(());
    }
    if oracle.is_level_leq(arena, field_level, ind_level) {
        Ok(())
    } else {
        Err(PositivityError::UniverseConstraintViolation {
            ctor: ctor_name,
            field_idx,
            field_level,
            ind_level,
        })
    }
}

// ============================================================================
// Large Elimination (`can_elim_to_type`), `is_k`, and `StructureEtaInfo` (§5, §6, §7.3)
// ============================================================================

/// Determines whether an inductive type is permitted to eliminate into an arbitrary universe
/// `Sort u_elim` (`!elim_only_at_universe_zero`), matching `lean4/src/kernel/inductive.cpp`.
///
/// Exact rules:
/// 1. If `level_is_not_zero(ind_level)` (provably `Type _` for ALL universe assignments): `true`.
/// 2. Otherwise (`ind_level` may be `0`, including `Zero`, `Param(u)`, `IMax(_, 0)`, `IMax(_, u)`):
///    - Must be single non-nested inductive (`num_types_in_block == 1 && num_nested == 0`).
///    - 0 constructors (`False`, `PEmpty`) => `true`.
///    - 1 constructor (`True`, `Eq`, `And`, `Acc`, `PUnit`, `SortElimProp`) =>
///      `true` iff EVERY field is either `Prop` OR appears directly as a bare index arg!
///    - `>= 2` constructors (`Or`, `NewBool : Prop`, `MyBool.{u} : Sort u`) => `false`!
///      Blocks `bad/bugs/large-elim-param.ndjson` and `bad/bugs/large-elim-prop-bool.ndjson`!
pub fn can_elim_to_type(
    arena: &GlobalArena,
    ind_level: LevelId,
    num_types_in_block: usize,
    num_nested: u32,
    ctors_field_info: &[CtorElimSummary],
) -> bool {
    if level_is_not_zero(arena, ind_level) {
        return true;
    }
    if num_types_in_block != 1 || num_nested > 0 {
        return false;
    }
    match ctors_field_info {
        [] => true,
        [single_ctor] => single_ctor
            .fields
            .iter()
            .all(|f| f.is_prop || f.appears_directly_as_index),
        _ => false,
    }
}

/// Determines whether K-like reduction (`RecursorInfo.k == true`) is sound for an inductive type,
/// matching `lean4/src/kernel/inductive.cpp::is_k_target`.
///
/// `true` iff ALL 5 hold:
/// 1. `level_is_zero(ind_level)` (strictly `Prop` — note `PUnit.{u}` with `Param(u)` is `false`!)
/// 2. `num_types_in_block == 1`
/// 3. `num_nested == 0`
/// 4. `ctor_num_fields.len() == 1`
/// 5. `ctor_num_fields[0] == 0` (`True`, `Eq` => `true`; `And`, `Acc`, `Nat`, `Bool`, `False` => `false`!)
pub fn compute_is_k(
    arena: &GlobalArena,
    ind_level: LevelId,
    num_types_in_block: usize,
    num_nested: u32,
    ctor_num_fields: &[u32],
) -> bool {
    level_is_zero(arena, ind_level)
        && num_types_in_block == 1
        && num_nested == 0
        && ctor_num_fields.len() == 1
        && ctor_num_fields[0] == 0
}

/// Computes `StructureEtaInfo` for Role 2 (`defeq.rs`).
pub fn compute_structure_eta_info(
    arena: &GlobalArena,
    ind: &InductiveInfo,
    ctor_num_fields: Option<u32>,
    result_level: LevelId,
    computed_is_rec: bool,
    computed_num_nested: u32,
) -> StructureEtaInfo {
    let eligible = ind.all.len() == 1
        && computed_num_nested == 0
        && ind.ctors.len() == 1
        && ind.num_indices == 0
        && !computed_is_rec
        && !level_is_zero(arena, result_level);
    let num_fields = ctor_num_fields.unwrap_or(0);
    StructureEtaInfo {
        eligible,
        ctor_name: if ind.ctors.len() == 1 {
            Some(ind.ctors[0])
        } else {
            None
        },
        num_params: ind.num_params,
        num_fields,
        is_unit_like: eligible && num_fields == 0,
    }
}

/// Constructs a verified `InductiveMetadata` and validates that exported `InductiveInfo` flags
/// (`is_rec`, `is_reflexive`, `num_nested`, `num_indices`) match kernel-computed truth.
#[allow(clippy::too_many_arguments)]
pub fn build_and_verify_inductive_metadata(
    arena: &GlobalArena,
    ind: &InductiveInfo,
    result_level: LevelId,
    computed_num_indices: u32,
    computed_num_nested: u32,
    computed_is_rec: bool,
    computed_is_reflexive: bool,
    ctors_elim: &[CtorElimSummary],
    ctor_num_fields: &[u32],
) -> Result<InductiveMetadata, PositivityError> {
    if ind.num_indices != computed_num_indices {
        return Err(PositivityError::MetadataMismatch {
            decl: ind.name,
            field: "num_indices",
            expected: computed_num_indices.to_string(),
            actual: ind.num_indices.to_string(),
        });
    }
    if ind.num_nested != computed_num_nested {
        return Err(PositivityError::MetadataMismatch {
            decl: ind.name,
            field: "num_nested",
            expected: computed_num_nested.to_string(),
            actual: ind.num_nested.to_string(),
        });
    }
    if ind.is_rec != computed_is_rec {
        return Err(PositivityError::MetadataMismatch {
            decl: ind.name,
            field: "is_rec",
            expected: computed_is_rec.to_string(),
            actual: ind.is_rec.to_string(),
        });
    }
    if ind.is_reflexive != computed_is_reflexive {
        return Err(PositivityError::MetadataMismatch {
            decl: ind.name,
            field: "is_reflexive",
            expected: computed_is_reflexive.to_string(),
            actual: ind.is_reflexive.to_string(),
        });
    }

    let num_types = ind.all.len();
    let is_prop = level_is_zero(arena, result_level);
    let large_elim = can_elim_to_type(arena, result_level, num_types, computed_num_nested, ctors_elim);
    let is_k = compute_is_k(arena, result_level, num_types, computed_num_nested, ctor_num_fields);
    let single_nf = if ctor_num_fields.len() == 1 {
        Some(ctor_num_fields[0])
    } else {
        None
    };
    let structure_eta = compute_structure_eta_info(
        arena,
        ind,
        single_nf,
        result_level,
        computed_is_rec,
        computed_num_nested,
    );

    Ok(InductiveMetadata {
        name: ind.name,
        level_params: ind.level_params.clone(),
        all: ind.all.clone(),
        ctors: ind.ctors.clone(),
        num_params: ind.num_params,
        num_indices: computed_num_indices,
        num_nested: computed_num_nested,
        result_level,
        is_rec: computed_is_rec,
        is_reflexive: computed_is_reflexive,
        is_prop,
        can_elim_to_type: large_elim,
        is_k,
        is_unsafe: ind.is_unsafe,
        structure_eta,
    })
}

// ============================================================================
// Recursor Metadata & Rule Header Verification (§8)
// ============================================================================

/// Validates an exported `RecursorInfo`'s metadata fields (name, `all`, `level_params`, `k`,
/// `num_params`, `num_indices`, `num_motives`, `num_minors`, `is_unsafe`, and rule `(ctor, nfields)`)
/// against kernel-computed expectations.
///
/// Combine with `expr_strict_alpha_eq` on kernel-synthesized `rec.ty` and `rule.rhs` to block
/// ALL recursor forgery and proof-irrelevance poisoning attacks.
#[allow(clippy::too_many_arguments)]
pub fn validate_recursor_metadata(
    ind_meta: &InductiveMetadata,
    rec: &RecursorInfo,
    expected_name: NameId,
    is_primary: bool,
    expected_num_indices: u32,
    expected_num_motives: u32,
    expected_num_minors: u32,
    expected_ctors_nfields: &[(NameId, u32)],
) -> Result<(), PositivityError> {
    if rec.name != expected_name {
        return Err(PositivityError::RecursorUnexpectedOrMissing { name: rec.name });
    }
    if rec.all.as_ref() != ind_meta.all.as_ref() {
        return Err(PositivityError::ForgedOrMismatchedAll {
            decl: rec.name,
            expected: ind_meta.all.clone(),
            actual: rec.all.clone(),
        });
    }

    // Validate `level_params` wrt `can_elim_to_type` (blocks `large-elim-param`, `large-elim-prop-bool`!).
    if ind_meta.can_elim_to_type {
        if rec.level_params.len() != ind_meta.level_params.len() + 1 {
            return Err(PositivityError::MetadataMismatch {
                decl: rec.name,
                field: "level_params.len",
                expected: (ind_meta.level_params.len() + 1).to_string(),
                actual: rec.level_params.len().to_string(),
            });
        }
        let u_elim = rec.level_params[0];
        if ind_meta.level_params.contains(&u_elim)
            || rec.level_params[1..] != *ind_meta.level_params
        {
            return Err(PositivityError::LevelParamsMismatch { decl: rec.name });
        }
    } else if rec.level_params.as_ref() != ind_meta.level_params.as_ref() {
        return Err(PositivityError::MetadataMismatch {
            decl: rec.name,
            field: "level_params (elim_only_at_zero)",
            expected: format!("{} params (no elim universe)", ind_meta.level_params.len()),
            actual: format!("{} params", rec.level_params.len()),
        });
    }

    let expected_k = is_primary && ind_meta.is_k;
    if rec.k != expected_k {
        return Err(PositivityError::MetadataMismatch {
            decl: rec.name,
            field: "k",
            expected: expected_k.to_string(),
            actual: rec.k.to_string(),
        });
    }
    if rec.num_params != ind_meta.num_params {
        return Err(PositivityError::MetadataMismatch {
            decl: rec.name,
            field: "num_params",
            expected: ind_meta.num_params.to_string(),
            actual: rec.num_params.to_string(),
        });
    }
    if rec.num_indices != expected_num_indices {
        return Err(PositivityError::MetadataMismatch {
            decl: rec.name,
            field: "num_indices",
            expected: expected_num_indices.to_string(),
            actual: rec.num_indices.to_string(),
        });
    }
    if rec.num_motives != expected_num_motives {
        return Err(PositivityError::MetadataMismatch {
            decl: rec.name,
            field: "num_motives",
            expected: expected_num_motives.to_string(),
            actual: rec.num_motives.to_string(),
        });
    }
    if rec.num_minors != expected_num_minors {
        return Err(PositivityError::MetadataMismatch {
            decl: rec.name,
            field: "num_minors",
            expected: expected_num_minors.to_string(),
            actual: rec.num_minors.to_string(),
        });
    }
    if rec.is_unsafe != ind_meta.is_unsafe {
        return Err(PositivityError::MetadataMismatch {
            decl: rec.name,
            field: "is_unsafe",
            expected: ind_meta.is_unsafe.to_string(),
            actual: rec.is_unsafe.to_string(),
        });
    }

    // Validate rules array length, constructor alignment, and exact `nfields`.
    if rec.rules.len() != expected_ctors_nfields.len() {
        return Err(PositivityError::MetadataMismatch {
            decl: rec.name,
            field: "rules.len",
            expected: expected_ctors_nfields.len().to_string(),
            actual: rec.rules.len().to_string(),
        });
    }
    for (rule, &(exp_ctor, exp_nf)) in rec.rules.iter().zip(expected_ctors_nfields.iter()) {
        if rule.ctor != exp_ctor {
            return Err(PositivityError::RecursorRuleMismatch {
                rec: rec.name,
                ctor: rule.ctor,
                detail: format!("expected rule for ctor {:?}", exp_ctor),
            });
        }
        if rule.nfields != exp_nf {
            return Err(PositivityError::RecursorRuleMismatch {
                rec: rec.name,
                ctor: rule.ctor,
                detail: format!("nfields mismatch: expected {exp_nf}, got {}", rule.nfields),
            });
        }
    }
    Ok(())
}

// ============================================================================
// Primitive Projection (`.proj`) Safety Guard (§7)
// ============================================================================

/// Validates a primitive projection `Proj(struct_name, field_idx, struct_expr)` where
/// `struct_expr` has inferred type `struct_expr_ty`.
///
/// Implements the exact `lean4/src/kernel/type_checker.cpp::infer_proj` safety barrier:
/// 1. `struct_name` must be a single non-mutual, single-ctor, 0-index, non-recursive,
///    non-nested inductive type (`all.len()==1 && ctors.len()==1 && num_indices==0 && !is_rec && num_nested==0`).
/// 2. `field_idx < ctor.num_fields`.
/// 3. `whnf(struct_expr_ty)` must be `Const(struct_name, inst_levels)` applied to `num_params` args.
/// 4. `is_prop_struct = oracle.is_prop_type(whnf_struct_ty)? || ind_meta.is_prop`.
/// 5. Walking instantiated constructor fields `i = 0 ..= field_idx`:
///    - For each prior field `i < field_idx`: if `has_loose_bvar(body, 0)`:
///      - If `is_prop_struct && !oracle.is_prop_type(dom)?` => REJECT (`PropProjDependsOnNonPropField`)!
///        (Blocks `093_projProp5` AND `094_projProp6`, while allowing `091_projProp3`!)
///      - Substitute `#0 := Proj(struct_name, i, struct_expr)`.
///    - Else lower `#0` without forbidding unrelated non-Prop prior fields.
///    - At target field `i == field_idx`:
///      - If `is_prop_struct && !oracle.is_prop_type(dom)?` => REJECT (`PropProjNonPropField`)!
///        (Blocks `090_projProp2`, `092_projProp4`, `proj-of-imax-prop`, `proj-of-param-prop`,
///         `proj-of-stuck-prop`, `proj-of-subst-prop`, `other/proj-of-prop`!)
#[allow(clippy::too_many_arguments)]
pub fn validate_proj_safety<O: ProjOracle>(
    arena: &GlobalArena,
    oracle: &mut O,
    struct_name: NameId,
    field_idx: u32,
    struct_expr: ExprId,
    struct_expr_ty: ExprId,
    ind_meta: &InductiveMetadata,
    ctor: &ConstructorInfo,
) -> Result<ProjSafetyCheck, ProjError> {
    if ind_meta.name != struct_name {
        return Err(ProjError::UnknownInductive(struct_name));
    }
    if ind_meta.all.len() != 1 {
        return Err(ProjError::NotStructureMutual(struct_name));
    }
    if ind_meta.ctors.len() != 1 || ctor.name != ind_meta.ctors[0] {
        return Err(ProjError::NotStructureCtorCount {
            ind: struct_name,
            ctors: ind_meta.ctors.len(),
        });
    }
    if ind_meta.num_indices != 0 {
        return Err(ProjError::NotStructureHasIndices {
            ind: struct_name,
            num_indices: ind_meta.num_indices,
        });
    }
    if ind_meta.is_rec || ind_meta.num_nested > 0 {
        return Err(ProjError::NotStructureRecursiveOrNested {
            ind: struct_name,
            is_rec: ind_meta.is_rec,
            num_nested: ind_meta.num_nested,
        });
    }
    if field_idx >= ctor.num_fields {
        return Err(ProjError::FieldOutOfRange {
            ind: struct_name,
            field_idx,
            num_fields: ctor.num_fields,
        });
    }

    // 3. Reduce `struct_expr_ty` via `whnf` and verify head == `struct_name` with exact params.
    let whnf_struct_ty = oracle.whnf(struct_expr_ty);
    let (head, param_args) =
        unwrap_app_spine(arena, whnf_struct_ty).map_err(|e| ProjError::OracleError(e.to_string()))?;
    let Some(hnode) = arena.expr_hot.get(head.0 as usize) else {
        return Err(ProjError::OracleError("struct type head out of bounds".into()));
    };
    if hnode.tag != ExprTag::Const || NameId(hnode.a) != struct_name {
        let actual_head = if hnode.tag == ExprTag::Const {
            Some(NameId(hnode.a))
        } else {
            None
        };
        return Err(ProjError::StructTypeMismatch {
            expected_ind: struct_name,
            actual_head,
        });
    }
    let start = hnode.b as usize;
    let len = hnode.c as usize;
    let Some(inst_levels) = arena.cold_levels.get(start..start.saturating_add(len)) else {
        return Err(ProjError::OracleError("cold_levels slice out of bounds".into()));
    };
    if inst_levels.len() != ind_meta.level_params.len() {
        return Err(ProjError::StructTypeLevelArityMismatch {
            ind: struct_name,
            expected: ind_meta.level_params.len(),
            actual: inst_levels.len(),
        });
    }
    if param_args.len() != ind_meta.num_params as usize {
        return Err(ProjError::StructTypeParamArityMismatch {
            ind: struct_name,
            expected: ind_meta.num_params,
            actual: param_args.len(),
        });
    }

    // 4. Determine whether the instantiated structure type lives in `Prop`.
    // Double-locked: both runtime `whnf(infer_type(whnf_struct_ty)) == Sort 0` AND static `ind_meta.is_prop`.
    let runtime_is_prop = oracle
        .is_prop_type(whnf_struct_ty)
        .map_err(|e| ProjError::OracleError(e.to_string()))?;
    let is_prop_struct = runtime_is_prop || ind_meta.is_prop;

    // 5. Instantiate constructor telescope with `inst_levels` and `param_args`, then walk `0..=field_idx`.
    let mut cur = oracle
        .instantiate_ctor_fields(ctor.ty, &ind_meta.level_params, inst_levels, &param_args)
        .map_err(|e| ProjError::OracleError(e.to_string()))?;

    let mut dependent_prior_fields = Vec::new();
    for i in 0..field_idx {
        cur = strip_mdata(arena, oracle.whnf(cur))
            .map_err(|e| ProjError::OracleError(e.to_string()))?;
        let Some(node) = arena.expr_hot.get(cur.0 as usize) else {
            return Err(ProjError::OracleError("ctor field telescope out of bounds".into()));
        };
        if node.tag != ExprTag::ForallE {
            return Err(ProjError::CtorTelescopeTooShort {
                ind: struct_name,
                ctor: ctor.name,
                required: field_idx + 1,
            });
        }
        let dom = ExprId(node.a);
        let body = ExprId(node.b);

        if has_loose_bvar(arena, body, 0) {
            if is_prop_struct {
                let dom_is_prop = oracle
                    .is_prop_type(dom)
                    .map_err(|e| ProjError::OracleError(e.to_string()))?;
                if !dom_is_prop {
                    return Err(ProjError::PropProjDependsOnNonPropField {
                        ind: struct_name,
                        target_field: field_idx,
                        dep_field: i,
                    });
                }
            }
            dependent_prior_fields.push(i);
            cur = oracle
                .subst_bvar0_with_proj(body, struct_name, i, struct_expr)
                .map_err(|e| ProjError::OracleError(e.to_string()))?;
        } else {
            cur = oracle
                .lower_bvar0(body)
                .map_err(|e| ProjError::OracleError(e.to_string()))?;
        }
    }

    // Target field `field_idx`.
    cur = strip_mdata(arena, oracle.whnf(cur))
        .map_err(|e| ProjError::OracleError(e.to_string()))?;
    let Some(node) = arena.expr_hot.get(cur.0 as usize) else {
        return Err(ProjError::OracleError("target field out of bounds".into()));
    };
    if node.tag != ExprTag::ForallE {
        return Err(ProjError::CtorTelescopeTooShort {
            ind: struct_name,
            ctor: ctor.name,
            required: field_idx + 1,
        });
    }
    let target_dom = ExprId(node.a);
    if is_prop_struct {
        let target_is_prop = oracle
            .is_prop_type(target_dom)
            .map_err(|e| ProjError::OracleError(e.to_string()))?;
        if !target_is_prop {
            return Err(ProjError::PropProjNonPropField {
                ind: struct_name,
                field_idx,
            });
        }
    }

    Ok(ProjSafetyCheck {
        struct_name,
        ctor_name: ctor.name,
        field_idx,
        is_prop_struct,
        field_type: target_dom,
        dependent_prior_fields,
    })
}

// ============================================================================
// Unit Tests (Directly Mirroring Real `/root/fast-lean-kernel-assets/bad/` & `good/` Cases)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{BinderInfo, ColdBinder, ExprHot, NameNode, RecursorRule};

    struct ArenaBuilder {
        arena: GlobalArena,
    }

    impl ArenaBuilder {
        fn new() -> Self {
            Self { arena: GlobalArena::new() }
        }

        fn name(&mut self, path: &[&str]) -> NameId {
            let mut cur = NameId::ANONYMOUS;
            for &seg in path {
                let id = NameId(self.arena.names.len() as u32);
                self.arena.names.push(NameNode::Str {
                    parent: cur,
                    s: seg.into(),
                });
                cur = id;
            }
            cur
        }

        fn succ(&mut self, l: LevelId) -> LevelId {
            let id = LevelId(self.arena.levels.len() as u32);
            self.arena.levels.push(LevelNode::Succ(l));
            id
        }

        fn max(&mut self, a: LevelId, b: LevelId) -> LevelId {
            let id = LevelId(self.arena.levels.len() as u32);
            self.arena.levels.push(LevelNode::Max(a, b));
            id
        }

        fn imax(&mut self, a: LevelId, b: LevelId) -> LevelId {
            let id = LevelId(self.arena.levels.len() as u32);
            self.arena.levels.push(LevelNode::IMax(a, b));
            id
        }

        fn lparam(&mut self, n: NameId) -> LevelId {
            let id = LevelId(self.arena.levels.len() as u32);
            self.arena.levels.push(LevelNode::Param(n));
            id
        }

        fn push_expr(&mut self, tag: ExprTag, a: u32, b: u32, c: u32) -> ExprId {
            let id = ExprId(self.arena.expr_hot.len() as u32);
            self.arena.expr_hot.push(ExprHot {
                tag,
                flags: 0,
                loose_bvar_range: 0,
                a,
                b,
                c,
            });
            id
        }

        fn bvar(&mut self, idx: u32) -> ExprId {
            self.push_expr(ExprTag::BVar, idx, 0, 0)
        }

        fn sort(&mut self, l: LevelId) -> ExprId {
            self.push_expr(ExprTag::Sort, l.0, 0, 0)
        }

        fn cnst(&mut self, n: NameId, ls: &[LevelId]) -> ExprId {
            let start = self.arena.cold_levels.len() as u32;
            self.arena.cold_levels.extend_from_slice(ls);
            self.push_expr(ExprTag::Const, n.0, start, ls.len() as u32)
        }

        fn app(&mut self, f: ExprId, a: ExprId) -> ExprId {
            self.push_expr(ExprTag::App, f.0, a.0, 0)
        }

        fn forall(&mut self, dom: ExprId, body: ExprId) -> ExprId {
            let cidx = self.arena.cold_binders.len() as u32;
            self.arena.cold_binders.push(ColdBinder {
                name: NameId::ANONYMOUS,
                info: BinderInfo::Default,
            });
            self.push_expr(ExprTag::ForallE, dom.0, body.0, cidx)
        }

        fn lam(&mut self, dom: ExprId, body: ExprId) -> ExprId {
            let cidx = self.arena.cold_binders.len() as u32;
            self.arena.cold_binders.push(ColdBinder {
                name: NameId::ANONYMOUS,
                info: BinderInfo::Default,
            });
            self.push_expr(ExprTag::Lam, dom.0, body.0, cidx)
        }

        fn mdata(&mut self, inner: ExprId) -> ExprId {
            self.push_expr(ExprTag::MData, inner.0, 0, 0)
        }
    }

    // ------------------------------------------------------------------------
    // 1. Level Predicates (`level_is_zero`, `level_is_not_zero`)
    // ------------------------------------------------------------------------

    #[test]
    fn level_zero_and_not_zero_semantics() {
        let mut ab = ArenaBuilder::new();
        let l0 = LevelId::ZERO;
        let l1 = ab.succ(l0);
        let u = ab.name(&["u"]);
        let lu = ab.lparam(u);
        let imax_1_0 = ab.imax(l1, l0); // `proj-of-imax-prop`: Sort(imax 1 0) == Prop!
        let imax_1_u = ab.imax(l1, lu);
        let imax_u_1 = ab.imax(lu, l1);
        let max_u_1 = ab.max(lu, l1);
        let max_0_u = ab.max(l0, lu);

        assert!(level_is_zero(&ab.arena, l0));
        assert!(level_is_zero(&ab.arena, imax_1_0));
        assert!(!level_is_zero(&ab.arena, l1));
        assert!(!level_is_zero(&ab.arena, lu));
        assert!(!level_is_zero(&ab.arena, imax_1_u));

        assert!(!level_is_not_zero(&ab.arena, l0));
        assert!(!level_is_not_zero(&ab.arena, imax_1_0));
        assert!(!level_is_not_zero(&ab.arena, lu)); // CRITICAL for `large-elim-param`!
        assert!(!level_is_not_zero(&ab.arena, imax_1_u));
        assert!(!level_is_not_zero(&ab.arena, max_0_u));
        assert!(level_is_not_zero(&ab.arena, l1));
        assert!(level_is_not_zero(&ab.arena, imax_u_1));
        assert!(level_is_not_zero(&ab.arena, max_u_1));
    }

    // ------------------------------------------------------------------------
    // 2. `all` Forgery & Splitting (`inductive-forged-all`, `inductive-split-all`)
    // ------------------------------------------------------------------------

    #[test]
    fn reject_inductive_forged_all_and_split_all() {
        let mut ab = ArenaBuilder::new();
        let false_n = ab.name(&["False"]);
        let fake_n = ab.name(&["Fake"]);
        let fake_mk = ab.name(&["Fake", "mk"]);
        let a_n = ab.name(&["A"]);
        let b_n = ab.name(&["B"]);
        let sort0 = ab.sort(LevelId::ZERO);
        let l1 = ab.succ(LevelId::ZERO);
        let sort1 = ab.sort(l1);
        let false_c = ab.cnst(false_n, &[]);

        // Case 1: `bad/bugs/inductive-forged-all.ndjson`
        // Fake claims `all = [False, Fake]` when block only declares `[Fake]`.
        let forged_ind = InductiveInfo {
            name: fake_n,
            level_params: Box::new([]),
            ty: sort0,
            num_params: 0,
            num_indices: 0,
            all: Box::new([false_n, fake_n]),
            ctors: Box::new([fake_mk]),
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        };
        let forged_ctor = ConstructorInfo {
            name: fake_mk,
            level_params: Box::new([]),
            ty: false_c,
            indep_ind: fake_n,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        };
        let block = InductiveBlockRef {
            types: &[forged_ind],
            ctors: &[forged_ctor],
            recs: &[],
        };
        let err = validate_inductive_block_structure(&ab.arena, &block, |n| n == false_n)
            .expect_err("forged `all` must be rejected");
        assert!(matches!(err, PositivityError::ForgedOrMismatchedAll { .. }));

        // Case 2: `bad/bugs/inductive-split-all.ndjson`
        // Mutual block `[A, B]` lies `A.all = [A]`, `B.all = [B]`.
        let ind_a = InductiveInfo {
            name: a_n,
            level_params: Box::new([]),
            ty: sort1,
            num_params: 0,
            num_indices: 0,
            all: Box::new([a_n]),
            ctors: Box::new([]),
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        };
        let ind_b = InductiveInfo {
            name: b_n,
            level_params: Box::new([]),
            ty: sort1,
            num_params: 0,
            num_indices: 0,
            all: Box::new([b_n]),
            ctors: Box::new([]),
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        };
        let split_block = InductiveBlockRef {
            types: &[ind_a, ind_b],
            ctors: &[],
            recs: &[],
        };
        let err = validate_inductive_block_structure(&ab.arena, &split_block, |_| false)
            .expect_err("split `all` in mutual block must be rejected");
        assert!(matches!(err, PositivityError::ForgedOrMismatchedAll { .. }));
    }

    #[test]
    fn reject_undeclared_universe_and_dup_level_param() {
        let mut ab = ArenaBuilder::new();
        let u_ind = ab.name(&["U"]);
        let u_lp = ab.name(&["u"]);
        let lu = ab.lparam(u_lp);
        let sort_u = ab.sort(lu);

        // `bad/other/inductive-undeclared-universe.ndjson`: `U.[] : Sort(u)`
        let bad_u = InductiveInfo {
            name: u_ind,
            level_params: Box::new([]),
            ty: sort_u,
            num_params: 0,
            num_indices: 0,
            all: Box::new([u_ind]),
            ctors: Box::new([]),
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        };
        let err = validate_inductive_block_structure(
            &ab.arena,
            &InductiveBlockRef { types: &[bad_u], ctors: &[], recs: &[] },
            |_| false,
        )
        .expect_err("undeclared universe param must be rejected");
        assert!(matches!(err, PositivityError::UndeclaredLevelParam { param, .. } if param == u_lp));

        // `bad/tutorial/048_inductLevelParam.ndjson`: `levelParams = [u, u]`
        let dup_lp = InductiveInfo {
            name: u_ind,
            level_params: Box::new([u_lp, u_lp]),
            ty: sort_u,
            num_params: 0,
            num_indices: 0,
            all: Box::new([u_ind]),
            ctors: Box::new([]),
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        };
        let err = validate_inductive_block_structure(
            &ab.arena,
            &InductiveBlockRef { types: &[dup_lp], ctors: &[], recs: &[] },
            |_| false,
        )
        .expect_err("duplicate level param must be rejected");
        assert!(matches!(err, PositivityError::DuplicateLevelParam { param, .. } if param == u_lp));
    }

    // ------------------------------------------------------------------------
    // 3. Strict Positivity (`054`, `056`, `057`, `117`, `118`, `ctor-num-fields`, nested)
    // ------------------------------------------------------------------------

    #[test]
    fn positivity_rejects_negative_and_reducible_negative_and_index_occ() {
        let mut ab = ArenaBuilder::new();
        let bad_n = ab.name(&["Bad"]);
        let bad_mk = ab.name(&["Bad", "mk"]);
        let const_type_n = ab.name(&["constType"]);
        let a_type_n = ab.name(&["aType"]);
        let nat_n = ab.name(&["Nat"]);

        let bad_c = ab.cnst(bad_n, &[]);
        let nat_c = ab.cnst(nat_n, &[]);
        let a_type_c = ab.cnst(a_type_n, &[]);
        let const_type_c = ab.cnst(const_type_n, &[]);

        let mut num_idx = FxHashMap::default();
        num_idx.insert(bad_n, 0);
        let ctx = InductiveCheckCtx {
            all_inds: &[bad_n],
            num_indices_by_ind: &num_idx,
            level_params: &[],
            num_params: 0,
            is_unsafe: false,
        };
        let mut oracle = SyntacticOracle::default();

        // Case 1 (`bad/tutorial/054_indNeg.ndjson`): `(Bad -> Bad) -> Bad`
        let neg_field = ab.forall(bad_c, bad_c);
        let err = check_arg_positivity(&ab.arena, &mut oracle, neg_field, &ctx, bad_mk, 0)
            .expect_err("Bad -> Bad must fail strict positivity");
        assert!(matches!(err, PositivityError::NegativeOccurrence { .. }));

        // Case 2 (`bad/tutorial/057_indNegReducible.ndjson`):
        // `(constType aType Bad -> Bad) -> Bad` MUST fail even if constType reduces to aType,
        // because Pi domains are checked syntactically WITHOUT whnf!
        let ct_a = ab.app(const_type_c, a_type_c);
        let ct_app = ab.app(ct_a, bad_c);
        let red_neg_field = ab.forall(ct_app, bad_c);
        let err = check_arg_positivity(&ab.arena, &mut oracle, red_neg_field, &ctx, bad_mk, 0)
            .expect_err("reducible negative occurrence in Pi domain must fail");
        assert!(matches!(err, PositivityError::NegativeOccurrence { .. }));

        // Case 3 (`bad/tutorial/117_reflOccLeft.ndjson`): `(Nat -> Bad -> Nat)`
        let inner_bad = ab.forall(bad_c, nat_c);
        let refl_left = ab.forall(nat_c, inner_bad);
        let err = check_arg_positivity(&ab.arena, &mut oracle, refl_left, &ctx, bad_mk, 0)
            .expect_err("Nat -> Bad -> Nat must fail");
        assert!(matches!(err, PositivityError::NegativeOccurrence { .. }));

        // Case 4 (Valid reflexive `good/tutorial/121_rTreeRec.ndjson`): `(Nat -> Bad)`
        let valid_refl = ab.forall(nat_c, bad_c);
        let out = check_arg_positivity(&ab.arena, &mut oracle, valid_refl, &ctx, bad_mk, 0)
            .expect("Nat -> Bad is strictly positive and reflexive");
        assert_eq!(
            out,
            PositivityOutcome::Recursive {
                target: bad_n,
                reflexive: true,
            }
        );

        // Case 5 (`bad/tutorial/118_reflOccInIndex.ndjson`): `∀ (x : Nat), IdxBad (IdxBad x)`
        let idx_bad_n = ab.name(&["IdxBad"]);
        let idx_bad_c = ab.cnst(idx_bad_n, &[]);
        let b0 = ab.bvar(0);
        let inner_idx = ab.app(idx_bad_c, b0);
        let outer_idx = ab.app(idx_bad_c, inner_idx);
        let field_idx_occ = ab.forall(nat_c, outer_idx);
        let mut num_idx2 = FxHashMap::default();
        num_idx2.insert(idx_bad_n, 1);
        let ctx2 = InductiveCheckCtx {
            all_inds: &[idx_bad_n],
            num_indices_by_ind: &num_idx2,
            level_params: &[],
            num_params: 0,
            is_unsafe: false,
        };
        let err = check_arg_positivity(&ab.arena, &mut oracle, field_idx_occ, &ctx2, bad_mk, 0)
            .expect_err("inductive occurrence in index argument must fail");
        assert!(matches!(err, PositivityError::InductiveInIndex { .. }));
    }

    #[test]
    fn positivity_nested_valid_and_negative_and_local_dep() {
        let mut ab = ArenaBuilder::new();
        let tree_n = ab.name(&["Tree"]);
        let tree_mk = ab.name(&["Tree", "node"]);
        let list_n = ab.name(&["List"]);
        let neg_box_n = ab.name(&["NegBox"]);
        let nat_n = ab.name(&["Nat"]);
        let u_n = ab.name(&["u"]);
        let l0 = LevelId::ZERO;

        let tree_c = ab.cnst(tree_n, &[]);
        let list_c = ab.cnst(list_n, &[l0]);
        let neg_box_c = ab.cnst(neg_box_n, &[]);
        let nat_c = ab.cnst(nat_n, &[]);
        let b0 = ab.bvar(0);

        let mut oracle = SyntacticOracle::default();
        oracle.externals.insert(
            list_n,
            ExternalInductiveView {
                name: list_n,
                level_params: Box::new([u_n]),
                num_params: 1,
                num_indices: 0,
                is_unsafe: false,
                positive_params: Some(Box::new([true])),
            },
        );
        oracle.externals.insert(
            neg_box_n,
            ExternalInductiveView {
                name: neg_box_n,
                level_params: Box::new([]),
                num_params: 1,
                num_indices: 0,
                is_unsafe: false,
                positive_params: Some(Box::new([false])),
            },
        );

        let mut num_idx = FxHashMap::default();
        num_idx.insert(tree_n, 0);
        let ctx = InductiveCheckCtx {
            all_inds: &[tree_n],
            num_indices_by_ind: &num_idx,
            level_params: &[],
            num_params: 0,
            is_unsafe: false,
        };

        // Valid nested: `List.{0} Tree`
        let list_tree = ab.app(list_c, tree_c);
        let out = check_arg_positivity(&ab.arena, &mut oracle, list_tree, &ctx, tree_mk, 0)
            .expect("List Tree must be accepted");
        assert!(matches!(
            out,
            PositivityOutcome::NestedRecursive { outer_ind, reflexive: false, .. } if outer_ind == list_n
        ));

        // Invalid nested: `NegBox Tree` (external inductive uses param negatively!)
        let neg_tree = ab.app(neg_box_c, tree_c);
        let err = check_arg_positivity(&ab.arena, &mut oracle, neg_tree, &ctx, tree_mk, 0)
            .expect_err("NegBox Tree must be rejected");
        assert!(matches!(err, PositivityError::NestedInductiveInvalid { .. }));

        // Invalid nested: parameter of external inductive depends on local binder `∀ (n : Nat), List (f n)`
        let vec_n = ab.name(&["Vec2"]);
        let vec_c = ab.cnst(vec_n, &[]);
        oracle.externals.insert(
            vec_n,
            ExternalInductiveView {
                name: vec_n,
                level_params: Box::new([]),
                num_params: 2,
                num_indices: 0,
                is_unsafe: false,
                positive_params: Some(Box::new([true, true])),
            },
        );
        // `∀ (n : Nat), Vec2 Tree #0` — param #1 is `#0` (the local `n` binder, NOT outer param!)
        let vec_tree = ab.app(vec_c, tree_c);
        let vec_local = ab.app(vec_tree, b0);
        let pi_vec = ab.forall(nat_c, vec_local);
        let err = check_arg_positivity(&ab.arena, &mut oracle, pi_vec, &ctx, tree_mk, 0)
            .expect_err("nested param depending on local ∀ binder must be rejected");
        assert!(matches!(err, PositivityError::NestedParamDependsOnLocal { param_pos: 1, .. }));
    }

    #[test]
    fn ctor_field_count_lie_and_bare_index_detection() {
        let mut ab = ArenaBuilder::new();
        let s_n = ab.name(&["S"]);
        let s_mk = ab.name(&["S", "mk"]);
        let bool_n = ab.name(&["Bool"]);
        let s_c = ab.cnst(s_n, &[]);
        let bool_c = ab.cnst(bool_n, &[]);
        let s_mk_ty = ab.forall(bool_c, s_c);

        let mut num_idx = FxHashMap::default();
        num_idx.insert(s_n, 0);
        let ctx = InductiveCheckCtx {
            all_inds: &[s_n],
            num_indices_by_ind: &num_idx,
            level_params: &[],
            num_params: 0,
            is_unsafe: false,
        };
        let mut oracle = SyntacticOracle::default();

        // `bad/bugs/ctor-num-fields.ndjson`: 1 field `(f : Bool)`, lies `num_fields = 0`!
        let lying_ctor = ConstructorInfo {
            name: s_mk,
            level_params: Box::new([]),
            ty: s_mk_ty,
            indep_ind: s_n,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        };
        let err = check_ctor_positivity(&ab.arena, &mut oracle, &lying_ctor, &ctx)
            .expect_err("lying ctor.num_fields must be rejected");
        assert_eq!(
            err,
            PositivityError::CtorFieldCountMismatch {
                ctor: s_mk,
                expected: 1,
                actual: 0,
            }
        );

        // `good/tutorial/076_sortElimPropRec.ndjson` vs `077_sortElimProp2Rec.ndjson`!
        let sep_n = ab.name(&["SortElimProp"]);
        let sep_mk = ab.name(&["SortElimProp", "mk"]);
        let id_n = ab.name(&["id"]);
        let sep_c = ab.cnst(sep_n, &[]);
        let id_c = ab.cnst(id_n, &[]);
        let b0 = ab.bvar(0);
        let b1 = ab.bvar(1);
        let b2 = ab.bvar(2);

        // 076: `∀ (b : Bool) (b1 : Bool) (b2 : Bool), SortElimProp #2 #0 #1`
        let s_b2 = ab.app(sep_c, b2);
        let s_b2_b0 = ab.app(s_b2, b0);
        let ret_076 = ab.app(s_b2_b0, b1);
        let t_076_2 = ab.forall(bool_c, ret_076);
        let t_076_1 = ab.forall(bool_c, t_076_2);
        let ty_076 = ab.forall(bool_c, t_076_1);
        let ctor_076 = ConstructorInfo {
            name: sep_mk,
            level_params: Box::new([]),
            ty: ty_076,
            indep_ind: sep_n,
            cidx: 0,
            num_params: 1,
            num_fields: 2,
            is_unsafe: false,
        };
        let mut idx_map = FxHashMap::default();
        idx_map.insert(sep_n, 2);
        let sep_ctx = InductiveCheckCtx {
            all_inds: &[sep_n],
            num_indices_by_ind: &idx_map,
            level_params: &[],
            num_params: 1,
            is_unsafe: false,
        };
        let an_076 = check_ctor_positivity(&ab.arena, &mut oracle, &ctor_076, &sep_ctx)
            .expect("076 must pass");
        assert!(an_076.fields[0].appears_directly_as_index);
        assert!(an_076.fields[1].appears_directly_as_index);
        let elim_076 = [CtorElimSummary {
            fields: an_076
                .fields
                .iter()
                .map(|f| FieldElimInfo {
                    is_prop: false,
                    appears_directly_as_index: f.appears_directly_as_index,
                })
                .collect(),
        }];
        assert!(can_elim_to_type(&ab.arena, LevelId::ZERO, 1, 0, &elim_076));

        // 077: `∀ (b : Bool) (b1 : Bool) (b2 : Bool), SortElimProp #2 #0 (id Bool #1)`
        let id_bool = ab.app(id_c, bool_c);
        let wrapped_b1 = ab.app(id_bool, b1);
        let s77_b2 = ab.app(sep_c, b2);
        let s77_b2_b0 = ab.app(s77_b2, b0);
        let ret_077 = ab.app(s77_b2_b0, wrapped_b1);
        let t_077_2 = ab.forall(bool_c, ret_077);
        let t_077_1 = ab.forall(bool_c, t_077_2);
        let ty_077 = ab.forall(bool_c, t_077_1);
        let ctor_077 = ConstructorInfo { ty: ty_077, ..ctor_076 };
        let an_077 = check_ctor_positivity(&ab.arena, &mut oracle, &ctor_077, &sep_ctx)
            .expect("077 must pass positivity");
        assert!(!an_077.fields[0].appears_directly_as_index);
        assert!(an_077.fields[1].appears_directly_as_index);
        let elim_077 = [CtorElimSummary {
            fields: an_077
                .fields
                .iter()
                .map(|f| FieldElimInfo {
                    is_prop: false,
                    appears_directly_as_index: f.appears_directly_as_index,
                })
                .collect(),
        }];
        assert!(!can_elim_to_type(&ab.arena, LevelId::ZERO, 1, 0, &elim_077));
    }

    // ------------------------------------------------------------------------
    // 4. Large Elimination & `is_k` (`large-elim-param`, `large-elim-prop-bool`, `rec-k-lie`)
    // ------------------------------------------------------------------------

    #[test]
    fn large_elim_and_is_k_exact_matrix() {
        let mut ab = ArenaBuilder::new();
        let l0 = LevelId::ZERO;
        let l1 = ab.succ(l0);
        let u = ab.name(&["u"]);
        let lu = ab.lparam(u);

        let empty_ctor = CtorElimSummary { fields: Box::new([]) };
        let prop_field_ctor = CtorElimSummary {
            fields: Box::new([FieldElimInfo { is_prop: true, appears_directly_as_index: false }]),
        };
        let data_field_ctor = CtorElimSummary {
            fields: Box::new([FieldElimInfo { is_prop: false, appears_directly_as_index: false }]),
        };

        // `False : Prop` (0 ctors): large-elim = true, is_k = false
        assert!(can_elim_to_type(&ab.arena, l0, 1, 0, &[]));
        assert!(!compute_is_k(&ab.arena, l0, 1, 0, &[]));

        // `True / Eq : Prop` (1 ctor, 0 fields): large-elim = true, is_k = true
        assert!(can_elim_to_type(&ab.arena, l0, 1, 0, &[empty_ctor.clone()]));
        assert!(compute_is_k(&ab.arena, l0, 1, 0, &[0]));

        // `PUnit.{u} : Sort u` (1 ctor, 0 fields): large-elim = true, is_k = FALSE!
        assert!(can_elim_to_type(&ab.arena, lu, 1, 0, &[empty_ctor.clone()]));
        assert!(!compute_is_k(&ab.arena, lu, 1, 0, &[0]));

        // `And / Acc : Prop` (1 ctor, Prop fields, >0 fields): large-elim = true, is_k = false
        assert!(can_elim_to_type(&ab.arena, l0, 1, 0, &[prop_field_ctor]));
        assert!(!compute_is_k(&ab.arena, l0, 1, 0, &[2]));

        // `Exists : Prop` (1 ctor with Type field not in index): large-elim = false, is_k = false
        assert!(!can_elim_to_type(&ab.arena, l0, 1, 0, &[data_field_ctor]));
        assert!(!compute_is_k(&ab.arena, l0, 1, 0, &[1]));

        // `bad/bugs/large-elim-prop-bool.ndjson`: `NewBool : Prop` (2 ctors) => large-elim = FALSE!
        assert!(!can_elim_to_type(&ab.arena, l0, 1, 0, &[empty_ctor.clone(), empty_ctor.clone()]));

        // `bad/bugs/large-elim-param.ndjson`: `MyBool.{u} : Sort u` (2 ctors) => large-elim = FALSE!
        assert!(!can_elim_to_type(&ab.arena, lu, 1, 0, &[empty_ctor.clone(), empty_ctor.clone()]));

        // `Bool : Sort 1` (2 ctors) => large-elim = true, is_k = false (`rec-k-lie`!)
        assert!(can_elim_to_type(&ab.arena, l1, 1, 0, &[empty_ctor.clone(), empty_ctor]));
        assert!(!compute_is_k(&ab.arena, l1, 1, 0, &[0, 0]));
    }

    // ------------------------------------------------------------------------
    // 5. `.proj` Safety Guard (`087`–`094`, `proj-non-structure`, `proj-of-*-prop`, `nested`)
    // ------------------------------------------------------------------------

    struct MockProjOracle {
        prop_types: FxHashSet<ExprId>,
        whnf_map: FxHashMap<ExprId, ExprId>,
        inst_fields: ExprId,
        /// Maps `(body, field_idx)` -> next telescope expression (simulating `subst` / `lower`).
        step_map: FxHashMap<(ExprId, u32), ExprId>,
    }

    impl ProjOracle for MockProjOracle {
        fn whnf(&mut self, expr: ExprId) -> ExprId {
            self.whnf_map.get(&expr).copied().unwrap_or(expr)
        }

        fn is_prop_type(&mut self, ty: ExprId) -> Result<bool, KernelError> {
            let w = self.whnf(ty);
            Ok(self.prop_types.contains(&w))
        }

        fn instantiate_ctor_fields(
            &mut self,
            _ctor_ty: ExprId,
            _level_params: &[NameId],
            _inst_levels: &[LevelId],
            _param_args: &[ExprId],
        ) -> Result<ExprId, KernelError> {
            Ok(self.inst_fields)
        }

        fn subst_bvar0_with_proj(
            &mut self,
            body: ExprId,
            _struct_name: NameId,
            field_idx: u32,
            _struct_expr: ExprId,
        ) -> Result<ExprId, KernelError> {
            Ok(self.step_map.get(&(body, field_idx)).copied().unwrap_or(body))
        }

        fn lower_bvar0(&mut self, body: ExprId) -> Result<ExprId, KernelError> {
            Ok(body)
        }
    }

    #[test]
    fn proj_safety_matches_089_to_094_prop_structure_exact_rules() {
        // Exact mirror of `PropStructure` in `good/089`, `bad/090`, `good/091`, `bad/092`, `bad/093`, `bad/094`:
        // field 0: aProof : PropTy
        // field 1: someData : DataTy         (NOT depended on by later fields!)
        // field 2: aSecondProof : PropTy
        // field 3: someMoreData : DataTy     (DEPENDED ON by field 4 via `#0`!)
        // field 4: aProofAboutData : Eq #0 #0 (PropTy, depends on field 3!)
        // field 5: aFinalProof : PropTy
        let mut ab = ArenaBuilder::new();
        let ps_n = ab.name(&["PropStructure"]);
        let ps_mk = ab.name(&["PropStructure", "mk"]);
        let punit_prop_n = ab.name(&["PUnitProp"]);
        let punit_data_n = ab.name(&["PUnitData"]);
        let eq_n = ab.name(&["Eq"]);
        let x_n = ab.name(&["x"]);
        let prop_ty = ab.cnst(punit_prop_n, &[]);
        let data_ty = ab.cnst(punit_data_n, &[]);
        let eq_c = ab.cnst(eq_n, &[]);
        let ps_c = ab.cnst(ps_n, &[]);
        let b0 = ab.bvar(0);
        let eq_0 = ab.app(eq_c, b0);
        let eq_0_0 = ab.app(eq_0, b0); // depends on bvar 0 (field 3)!
        let x_expr = ab.cnst(x_n, &[]);

        // Build telescope from field 5 backwards:
        let f5 = ab.forall(prop_ty, ps_c);
        let f4 = ab.forall(eq_0_0, f5);
        let f3 = ab.forall(data_ty, f4);
        let f2 = ab.forall(prop_ty, f3);
        let f1 = ab.forall(data_ty, f2);
        let f0 = ab.forall(prop_ty, f1);

        let ind_meta = InductiveMetadata {
            name: ps_n,
            level_params: Box::new([]),
            all: Box::new([ps_n]),
            ctors: Box::new([ps_mk]),
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            result_level: LevelId::ZERO,
            is_rec: false,
            is_reflexive: false,
            is_prop: true,
            can_elim_to_type: false,
            is_k: false,
            is_unsafe: false,
            structure_eta: StructureEtaInfo {
                eligible: false,
                ctor_name: Some(ps_mk),
                num_params: 0,
                num_fields: 6,
                is_unit_like: false,
            },
        };
        let ctor = ConstructorInfo {
            name: ps_mk,
            level_params: Box::new([]),
            ty: f0,
            indep_ind: ps_n,
            cidx: 0,
            num_params: 0,
            num_fields: 6,
            is_unsafe: false,
        };

        let mut prop_types = FxHashSet::default();
        prop_types.insert(ps_c);
        prop_types.insert(prop_ty);
        prop_types.insert(eq_0_0);

        let mk_oracle = || MockProjOracle {
            prop_types: prop_types.clone(),
            whnf_map: FxHashMap::default(),
            inst_fields: f0,
            step_map: FxHashMap::default(),
        };

        // 089_projProp1 (field 0: Prop) => OK!
        let r0 = validate_proj_safety(&ab.arena, &mut mk_oracle(), ps_n, 0, x_expr, ps_c, &ind_meta, &ctor)
            .expect("089_projProp1 (field 0) must be accepted");
        assert_eq!(r0.field_type, prop_ty);

        // 090_projProp2 (field 1: Data) => REJECT (PropProjNonPropField)!
        let e1 = validate_proj_safety(&ab.arena, &mut mk_oracle(), ps_n, 1, x_expr, ps_c, &ind_meta, &ctor)
            .expect_err("090_projProp2 (field 1) must be rejected");
        assert_eq!(e1, ProjError::PropProjNonPropField { ind: ps_n, field_idx: 1 });

        // 091_projProp3 (field 2: Prop, skipping independent non-Prop field 1!) => OK!
        let r2 = validate_proj_safety(&ab.arena, &mut mk_oracle(), ps_n, 2, x_expr, ps_c, &ind_meta, &ctor)
            .expect("091_projProp3 (field 2) must be accepted");
        assert_eq!(r2.field_type, prop_ty);

        // 092_projProp4 (field 3: Data) => REJECT!
        let e3 = validate_proj_safety(&ab.arena, &mut mk_oracle(), ps_n, 3, x_expr, ps_c, &ind_meta, &ctor)
            .expect_err("092_projProp4 (field 3) must be rejected");
        assert_eq!(e3, ProjError::PropProjNonPropField { ind: ps_n, field_idx: 3 });

        // 093_projProp5 (field 4: Prop, depends on non-Prop field 3) => REJECT!
        let e4 = validate_proj_safety(&ab.arena, &mut mk_oracle(), ps_n, 4, x_expr, ps_c, &ind_meta, &ctor)
            .expect_err("093_projProp5 (field 4) must be rejected");
        assert_eq!(
            e4,
            ProjError::PropProjDependsOnNonPropField {
                ind: ps_n,
                target_field: 4,
                dep_field: 3,
            }
        );

        // 094_projProp6 (field 5: Prop, does NOT directly use field 3, but field 3 IS used in f4!) => REJECT!
        let e5 = validate_proj_safety(&ab.arena, &mut mk_oracle(), ps_n, 5, x_expr, ps_c, &ind_meta, &ctor)
            .expect_err("094_projProp6 (field 5) must be rejected");
        assert_eq!(
            e5,
            ProjError::PropProjDependsOnNonPropField {
                ind: ps_n,
                target_field: 5,
                dep_field: 3,
            }
        );

        // 087_projOutOfRange (field 6) => REJECT!
        let e6 = validate_proj_safety(&ab.arena, &mut mk_oracle(), ps_n, 6, x_expr, ps_c, &ind_meta, &ctor)
            .expect_err("out-of-range field must be rejected");
        assert_eq!(e6, ProjError::FieldOutOfRange { ind: ps_n, field_idx: 6, num_fields: 6 });
    }

    #[test]
    fn proj_safety_blocks_non_structure_and_nested_and_runtime_subst_prop() {
        let mut ab = ArenaBuilder::new();
        let e_n = ab.name(&["E"]);
        let e_mk = ab.name(&["E", "mk"]);
        let bool_n = ab.name(&["Bool"]);
        let x_n = ab.name(&["x"]);
        let bool_ty = ab.cnst(bool_n, &[]);
        let e_c = ab.cnst(e_n, &[]);
        let ctor_ty = ab.forall(bool_ty, e_c);
        let x_expr = ab.cnst(x_n, &[]);
        let ctor = ConstructorInfo {
            name: e_mk,
            level_params: Box::new([]),
            ty: ctor_ty,
            indep_ind: e_n,
            cidx: 0,
            num_params: 0,
            num_fields: 1,
            is_unsafe: false,
        };

        // Case 1: Recursive/nested inductive (`nested-unused-param`: `E` has `is_rec=true, num_nested=1`)
        let nested_meta = InductiveMetadata {
            name: e_n,
            level_params: Box::new([]),
            all: Box::new([e_n]),
            ctors: Box::new([e_mk]),
            num_params: 0,
            num_indices: 0,
            num_nested: 1,
            result_level: ab.succ(LevelId::ZERO),
            is_rec: true,
            is_reflexive: false,
            is_prop: false,
            can_elim_to_type: true,
            is_k: false,
            is_unsafe: false,
            structure_eta: StructureEtaInfo {
                eligible: false,
                ctor_name: Some(e_mk),
                num_params: 0,
                num_fields: 1,
                is_unit_like: false,
            },
        };
        let mut oracle = MockProjOracle {
            prop_types: FxHashSet::default(),
            whnf_map: FxHashMap::default(),
            inst_fields: ctor_ty,
            step_map: FxHashMap::default(),
        };
        let err = validate_proj_safety(&ab.arena, &mut oracle, e_n, 0, x_expr, e_c, &nested_meta, &ctor)
            .expect_err("proj on recursive/nested inductive must be rejected");
        assert!(matches!(err, ProjError::NotStructureRecursiveOrNested { .. }));

        // Case 2: Runtime-Prop instantiation (e.g. `Owner.{u} : Sort u` instantiated at `u = 0` or `PR14806Subst.Owner witness`)
        // Even if `ind_meta.is_prop == false` (polymorphic `Sort u`), `oracle.is_prop_type(whnf_struct_ty) == true` MUST block!
        let poly_meta = InductiveMetadata {
            is_rec: false,
            num_nested: 0,
            is_prop: false,
            ..nested_meta
        };
        oracle.prop_types.insert(e_c); // Instantiated `e_c` reduces via whnf to Prop!
        let err = validate_proj_safety(&ab.arena, &mut oracle, e_n, 0, x_expr, e_c, &poly_meta, &ctor)
            .expect_err("proj of non-Prop field from runtime Prop instantiation must be rejected");
        assert_eq!(err, ProjError::PropProjNonPropField { ind: e_n, field_idx: 0 });
    }

    // ------------------------------------------------------------------------
    // 6. Strict Alpha-Eq & Recursor Metadata (`rec-rule-proof-irrel`, `rec-k-lie`, `nested-rec-rule-nfields`)
    // ------------------------------------------------------------------------

    #[test]
    fn strict_alpha_eq_catches_proof_irrel_poisoning_and_ignores_mdata() {
        let mut ab = ArenaBuilder::new();
        let id_n = ab.name(&["id"]);
        let box_mk = ab.name(&["Box", "mk"]);
        let bool_true_n = ab.name(&["Bool", "true"]);
        let bool_true = ab.cnst(bool_true_n, &[]);
        let sort0 = ab.sort(LevelId::ZERO);
        let b0 = ab.bvar(0);
        let b1 = ab.bvar(1);

        // Synthesized rule RHS: `fun (motive : ...) => fun (j1 : ...) => #1`
        let exp_inner = ab.lam(sort0, b1);
        let expected_rhs = ab.lam(sort0, exp_inner);
        let m_b1 = ab.mdata(b1);
        let m_inner = ab.lam(sort0, m_b1);
        let m_wrap = ab.mdata(m_inner);
        let m_outer = ab.lam(sort0, m_wrap);
        let expected_rhs_mdata = ab.mdata(m_outer);
        assert!(expr_strict_alpha_eq(&ab.arena, expected_rhs, expected_rhs_mdata));

        // Poisoned rule RHS (`bad/bugs/rec-rule-proof-irrel.ndjson`):
        // `fun (motive : ...) => fun (j1 : ...) => id (Box.mk Bool.true)`
        let id_c = ab.cnst(id_n, &[LevelId::ZERO]);
        let box_mk_c = ab.cnst(box_mk, &[]);
        let box_true = ab.app(box_mk_c, bool_true);
        let poisoned_body = ab.app(id_c, box_true);
        let p_inner = ab.lam(sort0, poisoned_body);
        let poisoned_rhs = ab.lam(sort0, p_inner);
        assert!(!expr_strict_alpha_eq(&ab.arena, expected_rhs, poisoned_rhs));

        // Wrong de Bruijn index (`bad/bugs/nat-rec-rules.ndjson` / `unit-rec-rule.ndjson`)
        let w_inner = ab.lam(sort0, b0);
        let wrong_bvar_rhs = ab.lam(sort0, w_inner);
        assert!(!expr_strict_alpha_eq(&ab.arena, expected_rhs, wrong_bvar_rhs));
    }

    #[test]
    fn recursor_metadata_blocks_k_lie_large_elim_lie_and_nfields_lie() {
        let mut ab = ArenaBuilder::new();
        let mb_n = ab.name(&["MyBool"]);
        let mb_tt = ab.name(&["MyBool", "tt"]);
        let mb_ff = ab.name(&["MyBool", "ff"]);
        let mb_rec = ab.name(&["MyBool", "rec"]);
        let u_n = ab.name(&["u"]);
        let v_n = ab.name(&["v"]);
        let lu = ab.lparam(u_n);
        let dummy_e = ab.sort(LevelId::ZERO);

        let ind_meta = InductiveMetadata {
            name: mb_n,
            level_params: Box::new([u_n]),
            all: Box::new([mb_n]),
            ctors: Box::new([mb_tt, mb_ff]),
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            result_level: lu,
            is_rec: false,
            is_reflexive: false,
            is_prop: false,
            can_elim_to_type: false, // 2 ctors at Sort u => NO large elim!
            is_k: false,
            is_unsafe: false,
            structure_eta: StructureEtaInfo {
                eligible: false,
                ctor_name: None,
                num_params: 0,
                num_fields: 0,
                is_unit_like: false,
            },
        };

        // 1. `bad/bugs/large-elim-param.ndjson`: claims `level_params = [v, u]`!
        let bad_large_elim_rec = RecursorInfo {
            name: mb_rec,
            level_params: Box::new([v_n, u_n]),
            ty: dummy_e,
            all: Box::new([mb_n]),
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 2,
            rules: Box::new([
                RecursorRule { ctor: mb_tt, nfields: 0, rhs: dummy_e },
                RecursorRule { ctor: mb_ff, nfields: 0, rhs: dummy_e },
            ]),
            k: false,
            is_unsafe: false,
        };
        let err = validate_recursor_metadata(
            &ind_meta,
            &bad_large_elim_rec,
            mb_rec,
            true,
            0,
            1,
            2,
            &[(mb_tt, 0), (mb_ff, 0)],
        )
        .expect_err("MyBool.{u} large elim must be rejected");
        assert!(matches!(err, PositivityError::MetadataMismatch { .. }));

        // 2. `bad/bugs/rec-k-lie.ndjson`: claims `k = true`!
        let bad_k_rec = RecursorInfo {
            level_params: Box::new([u_n]),
            k: true,
            ..bad_large_elim_rec.clone()
        };
        let err = validate_recursor_metadata(
            &ind_meta,
            &bad_k_rec,
            mb_rec,
            true,
            0,
            1,
            2,
            &[(mb_tt, 0), (mb_ff, 0)],
        )
        .expect_err("rec-k-lie must be rejected");
        assert!(matches!(err, PositivityError::MetadataMismatch { field: "k", .. }));

        // 3. `bad/bugs/nested-rec-rule-nfields.ndjson`: rule lies `nfields = 1` instead of `0`!
        let bad_nf_rec = RecursorInfo {
            level_params: Box::new([u_n]),
            k: false,
            rules: Box::new([
                RecursorRule { ctor: mb_tt, nfields: 1, rhs: dummy_e },
                RecursorRule { ctor: mb_ff, nfields: 0, rhs: dummy_e },
            ]),
            ..bad_large_elim_rec
        };
        let err = validate_recursor_metadata(
            &ind_meta,
            &bad_nf_rec,
            mb_rec,
            true,
            0,
            1,
            2,
            &[(mb_tt, 0), (mb_ff, 0)],
        )
        .expect_err("wrong rule nfields must be rejected");
        assert!(matches!(err, PositivityError::RecursorRuleMismatch { .. }));
    }

    // ------------------------------------------------------------------------
    // 7. Additional Adversarial Regression Tests (`051`, `052`, `053`, `055`, `056`, `061`,
    //    `orphan-ctor`, `orphan-rec`, `138`, `139`, `proj-non-structure`, `StructureEtaInfo`)
    // ------------------------------------------------------------------------

    struct ReducingMockOracle {
        whnf_map: FxHashMap<ExprId, ExprId>,
    }

    impl InductiveOracle for ReducingMockOracle {
        fn whnf(&mut self, expr: ExprId) -> ExprId {
            self.whnf_map.get(&expr).copied().unwrap_or(expr)
        }

        fn lookup_external_inductive(&self, _name: NameId) -> Option<ExternalInductiveView> {
            None
        }
    }

    #[test]
    fn ctor_result_checks_051_052_053_055_056_and_061() {
        let mut ab = ArenaBuilder::new();
        let u1 = ab.name(&["u1"]);
        let u2 = ab.name(&["u2"]);
        let lu1 = ab.lparam(u1);
        let lu2 = ab.lparam(u2);
        let l1 = ab.succ(LevelId::ZERO);
        let l2 = ab.succ(l1);
        let sort0 = ab.sort(LevelId::ZERO);
        let b0 = ab.bvar(0);
        let b1 = ab.bvar(1);

        let ind_n = ab.name(&["MyInd"]);
        let mk_n = ab.name(&["MyInd", "mk"]);
        let id_n = ab.name(&["id"]);
        let const_ty_n = ab.name(&["constType"]);

        let mut num_idx = FxHashMap::default();
        num_idx.insert(ind_n, 0);
        let ctx = InductiveCheckCtx {
            all_inds: &[ind_n],
            num_indices_by_ind: &num_idx,
            level_params: &[u1, u2],
            num_params: 2,
            is_unsafe: false,
        };
        let mut oracle = SyntacticOracle::default();

        // 051_inductWrongCtorResParams: swapped params `MyInd.{u1, u2} #0 #1` instead of `#1 #0`
        let ind_ok_lvls = ab.cnst(ind_n, &[lu1, lu2]);
        let app_0 = ab.app(ind_ok_lvls, b0);
        let ret_051 = ab.app(app_0, b1);
        let inner_051 = ab.forall(sort0, ret_051);
        let ty_051 = ab.forall(sort0, inner_051);
        let ctor_051 = ConstructorInfo {
            name: mk_n,
            level_params: Box::new([u1, u2]),
            ty: ty_051,
            indep_ind: ind_n,
            cidx: 0,
            num_params: 2,
            num_fields: 0,
            is_unsafe: false,
        };
        let err = check_ctor_positivity(&ab.arena, &mut oracle, &ctor_051, &ctx)
            .expect_err("051 swapped param args must be rejected");
        assert_eq!(err, PositivityError::CtorResultWrongParam { ctor: mk_n, param_pos: 0 });

        // 052_inductWrongCtorResLevel: swapped universe args `MyInd.{u2, u1} #1 #0`
        let ind_swapped_lvls = ab.cnst(ind_n, &[lu2, lu1]);
        let app_1 = ab.app(ind_swapped_lvls, b1);
        let ret_052 = ab.app(app_1, b0);
        let inner_052 = ab.forall(sort0, ret_052);
        let ty_052 = ab.forall(sort0, inner_052);
        let ctor_052 = ConstructorInfo { ty: ty_052, ..ctor_051.clone() };
        let err = check_ctor_positivity(&ab.arena, &mut oracle, &ctor_052, &ctx)
            .expect_err("052 swapped level args must be rejected");
        assert_eq!(err, PositivityError::CtorResultWrongLevels { ctor: mk_n });

        // 056_reduceCtorType: constructor return is `id MyInd` (NOT syntactic `MyInd`)!
        let ind_0 = ab.cnst(ind_n, &[]);
        let id_c = ab.cnst(id_n, &[]);
        let ret_056 = ab.app(id_c, ind_0);
        let ctx_0 = InductiveCheckCtx {
            all_inds: &[ind_n],
            num_indices_by_ind: &num_idx,
            level_params: &[],
            num_params: 0,
            is_unsafe: false,
        };
        let ctor_056 = ConstructorInfo {
            name: mk_n,
            level_params: Box::new([]),
            ty: ret_056,
            indep_ind: ind_n,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        };
        // Even if oracle reduces `id MyInd` -> `MyInd`, `check_ctor_positivity` MUST NOT whnf ctor return!
        let mut red_oracle = ReducingMockOracle { whnf_map: FxHashMap::default() };
        red_oracle.whnf_map.insert(ret_056, ind_0);
        let err = check_ctor_positivity(&ab.arena, &mut red_oracle, &ctor_056, &ctx_0)
            .expect_err("056 reducible ctor return type must be rejected");
        assert_eq!(
            err,
            PositivityError::CtorResultWrongHead {
                ctor: mk_n,
                expected: ind_n,
                actual: Some(id_n),
            }
        );

        // 055_reduceCtorParam: field type `constType MyInd MyInd` DOES reduce via whnf to `MyInd` => ACCEPTED!
        let ct_c = ab.cnst(const_ty_n, &[]);
        let ct_1 = ab.app(ct_c, ind_0);
        let ct_field = ab.app(ct_1, ind_0);
        red_oracle.whnf_map.insert(ct_field, ind_0);
        let ty_055 = ab.forall(ct_field, ind_0);
        let ctor_055 = ConstructorInfo {
            ty: ty_055,
            num_fields: 1,
            ..ctor_056
        };
        let an_055 = check_ctor_positivity(&ab.arena, &mut red_oracle, &ctor_055, &ctx_0)
            .expect("055 reducible positive field must be accepted");
        assert!(an_055.is_rec && !an_055.is_reflexive);

        // 061_typeWithTooHighTypeField: `Type 0` (Sort 1) cannot contain field of type `Sort 2`,
        // whereas `Prop` (Sort 0) CAN (impredicativity)!
        let err = check_field_universe_constraint(&ab.arena, &oracle, mk_n, 0, l2, l1)
            .expect_err("061 Sort 2 field in Sort 1 inductive must be rejected");
        assert!(matches!(err, PositivityError::UniverseConstraintViolation { .. }));
        check_field_universe_constraint(&ab.arena, &oracle, mk_n, 0, l2, LevelId::ZERO)
            .expect("Prop impredicativity allows Sort 2 field in Sort 0");
    }

    #[test]
    fn reject_orphan_ctor_orphan_rec_and_dup_names_138_139() {
        let mut ab = ArenaBuilder::new();
        let false_n = ab.name(&["False"]);
        let orphan_n = ab.name(&["Orphan"]);
        let rogue_n = ab.name(&["rogue"]);
        let dup_n = ab.name(&["Dup"]);
        let dup_mk = ab.name(&["Dup", "mk"]);
        let dup_rec = ab.name(&["Dup", "rec"]);
        let sort0 = ab.sort(LevelId::ZERO);
        let false_c = ab.cnst(false_n, &[]);

        let false_ind = InductiveInfo {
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
        };

        // `bad/other/orphan-ctor.ndjson`
        let orphan_ctor = ConstructorInfo {
            name: rogue_n,
            level_params: Box::new([]),
            ty: false_c,
            indep_ind: orphan_n,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        };
        let err = validate_inductive_block_structure(
            &ab.arena,
            &InductiveBlockRef { types: &[false_ind.clone()], ctors: &[orphan_ctor], recs: &[] },
            |_| false,
        )
        .expect_err("orphan ctor must be rejected");
        assert_eq!(err, PositivityError::CtorUnknownInductive { ctor: rogue_n, indep_ind: orphan_n });

        // `bad/bugs/orphan-rec.ndjson` (`all = []`)
        let orphan_rec = RecursorInfo {
            name: rogue_n,
            level_params: Box::new([]),
            ty: false_c,
            all: Box::new([]),
            num_params: 0,
            num_indices: 0,
            num_motives: 0,
            num_minors: 0,
            rules: Box::new([]),
            k: false,
            is_unsafe: false,
        };
        let err = validate_inductive_block_structure(
            &ab.arena,
            &InductiveBlockRef { types: &[false_ind], ctors: &[], recs: &[orphan_rec] },
            |_| false,
        )
        .expect_err("orphan rec with all=[] must be rejected");
        assert!(matches!(err, PositivityError::ForgedOrMismatchedAll { .. }));

        // `bad/tutorial/138_dup_ctor_rec.ndjson`: ctor name collides with rec name (`Dup.rec`)
        let dup_ind = InductiveInfo {
            name: dup_n,
            level_params: Box::new([]),
            ty: sort0,
            num_params: 0,
            num_indices: 0,
            all: Box::new([dup_n]),
            ctors: Box::new([dup_rec]),
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        };
        let colliding_ctor = ConstructorInfo {
            name: dup_rec,
            level_params: Box::new([]),
            ty: sort0,
            indep_ind: dup_n,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        };
        let colliding_rec = RecursorInfo {
            name: dup_rec,
            level_params: Box::new([]),
            ty: sort0,
            all: Box::new([dup_n]),
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 1,
            rules: Box::new([]),
            k: false,
            is_unsafe: false,
        };
        let err = validate_inductive_block_structure(
            &ab.arena,
            &InductiveBlockRef {
                types: &[dup_ind.clone()],
                ctors: &[colliding_ctor],
                recs: &[colliding_rec],
            },
            |_| false,
        )
        .expect_err("138 ctor/rec name collision must be rejected");
        assert_eq!(err, PositivityError::DuplicateName(dup_rec));

        // `bad/tutorial/139_DupConCon.ndjson`: two ctors with identical name `Dup.mk`
        let dup_ind2 = InductiveInfo { ctors: Box::new([dup_mk, dup_mk]), ..dup_ind };
        let c1 = ConstructorInfo {
            name: dup_mk,
            level_params: Box::new([]),
            ty: sort0,
            indep_ind: dup_n,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        };
        let c2 = ConstructorInfo { cidx: 1, ..c1.clone() };
        let err = validate_inductive_block_structure(
            &ab.arena,
            &InductiveBlockRef { types: &[dup_ind2], ctors: &[c1, c2], recs: &[] },
            |_| false,
        )
        .expect_err("139 duplicate ctor names must be rejected");
        assert_eq!(err, PositivityError::DuplicateName(dup_mk));
    }

    #[test]
    fn structure_eta_eligibility_blocks_indexed_recursive_and_prop() {
        let mut ab = ArenaBuilder::new();
        let l0 = LevelId::ZERO;
        let l1 = ab.succ(l0);
        let u = ab.name(&["u"]);
        let lu = ab.lparam(u);
        let n = ab.name(&["S"]);
        let mk = ab.name(&["S", "mk"]);
        let sort1 = ab.sort(l1);

        let base_ind = InductiveInfo {
            name: n,
            level_params: Box::new([]),
            ty: sort1,
            num_params: 0,
            num_indices: 0,
            all: Box::new([n]),
            ctors: Box::new([mk]),
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        };

        // Plain 1-field Type structure (`Prod` / `Box`): eligible!
        let ok = compute_structure_eta_info(&ab.arena, &base_ind, Some(1), l1, false, 0);
        assert!(ok.eligible && !ok.is_unit_like && ok.can_apply_at_runtime(false));
        assert!(!ok.can_apply_at_runtime(true));

        // Polymorphic `PUnit.{u}` (0 fields): eligible when `u >= 1`, disabled at runtime when `u = 0`!
        let punit = compute_structure_eta_info(&ab.arena, &base_ind, Some(0), lu, false, 0);
        assert!(punit.eligible && punit.is_unit_like);
        assert!(punit.can_apply_at_runtime(false));
        assert!(!punit.can_apply_at_runtime(true));

        // `111_indexedUnitEta` / `113_indexedStructEta` (`num_indices = 1`): NOT eligible!
        let indexed = InductiveInfo { num_indices: 1, ..base_ind.clone() };
        assert!(!compute_structure_eta_info(&ab.arena, &indexed, Some(0), l1, false, 0).eligible);

        // `125_accRecNoEta` (`is_rec = true`): NOT eligible!
        assert!(!compute_structure_eta_info(&ab.arena, &base_ind, Some(2), l1, true, 0).eligible);

        // `Prop` structure (`result_level = 0`): NOT eligible!
        assert!(!compute_structure_eta_info(&ab.arena, &base_ind, Some(1), l0, false, 0).eligible);
    }
}
