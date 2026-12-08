pub mod expr_pool;
pub mod level;
pub mod nat_fast;
pub mod whnf;
pub mod defeq;
pub mod infer;
pub mod inductive;
pub mod quot;
pub mod decl;

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{OnceLock, RwLock};

use rustc_hash::FxHashMap;

use crate::arena::intern::{GlobalArena, WellKnownNames};
use crate::arena::scratch::{ScratchArena, TypedBumpArena};
use crate::kernel::expr_pool::ExprPool;
use crate::kernel::inductive::{ExternalInductiveView, InductiveMetadata};
use crate::kernel::level::LevelPool;
use crate::kernel::quot::QuotEnvState;
use crate::kernel::whnf::{NbeEnvFrame, NbeSpine, NbeVal};
use crate::sched::MonotonicSessionCache;
use crate::types::{
    BinderInfo, ConstructorInfo, Decl, DeclId, DefinitionSafety, ExprId, ExprTag, FVarId,
    InductiveInfo, LevelId, LevelNode, NameId, NameNode, RecursorInfo,
};

pub use expr_pool::{ExprStore, SCRATCH_EXPR_BIT};

/// Policy governing `unsafe`/`partial` declarations and compiler-trust axioms.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum CheckPolicy {
    /// Strict Arena semantics (default for `.ndjson` and `check_arena`):
    /// - `unsafe` / `partial` declarations -> `KernelOutcome::Rejected` (exit 1)
    /// - `Lean.trustCompiler` / `ofReduceBool` / `ofReduceNat` -> `KernelOutcome::Declined` (exit 2)
    #[default]
    StrictArena,
    /// Real Lean library (`.olean`) semantics:
    /// - All safe declarations (`Safe Definition`, `Theorem`, `Safe Opaque`, `Safe Axiom`,
    ///   `Safe Inductive`, `Quot`) undergo full kernel verification.
    /// - `Lean.trustCompiler` / `ofReduceBool` / `ofReduceNat` have their types verified and
    ///   are counted in `CheckStats::trust_axioms`.
    /// - `Partial` definitions have their types and bodies verified and remain opaque.
    ///   Lean's compiler-only recursive implementations are invisible to logical declarations.
    /// - `Unsafe` declarations (`is_unsafe` / `DefinitionSafety::Unsafe`) are skipped during
    ///   body verification (counted in `CheckStats::unsafe_skipped`) and remain invisible to
    ///   safe declarations.
    OleanLibrary,
}

#[derive(Debug)]
struct PersistentLevelTable {
    levels: Vec<LevelNode>,
    intern: FxHashMap<LevelNode, LevelId>,
}

/// Lock-free / minimal-lock shared environment backing for parallel DAG verification.
///
/// Every visibility check enforces `dep_decl_id.0 < tc.decl_cutoff`, guaranteeing exact
/// sequential prefix visibility (zero self-reference, zero forward reference) across all
/// worker threads.
#[derive(Debug)]
pub struct ParallelEnv {
    first_decl_by_name: FxHashMap<NameId, DeclId>,
    ind_slot_of_decl: Vec<u32>,
    ind_slots: Vec<OnceLock<(InductiveMetadata, ExternalInductiveView)>>,
    quot_eq: OnceLock<(NameId, DeclId)>,
    quot_type: OnceLock<(NameId, DeclId)>,
    quot_ctor: OnceLock<(NameId, DeclId)>,
    quot_lift: OnceLock<(NameId, DeclId)>,
    quot_ind: OnceLock<(NameId, DeclId)>,
    base_levels_len: usize,
    persistent_len: AtomicUsize,
    persistent_levels: RwLock<PersistentLevelTable>,
}

fn is_decl_unsafe(decl: &Decl) -> bool {
    match decl {
        Decl::Axiom { is_unsafe, .. } | Decl::Opaque { is_unsafe, .. } => *is_unsafe,
        Decl::Definition { safety, .. } => *safety == DefinitionSafety::Unsafe,
        Decl::Theorem { .. } | Decl::Quot { .. } => false,
        Decl::Inductive(i) => i.is_unsafe,
        Decl::Constructor(c) => c.is_unsafe,
        Decl::Recursor(r) => r.is_unsafe,
    }
}

fn expr_mentions_const(arena: &GlobalArena, root: ExprId, target: NameId) -> bool {
    let mut stack = vec![root];
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let e = arena.get_expr(id);
        match e.tag {
            ExprTag::Const => {
                if NameId(e.a) == target {
                    return true;
                }
            }
            ExprTag::Proj => stack.push(ExprId(e.c)),
            ExprTag::MData => stack.push(ExprId(e.a)),
            ExprTag::App | ExprTag::Lam | ExprTag::ForallE => {
                stack.extend([ExprId(e.a), ExprId(e.b)]);
            }
            ExprTag::LetE => {
                stack.extend([ExprId(e.a), ExprId(e.b), ExprId(e.c)]);
            }
            _ => {}
        }
    }
    false
}

fn is_compiler_partial(arena: &GlobalArena, decl: &Decl) -> bool {
    matches!(
        decl,
        Decl::Definition {
            name,
            val,
            safety: DefinitionSafety::Partial,
            ..
        } if matches!(
            arena.names.get(name.0 as usize),
            Some(NameNode::Str { s, .. }) if s.as_ref() == "_unsafe_rec"
        ) || expr_mentions_const(arena, *val, *name)
    )
}

impl ParallelEnv {
    pub fn new(arena: &GlobalArena) -> Self {
        let mut first_decl_by_name: FxHashMap<NameId, DeclId> =
            FxHashMap::with_capacity_and_hasher(arena.decls.len(), Default::default());
        let mut ind_slot_of_decl = vec![u32::MAX; arena.decls.len()];
        let mut num_inds = 0u32;

        // Unsafe declarations (and any inductive block containing an unsafe decl) remain
        // invisible to safe declarations in OleanLibrary mode.
        let mut skip_unsafe = vec![false; arena.decls.len()];
        for (idx, decl) in arena.decls.iter().enumerate() {
            if is_decl_unsafe(decl) {
                skip_unsafe[idx] = true;
            }
        }
        for span in &arena.inductive_blocks {
            let start = span.types_start as usize;
            let end = (span.recs_end as usize).min(arena.decls.len());
            if start < end && skip_unsafe[start..end].iter().any(|&u| u) {
                skip_unsafe[start..end].fill(true);
            }
        }

        for (idx, decl) in arena.decls.iter().enumerate() {
            let did = DeclId(idx as u32);
            if !skip_unsafe[idx] && !is_compiler_partial(arena, decl) {
                first_decl_by_name.entry(decl.name()).or_insert(did);
            }
            if matches!(decl, Decl::Inductive(_)) {
                ind_slot_of_decl[idx] = num_inds;
                num_inds += 1;
            }
        }

        let mut ind_slots = Vec::with_capacity(num_inds as usize);
        ind_slots.resize_with(num_inds as usize, OnceLock::new);

        let base_levels_len = arena.levels.len();
        Self {
            first_decl_by_name,
            ind_slot_of_decl,
            ind_slots,
            quot_eq: OnceLock::new(),
            quot_type: OnceLock::new(),
            quot_ctor: OnceLock::new(),
            quot_lift: OnceLock::new(),
            quot_ind: OnceLock::new(),
            base_levels_len,
            persistent_len: AtomicUsize::new(base_levels_len),
            persistent_levels: RwLock::new(PersistentLevelTable {
                levels: arena.levels.clone(),
                intern: FxHashMap::default(),
            }),
        }
    }

    pub fn publish_inductive(
        &self,
        decl_id: DeclId,
        meta: InductiveMetadata,
        ext_view: ExternalInductiveView,
    ) {
        let slot_idx = self.ind_slot_of_decl[decl_id.0 as usize];
        debug_assert_ne!(slot_idx, u32::MAX);
        let _ = self.ind_slots[slot_idx as usize].set((meta, ext_view));
    }

    pub fn publish_eq(&self, name: NameId, decl_id: DeclId) -> bool {
        self.quot_eq.set((name, decl_id)).is_ok()
    }

    pub fn publish_quot(&self, kind: crate::types::QuotKind, name: NameId, decl_id: DeclId) -> bool {
        let slot = match kind {
            crate::types::QuotKind::Type => &self.quot_type,
            crate::types::QuotKind::Ctor => &self.quot_ctor,
            crate::types::QuotKind::Lift => &self.quot_lift,
            crate::types::QuotKind::Ind => &self.quot_ind,
        };
        slot.set((name, decl_id)).is_ok()
    }

    pub fn persist_level(&self, pool: &LevelPool<'_>, id: LevelId) -> LevelId {
        if (id.0 as usize) < self.base_levels_len {
            return id;
        }
        let mut guard = self
            .persistent_levels
            .write()
            .expect("ParallelEnv persistent_levels write lock");
        let table = &mut *guard;
        let persisted = persist_level_into(
            self.base_levels_len,
            &mut table.levels,
            &mut table.intern,
            pool,
            id,
        );
        self.persistent_len
            .store(table.levels.len(), Ordering::Release);
        persisted
    }
}

#[inline]
fn intern_persistent_level_in(
    levels: &mut Vec<LevelNode>,
    intern: &mut FxHashMap<LevelNode, LevelId>,
    node: LevelNode,
) -> LevelId {
    if node == LevelNode::Zero {
        return LevelId::ZERO;
    }
    if let Some(&id) = intern.get(&node) {
        return id;
    }
    let id = LevelId(u32::try_from(levels.len()).expect("persistent_levels exceeds u32::MAX"));
    levels.push(node);
    intern.insert(node, id);
    id
}

fn persist_level_into(
    base_len: usize,
    levels: &mut Vec<LevelNode>,
    intern: &mut FxHashMap<LevelNode, LevelId>,
    pool: &LevelPool<'_>,
    id: LevelId,
) -> LevelId {
    if (id.0 as usize) < base_len {
        return id;
    }

    let mut memo: FxHashMap<LevelId, LevelId> = FxHashMap::default();
    let mut stack: Vec<(LevelId, bool)> = vec![(id, false)];

    while let Some((cur, ready)) = stack.pop() {
        if memo.contains_key(&cur) {
            continue;
        }
        if cur == LevelId::ZERO || (cur.0 as usize) < base_len {
            memo.insert(cur, cur);
            continue;
        }
        match pool.get(cur) {
            LevelNode::Zero => {
                memo.insert(cur, LevelId::ZERO);
            }
            LevelNode::Param(p) => {
                let res = intern_persistent_level_in(levels, intern, LevelNode::Param(p));
                memo.insert(cur, res);
            }
            LevelNode::Succ(a) => {
                if !ready {
                    stack.push((cur, true));
                    if !memo.contains_key(&a) {
                        stack.push((a, false));
                    }
                } else {
                    let na = memo[&a];
                    let res = intern_persistent_level_in(levels, intern, LevelNode::Succ(na));
                    memo.insert(cur, res);
                }
            }
            LevelNode::Max(a, b) => {
                if !ready {
                    stack.push((cur, true));
                    if !memo.contains_key(&b) {
                        stack.push((b, false));
                    }
                    if a != b && !memo.contains_key(&a) {
                        stack.push((a, false));
                    }
                } else {
                    let na = memo[&a];
                    let nb = memo[&b];
                    let res = intern_persistent_level_in(levels, intern, LevelNode::Max(na, nb));
                    memo.insert(cur, res);
                }
            }
            LevelNode::IMax(a, b) => {
                if !ready {
                    stack.push((cur, true));
                    if !memo.contains_key(&b) {
                        stack.push((b, false));
                    }
                    if a != b && !memo.contains_key(&a) {
                        stack.push((a, false));
                    }
                } else {
                    let na = memo[&a];
                    let nb = memo[&b];
                    let res = intern_persistent_level_in(levels, intern, LevelNode::IMax(na, nb));
                    memo.insert(cur, res);
                }
            }
        }
    }

    memo[&id]
}

/// Local declaration entry (`Lam`/`ForallE` binder or `LetE` binding) in `LocalCtx`.
#[derive(Clone, Debug)]
pub struct LocalDecl {
    pub id: FVarId,
    pub ty: ExprId,
    pub val: Option<ExprId>,
    pub binder_info: BinderInfo,
}

/// Monotonic session-scoped local context.
///
/// `next_fvar_id` increases strictly monotonically across checks and across `pop_to` /
/// `clear_scope`, ensuring `FVarId`s are never reused and open-term caches never collide.
#[derive(Clone, Debug, Default)]
pub struct LocalCtx {
    decls: Vec<LocalDecl>,
    index_by_fvar: FxHashMap<FVarId, usize>,
    next_fvar_id: u32,
}

impl LocalCtx {
    pub fn new() -> Self {
        Self::default()
    }

    /// Allocate a fresh, strictly monotonic `FVarId` without pushing a `LocalDecl`.
    #[inline]
    pub fn alloc_fvar(&mut self) -> FVarId {
        let id = FVarId(self.next_fvar_id);
        self.next_fvar_id = self
            .next_fvar_id
            .checked_add(1)
            .expect("LocalCtx FVarId space exhausted");
        id
    }

    /// Push a non-let local binder (`val = None`) and return its fresh `FVarId`.
    #[inline]
    pub fn push_local(&mut self, ty: ExprId, binder_info: BinderInfo) -> FVarId {
        let id = self.alloc_fvar();
        let idx = self.decls.len();
        self.decls.push(LocalDecl {
            id,
            ty,
            val: None,
            binder_info,
        });
        self.index_by_fvar.insert(id, idx);
        id
    }

    /// Push a let-binding (`val = Some(val)`) and return its fresh `FVarId`.
    #[inline]
    pub fn push_let(&mut self, ty: ExprId, val: ExprId, binder_info: BinderInfo) -> FVarId {
        let id = self.alloc_fvar();
        let idx = self.decls.len();
        self.decls.push(LocalDecl {
            id,
            ty,
            val: Some(val),
            binder_info,
        });
        self.index_by_fvar.insert(id, idx);
        id
    }

    /// Pop active declarations back to `len`, preserving `next_fvar_id` monotonicity.
    #[inline]
    pub fn pop_to(&mut self, len: usize) {
        while self.decls.len() > len {
            if let Some(decl) = self.decls.pop() {
                self.index_by_fvar.remove(&decl.id);
            }
        }
    }

    /// Clear all active local declarations while keeping `next_fvar_id` strictly monotonic.
    #[inline]
    pub fn clear_scope(&mut self) {
        self.decls.clear();
        self.index_by_fvar.clear();
    }

    pub fn shrink_if_bloated(&mut self) {
        if self.decls.capacity() > 16_384 {
            self.decls.clear();
            self.decls.shrink_to(4_096);
        }
        if self.index_by_fvar.capacity() > 16_384 {
            self.index_by_fvar.clear();
            self.index_by_fvar.shrink_to(4_096);
        }
    }

    #[inline]
    pub fn get(&self, id: FVarId) -> Option<&LocalDecl> {
        self.index_by_fvar
            .get(&id)
            .map(|&idx| &self.decls[idx])
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.decls.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.decls.is_empty()
    }

    #[inline]
    pub fn decls(&self) -> &[LocalDecl] {
        &self.decls
    }

    #[inline]
    pub fn next_fvar_id(&self) -> u32 {
        self.next_fvar_id
    }
}

/// Validated environment state shared immutably during `whnf` / `infer` / `defeq`.
pub struct KernelEnv<'a> {
    pub arena: &'a GlobalArena,
    pub well_known: WellKnownNames,
    /// Only declarations that have passed kernel verification and are safe (sequential mode).
    pub registered: FxHashMap<NameId, DeclId>,
    pub ind_metas: FxHashMap<NameId, InductiveMetadata>,
    pub external_views: FxHashMap<NameId, ExternalInductiveView>,
    pub ctors: FxHashMap<NameId, ConstructorInfo>,
    pub recs: FxHashMap<NameId, RecursorInfo>,
    pub quot_state: QuotEnvState,
    /// Persistent `LevelNode` table (seeded from `arena.levels`) so `InductiveMetadata.result_level`
    /// remains valid across `TcState::reset_for_decl` scratch clears (sequential mode).
    pub persistent_levels: Vec<LevelNode>,
    persistent_level_intern: FxHashMap<LevelNode, LevelId>,
    /// Optional lock-free parallel backing (when `Some`, overrides sequential maps using `tc.decl_cutoff`).
    pub parallel: Option<&'a ParallelEnv>,
    /// Optional cross-thread monotonic positive result cache for closed global expressions.
    pub session_cache: Option<&'a MonotonicSessionCache<'a>>,
    /// Policy for `unsafe`/`partial` declarations and compiler-trust axioms.
    pub policy: CheckPolicy,
}

impl std::fmt::Debug for KernelEnv<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("KernelEnv")
            .field("registered_len", &self.registered.len())
            .field("parallel", &self.parallel.is_some())
            .field("session_cache", &self.session_cache.is_some())
            .field("policy", &self.policy)
            .finish()
    }
}

impl<'a> KernelEnv<'a> {
    pub fn new(arena: &'a GlobalArena) -> Self {
        Self {
            arena,
            well_known: WellKnownNames::from_arena(arena),
            registered: FxHashMap::default(),
            ind_metas: FxHashMap::default(),
            external_views: FxHashMap::default(),
            ctors: FxHashMap::default(),
            recs: FxHashMap::default(),
            quot_state: QuotEnvState::new(),
            persistent_levels: arena.levels.clone(),
            persistent_level_intern: FxHashMap::default(),
            parallel: None,
            session_cache: None,
            policy: CheckPolicy::StrictArena,
        }
    }

    pub fn new_parallel(
        arena: &'a GlobalArena,
        parallel: &'a ParallelEnv,
        session_cache: Option<&'a MonotonicSessionCache<'a>>,
        policy: CheckPolicy,
    ) -> Self {
        Self {
            arena,
            well_known: WellKnownNames::from_arena(arena),
            registered: FxHashMap::default(),
            ind_metas: FxHashMap::default(),
            external_views: FxHashMap::default(),
            ctors: FxHashMap::default(),
            recs: FxHashMap::default(),
            quot_state: QuotEnvState::new(),
            persistent_levels: Vec::new(),
            persistent_level_intern: FxHashMap::default(),
            parallel: Some(parallel),
            session_cache,
            policy,
        }
    }

    #[inline]
    pub fn get_registered(&self, cutoff: u32, name: NameId) -> Option<DeclId> {
        if let Some(p) = self.parallel {
            p.first_decl_by_name
                .get(&name)
                .copied()
                .filter(|&did| did.0 < cutoff)
        } else {
            self.registered.get(&name).copied()
        }
    }

    #[inline]
    pub fn is_registered(&self, cutoff: u32, name: NameId) -> bool {
        self.get_registered(cutoff, name).is_some()
    }

    #[inline]
    pub fn get_ctor(&self, cutoff: u32, name: NameId) -> Option<&ConstructorInfo> {
        if let Some(p) = self.parallel {
            let did = p
                .first_decl_by_name
                .get(&name)
                .copied()
                .filter(|&d| d.0 < cutoff)?;
            match self.arena.get_decl(did) {
                Decl::Constructor(c) => Some(c),
                _ => None,
            }
        } else {
            self.ctors.get(&name)
        }
    }

    #[inline]
    pub fn has_ctor(&self, cutoff: u32, name: NameId) -> bool {
        self.get_ctor(cutoff, name).is_some()
    }

    #[inline]
    pub fn get_rec(&self, cutoff: u32, name: NameId) -> Option<&RecursorInfo> {
        if let Some(p) = self.parallel {
            let did = p
                .first_decl_by_name
                .get(&name)
                .copied()
                .filter(|&d| d.0 < cutoff)?;
            match self.arena.get_decl(did) {
                Decl::Recursor(r) => Some(r),
                _ => None,
            }
        } else {
            self.recs.get(&name)
        }
    }

    #[inline]
    pub fn get_ind_meta(&self, cutoff: u32, name: NameId) -> Option<&InductiveMetadata> {
        if let Some(p) = self.parallel {
            let did = p
                .first_decl_by_name
                .get(&name)
                .copied()
                .filter(|&d| d.0 < cutoff)?;
            let slot_idx = *p.ind_slot_of_decl.get(did.0 as usize)?;
            if slot_idx == u32::MAX {
                return None;
            }
            p.ind_slots[slot_idx as usize].get().map(|(m, _)| m)
        } else {
            self.ind_metas.get(&name)
        }
    }

    #[inline]
    pub fn get_external_view(&self, cutoff: u32, name: NameId) -> Option<&ExternalInductiveView> {
        if let Some(p) = self.parallel {
            let did = p
                .first_decl_by_name
                .get(&name)
                .copied()
                .filter(|&d| d.0 < cutoff)?;
            let slot_idx = *p.ind_slot_of_decl.get(did.0 as usize)?;
            if slot_idx == u32::MAX {
                return None;
            }
            p.ind_slots[slot_idx as usize].get().map(|(_, v)| v)
        } else {
            self.external_views.get(&name)
        }
    }

    #[inline]
    pub fn quot_ctor(&self, cutoff: u32) -> Option<NameId> {
        if let Some(p) = self.parallel {
            p.quot_ctor
                .get()
                .filter(|&&(_, did)| did.0 < cutoff)
                .map(|&(n, _)| n)
        } else {
            self.quot_state.quot_ctor
        }
    }

    #[inline]
    pub fn quot_lift(&self, cutoff: u32) -> Option<NameId> {
        if let Some(p) = self.parallel {
            p.quot_lift
                .get()
                .filter(|&&(_, did)| did.0 < cutoff)
                .map(|&(n, _)| n)
        } else {
            self.quot_state.quot_lift
        }
    }

    #[inline]
    pub fn quot_ind(&self, cutoff: u32) -> Option<NameId> {
        if let Some(p) = self.parallel {
            p.quot_ind
                .get()
                .filter(|&&(_, did)| did.0 < cutoff)
                .map(|&(n, _)| n)
        } else {
            self.quot_state.quot_ind
        }
    }

    #[inline]
    pub fn quot_state_at(&self, cutoff: u32) -> QuotEnvState {
        if let Some(p) = self.parallel {
            let get = |slot: &OnceLock<(NameId, DeclId)>| {
                slot.get()
                    .filter(|&&(_, did)| did.0 < cutoff)
                    .map(|&(n, _)| n)
            };
            QuotEnvState {
                eq_name: get(&p.quot_eq),
                quot_type: get(&p.quot_type),
                quot_ctor: get(&p.quot_ctor),
                quot_lift: get(&p.quot_lift),
                quot_ind: get(&p.quot_ind),
            }
        } else {
            self.quot_state.clone()
        }
    }

    pub fn sync_levels_into(&self, pool: &mut ExprPool<'a>) {
        if let Some(p) = self.parallel {
            if p.persistent_len.load(Ordering::Acquire) <= p.base_levels_len {
                pool.levels.clear_scratch();
                return;
            }
            let table = p
                .persistent_levels
                .read()
                .expect("ParallelEnv persistent_levels read lock");
            pool.sync_persistent_levels(&table.levels);
        } else {
            pool.sync_persistent_levels(&self.persistent_levels);
        }
    }

    /// Persist a `LevelId` (possibly allocated in a scratch `LevelPool`) into
    /// `self.persistent_levels` iteratively so it survives `TcState::reset_for_decl`.
    pub fn persist_level(&mut self, pool: &LevelPool<'_>, id: LevelId) -> LevelId {
        if let Some(p) = self.parallel {
            return p.persist_level(pool, id);
        }
        persist_level_into(
            self.arena.levels.len(),
            &mut self.persistent_levels,
            &mut self.persistent_level_intern,
            pool,
            id,
        )
    }
}

/// Mutable per-check workspace separated from `&KernelEnv<'a>`.
#[derive(Debug)]
pub struct TcState<'a> {
    pub pool: ExprPool<'a>,
    pub local_ctx: LocalCtx,
    pub scratch: ScratchArena,
    pub nbe: TypedBumpArena<NbeVal, NbeEnvFrame, NbeSpine>,
    /// Allowed universe params for the declaration currently being checked.
    pub allowed_level_params: Vec<NameId>,
    /// Temporary inductive types visible only within the current inductive block check
    /// (e.g., `block.types` registered prior to constructor checks).
    pub temp_inds: FxHashMap<NameId, InductiveInfo>,
    /// Strict prefix visibility cutoff in parallel mode (`dep_decl_id.0 < decl_cutoff`).
    /// `u32::MAX` in sequential mode.
    pub decl_cutoff: u32,
    /// Current declaration/block start ID used as monotonic timestamp for `MonotonicSessionCache`.
    pub current_decl_id: DeclId,
}

impl<'a> TcState<'a> {
    pub fn new(arena: &'a GlobalArena) -> Self {
        Self {
            pool: ExprPool::new(arena),
            local_ctx: LocalCtx::new(),
            scratch: ScratchArena::new(),
            nbe: TypedBumpArena::new(),
            allowed_level_params: Vec::new(),
            temp_inds: FxHashMap::default(),
            decl_cutoff: u32::MAX,
            current_decl_id: DeclId(0),
        }
    }

    /// Configure prefix visibility cutoff and session-cache timestamp for a declaration/block.
    #[inline]
    pub fn set_decl_context(&mut self, cutoff: u32, current_decl_id: DeclId) {
        self.decl_cutoff = cutoff;
        self.current_decl_id = current_decl_id;
    }

    /// Reset all per-declaration scratch state while preserving `local_ctx` FVar monotonicity,
    /// `decl_cutoff`, `current_decl_id`, and syncing `pool.levels` with persistent levels.
    pub fn reset_for_decl(&mut self, env: &KernelEnv<'a>, allowed_level_params: &[NameId]) {
        self.pool.clear_scratch();
        self.pool.shrink_if_bloated();
        env.sync_levels_into(&mut self.pool);
        self.local_ctx.clear_scope();
        self.local_ctx.shrink_if_bloated();
        self.scratch.reset_o1();
        self.scratch.shrink_if_bloated();
        self.nbe.clear();
        self.nbe.shrink_if_bloated();
        self.temp_inds.clear();
        self.allowed_level_params.clear();
        self.allowed_level_params
            .extend_from_slice(allowed_level_params);
    }
}
