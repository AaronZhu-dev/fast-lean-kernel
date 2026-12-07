pub mod expr_pool;
pub mod level;
pub mod nat_fast;
pub mod whnf;
pub mod defeq;
pub mod infer;
pub mod inductive;
pub mod quot;
pub mod decl;

use rustc_hash::FxHashMap;

use crate::arena::intern::{GlobalArena, WellKnownNames};
use crate::arena::scratch::{ScratchArena, TypedBumpArena};
use crate::kernel::expr_pool::ExprPool;
use crate::kernel::inductive::{ExternalInductiveView, InductiveMetadata};
use crate::kernel::level::LevelPool;
use crate::kernel::quot::QuotEnvState;
use crate::kernel::whnf::{NbeEnvFrame, NbeSpine, NbeVal};
use crate::types::{
    BinderInfo, ConstructorInfo, DeclId, ExprId, FVarId, InductiveInfo, LevelId, LevelNode,
    NameId, RecursorInfo,
};

pub use expr_pool::{ExprStore, SCRATCH_EXPR_BIT};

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
#[derive(Debug)]
pub struct KernelEnv<'a> {
    pub arena: &'a GlobalArena,
    pub well_known: WellKnownNames,
    /// Only declarations that have passed kernel verification and are safe.
    pub registered: FxHashMap<NameId, DeclId>,
    pub ind_metas: FxHashMap<NameId, InductiveMetadata>,
    pub external_views: FxHashMap<NameId, ExternalInductiveView>,
    pub ctors: FxHashMap<NameId, ConstructorInfo>,
    pub recs: FxHashMap<NameId, RecursorInfo>,
    pub quot_state: QuotEnvState,
    /// Persistent `LevelNode` table (seeded from `arena.levels`) so `InductiveMetadata.result_level`
    /// remains valid across `TcState::reset_for_decl` scratch clears.
    pub persistent_levels: Vec<LevelNode>,
    /// Temporary inductive types visible only within the current inductive block check
    /// (e.g., `block.types` registered prior to constructor checks).
    pub temp_inds: FxHashMap<NameId, InductiveInfo>,
    persistent_level_intern: FxHashMap<LevelNode, LevelId>,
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
            temp_inds: FxHashMap::default(),
            persistent_level_intern: FxHashMap::default(),
        }
    }

    #[inline]
    fn intern_persistent_level(&mut self, node: LevelNode) -> LevelId {
        if node == LevelNode::Zero {
            return LevelId::ZERO;
        }
        if let Some(&id) = self.persistent_level_intern.get(&node) {
            return id;
        }
        let id = LevelId(
            u32::try_from(self.persistent_levels.len())
                .expect("KernelEnv persistent_levels exceeds u32::MAX"),
        );
        self.persistent_levels.push(node);
        self.persistent_level_intern.insert(node, id);
        id
    }

    /// Persist a `LevelId` (possibly allocated in a scratch `LevelPool`) into
    /// `self.persistent_levels` iteratively so it survives `TcState::reset_for_decl`.
    pub fn persist_level(&mut self, pool: &LevelPool<'_>, id: LevelId) -> LevelId {
        let base_len = self.arena.levels.len();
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
                    let res = self.intern_persistent_level(LevelNode::Param(p));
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
                        let res = self.intern_persistent_level(LevelNode::Succ(na));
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
                        let res = self.intern_persistent_level(LevelNode::Max(na, nb));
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
                        let res = self.intern_persistent_level(LevelNode::IMax(na, nb));
                        memo.insert(cur, res);
                    }
                }
            }
        }

        memo[&id]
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
}

impl<'a> TcState<'a> {
    pub fn new(arena: &'a GlobalArena) -> Self {
        Self {
            pool: ExprPool::new(arena),
            local_ctx: LocalCtx::new(),
            scratch: ScratchArena::new(),
            nbe: TypedBumpArena::new(),
            allowed_level_params: Vec::new(),
        }
    }

    /// Reset all per-declaration scratch state while preserving `local_ctx` FVar monotonicity
    /// and syncing `pool.levels` with `env.persistent_levels`.
    pub fn reset_for_decl(&mut self, env: &KernelEnv<'a>, allowed_level_params: &[NameId]) {
        self.pool.clear_scratch();
        self.pool.sync_persistent_levels(&env.persistent_levels);
        self.local_ctx.clear_scope();
        self.scratch.reset_o1();
        self.nbe.clear();
        self.allowed_level_params.clear();
        self.allowed_level_params
            .extend_from_slice(allowed_level_params);
    }
}
