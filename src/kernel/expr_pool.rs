//! Tier-2 Thread-Local Scratch Expression Pool & `ExprStore` Trait.
//!
//! Bridges the immutable `GlobalArena` (bit 31 = 0) and thread-local scratch
//! expressions (bit 31 = `SCRATCH_EXPR_BIT = 0x8000_0000`), embedding `LevelPool<'a>`.
//! All traversals and substitutions are strictly iterative (explicit heap stacks)
//! and DAG-memoized with O(1) `loose_bvar_range` / `flags` pruning.

use std::hash::{Hash, Hasher};

use num_bigint::BigUint;
use num_traits::ToPrimitive;
use rustc_hash::{FxHashMap, FxHasher};

use crate::arena::intern::{BinaryExpr, GlobalArena};
use crate::kernel::level::LevelPool;
use crate::kernel::nat_fast::NatVal;
use crate::types::{
    expr_flags, BinderInfo, ColdBinder, ExprHot, ExprId, ExprTag, FVarId, LevelId, LevelNode,
    NameId,
};

/// Bit 31 of `ExprId.0` distinguishing thread-local scratch IDs from `GlobalArena` IDs.
pub const SCRATCH_EXPR_BIT: u32 = 0x8000_0000;

const MAX_SCRATCH_EXPR_IDX: usize = (!SCRATCH_EXPR_BIT) as usize;
const PROP_FLAGS: u8 = expr_flags::HAS_FVAR | expr_flags::HAS_LEVEL_PARAM;

/// Read-only abstraction over `GlobalArena` and `ExprPool<'a>` keyed by `ExprId` / `LevelId`.
pub trait ExprStore {
    fn get_expr(&self, id: ExprId) -> Option<ExprHot>;
    fn get_const_levels(&self, id: ExprId) -> Option<&[LevelId]>;
    fn get_level(&self, id: LevelId) -> Option<LevelNode>;
    fn get_bignat(&self, id: ExprId) -> Option<&BigUint>;
    fn get_str(&self, id: ExprId) -> Option<&str>;
    fn get_binder(&self, id: ExprId) -> Option<ColdBinder>;
}

impl ExprStore for GlobalArena {
    #[inline]
    fn get_expr(&self, id: ExprId) -> Option<ExprHot> {
        if (id.0 & SCRATCH_EXPR_BIT) != 0 {
            return None;
        }
        self.expr_hot.get(id.0 as usize).copied()
    }

    #[inline]
    fn get_const_levels(&self, id: ExprId) -> Option<&[LevelId]> {
        let hot = <Self as ExprStore>::get_expr(self, id)?;
        if hot.tag != ExprTag::Const {
            return None;
        }
        let start = hot.b as usize;
        let end = start.checked_add(hot.c as usize)?;
        self.cold_levels.get(start..end)
    }

    #[inline]
    fn get_level(&self, id: LevelId) -> Option<LevelNode> {
        self.levels.get(id.0 as usize).copied()
    }

    #[inline]
    fn get_bignat(&self, id: ExprId) -> Option<&BigUint> {
        let hot = <Self as ExprStore>::get_expr(self, id)?;
        if hot.tag == ExprTag::LitNat && hot.c != 0 {
            self.cold_bignats.get((hot.c - 1) as usize)
        } else {
            None
        }
    }

    #[inline]
    fn get_str(&self, id: ExprId) -> Option<&str> {
        let hot = <Self as ExprStore>::get_expr(self, id)?;
        if hot.tag == ExprTag::LitStr {
            self.cold_strings.get(hot.a as usize).map(|s| s.as_ref())
        } else {
            None
        }
    }

    #[inline]
    fn get_binder(&self, id: ExprId) -> Option<ColdBinder> {
        let hot = <Self as ExprStore>::get_expr(self, id)?;
        if matches!(hot.tag, ExprTag::Lam | ExprTag::ForallE) {
            self.cold_binders.get(hot.c as usize).copied()
        } else {
            None
        }
    }
}

// Only valid until the next table mutation. Constructors may append cold
// data after probing, but insert the new expression before any other probe.
struct ScratchVacancy {
    hash: u32,
    index: usize,
}

/// Each slot stores (base + scratch ID, low 32 hash bits). Both fit
/// in the old generation/ID footprint. The hash filters collisions and
/// allows growth without touching expression nodes or their cold data.
/// Full equality still decides every hit.
///
/// Advance by the full expression count at reset. Adjacent pairs skip
/// the index, so the last ID can exceed the number of entries.
#[derive(Clone, Debug)]
struct ScratchInternTable {
    slots: Vec<(u32, u32)>,
    base: u32,
    len: usize,
}

impl Default for ScratchInternTable {
    fn default() -> Self {
        Self { slots: Vec::new(), base: 1, len: 0 }
    }
}

impl ScratchInternTable {
    #[inline]
    fn clear_o1(&mut self, expr_count: usize) {
        // Both insertion paths reserve the top bit and exclude INVALID.
        // Thus base <= 2^31 and expr_count <= 2^31 - 1.
        debug_assert!((self.len..=MAX_SCRATCH_EXPR_IDX).contains(&expr_count));
        self.base += expr_count as u32;
        self.len = 0;
        if self.base > SCRATCH_EXPR_BIT {
            self.slots.fill((0, 0));
            self.base = 1;
        }
    }

    #[inline]
    fn find_or_slot(
        &self,
        hash: u64,
        mut eq: impl FnMut(u32) -> bool,
    ) -> Result<ExprId, ScratchVacancy> {
        let hash = hash as u32;
        let cap = self.slots.len();
        if cap == 0 {
            return Err(ScratchVacancy { hash, index: 0 });
        }
        let mask = cap - 1;
        let mut index = (hash as usize) & mask;
        loop {
            let (entry, tag) = self.slots[index];
            let Some(slot_id) = entry.checked_sub(self.base) else {
                return Err(ScratchVacancy { hash, index });
            };
            if tag == hash && eq(slot_id) {
                return Ok(ExprId(slot_id | SCRATCH_EXPR_BIT));
            }
            index = (index + 1) & mask;
        }
    }

    #[inline]
    fn insert_at(&mut self, vacant: ScratchVacancy, id: u32) {
        let mut index = vacant.index;
        if (self.len + 1) * 10 >= self.slots.len() * 7 {
            // Growth (including first allocation) invalidates the old probe.
            let new_cap = (self.slots.len() * 2).max(64);
            self.grow(new_cap);
            let mask = new_cap - 1;
            index = vacant.hash as usize & mask;
            while self.slots[index].0 >= self.base {
                index = (index + 1) & mask;
            }
        }
        debug_assert!(self.slots[index].0 < self.base);
        self.slots[index] = (self.base + id, vacant.hash);
        self.len += 1;
    }

    #[cold]
    fn grow(&mut self, new_cap: usize) {
        debug_assert!(new_cap.is_power_of_two());
        // At most 2^31 - 1 expressions and a 70% load bound. Even the
        // largest mask therefore fits the saved hash on 64-bit hosts.
        debug_assert!(u32::try_from(new_cap - 1).is_ok());
        let mut slots = vec![(0, 0); new_cap];
        let mask = new_cap - 1;
        // Only the explicitly indexed subset moves. Rehashing every
        // expression would also insert adjacent pairs and break the load bound.
        for &entry in &self.slots {
            if entry.0 >= self.base {
                let mut index = entry.1 as usize & mask;
                while slots[index].0 != 0 {
                    index = (index + 1) & mask;
                }
                slots[index] = entry;
            }
        }
        self.slots = slots;
    }
}

#[inline]
fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

#[inline]
fn dec_loose(r: u16) -> u16 {
    if r == u16::MAX {
        u16::MAX
    } else {
        r.saturating_sub(1)
    }
}

#[inline]
fn hash_expr_u32_1(tag: ExprTag, a: u32) -> u64 {
    mix64(((tag as u64) << 32) | (a as u64))
}

#[inline]
fn hash_expr_u32_2(tag: ExprTag, a: u32, b: u32) -> u64 {
    let lo = ((a as u64) << 32) | (b as u64);
    mix64(lo ^ (tag as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
}

#[inline]
fn hash_expr_u32_3(tag: ExprTag, a: u32, b: u32, c: u32) -> u64 {
    let ab = ((a as u64) << 32) | (b as u64);
    let tc = ((tag as u64) << 32) | (c as u64);
    mix64(ab ^ mix64(tc))
}

#[inline]
fn hash_expr_const(name: NameId, levels: &[LevelId]) -> u64 {
    let mut h = FxHasher::default();
    (ExprTag::Const as u8).hash(&mut h);
    name.0.hash(&mut h);
    levels.len().hash(&mut h);
    for &l in levels {
        l.0.hash(&mut h);
    }
    mix64(h.finish())
}

#[inline]
fn hash_expr_let(ty: ExprId, value: ExprId, body: ExprId, non_dep: bool) -> u64 {
    let mut h = FxHasher::default();
    (ExprTag::LetE as u8).hash(&mut h);
    ty.0.hash(&mut h);
    value.0.hash(&mut h);
    body.0.hash(&mut h);
    (non_dep as u8).hash(&mut h);
    mix64(h.finish())
}

#[inline]
fn hash_expr_nat_u64(v: u64) -> u64 {
    let mut h = FxHasher::default();
    (ExprTag::LitNat as u8).hash(&mut h);
    0u8.hash(&mut h);
    v.hash(&mut h);
    mix64(h.finish())
}

#[inline]
fn hash_expr_nat_big(v: &BigUint) -> u64 {
    let mut h = FxHasher::default();
    (ExprTag::LitNat as u8).hash(&mut h);
    1u8.hash(&mut h);
    v.hash(&mut h);
    mix64(h.finish())
}

#[inline]
fn hash_expr_str(s: &str) -> u64 {
    let mut h = FxHasher::default();
    (ExprTag::LitStr as u8).hash(&mut h);
    s.as_bytes().hash(&mut h);
    mix64(h.finish())
}

// The result depends only on the original term, the ordered universe
// substitution, the environment length and the slots actually read.
// Store expression IDs, never evaluator handles that GC can recycle.
#[derive(Debug)]
struct ClosureResults {
    scope: std::sync::Arc<()>,
    valid: u64,
    entries: Box<[ClosureEntry]>,
}

impl ClosureResults {
    const SLOTS: usize = u64::BITS as usize;

    #[inline]
    fn index(body: ExprId) -> usize {
        (body.0.wrapping_mul(0x9e37_79b9) >> (u32::BITS - Self::SLOTS.ilog2())) as usize
    }

    #[inline]
    fn find(&self, body: ExprId, len: usize) -> Option<&ClosureEntry> {
        let slot = Self::index(body);
        let entry = &self.entries[slot];
        (self.valid & (1 << slot) != 0 && entry.body == body && usize::from(entry.len) == len)
            .then_some(entry)
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct ClosureEntry {
    body: ExprId,
    len: u8,
    arity: u8,
    params: [NameId; 8],
    levels: [LevelId; 8],
    live: u32,
    values: [ExprId; 32],
    result: ExprId,
}

/// Two-tier thread-local scratch expression pool over an immutable `GlobalArena`.
#[derive(Debug)]
pub struct ExprPool<'a> {
    arena: &'a GlobalArena,
    pub levels: LevelPool<'a>,
    scratch_exprs: Vec<ExprHot>,
    // A global containing free variables can bypass the scratch interner.
    global_capture: bool,
    scratch_cold_levels: Vec<LevelId>,
    scratch_cold_bignats: Vec<BigUint>,
    scratch_cold_strings: Vec<Box<str>>,
    scratch_cold_binders: Vec<ColdBinder>,
    scratch_table: ScratchInternTable,
    // Cache only immutable global results, so entries survive scratch resets.
    // Full child IDs are checked on every hit; direct-map collisions evict only.
    global_app_cache: [(u64, ExprId); 256],
    // Nested shifts use a separate workspace while the caller's memo is live.
    depth_workspaces: Vec<DepthWorkspace>,
    closures: Option<ClosureResults>,
}

impl<'a> ExprStore for ExprPool<'a> {
    #[inline]
    fn get_expr(&self, id: ExprId) -> Option<ExprHot> {
        if (id.0 & SCRATCH_EXPR_BIT) == 0 {
            self.arena.expr_hot.get(id.0 as usize).copied()
        } else {
            let idx = (id.0 & !SCRATCH_EXPR_BIT) as usize;
            self.scratch_exprs.get(idx).copied()
        }
    }

    #[inline]
    fn get_const_levels(&self, id: ExprId) -> Option<&[LevelId]> {
        let hot = self.get_expr(id)?;
        if hot.tag != ExprTag::Const {
            return None;
        }
        let start = hot.b as usize;
        let end = start.checked_add(hot.c as usize)?;
        if (id.0 & SCRATCH_EXPR_BIT) == 0 {
            self.arena.cold_levels.get(start..end)
        } else {
            self.scratch_cold_levels.get(start..end)
        }
    }

    #[inline]
    fn get_level(&self, id: LevelId) -> Option<LevelNode> {
        if (id.0 as usize) < self.levels.len() {
            Some(self.levels.get(id))
        } else {
            None
        }
    }

    #[inline]
    fn get_bignat(&self, id: ExprId) -> Option<&BigUint> {
        let hot = self.get_expr(id)?;
        if hot.tag != ExprTag::LitNat || hot.c == 0 {
            return None;
        }
        let idx = (hot.c - 1) as usize;
        if (id.0 & SCRATCH_EXPR_BIT) == 0 {
            self.arena.cold_bignats.get(idx)
        } else {
            self.scratch_cold_bignats.get(idx)
        }
    }

    #[inline]
    fn get_str(&self, id: ExprId) -> Option<&str> {
        let hot = self.get_expr(id)?;
        if hot.tag != ExprTag::LitStr {
            return None;
        }
        let idx = hot.a as usize;
        if (id.0 & SCRATCH_EXPR_BIT) == 0 {
            self.arena.cold_strings.get(idx).map(|s| s.as_ref())
        } else {
            self.scratch_cold_strings.get(idx).map(|s| s.as_ref())
        }
    }

    #[inline]
    fn get_binder(&self, id: ExprId) -> Option<ColdBinder> {
        let hot = self.get_expr(id)?;
        if !matches!(hot.tag, ExprTag::Lam | ExprTag::ForallE) {
            return None;
        }
        let idx = hot.c as usize;
        if (id.0 & SCRATCH_EXPR_BIT) == 0 {
            self.arena.cold_binders.get(idx).copied()
        } else {
            self.scratch_cold_binders.get(idx).copied()
        }
    }
}

impl<'a> ExprPool<'a> {
    /// The immutable arena this pool and its level pool are bound to.
    /// Construct a new pool to use a different arena; numeric IDs and caches
    /// are meaningful only in the arena that assigned them.
    ///
    /// ```compile_fail
    /// use fast_lean_kernel::{arena::intern::GlobalArena, kernel::expr_pool::ExprPool};
    /// let a = GlobalArena::new();
    /// let b = GlobalArena::new();
    /// let mut pool = ExprPool::new(&a);
    /// pool.arena = &b;
    /// ```
    #[inline]
    pub fn arena(&self) -> &'a GlobalArena {
        self.arena
    }

    /// Create a new scratch pool borrowing `arena` and `arena.levels`.
    pub fn new(arena: &'a GlobalArena) -> Self {
        Self::with_levels(arena, LevelPool::from_arena(arena))
    }

    /// Create a scratch pool with an explicitly seeded `LevelPool`.
    pub fn with_levels(arena: &'a GlobalArena, levels: LevelPool<'a>) -> Self {
        Self {
            arena,
            levels,
            scratch_exprs: Vec::new(),
            global_capture: false,
            scratch_cold_levels: Vec::new(),
            scratch_cold_bignats: Vec::new(),
            scratch_cold_strings: Vec::new(),
            scratch_cold_binders: Vec::new(),
            scratch_table: ScratchInternTable::default(),
            global_app_cache: [(0, ExprId::INVALID); 256],
            depth_workspaces: Vec::new(),
            closures: None,
        }
    }

    /// Number of scratch expressions currently allocated.
    #[inline]
    pub fn scratch_len(&self) -> usize {
        self.scratch_exprs.len()
    }

    /// Clear all scratch expression and level allocations in O(1) (keeping Vec capacities).
    ///
    /// **INVARIANT**: Callers rolling back or clearing scratch expressions MUST also clear
    /// `ScratchArena` caches (`defeq_cache`, `whnf_cache`, `infer_cache`).
    pub fn clear_scratch(&mut self) {
        self.scratch_table.clear_o1(self.scratch_exprs.len());
        self.scratch_exprs.clear();
        self.global_capture = false;
        if let Some(cache) = &mut self.closures {
            cache.valid = 0;
        }
        self.scratch_cold_levels.clear();
        self.scratch_cold_bignats.clear();
        self.scratch_cold_strings.clear();
        self.scratch_cold_binders.clear();
        self.levels.clear_scratch();
    }

    /// Release excess capacity if a single extreme declaration bloated scratch tables/vectors.
    /// Whenever any scratch table or the embedded `LevelPool` shrinks, all coupled scratch
    /// expression and level tables are cleared together so no dangling cold/level/table index survives.
    pub fn shrink_if_bloated(&mut self) {
        let any_bloated = self.scratch_exprs.capacity() > 65_536
            || self.scratch_cold_levels.capacity() > 65_536
            || self.scratch_cold_bignats.capacity() > 4_096
            || self.scratch_cold_strings.capacity() > 4_096
            || self.scratch_cold_binders.capacity() > 65_536
            || self.scratch_table.slots.capacity() > 131_072
            || self.levels.is_any_table_bloated();
        if !any_bloated {
            return;
        }
        self.clear_scratch();
        if self.scratch_exprs.capacity() > 65_536 {
            self.scratch_exprs.shrink_to(16_384);
        }
        if self.scratch_cold_levels.capacity() > 65_536 {
            self.scratch_cold_levels.shrink_to(16_384);
        }
        if self.scratch_cold_bignats.capacity() > 4_096 {
            self.scratch_cold_bignats.shrink_to(1_024);
        }
        if self.scratch_cold_strings.capacity() > 4_096 {
            self.scratch_cold_strings.shrink_to(1_024);
        }
        if self.scratch_cold_binders.capacity() > 65_536 {
            self.scratch_cold_binders.shrink_to(16_384);
        }
        if self.scratch_table.slots.capacity() > 131_072 {
            self.scratch_table.slots.clear();
            self.scratch_table.slots.shrink_to(0);
            self.scratch_table.base = 1;
            self.scratch_table.len = 0;
        }
        self.levels.shrink_if_bloated();
    }

    /// Replay `persistent_levels[arena.levels.len()..]` into `self.levels` after `clear_scratch`,
    /// keeping `LevelId`s 1-to-1 aligned with `KernelEnv::persistent_levels` without borrowing `env`.
    pub fn sync_persistent_levels(&mut self, persistent_levels: &[LevelNode]) {
        self.levels.clear_scratch();
        let base_len = self.arena.levels.len();
        if persistent_levels.len() <= base_len {
            return;
        }
        for &node in &persistent_levels[base_len..] {
            match node {
                LevelNode::Zero => {
                    unreachable!("persistent_levels suffix must not contain LevelNode::Zero")
                }
                LevelNode::Param(p) => {
                    self.levels.mk_param(p);
                }
                LevelNode::Succ(a) => {
                    self.levels.mk_succ(a);
                }
                LevelNode::Max(a, b) => {
                    self.levels.mk_max_raw(a, b);
                }
                LevelNode::IMax(a, b) => {
                    self.levels.mk_imax_raw(a, b);
                }
            }
        }
        assert_eq!(
            self.levels.len(),
            persistent_levels.len(),
            "ExprPool::sync_persistent_levels: level table length mismatch"
        );
    }

    #[inline]
    fn get_expr_hot(&self, id: ExprId) -> ExprHot {
        self.get_expr(id)
            .expect("ExprPool: ExprId out of bounds")
    }

    // All scratch parents are built after their children. Record the
    // exception to scratch-only FVar provenance when attaching a global
    // subtree. Such terms occur in kernel-internal, synthetic arenas.
    #[inline]
    fn child_hot(&mut self, id: ExprId) -> ExprHot {
        let hot = self.get_expr_hot(id);
        if id.0 & SCRATCH_EXPR_BIT == 0 && hot.flags & expr_flags::HAS_FVAR != 0 {
            self.global_capture = true;
        }
        hot
    }

    #[inline]
    fn level_has_param(&self, id: LevelId) -> bool {
        let idx = id.0 as usize;
        if idx < self.arena.level_has_param.len() {
            self.arena.level_has_param[idx]
        } else {
            self.levels.has_param(id)
        }
    }

    #[inline]
    fn push_scratch(&mut self, vacancy: ScratchVacancy, hot: ExprHot) -> ExprId {
        assert!(
            self.scratch_exprs.len() < MAX_SCRATCH_EXPR_IDX,
            "ExprPool scratch ExprId space exhausted"
        );
        let slot = self.scratch_exprs.len() as u32;
        self.scratch_exprs.push(hot);
        self.scratch_table.insert_at(vacancy, slot);
        ExprId(slot | SCRATCH_EXPR_BIT)
    }

    // -------------------------------------------------------------------------
    // Scratch Hash-Consed Constructors
    // -------------------------------------------------------------------------

    pub fn mk_bvar(&mut self, idx: u32) -> ExprId {
        if let Some(id) = self.arena.lookup_bvar(idx) {
            return id;
        }
        let h = hash_expr_u32_1(ExprTag::BVar, idx);
        let exprs = &self.scratch_exprs;
        let vacancy = match self.scratch_table.find_or_slot(h, |s| {
            let e = exprs[s as usize];
            e.tag == ExprTag::BVar && e.a == idx
        }) {
            Ok(id) => return id,
            Err(vacant) => vacant,
        };
        let loose = idx.saturating_add(1).min(u16::MAX as u32) as u16;
        self.push_scratch(
            vacancy,
            ExprHot {
                tag: ExprTag::BVar,
                flags: 0,
                loose_bvar_range: loose,
                a: idx,
                b: 0,
                c: 0,
            },
        )
    }

    pub fn mk_sort(&mut self, level: LevelId) -> ExprId {
        if (level.0 as usize) < self.arena.levels.len() {
            if let Some(id) = self.arena.lookup_sort(level) {
                return id;
            }
        }
        let h = hash_expr_u32_1(ExprTag::Sort, level.0);
        let exprs = &self.scratch_exprs;
        let vacancy = match self.scratch_table.find_or_slot(h, |s| {
            let e = exprs[s as usize];
            e.tag == ExprTag::Sort && e.a == level.0
        }) {
            Ok(id) => return id,
            Err(vacant) => vacant,
        };
        let flags = if self.level_has_param(level) {
            expr_flags::HAS_LEVEL_PARAM
        } else {
            0
        };
        self.push_scratch(
            vacancy,
            ExprHot {
                tag: ExprTag::Sort,
                flags,
                loose_bvar_range: 0,
                a: level.0,
                b: 0,
                c: 0,
            },
        )
    }

    pub fn mk_const(&mut self, name: NameId, levels: &[LevelId]) -> ExprId {
        if (name.0 as usize) < self.arena.names.len()
            && levels.iter().all(|l| (l.0 as usize) < self.arena.levels.len())
        {
            if let Some(id) = self.arena.lookup_const(name, levels) {
                return id;
            }
        }
        let h = hash_expr_const(name, levels);
        let exprs = &self.scratch_exprs;
        let cold_levels = &self.scratch_cold_levels;
        let vacancy = match self.scratch_table.find_or_slot(h, |s| {
            let e = exprs[s as usize];
            if e.tag != ExprTag::Const || e.a != name.0 || (e.c as usize) != levels.len() {
                return false;
            }
            let start = e.b as usize;
            &cold_levels[start..start + levels.len()] == levels
        }) {
            Ok(id) => return id,
            Err(vacant) => vacant,
        };

        let mut flags = 0u8;
        for &l in levels {
            if self.level_has_param(l) {
                flags |= expr_flags::HAS_LEVEL_PARAM;
                break;
            }
        }
        let start = self.scratch_cold_levels.len() as u32;
        let len = u32::try_from(levels.len()).expect("const level list exceeds u32::MAX");
        self.scratch_cold_levels.extend_from_slice(levels);
        self.push_scratch(
            vacancy,
            ExprHot {
                tag: ExprTag::Const,
                flags,
                loose_bvar_range: 0,
                a: name.0,
                b: start,
                c: len,
            },
        )
    }

    #[inline]
    fn mk_pair(&mut self, kind: BinaryExpr, left: ExprId, right: ExprId) -> ExprId {
        let tag = kind.tag();
        let child = left.0.max(right.0);
        let next = (child & !SCRATCH_EXPR_BIT) as usize + 1;
        let adjacent = child & SCRATCH_EXPR_BIT != 0 && next == self.scratch_exprs.len();
        let vacancy = if adjacent {
            None
        } else {
            let h = hash_expr_u32_2(tag, left.0, right.0);
            if child & SCRATCH_EXPR_BIT == 0 {
                if tag == ExprTag::App {
                    let key = ((left.0 as u64) << 32) | right.0 as u64;
                    let slot = h as usize & (self.global_app_cache.len() - 1);
                    let (cached_key, result) = self.global_app_cache[slot];
                    if result != ExprId::INVALID && cached_key == key {
                        return result;
                    }
                    if let Some(id) = self.arena.lookup_app(left, right) {
                        self.global_app_cache[slot] = (key, id);
                        return id;
                    }
                } else if let Some(id) = self.arena.lookup_pair(tag, left, right) {
                    return id;
                }
            } else if let Some(e) = self.scratch_exprs.get(next) {
                if e.tag == tag && e.a == left.0 && e.b == right.0 {
                    return ExprId(next as u32 | SCRATCH_EXPR_BIT);
                }
            }
            let exprs = &self.scratch_exprs;
            Some(match self.scratch_table.find_or_slot(h, |s| {
                let e = exprs[s as usize];
                e.tag == tag && e.a == left.0 && e.b == right.0
            }) {
                Ok(id) => return id,
                Err(vacant) => vacant,
            })
        };

        let hot = kind.record(
            left,
            right,
            self.child_hot(left),
            self.child_hot(right),
            &mut self.scratch_cold_binders,
        );
        // Scratch storage is private and append-only until clear_scratch.
        // Only a pair with a scratch child may use an implicit scratch slot.
        if let Some(vacant) = vacancy {
            return self.push_scratch(vacant, hot);
        }
        assert!(next < MAX_SCRATCH_EXPR_IDX, "ExprPool scratch ExprId space exhausted");
        self.scratch_exprs.push(hot);
        ExprId(next as u32 | SCRATCH_EXPR_BIT)
    }

    /// An application tree needs no depth map if every open leaf is
    /// supplied by the caller. Record it right-first, then replay in the
    /// usual left-to-right order. Resolve leaves while planning, but only
    /// rebuild applications once the entire shape is known.
    fn instantiate_app(&mut self, root: ExprHot, args: &[ExprId]) -> Option<ExprId> {
        self.map_app_vars(root, |_, id, index| {
            let arg = *args.get(index as usize)?;
            (arg != id).then_some(arg)
        })
    }

    /// Substitute the outer argument of a pair of lambdas. The second
    /// argument stays at #0 and earlier captures move down one slot.
    pub(super) fn bind_outer_nat(&mut self, body: ExprId, n: u64) -> Option<ExprId> {
        let root = self.get_expr(body)?;
        if root.tag != ExprTag::App || root.loose_bvar_range < 2 {
            return None;
        }
        self.map_app_vars(root, |pool, id, index| Some(match index {
            0 => id,
            1 => pool.mk_nat_u64(n),
            _ => pool.mk_bvar(index - 1),
        }))
    }

    fn map_app_vars(
        &mut self,
        root: ExprHot,
        mut var: impl FnMut(&mut Self, ExprId, u32) -> Option<ExprId>,
    ) -> Option<ExprId> {
        // A tree with 16 leaves has 15 applications. One bit per visit
        // bounds even repeated visits to a shared DAG. One denotes App.
        const LEAVES: usize = 16;
        // Pending left subtrees grow from the front. Resolved leaves
        // grow from the back, already in replay order. Both together
        // have at most one slot per leaf of the expanded tree.
        let mut stack = [ExprId::INVALID; LEAVES];
        let mut pending = 1;
        let mut read = LEAVES;
        let mut plan = 1u32;
        stack[0] = ExprId(root.a);
        let mut next = ExprId(root.b);
        loop {
            let hot = self.get_expr(next)?;
            plan <<= 1;
            let leaf = if hot.loose_bvar_range == 0 {
                next
            } else if hot.tag == ExprTag::BVar {
                var(self, next, hot.a)?
            } else if hot.tag == ExprTag::App && pending + 1 < read {
                plan |= 1;
                stack[pending] = ExprId(hot.a);
                pending += 1;
                next = ExprId(hot.b);
                continue;
            } else {
                return None;
            };
            read -= 1;
            stack[read] = leaf;
            if pending == 0 {
                break;
            }
            pending -= 1;
            next = stack[pending];
        }

        // A push consumes one unread leaf and a reduction frees one
        // slot, so the output frontier never overtakes the input.
        let mut len = 0;
        while read < LEAVES {
            let mut expr = stack[read];
            read += 1;
            plan >>= 1;
            while plan & 1 != 0 {
                len -= 1;
                expr = self.mk_app(stack[len], expr);
                plan >>= 1;
            }
            stack[len] = expr;
            len += 1;
        }
        debug_assert_eq!(len, 1);
        debug_assert_eq!(plan, 0);
        Some(stack[0])
    }

    pub fn mk_app(&mut self, fn_id: ExprId, arg_id: ExprId) -> ExprId {
        self.mk_pair(BinaryExpr::App, fn_id, arg_id)
    }

    /// Intern `Lam` ignoring binder name and info for equality.
    pub fn mk_lam(
        &mut self,
        binder_name: NameId,
        domain_ty: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    ) -> ExprId {
        self.mk_pair(
            BinaryExpr::Lam(ColdBinder { name: binder_name, info: binder_info }),
            domain_ty,
            body,
        )
    }

    /// Intern `ForallE` ignoring binder name and info for equality.
    pub fn mk_forall(
        &mut self,
        binder_name: NameId,
        domain_ty: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    ) -> ExprId {
        self.mk_pair(
            BinaryExpr::Forall(ColdBinder { name: binder_name, info: binder_info }),
            domain_ty,
            body,
        )
    }

    pub fn mk_let(
        &mut self,
        _binder_name: NameId,
        ty: ExprId,
        value: ExprId,
        body: ExprId,
        non_dep: bool,
    ) -> ExprId {
        if ((ty.0 | value.0 | body.0) & SCRATCH_EXPR_BIT) == 0 {
            if let Some(id) = self.arena.lookup_let(ty, value, body, non_dep) {
                return id;
            }
        }
        let h = hash_expr_let(ty, value, body, non_dep);
        let exprs = &self.scratch_exprs;
        let vacancy = match self.scratch_table.find_or_slot(h, |s| {
            let e = exprs[s as usize];
            e.tag == ExprTag::LetE
                && e.a == ty.0
                && e.b == value.0
                && e.c == body.0
                && ((e.flags & expr_flags::NON_DEP_LET) != 0) == non_dep
        }) {
            Ok(id) => return id,
            Err(vacant) => vacant,
        };
        let t = self.child_hot(ty);
        let v = self.child_hot(value);
        let b = self.child_hot(body);
        let mut flags = (t.flags | v.flags | b.flags) & PROP_FLAGS;
        if non_dep {
            flags |= expr_flags::NON_DEP_LET;
        }
        let loose = t
            .loose_bvar_range
            .max(v.loose_bvar_range)
            .max(dec_loose(b.loose_bvar_range));
        self.push_scratch(
            vacancy,
            ExprHot {
                tag: ExprTag::LetE,
                flags,
                loose_bvar_range: loose,
                a: ty.0,
                b: value.0,
                c: body.0,
            },
        )
    }

    pub fn mk_nat(&mut self, val: NatVal) -> ExprId {
        match val {
            NatVal::Small(v) => self.mk_nat_u64(v),
            NatVal::Big(b) => self.mk_nat_big(&b),
        }
    }

    pub fn mk_nat_u64(&mut self, v: u64) -> ExprId {
        if let Some(id) = self.arena.lookup_nat_u64(v) {
            return id;
        }
        let lo = v as u32;
        let hi = (v >> 32) as u32;
        let h = hash_expr_nat_u64(v);
        let exprs = &self.scratch_exprs;
        let vacancy = match self.scratch_table.find_or_slot(h, |s| {
            let e = exprs[s as usize];
            e.tag == ExprTag::LitNat && e.c == 0 && e.a == lo && e.b == hi
        }) {
            Ok(id) => return id,
            Err(vacant) => vacant,
        };
        self.push_scratch(
            vacancy,
            ExprHot {
                tag: ExprTag::LitNat,
                flags: 0,
                loose_bvar_range: 0,
                a: lo,
                b: hi,
                c: 0,
            },
        )
    }

    pub fn mk_nat_big(&mut self, v: &BigUint) -> ExprId {
        if let Some(small) = v.to_u64() {
            return self.mk_nat_u64(small);
        }
        if let Some(id) = self.arena.lookup_nat_big(v) {
            return id;
        }
        let h = hash_expr_nat_big(v);
        let exprs = &self.scratch_exprs;
        let bignats = &self.scratch_cold_bignats;
        let vacancy = match self.scratch_table.find_or_slot(h, |s| {
            let e = exprs[s as usize];
            e.tag == ExprTag::LitNat && e.c != 0 && &bignats[(e.c - 1) as usize] == v
        }) {
            Ok(id) => return id,
            Err(vacant) => vacant,
        };
        let idx = self.scratch_cold_bignats.len() as u32;
        self.scratch_cold_bignats.push(v.clone());
        self.push_scratch(
            vacancy,
            ExprHot {
                tag: ExprTag::LitNat,
                flags: 0,
                loose_bvar_range: 0,
                a: 0,
                b: 0,
                c: idx + 1,
            },
        )
    }

    pub fn mk_str(&mut self, s: &str) -> ExprId {
        if let Some(id) = self.arena.lookup_str(s) {
            return id;
        }
        let h = hash_expr_str(s);
        let exprs = &self.scratch_exprs;
        let strings = &self.scratch_cold_strings;
        let vacancy = match self.scratch_table.find_or_slot(h, |slot_idx| {
            let e = exprs[slot_idx as usize];
            e.tag == ExprTag::LitStr && strings[e.a as usize].as_ref() == s
        }) {
            Ok(id) => return id,
            Err(vacant) => vacant,
        };
        let idx = self.scratch_cold_strings.len() as u32;
        self.scratch_cold_strings.push(s.into());
        self.push_scratch(
            vacancy,
            ExprHot {
                tag: ExprTag::LitStr,
                flags: 0,
                loose_bvar_range: 0,
                a: idx,
                b: 0,
                c: 0,
            },
        )
    }

    pub fn mk_proj(&mut self, struct_name: NameId, field_idx: u32, struct_expr: ExprId) -> ExprId {
        if (struct_name.0 as usize) < self.arena.names.len()
            && (struct_expr.0 & SCRATCH_EXPR_BIT) == 0
        {
            if let Some(id) = self.arena.lookup_proj(struct_name, field_idx, struct_expr) {
                return id;
            }
        }
        let h = hash_expr_u32_3(ExprTag::Proj, struct_name.0, field_idx, struct_expr.0);
        let exprs = &self.scratch_exprs;
        let vacancy = match self.scratch_table.find_or_slot(h, |s| {
            let e = exprs[s as usize];
            e.tag == ExprTag::Proj
                && e.a == struct_name.0
                && e.b == field_idx
                && e.c == struct_expr.0
        }) {
            Ok(id) => return id,
            Err(vacant) => vacant,
        };
        let s = self.child_hot(struct_expr);
        self.push_scratch(
            vacancy,
            ExprHot {
                tag: ExprTag::Proj,
                flags: s.flags & PROP_FLAGS,
                loose_bvar_range: s.loose_bvar_range,
                a: struct_name.0,
                b: field_idx,
                c: struct_expr.0,
            },
        )
    }

    pub fn mk_fvar(&mut self, fvar: FVarId) -> ExprId {
        let h = hash_expr_u32_1(ExprTag::FVar, fvar.0);
        let exprs = &self.scratch_exprs;
        let vacancy = match self.scratch_table.find_or_slot(h, |s| {
            let e = exprs[s as usize];
            e.tag == ExprTag::FVar && e.a == fvar.0
        }) {
            Ok(id) => return id,
            Err(vacant) => vacant,
        };
        self.push_scratch(
            vacancy,
            ExprHot {
                tag: ExprTag::FVar,
                flags: expr_flags::HAS_FVAR,
                loose_bvar_range: 0,
                a: fvar.0,
                b: 0,
                c: 0,
            },
        )
    }

    pub fn mk_mdata(&mut self, inner: ExprId) -> ExprId {
        if (inner.0 & SCRATCH_EXPR_BIT) == 0 {
            if let Some(id) = self.arena.lookup_mdata(inner) {
                return id;
            }
        }
        let h = hash_expr_u32_1(ExprTag::MData, inner.0);
        let exprs = &self.scratch_exprs;
        let vacancy = match self.scratch_table.find_or_slot(h, |s| {
            let e = exprs[s as usize];
            e.tag == ExprTag::MData && e.a == inner.0
        }) {
            Ok(id) => return id,
            Err(vacant) => vacant,
        };
        let e = self.child_hot(inner);
        self.push_scratch(
            vacancy,
            ExprHot {
                tag: ExprTag::MData,
                flags: e.flags & PROP_FLAGS,
                loose_bvar_range: e.loose_bvar_range,
                a: inner.0,
                b: 0,
                c: 0,
            },
        )
    }

    // -------------------------------------------------------------------------
    // Queries & Iterative, DAG-Memoized Term Operations
    // -------------------------------------------------------------------------

    /// Uniformly decode a `LitNat` across `GlobalArena` and scratch storage.
    #[inline]
    pub fn get_nat_val(&self, id: ExprId) -> Option<NatVal> {
        let hot = self.get_expr(id)?;
        if hot.tag != ExprTag::LitNat {
            return None;
        }
        if hot.c == 0 {
            Some(NatVal::Small(((hot.b as u64) << 32) | (hot.a as u64)))
        } else {
            self.get_bignat(id)
                .map(|b| NatVal::from_biguint(b.clone()))
        }
    }

    /// Iteratively strip outer `MData` wrappers.
    #[inline]
    pub fn strip_mdata(&self, mut expr: ExprId) -> ExprId {
        while let Some(hot) = self.get_expr(expr) {
            if hot.tag == ExprTag::MData {
                expr = ExprId(hot.a);
            } else {
                break;
            }
        }
        expr
    }

    /// Reconstruct a compound expression only if at least one child changed.
    #[inline]
    fn rebuild_compound(
        &mut self,
        orig: ExprId,
        hot: ExprHot,
        c0: ExprId,
        c1: ExprId,
        c2: ExprId,
    ) -> ExprId {
        match hot.tag {
            ExprTag::App => unreachable!("application rebuilt by its own continuation"),
            ExprTag::Lam => {
                if c0.0 == hot.a && c1.0 == hot.b {
                    orig
                } else {
                    let cb = self.get_binder(orig).unwrap_or(ColdBinder {
                        name: NameId::ANONYMOUS,
                        info: BinderInfo::Default,
                    });
                    self.mk_lam(cb.name, c0, c1, cb.info)
                }
            }
            ExprTag::ForallE => {
                if c0.0 == hot.a && c1.0 == hot.b {
                    orig
                } else {
                    let cb = self.get_binder(orig).unwrap_or(ColdBinder {
                        name: NameId::ANONYMOUS,
                        info: BinderInfo::Default,
                    });
                    self.mk_forall(cb.name, c0, c1, cb.info)
                }
            }
            ExprTag::LetE => {
                if c0.0 == hot.a && c1.0 == hot.b && c2.0 == hot.c {
                    orig
                } else {
                    let non_dep = (hot.flags & expr_flags::NON_DEP_LET) != 0;
                    self.mk_let(NameId::ANONYMOUS, c0, c1, c2, non_dep)
                }
            }
            ExprTag::Proj => {
                if c0.0 == hot.c {
                    orig
                } else {
                    self.mk_proj(NameId(hot.a), hot.b, c0)
                }
            }
            ExprTag::MData => {
                if c0.0 == hot.a {
                    orig
                } else {
                    self.mk_mdata(c0)
                }
            }
            ExprTag::BVar | ExprTag::Sort | ExprTag::Const | ExprTag::LitNat | ExprTag::LitStr | ExprTag::FVar => orig,
        }
    }

    /// Checked variant of [`Self::shift_bvars`] that returns `None` instead of panicking
    /// if any visited `ExprId` is out of bounds.
    pub fn try_shift_bvars(&mut self, expr: ExprId, delta: i32, cutoff: u32) -> Option<ExprId> {
        let root_hot = self.get_expr(expr)?;
        if delta == 0 {
            return Some(expr);
        }
        if root_hot.loose_bvar_range != u16::MAX && (root_hot.loose_bvar_range as u32) <= cutoff {
            return Some(expr);
        }
        if root_hot.tag == ExprTag::BVar {
            if root_hot.a >= cutoff {
                let shifted = u32::try_from((root_hot.a as i64) + (delta as i64)).ok()?;
                return Some(self.mk_bvar(shifted));
            }
            return Some(expr);
        }

        self.transform::<SUBST_VARS>(expr, cutoff, |pool, id, hot, depth| {
            if (hot.a as u64) < u64::from(cutoff) + u64::from(depth) {
                return Some(id);
            }
            let shifted = u32::try_from(i64::from(hot.a) + i64::from(delta)).ok()?;
            Some(pool.mk_bvar(shifted))
        })
    }

    /// Shift all loose `BVar(idx)` with `idx >= cutoff + depth` by `delta`.
    /// Iterative, DAG-memoized, with O(1) `loose_bvar_range` pruning.
    pub fn shift_bvars(&mut self, expr: ExprId, delta: i32, cutoff: u32) -> ExprId {
        if delta == 0 {
            return expr;
        }
        let root_hot = self.get_expr_hot(expr);
        if root_hot.loose_bvar_range != u16::MAX && (root_hot.loose_bvar_range as u32) <= cutoff {
            return expr;
        }
        if root_hot.tag == ExprTag::BVar {
            if root_hot.a >= cutoff {
                let shifted = u32::try_from((root_hot.a as i64) + (delta as i64))
                    .expect("shift_bvars: shifted index out of u32 bounds");
                return self.mk_bvar(shifted);
            }
            return expr;
        }

        self.transform::<SUBST_VARS>(expr, cutoff, |pool, id, hot, depth| {
            if (hot.a as u64) < u64::from(cutoff) + u64::from(depth) {
                return Some(id);
            }
            let shifted = u32::try_from(i64::from(hot.a) + i64::from(delta))
                .expect("shift_bvars: shifted index out of u32 bounds");
            Some(pool.mk_bvar(shifted))
        })
        .expect("ExprPool: invalid expression in depth traversal")
    }

    /// Lower all loose `BVar(k)` with `k >= 1` by `1` (`shift_bvars(expr, -1, 1)`).
    #[inline]
    pub fn lower_bvar0(&mut self, expr: ExprId) -> ExprId {
        self.shift_bvars(expr, -1, 1)
    }

    /// Checked variant of [`Self::instantiate_bvar0`] returning `None` if `body`, `subst`,
    /// or any traversed descendant `ExprId` is out of bounds.
    pub fn try_instantiate_bvar0(&mut self, body: ExprId, subst: ExprId) -> Option<ExprId> {
        let root_hot = self.get_expr(body)?;
        let subst_hot = self.get_expr(subst)?;
        if root_hot.loose_bvar_range == 0 {
            return Some(body);
        }
        if root_hot.tag == ExprTag::BVar {
            return Some(if root_hot.a == 0 {
                subst
            } else {
                self.mk_bvar(root_hot.a - 1)
            });
        }

        if root_hot.tag == ExprTag::App {
            if let Some(result) = self.instantiate_app(root_hot, &[subst]) {
                return Some(result);
            }
        }
        let subst_closed = subst_hot.loose_bvar_range == 0;
        let mut shifted_subst_cache: FxHashMap<u32, ExprId> = FxHashMap::default();
        self.transform::<SUBST_VARS>(body, 0, |pool, id, hot, depth| {
            Some(if hot.a < depth {
                id
            } else if hot.a > depth {
                pool.mk_bvar(hot.a - 1)
            } else if subst_closed || depth == 0 {
                subst
            } else if let Some(&cached) = shifted_subst_cache.get(&depth) {
                cached
            } else {
                let shifted = pool.try_shift_bvars(subst, depth as i32, 0)?;
                shifted_subst_cache.insert(depth, shifted);
                shifted
            })
        })
    }

    /// Checked variant of [`Self::instantiate_bvars`] returning `None` if `body`, any `args[i]`,
    /// or any traversed descendant `ExprId` is out of bounds.
    pub fn try_instantiate_bvars(&mut self, body: ExprId, args: &[ExprId]) -> Option<ExprId> {
        if args.is_empty() {
            self.get_expr(body)?;
            return Some(body);
        }
        if args.len() == 1 {
            return self.try_instantiate_bvar0(body, args[0]);
        }
        for &arg in args {
            self.get_expr(arg)?;
        }
        self.try_instantiate_from(body, args.len(), |i| Some(args[i]))
    }

    /// Substitution from a stable indexed environment. A missing value
    /// within the supplied range is an error only if the term needs it.
    /// Entries outside the range remain loose and are lowered as usual.
    pub(super) fn try_instantiate_from(
        &mut self,
        body: ExprId,
        len: usize,
        resolve: impl Fn(usize) -> Option<ExprId>,
    ) -> Option<ExprId> {
        let n_args = u32::try_from(len).ok()?;
        let root_hot = self.get_expr(body)?;
        if len == 0 || root_hot.loose_bvar_range == 0 {
            return Some(body);
        }
        if root_hot.tag == ExprTag::BVar {
            let idx = root_hot.a as usize;
            return Some(if idx < len {
                let arg = resolve(idx)?;
                self.get_expr(arg)?;
                arg
            } else {
                self.mk_bvar(root_hot.a - n_args)
            });
        }

        if root_hot.tag == ExprTag::App {
            if let Some(result) = self.map_app_vars(root_hot, |pool, id, index| {
                if index >= n_args {
                    return None;
                }
                let arg = resolve(index as usize)?;
                pool.get_expr(arg)?;
                (arg != id).then_some(arg)
            }) {
                return Some(result);
            }
        }
        self.instantiate_closure::<SUBST_VARS>(body, len, resolve, &[], &[])
    }

    /// A successful walk resolves every referenced capture. For immutable
    /// syntax the set depends only on the term and the environment length.
    /// No value or level handles are used to decide which slots are live.
    #[inline]
    pub(super) fn closure_slots(&self, body: ExprId, len: usize) -> Option<u32> {
        if body.0 & SCRATCH_EXPR_BIT != 0 {
            return None;
        }
        Some(self.closures.as_ref()?.find(body, len)?.live)
    }

    /// The resolver must be stable for a slot throughout this call. An
    /// incomplete walk never publishes a result or a partial usage mask.
    pub(super) fn try_instantiate_closure(
        &mut self,
        body: ExprId,
        len: usize,
        resolve: impl Fn(usize) -> Option<ExprId>,
        params: &[NameId],
        args: &[LevelId],
    ) -> Option<ExprId> {
        if params.is_empty() || args.is_empty() {
            return self.try_instantiate_from(body, len, resolve);
        }
        let arity = params.len();
        if len > 32 || arity > 8 || arity != args.len() {
            return self.instantiate_closure::<SUBST_CLOSURE>(body, len, resolve, params, args);
        }

        // Results are valid only while *both* expression and level IDs
        // remain stable. clear_scratch also clears the validity bitmap.
        let scope = self.levels.substitution_scope();
        let slot = ClosureResults::index(body);
        let bit = 1u64 << slot;
        if let Some(cache) = &mut self.closures {
            if !std::sync::Arc::ptr_eq(&cache.scope, scope) {
                cache.scope = scope.clone();
                cache.valid = 0;
            }
            if let Some(e) = cache.find(body, len) {
                if usize::from(e.arity) == arity
                    && e.params[..arity] == *params
                    && e.levels[..arity] == *args
                {
                    let mut mask = e.live;
                    while mask != 0 {
                        let i = mask.trailing_zeros() as usize;
                        if resolve(i) != Some(e.values[i]) {
                            break;
                        }
                        mask &= mask - 1;
                    }
                    if mask == 0 {
                        return Some(e.result);
                    }
                }
            }
        } else {
            self.closures = Some(ClosureResults {
                scope: scope.clone(),
                valid: 0,
                entries: vec![ClosureEntry::default(); ClosureResults::SLOTS].into_boxed_slice(),
            });
        }
        let mut live = 0u32;
        let mut values = [ExprId::INVALID; 32];
        let result = self.instantiate_closure::<SUBST_CLOSURE>(
            body,
            len,
            |i| {
                // Capture each referenced expression once, even if the same
                // variable occurs at several binder depths.
                if live & (1 << i) == 0 {
                    values[i] = resolve(i)?;
                    live |= 1 << i;
                }
                Some(values[i])
            },
            params,
            args,
        )?;
        let cache = self.closures.as_mut().expect("initialized closure cache");
        let e = &mut cache.entries[slot];
        e.body = body;
        e.len = len as u8;
        e.arity = arity as u8;
        e.params[..arity].copy_from_slice(params);
        e.levels[..arity].copy_from_slice(args);
        e.live = live;
        e.values = values;
        e.result = result;
        cache.valid |= bit;
        Some(result)
    }

    fn instantiate_closure<const MODE: u8>(
        &mut self,
        body: ExprId,
        len: usize,
        mut resolve: impl FnMut(usize) -> Option<ExprId>,
        params: &[NameId],
        args: &[LevelId],
    ) -> Option<ExprId> {
        let n_args = u32::try_from(len).ok()?;
        let mut shifted_arg_cache: FxHashMap<(usize, u32), ExprId> = FxHashMap::default();
        self.transform::<MODE>(body, 0, |pool, id, hot, depth| {
            if MODE == SUBST_CLOSURE && hot.tag != ExprTag::BVar {
                return Some(pool.subst_level_leaf(id, hot, params, args));
            }
            let Some(rel) = hot.a.checked_sub(depth) else {
                return Some(id);
            };
            let rel = rel as usize;
            if rel >= len {
                return Some(pool.mk_bvar(hot.a - n_args));
            }
            let arg = resolve(rel)?;
            let closed = pool.get_expr(arg)?.loose_bvar_range == 0;
            if depth == 0 || closed {
                return Some(arg);
            }
            if let Some(&cached) = shifted_arg_cache.get(&(rel, depth)) {
                return Some(cached);
            }
            let shifted = pool.try_shift_bvars(arg, depth as i32, 0)?;
            shifted_arg_cache.insert((rel, depth), shifted);
            Some(shifted)
        })
    }

    /// Substitute `BVar(0)` with `subst` and lower all higher loose `BVar`s by 1.
    /// Iterative, DAG-memoized, with O(1) `loose_bvar_range` pruning.
    pub fn instantiate_bvar0(&mut self, body: ExprId, subst: ExprId) -> ExprId {
        let root_hot = self.get_expr_hot(body);
        if root_hot.loose_bvar_range == 0 {
            return body;
        }
        if root_hot.tag == ExprTag::BVar {
            return if root_hot.a == 0 {
                subst
            } else {
                self.mk_bvar(root_hot.a - 1)
            };
        }

        if root_hot.tag == ExprTag::App {
            if let Some(result) = self.instantiate_app(root_hot, &[subst]) {
                return result;
            }
        }
        let subst_closed = self.get_expr_hot(subst).loose_bvar_range == 0;
        let mut shifted_subst_cache: FxHashMap<u32, ExprId> = FxHashMap::default();
        self.transform::<SUBST_VARS>(body, 0, |pool, id, hot, depth| {
            Some(if hot.a < depth {
                id
            } else if hot.a > depth {
                pool.mk_bvar(hot.a - 1)
            } else if subst_closed || depth == 0 {
                subst
            } else if let Some(&cached) = shifted_subst_cache.get(&depth) {
                cached
            } else {
                let shifted = pool.shift_bvars(subst, depth as i32, 0);
                shifted_subst_cache.insert(depth, shifted);
                shifted
            })
        })
        .expect("ExprPool: invalid expression in depth traversal")
    }

    /// Batch substitution for `#0 .. #(args.len() - 1)` (`#i -> args[i]`, `#m -> #(m - args.len())` for `m >= args.len()`).
    /// Iterative, DAG-memoized, with O(1) `loose_bvar_range` pruning.
    pub fn instantiate_bvars(&mut self, body: ExprId, args: &[ExprId]) -> ExprId {
        if args.len() > 1 && u32::try_from(args.len()).is_ok() {
            let hot = self.get_expr_hot(body);
            if hot.tag == ExprTag::App && hot.loose_bvar_range != 0 {
                if let Some(result) = self.instantiate_app(hot, args) {
                    return result;
                }
            }
        }
        if args.is_empty() {
            return body;
        }
        if args.len() == 1 {
            return self.instantiate_bvar0(body, args[0]);
        }
        self.instantiate_bvars_with(body, args.len(), |_, i| args[i])
    }

    /// Simultaneous substitution from a stable, indexed source. The resolver
    /// receives a de Bruijn index relative to the outermost binder. It may
    /// run a nested substitution using the pool's independent workspace.
    pub(super) fn instantiate_bvars_with(
        &mut self,
        body: ExprId,
        len: usize,
        mut resolve: impl FnMut(&mut Self, usize) -> ExprId,
    ) -> ExprId {
        if len == 0 {
            return body;
        }
        let n_args = u32::try_from(len).expect("instantiate_bvars: args exceeds u32::MAX");
        let root_hot = self.get_expr_hot(body);
        if root_hot.loose_bvar_range == 0 {
            return body;
        }
        if root_hot.tag == ExprTag::BVar {
            let idx = root_hot.a as usize;
            return if idx < len {
                resolve(self, idx)
            } else {
                self.mk_bvar(root_hot.a - n_args)
            };
        }

        // A short application with no intervening binder needs neither a
        // depth memo nor shifted arguments. The resolver is stable by index
        // and may cache a closed argument even if a later leaf falls back.
        if root_hot.tag == ExprTag::App {
            if let Some(result) = self.map_app_vars(root_hot, |pool, id, index| {
                if index >= n_args {
                    return None;
                }
                let arg = resolve(pool, index as usize);
                (arg != id).then_some(arg)
            }) {
                return result;
            }
        }

        let mut shifted_arg_cache: FxHashMap<(usize, u32), ExprId> = FxHashMap::default();
        self.transform::<SUBST_VARS>(body, 0, |pool, id, hot, depth| {
            let Some(rel) = hot.a.checked_sub(depth) else {
                return Some(id);
            };
            let rel = rel as usize;
            if rel >= len {
                return Some(pool.mk_bvar(hot.a - n_args));
            }
            let arg = resolve(pool, rel);
            if depth == 0 || pool.get_expr(arg)?.loose_bvar_range == 0 {
                return Some(arg);
            }
            if let Some(&cached) = shifted_arg_cache.get(&(rel, depth)) {
                return Some(cached);
            }
            let shifted = pool.shift_bvars(arg, depth as i32, 0);
            shifted_arg_cache.insert((rel, depth), shifted);
            Some(shifted)
        })
        .expect("ExprPool: invalid expression in depth traversal")
    }

    /// The local context stores FVars in introduction order. Unlike general
    /// substitutions these leaves cannot contain loose variables, so no
    /// shifting or reversed argument buffer is required.
    pub(super) fn instantiate_fvars(&mut self, body: ExprId, locals: &[ExprId]) -> ExprId {
        if locals.is_empty() {
            return body;
        }
        let n = u32::try_from(locals.len()).expect("too many locals");
        let root = self.get_expr_hot(body);
        if root.tag == ExprTag::App && root.loose_bvar_range != 0 {
            if let Some(result) = self.map_app_vars(root, |_, _, index| {
                let i = (n - 1).checked_sub(index)?;
                Some(locals[i as usize])
            }) {
                return result;
            }
        }
        self.transform::<SUBST_VARS>(body, 0, |pool, id, hot, depth| {
            let Some(rel) = hot.a.checked_sub(depth) else {
                return Some(id);
            };
            if rel >= n {
                return Some(pool.mk_bvar(hot.a - n));
            }
            let local = locals[(n - 1 - rel) as usize];
            debug_assert_eq!(pool.get_expr_hot(local).tag, ExprTag::FVar);
            Some(local)
        })
        .expect("ExprPool: invalid expression in local substitution")
    }

    /// Abstract free variable `fvar` to `BVar(depth)`.
    /// Iterative, DAG-memoized, with O(1) `HAS_FVAR` pruning.
    pub fn abstract_fvar(&mut self, expr: ExprId, fvar: FVarId) -> ExprId {
        let hot = self.get_expr_hot(expr);
        self.abstract_short_prefix(expr, hot, &[fvar])
    }

    /// Locals are ordered from outermost to innermost. Look up each
    /// scratch leaf once, even if several binders never occur. An older
    /// scratch node cannot contain a leaf allocated after it. Fall back
    /// to the ordinary traversal if any global FVar could be involved.
    pub(super) fn abstract_short_prefix(
        &mut self,
        expr: ExprId,
        hot: ExprHot,
        locals: &[FVarId],
    ) -> ExprId {
        if hot.flags & expr_flags::HAS_FVAR == 0 {
            return expr;
        }
        let mut floor = 0;
        if expr.0 & SCRATCH_EXPR_BIT != 0 && !self.global_capture {
            floor = u32::MAX;
            for &fv in locals {
                let hash = hash_expr_u32_1(ExprTag::FVar, fv.0);
                if let Ok(id) = self.scratch_table.find_or_slot(hash, |slot| {
                    let e = self.scratch_exprs[slot as usize];
                    e.tag == ExprTag::FVar && e.a == fv.0
                }) {
                    floor = floor.min(id.0);
                }
            }
            if expr.0 < floor {
                return expr;
            }
        }
        self.abstract_from(expr, hot, floor, |id| {
            locals.iter().rev().position(|&v| v == id).map(|i| i as u32)
        })
    }

    /// Abstract a fixed set of locals. The resolver returns each local's
    /// index at the root, before accounting for binders inside the term.
    pub(super) fn abstract_fvars_with(
        &mut self,
        expr: ExprId,
        hot: ExprHot,
        relative: impl Fn(FVarId) -> Option<u32>,
    ) -> ExprId {
        self.abstract_from(expr, hot, 0, relative)
    }

    fn abstract_from(
        &mut self,
        expr: ExprId,
        hot: ExprHot,
        floor: u32,
        relative: impl Fn(FVarId) -> Option<u32>,
    ) -> ExprId {
        if (hot.flags & expr_flags::HAS_FVAR) == 0 {
            return expr;
        }
        if hot.tag == ExprTag::FVar {
            return match relative(FVarId(hot.a)) {
                Some(index) => self.mk_bvar(index),
                None => expr,
            };
        }
        self.transform::<ABSTRACT_VARS>(expr, floor, |pool, id, hot, depth| {
            Some(match relative(FVarId(hot.a)) {
                Some(index) => pool.mk_bvar(depth + index),
                None => id,
            })
        })
        .expect("ExprPool: invalid expression in depth traversal")
    }

    /// Substitute universe parameters `params[i] -> args[i]` across `expr`.
    /// Iterative, DAG-memoized, with O(1) `HAS_LEVEL_PARAM` pruning.
    pub fn subst_levels(
        &mut self,
        expr: ExprId,
        params: &[NameId],
        args: &[LevelId],
    ) -> ExprId {
        if params.is_empty() || args.is_empty() {
            return expr;
        }
        let root_hot = self.get_expr_hot(expr);
        if (root_hot.flags & expr_flags::HAS_LEVEL_PARAM) == 0 {
            return expr;
        }
        match root_hot.tag {
            ExprTag::Sort => {
                let l = LevelId(root_hot.a);
                let nl = self.levels.instantiate_level_params(l, params, args);
                return if nl == l { expr } else { self.mk_sort(nl) };
            }
            ExprTag::Const => {
                return self.subst_const_levels(expr, NameId(root_hot.a), params, args);
            }
            ExprTag::BVar | ExprTag::App | ExprTag::Lam | ExprTag::ForallE | ExprTag::LetE | ExprTag::LitNat | ExprTag::LitStr | ExprTag::Proj | ExprTag::MData | ExprTag::FVar => {}
        }

        // Level parameters are independent of binder depth. Reuse the
        // ordinary substitution stack, with a single memo entry per ID
        // even for shared subtrees reached under different binders.
        self.transform::<SUBST_LEVELS>(expr, 0, |pool, id, hot, _| {
            Some(pool.subst_level_leaf(id, hot, params, args))
        })
        .expect("ExprPool: invalid expression in level substitution")
    }

    fn subst_level_leaf(
        &mut self,
        id: ExprId,
        hot: ExprHot,
        params: &[NameId],
        args: &[LevelId],
    ) -> ExprId {
        if hot.tag == ExprTag::Sort {
            let l = LevelId(hot.a);
            let nl = self.levels.instantiate_level_params(l, params, args);
            if nl == l { id } else { self.mk_sort(nl) }
        } else {
            debug_assert_eq!(hot.tag, ExprTag::Const);
            self.subst_const_levels(id, NameId(hot.a), params, args)
        }
    }

    // Only a leaf transformation can start a nested shift. Keep the
    // suspended traversal outside the pool until it returns, even on error.
    #[inline]
    fn transform<const MODE: u8>(
        &mut self,
        root: ExprId,
        cutoff: u32,
        leaf: impl FnMut(&mut Self, ExprId, ExprHot, u32) -> Option<ExprId>,
    ) -> Option<ExprId> {
        let mut work = self.depth_workspaces.pop().unwrap_or_default();
        let result = work.walk::<MODE>(self, root, cutoff, leaf);
        self.recycle_depth_workspace(work);
        result
    }

    fn recycle_depth_workspace(&mut self, mut work: DepthWorkspace) {
        // A nested shift uses its own buffers. Drop oversized stacks, also
        // on early exits with partially evaluated children.
        if self.depth_workspaces.len() < 2 {
            work.direct.clear();
            retain_transform_buffers(&mut work.memo, &mut work.stack);
            self.depth_workspaces.push(work);
        }
    }

    fn subst_const_levels(
        &mut self,
        orig: ExprId,
        name: NameId,
        params: &[NameId],
        args: &[LevelId],
    ) -> ExprId {
        let hot = self.get_expr_hot(orig);
        debug_assert_eq!(hot.tag, ExprTag::Const);
        let start = hot.b as usize;
        let len = hot.c as usize;
        // Borrow the cold level slice independently of the mutable LevelPool.
        // Most constants have very few universes: avoid both copying the old
        // list onto the heap and allocating a second Vec for its replacement.
        let old_levels = if (orig.0 & SCRATCH_EXPR_BIT) == 0 {
            &self.arena.cold_levels[start..start + len]
        } else {
            &self.scratch_cold_levels[start..start + len]
        };
        let mut inline = [LevelId::ZERO; 8];
        let mut heap = Vec::new();
        let new_levels = if len <= inline.len() {
            &mut inline[..len]
        } else {
            heap.resize(len, LevelId::ZERO);
            &mut heap[..]
        };
        let mut changed = false;
        for (&l, out) in old_levels.iter().zip(new_levels.iter_mut()) {
            let nl = self.levels.instantiate_level_params(l, params, args);
            if nl != l {
                changed = true;
            }
            *out = nl;
        }
        if !changed {
            orig
        } else {
            self.mk_const(name, new_levels)
        }
    }
}

// Most substitutions touch only a few compound nodes. Keep the first
// two results in each pair of slots. A slot is never evicted, so a stale
// generation in either probe proves the key cannot have spilled.
#[derive(Debug)]
struct DirectResults {
    slots: Box<[(u32, ExprId, u32, ExprId); 128]>,
    generation: u32,
}

impl Default for DirectResults {
    fn default() -> Self {
        Self {
            slots: Box::new([(0, ExprId::INVALID, 0, ExprId::INVALID); 128]),
            generation: 1,
        }
    }
}

impl DirectResults {
    #[inline]
    fn index(id: ExprId, depth: u32) -> usize {
        // Mix the scratch bit and depth into the index. All hits still
        // compare the full ID and depth, including saturated binder ranges.
        (id.0.wrapping_mul(0x9e37_79b9).wrapping_add(depth.wrapping_mul(0x85eb_ca6b)) >> 25) as usize
    }

    #[inline]
    fn clear(&mut self) {
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            for entry in self.slots.iter_mut() {
                entry.0 = 0;
            }
            self.generation = 1;
        }
    }
}

#[derive(Debug, Default)]
struct DepthWorkspace {
    direct: DirectResults,
    memo: FxHashMap<(ExprId, u32), ExprId>,
    stack: Vec<DepthTask>,
}

fn retain_transform_buffers<K, T>(memo: &mut FxHashMap<K, ExprId>, stack: &mut Vec<T>)
where
    K: Eq + Hash,
{
    if memo.capacity() > 4096 {
        *memo = FxHashMap::default();
    } else {
        memo.clear();
    }
    if stack.capacity() > 1024 {
        *stack = Vec::new();
    } else {
        stack.clear();
    }
}

// A reservation fits in the padding before the first expression ID.
#[derive(Clone, Copy, Debug)]
struct DepthSlot(u8);

impl DepthSlot {
    const SPILL: Self = Self(u8::MAX);
}

#[derive(Debug)]
#[repr(u8)]
enum DepthTask {
    AppFn(DepthSlot, ExprId, ExprId, ExprId),
    AppArg(DepthSlot, ExprId, ExprId, ExprId),
    First(DepthSlot, ExprId),
    Second(DepthSlot, ExprId, ExprId),
    LetBody(DepthSlot, ExprId, ExprId, ExprId),
}

// Keep the traversal specialized for each operation. Only closure
// readback transforms both bound variables and universe levels.
const SUBST_VARS: u8 = 0;
const ABSTRACT_VARS: u8 = 1;
const SUBST_LEVELS: u8 = 2;
const SUBST_CLOSURE: u8 = 3;

impl DepthWorkspace {
    // Reserve a direct slot before visiting children. Nested traversals have
    // independent workspaces. An unfinished entry is never a usable result.
    // Both completed and unfinished entries expire on every return path.
    #[inline]
    fn probe(&mut self, id: ExprId, depth: u32) -> Result<ExprId, DepthSlot> {
        let first = DirectResults::index(id, depth);
        for index in [first, first ^ 1] {
            let slot = &mut self.direct.slots[index];
            if slot.0 != self.direct.generation {
                *slot = (self.direct.generation, id, depth, ExprId::INVALID);
                return Err(DepthSlot(index as u8));
            }
            if slot.1 == id && slot.2 == depth {
                return Ok(slot.3);
            }
        }
        self.memo.get(&(id, depth)).copied().ok_or(DepthSlot::SPILL)
    }

    #[inline]
    fn complete(&mut self, slot: DepthSlot, id: ExprId, depth: u32, value: ExprId) {
        if slot.0 == DepthSlot::SPILL.0 {
            self.memo.insert((id, depth), value);
        } else {
            let entry = &mut self.direct.slots[slot.0 as usize];
            debug_assert_eq!((entry.0, entry.1, entry.3), (self.direct.generation, id, ExprId::INVALID));
            entry.3 = value;
        }
    }

    // Carry one result directly into its parent's frame. Children are visited
    // in syntax order. Depth changes only across a binder's body edge, and
    // is restored before recording the parent's (ID, depth) memo entry.
    fn walk<'a, const MODE: u8>(
        &mut self,
        pool: &mut ExprPool<'a>,
        mut id: ExprId,
        cutoff: u32,
        mut leaf: impl FnMut(&mut ExprPool<'a>, ExprId, ExprHot, u32) -> Option<ExprId>,
    ) -> Option<ExprId> {
        let variable = if MODE == ABSTRACT_VARS { ExprTag::FVar } else { ExprTag::BVar };
        let levels = MODE == SUBST_LEVELS || MODE == SUBST_CLOSURE;
        // When no variable can be substituted, only the universe pass
        // remains. Share its result across depths, including in shared
        // subtrees reached through different numbers of binders.
        let memo_depth = |hot: ExprHot, depth: u32| {
            if MODE == SUBST_CLOSURE && hot.loose_bvar_range != u16::MAX
                && u32::from(hot.loose_bvar_range) <= depth
            {
                u32::MAX
            } else {
                depth
            }
        };
        let mut depth = 0u32;
        'visit: loop {
            let hot = pool.get_expr(id)?;
            let unchanged = if MODE == SUBST_LEVELS {
                hot.flags & expr_flags::HAS_LEVEL_PARAM == 0
            } else if MODE == ABSTRACT_VARS {
                id.0 < cutoff || hot.flags & expr_flags::HAS_FVAR == 0
            } else {
                hot.loose_bvar_range != u16::MAX
                    && u32::from(hot.loose_bvar_range) <= cutoff.saturating_add(depth)
                    && (!levels || hot.flags & expr_flags::HAS_LEVEL_PARAM == 0)
            };
            let mut value = if unchanged {
                id
            } else if MODE != SUBST_LEVELS && hot.tag == variable {
                leaf(pool, id, hot, depth)?
            } else {
                let at = memo_depth(hot, depth);
                match self.probe(id, at) {
                    Ok(ExprId::INVALID) => return None,
                    Ok(cached) => cached,
                    Err(slot) => match hot.tag {
                        ExprTag::App => {
                            self.stack.push(DepthTask::AppFn(slot, id, ExprId(hot.a), ExprId(hot.b)));
                            id = ExprId(hot.a);
                            continue;
                        }
                        ExprTag::Lam | ExprTag::ForallE | ExprTag::LetE
                        | ExprTag::Proj | ExprTag::MData => {
                            self.stack.push(DepthTask::First(slot, id));
                            id = ExprId(if hot.tag == ExprTag::Proj { hot.c } else { hot.a });
                            continue;
                        }
                        ExprTag::BVar | ExprTag::FVar | ExprTag::Sort | ExprTag::Const
                        | ExprTag::LitNat | ExprTag::LitStr => {
                            let result = if levels && matches!(hot.tag, ExprTag::Sort | ExprTag::Const) {
                                leaf(pool, id, hot, depth)?
                            } else {
                                id
                            };
                            self.complete(slot, id, at, result);
                            result
                        }
                    },
                }
            };

            while let Some(frame) = self.stack.last_mut() {
                let (slot, orig, hot, c0, c1, c2) = match *frame {
                    DepthTask::AppFn(slot, orig, fun, arg) => {
                        // Retain a candidate for identity only if the function
                        // survived. Both continuations fit in a LetBody frame.
                        let keep = if value == fun { arg } else { ExprId::INVALID };
                        *frame = DepthTask::AppArg(slot, orig, value, keep);
                        id = arg;
                        continue 'visit;
                    }
                    DepthTask::AppArg(slot, orig, fun, keep) => {
                        self.stack.pop();
                        value = if keep != ExprId::INVALID && value == keep {
                            orig
                        } else {
                            pool.mk_app(fun, value)
                        };
                        // Only fused universe substitution can use the
                        // depth-independent key for an application.
                        let at = if MODE == SUBST_CLOSURE && slot.0 == DepthSlot::SPILL.0 {
                            memo_depth(pool.get_expr_hot(orig), depth)
                        } else {
                            depth
                        };
                        self.complete(slot, orig, at, value);
                        continue;
                    }
                    DepthTask::First(slot, orig) => {
                        let hot = pool.get_expr_hot(orig);
                        if !matches!(hot.tag, ExprTag::Proj | ExprTag::MData) {
                            if MODE != SUBST_LEVELS && hot.tag != ExprTag::LetE {
                                depth = depth.checked_add(1).expect("binder depth overflow");
                            }
                            *frame = DepthTask::Second(slot, orig, value);
                            id = ExprId(hot.b);
                            continue 'visit;
                        }
                        (slot, orig, hot, value, ExprId::INVALID, ExprId::INVALID)
                    }
                    DepthTask::Second(slot, orig, first) => {
                        let hot = pool.get_expr_hot(orig);
                        if hot.tag == ExprTag::LetE {
                            *frame = DepthTask::LetBody(slot, orig, first, value);
                            if MODE != SUBST_LEVELS {
                                depth = depth.checked_add(1).expect("binder depth overflow");
                            }
                            id = ExprId(hot.c);
                            continue 'visit;
                        }
                        if MODE != SUBST_LEVELS {
                            depth -= 1;
                        }
                        (slot, orig, hot, first, value, ExprId::INVALID)
                    }
                    DepthTask::LetBody(slot, orig, ty, val) => {
                        if MODE != SUBST_LEVELS {
                            depth -= 1;
                        }
                        (slot, orig, pool.get_expr_hot(orig), ty, val, value)
                    }
                };
                self.stack.pop();
                value = pool.rebuild_compound(orig, hot, c0, c1, c2);
                self.complete(slot, orig, memo_depth(hot, depth), value);
            }
            debug_assert_eq!(depth, 0);
            return Some(value);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{KernelEnv, TcState};
    use crate::types::{Decl, DefinitionSafety, ReducibilityHints};

    #[test]
    fn application_cache_is_bound_to_its_original_arena() {
        let mut a = GlobalArena::new();
        let mut b = GlobalArena::new();
        let af = a.intern_bvar(0);
        let aa = a.intern_bvar(1);
        let bf = b.intern_bvar(0);
        let ba = b.intern_bvar(1);
        assert_eq!((af, aa), (bf, ba));
        b.intern_bvar(2);
        let ax = a.intern_app(af, aa);
        let bx = b.intern_app(bf, ba);
        assert_ne!(ax, bx);
        let mut ap = ExprPool::new(&a);
        let mut bp = ExprPool::new(&b);
        for _ in 0..3 {
            assert!(std::ptr::eq(ap.arena(), &a));
            assert!(std::ptr::eq(bp.arena(), &b));
            assert_eq!(ap.mk_app(af, aa), ax);
            assert_eq!(bp.mk_app(bf, ba), bx);
            ap.clear_scratch();
            bp.clear_scratch();
        }
    }

    #[test]
    fn application_substitution_replays_both_orders_and_bounds_shared_visits() {
        let mut arena = GlobalArena::new();
        let x = arena.intern_bvar(0);
        let y = arena.intern_bvar(1);
        let xy = arena.intern_app(x, y);
        let mut pool = ExprPool::new(&arena);
        let a = pool.mk_bvar(3);
        let b = pool.mk_sort(LevelId::ZERO);
        for reverse in [false, true] {
            let mut body = xy;
            let mut expected = pool.mk_app(a, b);
            for leaves in 3..=17 {
                if reverse {
                    body = pool.mk_app(y, body);
                    expected = pool.mk_app(b, expected);
                } else {
                    body = pool.mk_app(body, x);
                    expected = pool.mk_app(expected, a);
                }
                let root = pool.get_expr_hot(body);
                let fast = pool.instantiate_app(root, &[a, b]);
                assert_eq!(fast, (leaves <= 16).then_some(expected));
                assert_eq!(pool.instantiate_bvars(body, &[a, b]), expected);
                assert_eq!(pool.try_instantiate_bvars(body, &[a, b]), Some(expected));
            }
        }
        let mut dag = x;
        let mut expected = b;
        for _ in 0..256 {
            dag = pool.mk_app(dag, dag);
            expected = pool.mk_app(expected, expected);
        }
        assert_eq!(pool.instantiate_app(pool.get_expr_hot(dag), &[b]), None);
        assert_eq!(pool.try_instantiate_bvar0(dag, b), Some(expected));
        assert_eq!(pool.instantiate_bvar0(dag, b), expected);
    }

    #[test]
    fn application_replay_keeps_unread_leaves_on_mixed_branch_shapes() {
        let mut arena = GlobalArena::new();
        let x = arena.intern_bvar(0);
        let y = arena.intern_bvar(1);
        let mut pool = ExprPool::new(&arena);
        let a = pool.mk_bvar(8);
        let b = pool.mk_sort(LevelId::ZERO);
        // Build every binary shape through eight leaves. Form expected
        // results bottom up, without using substitution or replay.
        let mut shapes = vec![Vec::new(), vec![(x, a)]];
        for n in 2..=8 {
            let mut level = Vec::new();
            for split in 1..n {
                for &(left, l) in &shapes[split] {
                    for &(right, r) in &shapes[n - split] {
                        let (right, r) = if n - split == 1 { (y, b) } else { (right, r) };
                        let root = pool.mk_app(left, right);
                        let expected = pool.mk_app(l, r);
                        let hot = pool.get_expr_hot(root);
                        assert_eq!(pool.instantiate_app(hot, &[a, b]), Some(expected));
                        level.push((root, expected));
                    }
                }
            }
            shapes.push(level);
        }
        assert_eq!(shapes[8].len(), 429);
        for &(tree, result) in &shapes[8] {
            let doubled = pool.mk_app(tree, tree);
            let expected = pool.mk_app(result, result);
            assert_eq!(pool.instantiate_app(pool.get_expr_hot(doubled), &[a, b]), Some(expected));
        }
    }

    #[test]
    fn application_plan_falls_back_before_allocating_and_keeps_checked_errors() {
        let mut arena = GlobalArena::new();
        let x = arena.intern_bvar(0);
        let y = arena.intern_bvar(1);
        let z = arena.intern_bvar(2);
        let ty = arena.intern_sort(LevelId::ZERO);
        let lambda = arena.intern_lam(NameId::ANONYMOUS, ty, y, BinderInfo::Default);
        let pair = arena.intern_app(x, x);
        let body = arena.intern_app(lambda, pair);
        let mut invalid = arena.get_expr(pair);
        invalid.a = ExprId::INVALID.0;
        let bad = ExprId(arena.expr_hot.len() as u32);
        arena.expr_hot.push(invalid);
        let mut pool = ExprPool::new(&arena);
        let root = pool.get_expr_hot(body);
        assert_eq!(pool.instantiate_app(root, &[y]), None);
        assert_eq!(pool.scratch_len(), 0);
        assert_eq!(pool.try_instantiate_bvar0(bad, ty), None);
        assert_eq!(pool.try_instantiate_bvars(pair, &[ty, ExprId::INVALID]), None);
        assert_eq!(pool.instantiate_bvar0(pair, x), pair);
        let result = pool.try_instantiate_bvar0(body, y).unwrap();
        let shifted = pool.mk_lam(NameId::ANONYMOUS, ty, z, BinderInfo::Default);
        let yy = pool.mk_app(y, y);
        assert_eq!(result, pool.mk_app(shifted, yy));
        let higher = pool.mk_app(z, x);
        let lowered = pool.mk_app(x, ty);
        assert_eq!(pool.instantiate_bvars(higher, &[ty, y]), lowered);
    }

    #[test]
    fn scratch_hash_collisions_sparse_ids_and_epoch_wrap() {
        let mut table = ScratchInternTable::default();
        // Identical low 32 bits, distinct upper halves, wrapped clusters,
        // and IDs separated by implicit pairs through several resizes.
        for _ in 0..2 {
            for i in 0..170 {
                let id = i * 5;
                let hash = ((id as u64) << 32) | u32::MAX as u64;
                let slot = table.find_or_slot(hash, |s| s == id).unwrap_err();
                table.insert_at(slot, id);
            }
            for i in 0..170 {
                let id = i * 5;
                assert_eq!(table.find_or_slot(u64::MAX, |s| s == id).ok(),
                           Some(ExprId(SCRATCH_EXPR_BIT | id)));
            }
            table.clear_o1(850);
            assert!(table.find_or_slot(u64::MAX, |_| panic!("stale ID")).is_err());
        }
        table.base = SCRATCH_EXPR_BIT;
        let last = MAX_SCRATCH_EXPR_IDX as u32 - 1;
        let vacant = table.find_or_slot(3, |_| true).unwrap_err();
        table.insert_at(vacant, last);
        assert_eq!(table.find_or_slot(3, |id| id == last).ok(),
                   Some(ExprId(last | SCRATCH_EXPR_BIT)));
        table.clear_o1(MAX_SCRATCH_EXPR_IDX);
        assert_eq!(table.base, 1);
        assert!(table.find_or_slot(3, |_| panic!("wrapped ID")).is_err());
    }

    #[test]
    fn pending_and_local_applications_preserve_order_and_binder_depth() {
        let a = GlobalArena::new();
        let mut pool = ExprPool::new(&a);
        let x = pool.mk_bvar(0);
        let y = pool.mk_bvar(1);
        let z = pool.mk_bvar(2);
        let u = pool.mk_fvar(FVarId(1));
        let v = pool.mk_fvar(FVarId(2));
        let xy = pool.mk_app(x, y);
        let vu = pool.mk_app(v, u);
        let both = pool.mk_app(xy, x);
        let expected = pool.mk_app(vu, v);
        assert_eq!(pool.instantiate_fvars(both, &[u, v]), expected);
        assert_eq!(pool.instantiate_bvars_with(both, 2, |_, i| [v, u][i]), expected);

        // Plan the right leaf first, then fall back on the left binder.
        // An open argument must be shifted under the binder only.
        let lam = pool.mk_lam(NameId::ANONYMOUS, y, y, BinderInfo::Default);
        let body = pool.mk_app(lam, x);
        let shifted = pool.mk_lam(NameId::ANONYMOUS, u, z, BinderInfo::Default);
        let expected = pool.mk_app(shifted, y);
        assert_eq!(pool.instantiate_bvars_with(body, 2, |_, i| [y, u][i]), expected);
        let closed = pool.mk_lam(NameId::ANONYMOUS, u, v, BinderInfo::Default);
        let expected = pool.mk_app(closed, v);
        assert_eq!(pool.instantiate_fvars(body, &[u, v]), expected);
    }

    #[test]
    fn scratch_growth_preserves_cold_payloads_and_binder_identity() {
        let arena = GlobalArena::new();
        let mut pool = ExprPool::new(&arena);
        let name = NameId::ANONYMOUS;
        let v = pool.mk_bvar(0);
        let text = pool.mk_str("abc");
        let big = BigUint::from(1u32) << 160usize;
        let nat = pool.mk_nat_big(&big);
        let levels = [LevelId::ZERO; 3];
        let c = pool.mk_const(name, &levels);
        let app = pool.mk_app(c, v);
        let lam = pool.mk_lam(name, c, app, BinderInfo::Default);
        let term = pool.mk_let(name, c, lam, app, false);
        for i in 0..1024 {
            pool.mk_nat_u64(i);
        }
        assert_eq!(text, pool.mk_str("abc"));
        assert_eq!(nat, pool.mk_nat_big(&big));
        assert_eq!(c, pool.mk_const(name, &levels));
        assert_eq!(app, pool.mk_app(c, v));
        assert_eq!(lam, pool.mk_lam(name, c, app, BinderInfo::Implicit));
        assert_eq!(term, pool.mk_let(name, c, lam, app, false));
        assert_ne!(term, pool.mk_let(name, c, lam, app, true));
    }

    #[test]
    fn abstraction_floor_handles_global_captures_and_scratch_reuse() {
        let mut arena = GlobalArena::new();
        let fv = FVarId(17);
        let global = arena.intern_fvar(fv);
        let mut pool = ExprPool::new(&arena);
        let name = NameId::ANONYMOUS;
        for kind in 0..6 {
            pool.clear_scratch();
            let outer = pool.mk_fvar(FVarId(42));
            let old = match kind {
                0 => pool.mk_app(global, outer),
                1 => pool.mk_lam(name, outer, global, BinderInfo::Default),
                2 => pool.mk_forall(name, global, outer, BinderInfo::Default),
                3 => pool.mk_let(name, outer, global, outer, false),
                4 => pool.mk_proj(name, 0, global),
                _ => pool.mk_mdata(global),
            };
            // This global occurrence predates the matching scratch leaf.
            // A scratch-only age test would incorrectly skip it.
            let local = pool.mk_fvar(fv);
            let pair = pool.mk_app(old, local);
            for term in [global, old, pair] {
                let hot = pool.get_expr_hot(term);
                let expected = pool.abstract_fvars_with(term, hot, |id| (id == fv).then_some(0));
                assert_ne!(expected, term);
                assert_eq!(pool.abstract_fvar(term, fv), expected);
            }
        }
        pool.clear_scratch();
        let before = pool.mk_fvar(FVarId(91));
        let inner = pool.mk_fvar(FVarId(77));
        let outer = pool.mk_fvar(fv);
        let pair = pool.mk_app(outer, inner);
        let nested = pool.mk_lam(name, before, pair, BinderInfo::Default);
        let ids = [fv, FVarId(50), FVarId(77)];
        for n in 100..500 {
            pool.mk_fvar(FVarId(n));
        }
        let hot = pool.get_expr_hot(nested);
        let result = pool.abstract_short_prefix(nested, hot, &ids);
        let a = pool.mk_bvar(3);
        let b = pool.mk_bvar(1);
        let body = pool.mk_app(a, b);
        assert_eq!(result, pool.mk_lam(name, before, body, BinderInfo::Default));
        assert_eq!(pool.abstract_fvar(nested, FVarId(50)), nested);
    }

    #[test]
    fn scratch_pairs_share_only_matching_nodes_until_reset() {
        let mut arena = GlobalArena::new();
        let base = arena.intern_bvar(0);
        let global = arena.intern_app(base, base);
        let mut pool = ExprPool::new(&arena);
        for round in 0..3 {
            let mut tail = pool.mk_bvar(1 + round);
            let mut expected = Vec::new();
            for i in 0..512 {
                let next = match i % 3 {
                    0 => pool.mk_app(base, tail),
                    1 => pool.mk_lam(NameId::ANONYMOUS, tail, base, BinderInfo::Implicit),
                    _ => pool.mk_forall(NameId::ANONYMOUS, base, tail, BinderInfo::Default),
                };
                assert_eq!(next.0, tail.0 + 1);
                expected.push((i, tail, next));
                tail = next;
            }
            assert_eq!(pool.scratch_table.len, 1);
            for i in 0..1024 {
                let n = pool.mk_nat_u64(i);
                assert_eq!(pool.mk_app(n, n).0, n.0 + 1);
            }
            for (i, old, next) in expected {
                let app = pool.mk_app(base, old);
                let lam = pool.mk_lam(NameId::ANONYMOUS, old, base, BinderInfo::Default);
                let pi = pool.mk_forall(NameId::ANONYMOUS, base, old, BinderInfo::Implicit);
                assert_eq!([app, lam, pi][i % 3], next);
                assert!(app != lam && lam != pi && app != pi);
                assert_eq!(pool.mk_app(base, base), global);
                assert_eq!(pool.mk_app(base, old), app);
            }
            pool.clear_scratch();
        }
    }

    #[test]
    fn global_app_cache_checks_full_keys_and_survives_scratch_reset() {
        let mut arena = GlobalArena::new();
        let f = arena.intern_bvar(0);
        let apps: Vec<_> = (0..1024).map(|i| {
            let arg = arena.intern_nat_u64(i);
            (arg, arena.intern_app(f, arg))
        }).collect();
        let mut pool = ExprPool::new(&arena);
        // More keys than slots guarantees collisions. Repeated mixed-order
        // queries must return exact global IDs, including after scratch resets.
        for round in 0..3 {
            for i in 0..apps.len() {
                let (arg, expected) = apps[(i * 173 + round) % apps.len()];
                assert_eq!(pool.mk_app(f, arg), expected);
                assert_eq!(pool.mk_app(f, arg), expected);
            }
            pool.clear_scratch();
        }
        assert_eq!(pool.scratch_len(), 0);
    }

    #[test]
    fn expr_store_dispatch_global_and_scratch() {
        let mut arena = GlobalArena::new();
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let nf = arena.intern_name_str(NameId::ANONYMOUS, "f");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let g_const = arena.intern_const(nf, &[lu]);
        let huge = BigUint::parse_bytes(b"9999999999999999999999999999", 10).unwrap();
        let g_big = arena.intern_nat_big(&huge);
        let g_str = arena.intern_str("global_s");
        let prop = arena.intern_sort(LevelId::ZERO);
        let b0 = arena.intern_bvar(0);
        let g_lam = arena.intern_lam(nu, prop, b0, BinderInfo::Implicit);

        assert!(ExprStore::get_expr(&arena, g_const).is_some());
        assert_eq!(ExprStore::get_const_levels(&arena, g_const), Some(&[lu][..]));
        assert_eq!(ExprStore::get_bignat(&arena, g_big), Some(&huge));
        assert_eq!(ExprStore::get_str(&arena, g_str), Some("global_s"));
        assert_eq!(
            ExprStore::get_binder(&arena, g_lam),
            Some(ColdBinder {
                name: nu,
                info: BinderInfo::Implicit
            })
        );

        let mut pool = ExprPool::new(&arena);
        let nv = arena.lookup_name_str(NameId::ANONYMOUS, "u").unwrap();
        let l_succ = pool.levels.mk_succ(lu);
        let s_const = pool.mk_const(nf, &[l_succ]);
        assert_ne!(s_const.0 & SCRATCH_EXPR_BIT, 0);
        assert_eq!(pool.get_const_levels(s_const), Some(&[l_succ][..]));
        assert_eq!(pool.get_const_levels(g_const), Some(&[lu][..]));
        assert_eq!(pool.get_level(l_succ), Some(LevelNode::Succ(lu)));
        // GlobalArena cannot see scratch IDs
        assert_eq!(ExprStore::get_expr(&arena, s_const), None);

        let huge2 = BigUint::parse_bytes(b"123456789012345678901234567890", 10).unwrap();
        let s_big = pool.mk_nat(NatVal::Big(huge2.clone()));
        assert_eq!(pool.get_bignat(s_big), Some(&huge2));
        assert_eq!(pool.get_nat_val(s_big), Some(NatVal::Big(huge2)));
        assert_eq!(pool.get_nat_val(g_big), Some(NatVal::Big(huge)));

        let s_small = pool.mk_nat(NatVal::Big(BigUint::from(42u64)));
        assert_eq!(pool.get_nat_val(s_small), Some(NatVal::Small(42)));
        assert_eq!(pool.get_bignat(s_small), None);

        let s_str = pool.mk_str("scratch_s");
        assert_eq!(pool.get_str(s_str), Some("scratch_s"));
        assert_eq!(pool.get_str(g_str), Some("global_s"));

        assert_eq!(pool.mk_lam(nv, prop, b0, BinderInfo::StrictImplicit), g_lam);

        let b1 = pool.mk_bvar(1);
        let s_lam = pool.mk_lam(nv, prop, b1, BinderInfo::StrictImplicit);
        assert_eq!(
            pool.get_binder(s_lam),
            Some(ColdBinder {
                name: nv,
                info: BinderInfo::StrictImplicit
            })
        );
        // Hash-consing in scratch ignores binder name & info.
        let s_lam2 = pool.mk_lam(NameId::ANONYMOUS, prop, b1, BinderInfo::Default);
        assert_eq!(s_lam, s_lam2);
    }

    #[test]
    fn transform_workspaces_isolate_nested_shifts_and_reused_scratch_ids() {
        let mut arena = GlobalArena::new();
        let u = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(u));
        let sort_u = arena.intern_sort(lu);
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);
        let body = arena.intern_lam(NameId::ANONYMOUS, sort_u, b1, BinderInfo::Default);
        let mut pool = ExprPool::new(&arena);
        for round in 0..4 {
            pool.clear_scratch();
            let fv = pool.mk_fvar(FVarId(round));
            let arg = pool.mk_app(fv, b0);
            // The outer substitution must keep its memo while shifting an open
            // compound argument under the lambda in a second workspace.
            let result = pool.instantiate_bvar0(body, arg);
            let shifted = pool.mk_app(fv, b1);
            assert_eq!(result, pool.mk_lam(NameId::ANONYMOUS, sort_u, shifted, BinderInfo::Default));
            let batch = pool.instantiate_bvars(body, &[arg, b0]);
            assert_eq!(batch, result);
            let level = pool.levels.mk_const(round + 1);
            let specialized = pool.subst_levels(result, &[u], &[level]);
            let sort = pool.mk_sort(level);
            assert_eq!(specialized, pool.mk_lam(NameId::ANONYMOUS, sort, shifted, BinderInfo::Default));
            let abstracted = pool.abstract_fvar(shifted, FVarId(round));
            assert_eq!(abstracted, pool.mk_app(b0, b1));
            assert!(pool.depth_workspaces.iter().all(|w| {
                w.memo.is_empty() && w.stack.is_empty()
            }));
            assert_eq!(pool.depth_workspaces.len(), 2);
        }
    }

    #[test]
    fn shared_children_keep_order_and_depth_when_returned_to_a_let() {
        let mut arena = GlobalArena::new();
        let name = arena.intern_name_str(NameId::ANONYMOUS, "Example");
        let mut pool = ExprPool::new(&arena);
        let zero = pool.mk_bvar(0);
        let one = pool.mk_bvar(1);
        let pair = pool.mk_app(zero, one);
        let projected = pool.mk_proj(name, 3, pair);
        let wrapped = pool.mk_mdata(projected);
        let val = pool.mk_app(wrapped, wrapped);
        // The same node occurs in the type, twice in the value, and under
        // one more binder in the body. Substitution differs at that depth.
        let term = pool.mk_let(name, wrapped, val, wrapped, false);
        let a = pool.mk_fvar(FVarId(1));
        let b = pool.mk_fvar(FVarId(2));
        let outer_pair = pool.mk_app(a, b);
        let outer_proj = pool.mk_proj(name, 3, outer_pair);
        let outer = pool.mk_mdata(outer_proj);
        let value = pool.mk_app(outer, outer);
        let inner_pair = pool.mk_app(zero, a);
        let inner_proj = pool.mk_proj(name, 3, inner_pair);
        let inner = pool.mk_mdata(inner_proj);
        let expected = pool.mk_let(name, outer, value, inner, false);
        assert_eq!(pool.try_instantiate_bvars(term, &[a, b]), Some(expected));
        assert_eq!(pool.instantiate_bvars(term, &[a, b]), expected);
    }

    #[test]
    fn nested_bodies_restore_depth_before_siblings_and_parent_memoization() {
        let arena = GlobalArena::new();
        let mut pool = ExprPool::new(&arena);
        let name = NameId::ANONYMOUS;
        let info = BinderInfo::Default;
        let fv = pool.mk_fvar(FVarId(42));
        let zero = pool.mk_bvar(0);
        let one = pool.mk_bvar(1);
        let two = pool.mk_bvar(2);
        let three = pool.mk_bvar(3);
        let inner = pool.mk_forall(name, fv, fv, info);
        let middle = pool.mk_lam(name, fv, inner, info);
        let left = pool.mk_let(name, inner, middle, middle, false);
        let pair = pool.mk_app(left, inner);
        let term = pool.mk_app(pair, left);
        let at_zero = pool.mk_forall(name, zero, one, info);
        let at_one = pool.mk_forall(name, one, two, info);
        let at_two = pool.mk_forall(name, two, three, info);
        let val = pool.mk_lam(name, zero, at_one, info);
        let body = pool.mk_lam(name, one, at_two, info);
        let expected_left = pool.mk_let(name, at_zero, val, body, false);
        let expected_pair = pool.mk_app(expected_left, at_zero);
        let expected = pool.mk_app(expected_pair, expected_left);
        assert_eq!(pool.abstract_fvar(term, FVarId(42)), expected);
        assert_eq!(pool.try_instantiate_bvar0(expected, fv), Some(term));
        assert_eq!(pool.instantiate_bvars(expected, &[fv, one]), term);
    }

    #[test]
    fn pending_depth_slots_survive_collisions_and_clear_on_abort() {
        assert_eq!(std::mem::size_of::<DepthTask>(), 16);
        let mut work = DepthWorkspace::default();
        let a = ExprId(0);
        let mut same_pair = (1..)
            .map(ExprId)
            .filter(|&x| DirectResults::index(x, 0) / 2 == DirectResults::index(a, 0) / 2);
        let b = same_pair.next().unwrap();
        let c = same_pair.next().unwrap();
        let first = work.probe(a, 0).unwrap_err();
        let second = work.probe(b, 0).unwrap_err();
        let spill = work.probe(c, 0).unwrap_err();
        assert_ne!(first.0, second.0);
        assert_eq!(spill.0, DepthSlot::SPILL.0);
        work.complete(spill, c, 0, a);
        work.complete(second, b, 0, c);
        assert_eq!(work.probe(c, 0).unwrap(), a);
        assert_eq!(work.probe(b, 0).unwrap(), c);
        assert!(work.probe(b, 1).is_err());

        // Abort before the outermost entry has a result.
        let arena = GlobalArena::new();
        let mut pool = ExprPool::new(&arena);
        pool.recycle_depth_workspace(work);
        let mut next = pool.depth_workspaces.pop().unwrap();
        assert!(next.probe(a, 0).is_err());
        assert!(next.probe(b, 0).is_err());
        assert!(next.probe(c, 0).is_err());
    }

    #[test]
    fn application_identity_needs_both_transformed_children() {
        let arena = GlobalArena::new();
        let mut pool = ExprPool::new(&arena);
        let x = pool.mk_bvar(0);
        let y = pool.mk_bvar(1);
        let f = pool.mk_fvar(FVarId(9));
        let base = pool.mk_app(x, y);
        let lhs = pool.mk_app(f, y);
        let rhs = pool.mk_app(x, f);
        // An identity replacement makes the short application path
        // fall back to the shared depth traversal.
        assert_eq!(pool.try_instantiate_bvars(base, &[x, y]), Some(base));
        assert_eq!(pool.try_instantiate_bvars(base, &[f, y]), Some(lhs));
        assert_eq!(pool.try_instantiate_bvars(base, &[x, f]), Some(rhs));
    }

    #[test]
    fn depth_collisions_and_generation_wrap_preserve_exact_results() {
        let arena = GlobalArena::new();
        let mut pool = ExprPool::new(&arena);
        let x = pool.mk_bvar(0);
        let y = pool.mk_bvar(1);
        let mut dag = pool.mk_app(x, y);
        let mut expected = pool.mk_app(y, x);
        // More shared compounds than slots. Ancestors collide with descendants
        // before they are rebuilt, and must remain memoized as well.
        for _ in 0..512 {
            dag = pool.mk_app(dag, dag);
            expected = pool.mk_app(expected, expected);
        }
        assert_eq!(pool.instantiate_bvars(dag, &[y, x]), expected);
        let work = pool.depth_workspaces.last_mut().unwrap();
        work.direct.generation = u32::MAX;
        work.direct.clear();
        assert_eq!(work.direct.generation, 1);
        assert_eq!(pool.try_instantiate_bvars(dag, &[x, y]), Some(dag));
        assert_eq!(pool.instantiate_bvars(dag, &[y, x]), expected);
    }

    #[test]
    fn closure_results_check_slots_levels_and_reset_boundaries() {
        let mut arena = GlobalArena::new();
        let u = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let v = arena.intern_name_str(NameId::ANONYMOUS, "v");
        let level = arena.intern_level(LevelNode::Param(u));
        let sort = arena.intern_sort(level);
        let prop = arena.intern_sort(LevelId::ZERO);
        let x = arena.intern_bvar(0);
        let y = arena.intern_bvar(31);
        let body = arena.intern_app(sort, y);
        let other = (0..256)
            .map(|i| arena.intern_bvar(100 + i))
            .find(|&id| ClosureResults::index(id) == ClosureResults::index(body))
            .unwrap();
        let mut p = ExprPool::new(&arena);
        let zero = &[LevelId::ZERO];
        let apply = |p: &mut ExprPool<'_>, arg| {
            p.try_instantiate_closure(body, 32, |i| {
                assert_eq!(i, 31);
                arg
            }, &[u], zero)
        };
        assert_eq!(p.closure_slots(body, 32), None);
        assert_eq!(apply(&mut p, None), None);
        assert_eq!(p.closure_slots(body, 32), None);
        let expected = p.mk_app(prop, sort);
        assert_eq!(apply(&mut p, Some(sort)), Some(expected));
        assert_eq!(p.closure_slots(body, 32), Some(1 << 31));
        assert_eq!(p.closure_slots(body, 31), None);
        assert_eq!(p.closure_slots(other, 32), None);
        assert_eq!(apply(&mut p, None), None);
        let changed = p.mk_app(prop, x);
        assert_eq!(apply(&mut p, Some(x)), Some(changed));
        let unchanged = p.mk_app(sort, x);
        assert_eq!(
            p.try_instantiate_closure(body, 32, |_| Some(x), &[v], zero),
            Some(unchanged)
        );
        assert_eq!(
            p.try_instantiate_closure(body, 32, |_| Some(x), &[u], &[level]),
            Some(unchanged)
        );
        assert_eq!(
            p.try_instantiate_closure(body, 31, |_| None, &[u], zero),
            Some(changed)
        );
        assert_eq!(p.closure_slots(body, 31), Some(0));
        assert_eq!(apply(&mut p, Some(x)), Some(changed));
        let old_scope = p.closures.as_ref().unwrap().scope.clone();
        p.levels.clear_scratch();
        assert_eq!(apply(&mut p, Some(x)), Some(changed));
        assert!(!std::sync::Arc::ptr_eq(&old_scope, &p.closures.as_ref().unwrap().scope));
        p.clear_scratch();
        assert_eq!(p.closure_slots(body, 32), None);
        let fresh = p.mk_app(sort, prop);
        assert_eq!(fresh, expected);
        let after = p.mk_app(prop, sort);
        assert_ne!(after, fresh);
        assert_eq!(apply(&mut p, Some(sort)), Some(after));
        assert_eq!(
            p.try_instantiate_closure(body, 33, |_| Some(x), &[u], zero),
            Some(p.mk_app(prop, x))
        );
    }

    #[test]
    fn closure_walk_matches_staged_substitution_at_shared_depths() {
        let mut arena = GlobalArena::new();
        let name = NameId::ANONYMOUS;
        let u = arena.intern_name_str(name, "u");
        let v = arena.intern_name_str(name, "v");
        let a = arena.intern_level(LevelNode::Param(u));
        let b = arena.intern_level(LevelNode::Param(v));
        let mut pool = ExprPool::new(&arena);
        for (from, to) in [(a, b), (b, a)] {
            pool.clear_scratch();
            let sort = pool.mk_sort(from);
            let head = pool.mk_const(u, &[from, to]);
            let x = pool.mk_bvar(0);
            let y = pool.mk_bvar(1);
            let far = pool.mk_bvar(u16::MAX as u32 + 3);
            let open = pool.mk_app(sort, x);
            let mut shared = pool.mk_app(head, y);
            for _ in 0..128 {
                shared = pool.mk_app(shared, shared);
            }
            // The same subterm sees an argument at depths zero and one,
            // and a bound index at depth two. Captures keep their levels.
            let proj = pool.mk_proj(v, 0, shared);
            let meta = pool.mk_mdata(proj);
            let pi = pool.mk_forall(v, shared, meta, BinderInfo::Implicit);
            let lam = pool.mk_lam(u, meta, pi, BinderInfo::Default);
            let body = pool.mk_let(u, lam, shared, far, false);
            for levels in [&[to, from][..], &[LevelId::ZERO][..], &[]] {
                let staged = pool.subst_levels(body, &[u, v], levels);
                for env in [&[open, sort][..], &[open][..], &[]] {
                    let expected = pool.try_instantiate_bvars(staged, env);
                    assert!(expected.is_some());
                    assert_eq!(
                        pool.try_instantiate_closure(
                            body, env.len(), |i| env.get(i).copied(), &[u, v], levels,
                        ),
                        expected
                    );
                }
            }
            assert_eq!(
                pool.try_instantiate_closure(body, 2, |_| None, &[u], &[to]),
                None
            );
            let staged = pool.subst_levels(body, &[u], &[to]);
            let expected = pool.try_instantiate_bvars(staged, &[open, sort]);
            assert_eq!(
                pool.try_instantiate_closure(body, 2, |i| Some([open, sort][i]), &[u], &[to]),
                expected
            );
        }
    }

    #[test]
    fn closure_walk_does_not_build_a_level_only_intermediate_spine() {
        let mut arena = GlobalArena::new();
        let u = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let a = arena.intern_level(LevelNode::Param(u));
        let sort = arena.intern_sort(a);
        let prop = arena.intern_sort(LevelId::ZERO);
        let x = arena.intern_bvar(0);
        let mut body = arena.intern_app(sort, x);
        for _ in 0..2048 {
            body = arena.intern_app(body, x);
        }
        let mut pool = ExprPool::new(&arena);
        let result = pool
            .try_instantiate_closure(body, 1, |_| Some(sort), &[u], &[LevelId::ZERO])
            .unwrap();
        assert_eq!(pool.scratch_len(), 2049);
        let mut expected = pool.mk_app(prop, sort);
        for _ in 0..2048 {
            expected = pool.mk_app(expected, sort);
        }
        assert_eq!(result, expected);
    }

    #[test]
    fn level_walk_keeps_shared_dags_across_binders_and_separates_substitutions() {
        let mut arena = GlobalArena::new();
        let name = NameId::ANONYMOUS;
        let u = arena.intern_name_str(name, "u");
        let v = arena.intern_name_str(name, "v");
        let a = arena.intern_level(LevelNode::Param(u));
        let b = arena.intern_level(LevelNode::Param(v));
        let f = arena.intern_name_str(name, "f");
        let mut pool = ExprPool::new(&arena);
        let bound = pool.mk_bvar(0);
        let mut build = |a: LevelId, b: LevelId| {
            let ty = pool.mk_sort(a);
            let head = pool.mk_const(f, &[a, b]);
            let mut shared = pool.mk_app(head, bound);
            for _ in 0..256 {
                shared = pool.mk_app(shared, shared);
            }
            let meta = pool.mk_mdata(shared);
            let proj = pool.mk_proj(f, 0, meta);
            let lam = pool.mk_lam(name, ty, proj, BinderInfo::Implicit);
            let pi = pool.mk_forall(name, shared, lam, BinderInfo::Default);
            pool.mk_let(name, pi, shared, shared, false)
        };
        let original = build(a, b);
        let swapped = build(b, a);
        let partial = build(LevelId::ZERO, b);
        assert_eq!(pool.subst_levels(original, &[u, v], &[b, a]), swapped);
        assert_eq!(pool.subst_levels(original, &[u], &[LevelId::ZERO]), partial);
        assert_eq!(pool.subst_levels(swapped, &[u, v], &[b, a]), original);
        assert_eq!(pool.subst_levels(original, &[u], &[a]), original);
        assert_eq!(pool.depth_workspaces.len(), 1);
        let work = &pool.depth_workspaces[0];
        assert!(work.stack.is_empty() && work.memo.is_empty());
    }

    #[test]
    fn partial_depth_results_are_discarded_on_shift_failure() {
        let arena = GlobalArena::new();
        let mut pool = ExprPool::new(&arena);
        let zero = pool.mk_bvar(0);
        let one = pool.mk_bvar(1);
        let two = pool.mk_bvar(2);
        let shared = pool.mk_app(two, one);
        let term = pool.mk_app(shared, zero);
        // The first child succeeds and both the memo and value stack are
        // populated before the second child underflows.
        assert_eq!(pool.try_shift_bvars(term, -1, 0), None);
        assert!(pool.depth_workspaces.iter().all(|w| {
            w.memo.is_empty() && w.stack.is_empty()
        }));
        let expected = pool.mk_app(one, zero);
        assert_eq!(pool.try_shift_bvars(shared, -1, 0), Some(expected));
        let mut dag = zero;
        let mut shifted = one;
        for _ in 0..256 {
            dag = pool.mk_app(dag, dag);
            shifted = pool.mk_app(shifted, shifted);
        }
        assert_eq!(pool.shift_bvars(dag, 1, 0), shifted);
        assert_eq!(pool.try_shift_bvars(dag, 1, 0), Some(shifted));
    }

    #[test]
    fn instantiate_abstract_shift_subst_levels_and_mdata() {
        let mut arena = GlobalArena::new();
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort0 = arena.intern_sort(LevelId::ZERO);
        let sort_u = arena.intern_sort(lu);
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);
        let b2 = arena.intern_bvar(2);
        let const8 = arena.intern_const(nx, &[lu; 8]);
        let const9 = arena.intern_const(nx, &[lu; 9]);

        let mut pool = ExprPool::new(&arena);
        let fv1 = FVarId(1);
        let fv2 = FVarId(2);
        let f1_expr = pool.mk_fvar(fv1);
        let f2_expr = pool.mk_fvar(fv2);

        // `fun (_ : Sort 0) => fvar(1) #1` -> abstract fv1 => `fun (_ : Sort 0) => #1 #1`
        let body = pool.mk_app(f1_expr, b1);
        let lam = pool.mk_lam(nx, sort0, body, BinderInfo::Default);
        let abs = pool.abstract_fvar(lam, fv1);
        let abs_hot = pool.get_expr(abs).unwrap();
        assert_eq!(abs_hot.tag, ExprTag::Lam);
        assert_eq!(abs_hot.flags & expr_flags::HAS_FVAR, 0);
        assert_eq!(abs_hot.loose_bvar_range, 1);

        // Instantiate #0 with f2_expr on `abs` body (first peel lambda):
        let inner_abs = ExprId(abs_hot.b); // `#1 #1`
        let inst1 = pool.instantiate_bvar0(inner_abs, f2_expr);
        // `#1` lowers to `#0`
        let sb0 = pool.mk_bvar(0);
        let expected_app = pool.mk_app(sb0, sb0);
        assert_eq!(inst1, expected_app);

        // Batch instantiate `#0 -> f1_expr, #1 -> f2_expr` on `(#0 #1) #2`
        let t01 = pool.mk_app(b0, b1);
        let t012 = pool.mk_app(t01, b2);
        let batch = pool.instantiate_bvars(t012, &[f1_expr, f2_expr]);
        let f12 = pool.mk_app(f1_expr, f2_expr);
        let expected_batch = pool.mk_app(f12, sb0);
        assert_eq!(batch, expected_batch);

        // `lower_bvar0` on `fun _ => #2` (inside 1 binder, `#2` is root `#1`, lowers to `#1`)
        let lam_b2 = pool.mk_lam(nx, sort0, b2, BinderInfo::Default);
        let lowered = pool.lower_bvar0(lam_b2);
        let sb1 = pool.mk_bvar(1);
        let expected_lowered = pool.mk_lam(nx, sort0, sb1, BinderInfo::Default);
        assert_eq!(lowered, expected_lowered);

        // `shift_bvars` on open term under binder
        let shifted = pool.shift_bvars(lam_b2, 3, 1);
        let b5 = pool.mk_bvar(5);
        let expected_shifted = pool.mk_lam(nx, sort0, b5, BinderInfo::Default);
        assert_eq!(shifted, expected_shifted);

        // `subst_levels`: `Sort u -> Sort (succ 0)`
        let l1 = pool.levels.mk_const(1);
        let lam_u = pool.mk_lam(nx, sort_u, b0, BinderInfo::Default);
        let lam_1 = pool.subst_levels(lam_u, &[nu], &[l1]);
        let sort1 = pool.mk_sort(l1);
        assert_eq!(lam_1, pool.mk_lam(nx, sort1, b0, BinderInfo::Default));
        assert_eq!(
            pool.get_expr(lam_1).unwrap().flags & expr_flags::HAS_LEVEL_PARAM,
            0
        );

        // Both sides of the inline-buffer boundary, with global and scratch
        // cold level lists. Unused parameters must leave the original ID alone.
        for (global, len) in [(const8, 8), (const9, 9)] {
            assert_eq!(pool.subst_levels(global, &[nx], &[l1]), global);
            let result = pool.subst_levels(global, &[nu], &[l1]);
            assert_eq!(pool.get_const_levels(result).unwrap(), vec![l1; len]);
            let scratch_level = pool.levels.mk_succ(lu);
            let scratch = pool.mk_const(nx, &vec![scratch_level; len]);
            let result = pool.subst_levels(scratch, &[nu], &[l1]);
            let expected_level = pool.levels.mk_succ(l1);
            assert_eq!(pool.get_const_levels(result).unwrap(), vec![expected_level; len]);
        }

        // `strip_mdata`
        let md1 = pool.mk_mdata(sort_u);
        let md2 = pool.mk_mdata(md1);
        assert_eq!(pool.strip_mdata(md2), sort_u);
    }

    #[test]
    fn deep_chain_no_stack_overflow_and_reset_invariants() {
        let mut arena = GlobalArena::new();
        let prop = arena.intern_sort(LevelId::ZERO);
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort_u = arena.intern_sort(lu);

        let mut pool = ExprPool::new(&arena);
        let mut cur = pool.mk_fvar(FVarId(7));
        for _ in 0..12_000 {
            cur = pool.mk_lam(NameId::ANONYMOUS, sort_u, cur, BinderInfo::Default);
        }
        let abs = pool.abstract_fvar(cur, FVarId(7));
        assert_eq!(pool.get_expr(abs).unwrap().loose_bvar_range, 1);
        let closed = pool.mk_lam(NameId::ANONYMOUS, sort_u, abs, BinderInfo::Default);
        assert_eq!(pool.get_expr(closed).unwrap().loose_bvar_range, 0);
        let l1 = pool.levels.mk_const(1);
        let sub = pool.subst_levels(closed, &[nu], &[l1]);
        assert_eq!(
            pool.get_expr(sub).unwrap().flags & expr_flags::HAS_LEVEL_PARAM,
            0
        );

        // Verify LocalCtx monotonic FVarIds and KernelEnv persistent levels across reset_for_decl.
        let mut env = KernelEnv::new(&arena);
        let mut tc = TcState::new(&arena);
        tc.reset_for_decl(&env, &[nu]);
        let fv_a = tc.local_ctx.push_local(prop, BinderInfo::Default);
        let fv_b = tc.local_ctx.push_let(prop, prop, BinderInfo::Default);
        assert_ne!(fv_a, fv_b);
        tc.local_ctx.pop_to(1);
        let fv_c = tc.local_ctx.push_local(prop, BinderInfo::Default);
        assert_ne!(fv_c, fv_b);
        assert!(tc.local_ctx.get(fv_b).is_none());
        assert_eq!(tc.local_ctx.get(fv_c).unwrap().id, fv_c);

        let scratch_lvl = tc.pool.levels.mk_succ(lu);
        let persisted_lvl = env.persist_level(&tc.pool.levels, scratch_lvl);
        assert_eq!(env.persistent_levels[persisted_lvl.0 as usize], LevelNode::Succ(lu));

        tc.reset_for_decl(&env, &[]);
        assert_eq!(tc.pool.scratch_len(), 0);
        // `reset_for_decl` skips eager level sync; verify lazy `resolve_persisted_level` works
        // even after unrelated scratch levels have already been allocated in `tc.pool.levels`.
        let other_scratch = tc.pool.levels.mk_succ(LevelId::ZERO);
        let resolved = env.resolve_persisted_level(&mut tc.pool.levels, persisted_lvl);
        assert_eq!(tc.pool.get_level(resolved), Some(LevelNode::Succ(lu)));
        assert_eq!(
            tc.pool.get_level(other_scratch),
            Some(LevelNode::Succ(LevelId::ZERO))
        );
        env.sync_levels_into(&mut tc.pool);
        assert_eq!(tc.pool.get_level(persisted_lvl), Some(LevelNode::Succ(lu)));
        let fv_d = tc.local_ctx.alloc_fvar();
        assert!(fv_d.0 > fv_c.0);

        // Keep Decl import exercised
        let _ = Decl::Axiom {
            name: nu,
            level_params: Box::new([]),
            ty: prop,
            is_unsafe: false,
        };
        let _ = (DefinitionSafety::Safe, ReducibilityHints::Abbrev);
    }

    #[test]
    fn u16_max_saturation_let_proj_and_diamond_dag() {
        let mut arena = GlobalArena::new();
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let ns = arena.intern_name_str(NameId::ANONYMOUS, "S");
        let lu = arena.intern_level(LevelNode::Param(nu));
        let sort0 = arena.intern_sort(LevelId::ZERO);
        let sort_u = arena.intern_sort(lu);

        let mut pool = ExprPool::new(&arena);
        // u16::MAX saturation
        let b_huge = pool.mk_bvar(70_000);
        assert_eq!(pool.get_expr(b_huge).unwrap().loose_bvar_range, u16::MAX);
        let lam_huge = pool.mk_lam(NameId::ANONYMOUS, sort0, b_huge, BinderInfo::Default);
        assert_eq!(pool.get_expr(lam_huge).unwrap().loose_bvar_range, u16::MAX);
        let shifted = pool.shift_bvars(lam_huge, -1, 1);
        assert_eq!(pool.get_expr(shifted).unwrap().loose_bvar_range, u16::MAX);

        // LetE non_dep preservation + Proj + MData
        let fv = FVarId(99);
        let fv_e = pool.mk_fvar(fv);
        let b0 = pool.mk_bvar(0);
        let let_nd = pool.mk_let(NameId::ANONYMOUS, sort_u, fv_e, b0, true);
        let proj = pool.mk_proj(ns, 2, let_nd);
        let md = pool.mk_mdata(proj);
        assert_ne!(pool.get_expr(let_nd).unwrap().flags & expr_flags::NON_DEP_LET, 0);
        assert_eq!(pool.get_expr(proj).unwrap().flags & expr_flags::NON_DEP_LET, 0);

        let abs = pool.abstract_fvar(md, fv);
        let l0 = LevelId::ZERO;
        let sub = pool.subst_levels(abs, &[nu], &[l0]);
        let unwrapped = pool.strip_mdata(sub);
        let p_hot = pool.get_expr(unwrapped).unwrap();
        assert_eq!(p_hot.tag, ExprTag::Proj);
        let l_hot = pool.get_expr(ExprId(p_hot.c)).unwrap();
        assert_eq!(l_hot.tag, ExprTag::LetE);
        assert_ne!(l_hot.flags & expr_flags::NON_DEP_LET, 0);
        assert_eq!(l_hot.flags & expr_flags::HAS_FVAR, 0);
        assert_eq!(l_hot.flags & expr_flags::HAS_LEVEL_PARAM, 0);

        // Diamond DAG of depth 60 (2^60 AST leaves if unmemoized!)
        let mut dag = pool.mk_fvar(FVarId(5));
        for _ in 0..60 {
            dag = pool.mk_app(dag, dag);
        }
        let dag_abs = pool.abstract_fvar(dag, FVarId(5));
        let dag_inst = pool.instantiate_bvar0(dag_abs, sort0);
        let mut expected = sort0;
        for _ in 0..60 {
            expected = pool.mk_app(expected, expected);
        }
        assert_eq!(dag_inst, expected);
    }

    #[test]
    fn mk_preserves_global_expr_ids_when_all_children_global() {
        let mut arena = GlobalArena::new();
        let nu = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let nx = arena.intern_name_str(NameId::ANONYMOUS, "x");
        let nf = arena.intern_name_str(NameId::ANONYMOUS, "f");
        let ns = arena.intern_name_str(NameId::ANONYMOUS, "S");
        let lu = arena.intern_level(LevelNode::Param(nu));

        let g_b0 = arena.intern_bvar(0);
        let g_sort0 = arena.intern_sort(LevelId::ZERO);
        let g_const = arena.intern_const(nf, &[lu]);
        let g_app = arena.intern_app(g_const, g_sort0);
        let g_lam = arena.intern_lam(nx, g_sort0, g_b0, BinderInfo::Implicit);
        let g_pi = arena.intern_forall(nx, g_sort0, g_b0, BinderInfo::Default);
        let g_let_dep = arena.intern_let(nx, g_sort0, g_sort0, g_b0, false);
        let g_let_nondep = arena.intern_let(nx, g_sort0, g_sort0, g_b0, true);
        let g_proj = arena.intern_proj(ns, 1, g_const);
        let g_mdata = arena.intern_mdata(g_app);
        let g_nat_u64 = arena.intern_nat_u64(77);
        let huge = BigUint::parse_bytes(b"99999999999999999999999999999", 10).unwrap();
        let g_nat_big = arena.intern_nat_big(&huge);
        let g_str = arena.intern_str("global_lit");

        let mut pool = ExprPool::new(&arena);
        assert_eq!(pool.mk_bvar(0), g_b0);
        assert_eq!(pool.mk_sort(LevelId::ZERO), g_sort0);
        assert_eq!(pool.mk_const(nf, &[lu]), g_const);
        assert_eq!(pool.mk_app(g_const, g_sort0), g_app);
        // Alpha-eq preserves global id even with different binder name/info
        assert_eq!(
            pool.mk_lam(NameId::ANONYMOUS, g_sort0, g_b0, BinderInfo::Default),
            g_lam
        );
        assert_eq!(
            pool.mk_forall(NameId::ANONYMOUS, g_sort0, g_b0, BinderInfo::Implicit),
            g_pi
        );
        assert_eq!(
            pool.mk_let(NameId::ANONYMOUS, g_sort0, g_sort0, g_b0, false),
            g_let_dep
        );
        assert_eq!(
            pool.mk_let(NameId::ANONYMOUS, g_sort0, g_sort0, g_b0, true),
            g_let_nondep
        );
        assert_eq!(pool.mk_proj(ns, 1, g_const), g_proj);
        assert_eq!(pool.mk_mdata(g_app), g_mdata);
        assert_eq!(pool.mk_nat_u64(77), g_nat_u64);
        assert_eq!(pool.mk_nat_big(&BigUint::from(77u64)), g_nat_u64);
        assert_eq!(pool.mk_nat_big(&huge), g_nat_big);
        assert_eq!(pool.mk_str("global_lit"), g_str);
        // Zero scratch nodes should have been allocated!
        assert_eq!(pool.scratch_len(), 0);

        // Scratch level or scratch child must NOT hit global and allocates in scratch.
        let l_scratch = pool.levels.mk_succ(lu);
        let s_sort = pool.mk_sort(l_scratch);
        assert_ne!(s_sort.0 & SCRATCH_EXPR_BIT, 0);
        let s_const = pool.mk_const(nf, &[l_scratch]);
        assert_ne!(s_const.0 & SCRATCH_EXPR_BIT, 0);
        let s_app = pool.mk_app(g_const, s_sort);
        assert_ne!(s_app.0 & SCRATCH_EXPR_BIT, 0);
    }

    #[test]
    fn issue270_expr_pool_shrink_if_bloated_no_dangling_indices() {
        let arena = GlobalArena::new();
        let mut pool = ExprPool::new(&arena);

        // Case 1: Bloat `scratch_cold_bignats` past 4,096 while `scratch_exprs` stays small (< 65,536).
        // Calling `shrink_if_bloated` directly without `clear_scratch` must not leave dangling
        // `scratch_exprs` / `scratch_table` indices pointing into cleared `scratch_cold_bignats`.
        let base = BigUint::from(1u64) << 70usize;
        for i in 0..4_200u64 {
            let v = &base + i;
            let _ = pool.mk_nat_big(&v);
        }
        assert!(pool.scratch_cold_bignats.capacity() > 4_096);
        assert!(pool.scratch_exprs.capacity() <= 65_536);

        pool.shrink_if_bloated();
        assert_eq!(pool.scratch_len(), 0);
        // Re-inserting bignats (and forcing table lookups/rehash) must work cleanly with zero panic.
        for i in 0..128u64 {
            let v = &base + i;
            let id = pool.mk_nat_big(&v);
            assert_eq!(pool.get_bignat(id), Some(&v));
        }

        // Case 2: Bloat `levels.scratch` past 16,384 while `scratch_exprs` holds scratch Sort nodes.
        pool.clear_scratch();
        let mut l = LevelId::ZERO;
        for _ in 0..17_000 {
            l = pool.levels.mk_succ(l);
        }
        let s_expr = pool.mk_sort(l);
        assert!(pool.get_expr(s_expr).is_some());
        pool.shrink_if_bloated();
        assert_eq!(pool.scratch_len(), 0);
        let l1 = pool.levels.mk_succ(LevelId::ZERO);
        let s1 = pool.mk_sort(l1);
        assert_eq!(pool.get_expr(s1).unwrap().a, l1.0);
    }
}
