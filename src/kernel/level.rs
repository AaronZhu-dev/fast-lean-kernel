//! Universe Level Engine: normalization, param substitution, is_equiv, is_leq with imax splitting.
//! OWNER: Role 2 (`nbe-defeq`).
//!
//! Design invariants:
//! - Zero OS recursion in every traversal, normalization, substitution, and inequality check
//!   (explicit heap stacks / tail loops prevent stack overflow on 10,000+ deep terms).
//! - DAG-memoized normalization and substitution prevent exponential blowup on shared `Max`/`IMax` DAGs.
//! - `LevelPool<'a>` supports zero-copy read-only views over `GlobalArena::levels` with a thread-local
//!   hash-consed scratch extension, enabling lock-free parallel checking in M3.
//! - `is_leq` implements sound & complete Lean 4 universe inequality checking with `imax` parameter
//!   case-splitting (`p := 0` and `p := succ(p)`), strictly matching Lean 4 `src/kernel/level.cpp`.

use std::cmp::Ordering;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::arena::intern::GlobalArena;
use crate::types::{LevelId, LevelNode, NameId};

static ZERO_SLICE: [LevelNode; 1] = [LevelNode::Zero];

/// Fast, hash-consed, two-tier Universe Level pool.
///
/// Tier 1 (`base`): immutable slice borrowed from `GlobalArena::levels` (or static `[Zero]`).
/// Tier 2 (`scratch`): thread-local newly constructed & normalized nodes.
#[derive(Debug)]
pub struct LevelPool<'a> {
    base: &'a [LevelNode],
    scratch: Vec<LevelNode>,
    intern: FxHashMap<LevelNode, LevelId>,
    norm_cache: FxHashMap<LevelId, LevelId>,
}

impl Default for LevelPool<'static> {
    fn default() -> Self {
        Self::new()
    }
}

impl LevelPool<'static> {
    /// Create a standalone empty `LevelPool` seeded with `LevelId::ZERO = LevelNode::Zero`.
    pub fn new() -> Self {
        Self {
            base: &ZERO_SLICE,
            scratch: Vec::new(),
            intern: FxHashMap::default(),
            norm_cache: FxHashMap::default(),
        }
    }
}

impl<'a> LevelPool<'a> {
    /// Create a two-tier `LevelPool` backed by an immutable slice of `LevelNode`s (zero-copy).
    ///
    /// Expects `base[0] == LevelNode::Zero` when non-empty (matches `GlobalArena::new()`).
    #[inline]
    pub fn from_slice(base: &'a [LevelNode]) -> Self {
        let base = if base.is_empty() { &ZERO_SLICE } else { base };
        debug_assert_eq!(base[0], LevelNode::Zero);
        Self {
            base,
            scratch: Vec::new(),
            intern: FxHashMap::default(),
            norm_cache: FxHashMap::default(),
        }
    }

    /// Create a two-tier `LevelPool` borrowing `arena.levels` without copying.
    #[inline]
    pub fn from_arena(arena: &'a GlobalArena) -> Self {
        Self::from_slice(&arena.levels)
    }

    /// Total number of `LevelNode` entries addressable in this pool (`base + scratch`).
    #[inline]
    pub fn len(&self) -> usize {
        self.base.len() + self.scratch.len()
    }

    /// Always false because `LevelId::ZERO` is always present.
    #[inline]
    pub fn is_empty(&self) -> bool {
        false
    }

    /// Number of newly allocated scratch nodes in this pool.
    #[inline]
    pub fn scratch_len(&self) -> usize {
        self.scratch.len()
    }

    /// Clear all scratch allocations and caches, retaining `base` and allocated Vec capacity.
    pub fn clear_scratch(&mut self) {
        self.scratch.clear();
        self.intern.clear();
        self.norm_cache.clear();
    }

    /// Release excess capacity if an extreme declaration bloated level scratch pools.
    pub fn shrink_if_bloated(&mut self) {
        if self.scratch.capacity() > 16_384 {
            self.scratch.clear();
            self.scratch.shrink_to(4_096);
        }
        if self.intern.capacity() > 16_384 {
            self.intern.clear();
            self.intern.shrink_to(4_096);
        }
        if self.norm_cache.capacity() > 16_384 {
            self.norm_cache.clear();
            self.norm_cache.shrink_to(4_096);
        }
    }

    /// Look up the `LevelNode` for `id`.
    #[inline(always)]
    pub fn get(&self, id: LevelId) -> LevelNode {
        let idx = id.0 as usize;
        if idx < self.base.len() {
            self.base[idx]
        } else {
            self.scratch[idx - self.base.len()]
        }
    }

    /// Intern a `LevelNode` into the pool, returning its canonical `LevelId`.
    #[inline]
    fn intern_node(&mut self, node: LevelNode) -> LevelId {
        self.intern_or_reuse(node, None)
    }

    /// Intern `node`, reusing `hint` when `hint` already holds `node` and no canonical ID exists yet.
    #[inline]
    fn intern_or_reuse(&mut self, node: LevelNode, hint: Option<LevelId>) -> LevelId {
        if node == LevelNode::Zero {
            return LevelId::ZERO;
        }
        if let Some(&id) = self.intern.get(&node) {
            return id;
        }
        if let Some(h) = hint {
            if self.get(h) == node {
                self.intern.insert(node, h);
                return h;
            }
        }
        let id = LevelId((self.base.len() + self.scratch.len()) as u32);
        self.scratch.push(node);
        self.intern.insert(node, id);
        id
    }

    /// Return `Level::Zero`.
    #[inline(always)]
    pub fn mk_zero(&self) -> LevelId {
        LevelId::ZERO
    }

    /// Construct or intern `Level::Param(name)`.
    #[inline]
    pub fn mk_param(&mut self, name: NameId) -> LevelId {
        self.intern_node(LevelNode::Param(name))
    }

    /// Construct or intern `Level::Succ(l)`.
    #[inline]
    pub fn mk_succ(&mut self, l: LevelId) -> LevelId {
        self.intern_node(LevelNode::Succ(l))
    }

    /// Construct a constant level `k` (`Succ^k(Zero)`).
    #[inline]
    pub fn mk_const(&mut self, k: u32) -> LevelId {
        self.add_offset(LevelId::ZERO, k)
    }

    /// Wrap `l` in `k` layers of `Succ` iteratively.
    pub fn add_offset(&mut self, mut l: LevelId, k: u32) -> LevelId {
        for _ in 0..k {
            l = self.mk_succ(l);
        }
        l
    }

    /// Construct an unsimplified raw `Level::Max(l1, l2)` (useful for testing or raw import).
    #[inline]
    pub fn mk_max_raw(&mut self, l1: LevelId, l2: LevelId) -> LevelId {
        self.intern_node(LevelNode::Max(l1, l2))
    }

    /// Construct an unsimplified raw `Level::IMax(l1, l2)` (useful for testing or raw import).
    #[inline]
    pub fn mk_imax_raw(&mut self, l1: LevelId, l2: LevelId) -> LevelId {
        self.intern_node(LevelNode::IMax(l1, l2))
    }

    /// Smart constructor for `Max(l1, l2)` applying immediate sound simplifications
    /// (zero elimination, idempotency, offset subsumption).
    pub fn mk_max(&mut self, l1: LevelId, l2: LevelId) -> LevelId {
        if l1 == l2 {
            return l1;
        }
        if l1 == LevelId::ZERO || self.is_zero(l1) {
            return l2;
        }
        if l2 == LevelId::ZERO || self.is_zero(l2) {
            return l1;
        }
        if let LevelNode::Max(a, b) = self.get(l1) {
            if a == l2 || b == l2 {
                return l1;
            }
        }
        if let LevelNode::Max(a, b) = self.get(l2) {
            if a == l1 || b == l1 {
                return l2;
            }
        }
        let (b1, k1) = self.to_offset(l1);
        let (b2, k2) = self.to_offset(l2);
        if b1 == b2 {
            return if k1 >= k2 { l1 } else { l2 };
        }
        if b1 == LevelId::ZERO && k1 <= k2 {
            return l2;
        }
        if b2 == LevelId::ZERO && k2 <= k1 {
            return l1;
        }
        self.intern_node(LevelNode::Max(l1, l2))
    }

    /// Smart constructor for `IMax(l1, l2)` applying immediate sound simplifications:
    /// - `imax u v = max u v` when `is_nonzero(v)` (covers `imax u (succ v)`)
    /// - `imax u 0 = 0`
    /// - `imax 0 v = v` and `imax 1 v = v`
    /// - `imax u u = u`
    pub fn mk_imax(&mut self, l1: LevelId, l2: LevelId) -> LevelId {
        if l2 == LevelId::ZERO || self.is_zero(l2) {
            return LevelId::ZERO;
        }
        if self.is_nonzero(l2) {
            return self.mk_max(l1, l2);
        }
        if l1 == LevelId::ZERO || self.is_zero(l1) || self.is_const_one(l1) {
            return l2;
        }
        if l1 == l2 {
            return l1;
        }
        self.intern_node(LevelNode::IMax(l1, l2))
    }

    /// Strip all outer `Succ` constructors iteratively: returns `(base, offset)`.
    #[inline]
    pub fn to_offset(&self, mut l: LevelId) -> (LevelId, u32) {
        let mut k: u32 = 0;
        while let LevelNode::Succ(inner) = self.get(l) {
            l = inner;
            k = k.saturating_add(1);
        }
        (l, k)
    }

    /// Check whether `l` is syntactically `Succ(Zero)` (constant 1).
    #[inline]
    fn is_const_one(&self, l: LevelId) -> bool {
        matches!(self.get(l), LevelNode::Succ(inner) if inner == LevelId::ZERO)
    }

    /// Exact semantic zero check: `forall sigma, [[l]]_sigma == 0`.
    ///
    /// Iterative, DAG-safe, zero heap allocation on small levels.
    pub fn is_zero(&self, l: LevelId) -> bool {
        if l == LevelId::ZERO {
            return true;
        }
        let mut cur = l;
        let mut stack: Vec<LevelId> = Vec::new();
        let mut visited: Option<FxHashSet<LevelId>> = None;
        let mut steps: u32 = 0;

        loop {
            steps = steps.wrapping_add(1);
            if steps == 32 {
                visited = Some(FxHashSet::default());
            }
            if let Some(ref mut vis) = visited {
                if !vis.insert(cur) {
                    match stack.pop() {
                        Some(next) => {
                            cur = next;
                            continue;
                        }
                        None => return true,
                    }
                }
            }

            match self.get(cur) {
                LevelNode::Zero => match stack.pop() {
                    Some(next) => cur = next,
                    None => return true,
                },
                LevelNode::Succ(_) | LevelNode::Param(_) => return false,
                LevelNode::Max(a, b) => {
                    if a != b {
                        stack.push(b);
                    }
                    cur = a;
                }
                LevelNode::IMax(_, b) => {
                    cur = b;
                }
            }
        }
    }

    /// Exact semantic non-zero check: `forall sigma, [[l]]_sigma >= 1`.
    ///
    /// Because all level constructors are monotone, `[[l]]_sigma >= 1` for all `sigma`
    /// iff `[[l]]_{sigma_0} >= 1` at the all-zeros assignment `sigma_0`.
    /// Iterative, DAG-safe, zero heap allocation on small levels.
    pub fn is_nonzero(&self, l: LevelId) -> bool {
        if l == LevelId::ZERO {
            return false;
        }
        let mut cur = l;
        let mut stack: Vec<LevelId> = Vec::new();
        let mut visited: Option<FxHashSet<LevelId>> = None;
        let mut steps: u32 = 0;

        loop {
            steps = steps.wrapping_add(1);
            if steps == 32 {
                visited = Some(FxHashSet::default());
            }
            if let Some(ref mut vis) = visited {
                if !vis.insert(cur) {
                    match stack.pop() {
                        Some(next) => {
                            cur = next;
                            continue;
                        }
                        None => return false,
                    }
                }
            }

            match self.get(cur) {
                LevelNode::Succ(_) => return true,
                LevelNode::Zero | LevelNode::Param(_) => match stack.pop() {
                    Some(next) => cur = next,
                    None => return false,
                },
                LevelNode::Max(a, b) => {
                    if a != b {
                        stack.push(b);
                    }
                    cur = a;
                }
                LevelNode::IMax(_, b) => {
                    cur = b;
                }
            }
        }
    }

    /// Return `true` if `l` syntactically contains any `LevelNode::Param`.
    pub fn has_param(&self, l: LevelId) -> bool {
        self.any_node(l, |n| matches!(n, LevelNode::Param(_)))
    }

    /// Return `true` if `l` syntactically contains `LevelNode::Param(param)`.
    pub fn contains_param(&self, l: LevelId, param: NameId) -> bool {
        self.any_node(l, |n| n == LevelNode::Param(param))
    }

    /// Return `true` if `l` syntactically contains any `LevelNode::IMax`.
    pub fn has_imax(&self, l: LevelId) -> bool {
        self.any_node(l, |n| matches!(n, LevelNode::IMax(_, _)))
    }

    /// Collect all distinct parameter names occurring syntactically in `l` (sorted by `NameId`).
    pub fn collect_params(&self, l: LevelId, out: &mut Vec<NameId>) {
        if l == LevelId::ZERO {
            return;
        }
        let mut stack = vec![l];
        let mut visited = FxHashSet::default();
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            match self.get(id) {
                LevelNode::Zero => {}
                LevelNode::Param(n) => out.push(n),
                LevelNode::Succ(a) => stack.push(a),
                LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                    stack.push(b);
                    if a != b {
                        stack.push(a);
                    }
                }
            }
        }
        out.sort_unstable();
        out.dedup();
    }

    /// Generic iterative DAG predicate check (zero allocation for small levels).
    fn any_node(&self, l: LevelId, pred: impl Fn(LevelNode) -> bool) -> bool {
        if l == LevelId::ZERO {
            return pred(LevelNode::Zero);
        }
        let mut cur = l;
        let mut stack: Vec<LevelId> = Vec::new();
        let mut visited: Option<FxHashSet<LevelId>> = None;
        let mut steps: u32 = 0;

        loop {
            steps = steps.wrapping_add(1);
            if steps == 32 {
                visited = Some(FxHashSet::default());
            }
            if let Some(ref mut vis) = visited {
                if !vis.insert(cur) {
                    match stack.pop() {
                        Some(next) => {
                            cur = next;
                            continue;
                        }
                        None => return false,
                    }
                }
            }

            let node = self.get(cur);
            if pred(node) {
                return true;
            }
            match node {
                LevelNode::Zero | LevelNode::Param(_) => match stack.pop() {
                    Some(next) => cur = next,
                    None => return false,
                },
                LevelNode::Succ(a) => cur = a,
                LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                    if a != b {
                        stack.push(b);
                    }
                    cur = a;
                }
            }
        }
    }

    /// Alias for [`Self::normalize`] (full canonical simplification).
    #[inline]
    pub fn simplify(&mut self, l: LevelId) -> LevelId {
        self.normalize(l)
    }

    /// Normalize `l` into canonical Lean 4 normal form (100% iterative, DAG-memoized).
    ///
    /// Canonical normal form invariants:
    /// - `imax u 0 = 0`, `imax 0 v = v`, `imax 1 v = v`, `imax u u = u`
    /// - `imax u v = max u v` whenever `is_nonzero(v)` (including `imax u (succ v)`)
    /// - Right-hand `imax` distribution:
    ///   `imax u (max v w) = max (imax u v) (imax u w)` and
    ///   `imax u (imax v w) = max (imax u w) (imax v w)`,
    ///   so every surviving `IMax(a, b)` has a bare `Param(p)` on the right!
    /// - `max` flattening, deduplication (retaining maximum offset per base),
    ///   subsumption of constant `Zero` terms and `Param(p)` terms dominated by `IMax(_, p)`.
    /// - Common outer constant offset extracted (`max (succ u) (succ v) = succ (max u v)`).
    /// - Deterministic canonical ordering (`Zero < Param < IMax`), right-associative `Max` fold.
    /// - For all `imax`-free levels, `normalize(l1) == normalize(l2)` iff `is_equiv(l1, l2)`.
    pub fn normalize(&mut self, root: LevelId) -> LevelId {
        if root == LevelId::ZERO {
            return LevelId::ZERO;
        }
        if let Some(&cached) = self.norm_cache.get(&root) {
            return cached;
        }

        enum NormTask {
            Enter(LevelId),
            FinishSucc { orig: LevelId, base: LevelId, k: u32 },
            FinishMax { orig: LevelId, x: LevelId, y: LevelId },
            FinishIMaxY { orig: LevelId, x: LevelId, y: LevelId },
            FinishIMaxBoth { orig: LevelId, x: LevelId, ny: LevelId },
        }

        let mut stack = vec![NormTask::Enter(root)];

        while let Some(task) = stack.pop() {
            match task {
                NormTask::Enter(id) => {
                    if id == LevelId::ZERO || self.norm_cache.contains_key(&id) {
                        continue;
                    }
                    let (base, k) = self.to_offset(id);
                    if k > 0 {
                        if base == LevelId::ZERO {
                            let res = self.add_offset_with_hint(LevelId::ZERO, k, id);
                            self.norm_cache.insert(id, res);
                            continue;
                        }
                        if let LevelNode::Param(p) = self.get(base) {
                            let p_id = self.intern_or_reuse(LevelNode::Param(p), Some(base));
                            self.norm_cache.insert(base, p_id);
                            let res = self.add_offset_with_hint(p_id, k, id);
                            self.norm_cache.insert(id, res);
                            continue;
                        }
                        stack.push(NormTask::FinishSucc { orig: id, base, k });
                        if !self.norm_cache.contains_key(&base) {
                            stack.push(NormTask::Enter(base));
                        }
                        continue;
                    }

                    // k == 0: base == id
                    match self.get(id) {
                        LevelNode::Zero => {
                            self.norm_cache.insert(id, LevelId::ZERO);
                        }
                        LevelNode::Param(p) => {
                            let p_id = self.intern_or_reuse(LevelNode::Param(p), Some(id));
                            self.norm_cache.insert(id, p_id);
                        }
                        LevelNode::Succ(_) => unreachable!("to_offset stripped all outer Succs"),
                        LevelNode::Max(x, y) => {
                            stack.push(NormTask::FinishMax { orig: id, x, y });
                            if !self.norm_cache.contains_key(&y) && y != LevelId::ZERO {
                                stack.push(NormTask::Enter(y));
                            }
                            if x != y && !self.norm_cache.contains_key(&x) && x != LevelId::ZERO {
                                stack.push(NormTask::Enter(x));
                            }
                        }
                        LevelNode::IMax(x, y) => {
                            // Normalize `y` first so `imax x 0` skips normalizing `x` entirely!
                            stack.push(NormTask::FinishIMaxY { orig: id, x, y });
                            if !self.norm_cache.contains_key(&y) && y != LevelId::ZERO {
                                stack.push(NormTask::Enter(y));
                            }
                        }
                    }
                }

                NormTask::FinishSucc { orig, base, k } => {
                    let nb = if base == LevelId::ZERO {
                        LevelId::ZERO
                    } else {
                        self.norm_cache[&base]
                    };
                    let res = self.add_offset_with_hint(nb, k, orig);
                    self.norm_cache.insert(orig, res);
                }

                NormTask::FinishMax { orig, x, y } => {
                    let nx = if x == LevelId::ZERO {
                        LevelId::ZERO
                    } else {
                        self.norm_cache[&x]
                    };
                    let ny = if y == LevelId::ZERO {
                        LevelId::ZERO
                    } else {
                        self.norm_cache[&y]
                    };
                    let res = self.merge_normalized_max(nx, ny);
                    self.norm_cache.insert(orig, res);
                }

                NormTask::FinishIMaxY { orig, x, y } => {
                    let ny = if y == LevelId::ZERO {
                        LevelId::ZERO
                    } else {
                        self.norm_cache[&y]
                    };
                    if ny == LevelId::ZERO {
                        self.norm_cache.insert(orig, LevelId::ZERO);
                        continue;
                    }
                    stack.push(NormTask::FinishIMaxBoth { orig, x, ny });
                    if !self.norm_cache.contains_key(&x) && x != LevelId::ZERO {
                        stack.push(NormTask::Enter(x));
                    }
                }

                NormTask::FinishIMaxBoth { orig, x, ny } => {
                    let nx = if x == LevelId::ZERO {
                        LevelId::ZERO
                    } else {
                        self.norm_cache[&x]
                    };
                    let res = self.normalize_imax_normalized(nx, ny);
                    self.norm_cache.insert(orig, res);
                }
            }
        }

        let final_res = self.norm_cache[&root];
        self.norm_cache.insert(final_res, final_res);
        final_res
    }

    /// Add `k` layers of `Succ` to `base`, reusing `orig_hint` when `base` + `k` already matches it.
    #[inline]
    fn add_offset_with_hint(&mut self, base: LevelId, k: u32, orig_hint: LevelId) -> LevelId {
        if k == 0 {
            return base;
        }
        if k == 1 {
            return self.intern_or_reuse(LevelNode::Succ(base), Some(orig_hint));
        }
        let mut cur = base;
        for _ in 0..(k - 1) {
            cur = self.intern_node(LevelNode::Succ(cur));
        }
        self.intern_or_reuse(LevelNode::Succ(cur), Some(orig_hint))
    }

    /// Extract flat `(atom, offset)` terms from an ALREADY-NORMALIZED level into `out`.
    /// Each `atom` is `Zero`, `Param`, or `IMax(norm_a, Param)`.
    fn collect_normalized_terms(&self, norm_l: LevelId, out: &mut Vec<(LevelId, u32)>) {
        let mut stack = vec![(norm_l, 0u32)];
        while let Some((id, extra)) = stack.pop() {
            let (base, k) = self.to_offset(id);
            let off = extra.saturating_add(k);
            match self.get(base) {
                LevelNode::Max(a, b) => {
                    stack.push((b, off));
                    stack.push((a, off));
                }
                LevelNode::Zero | LevelNode::Param(_) | LevelNode::IMax(_, _) => {
                    out.push((base, off));
                }
                LevelNode::Succ(_) => unreachable!("to_offset stripped Succ"),
            }
        }
    }

    /// Merge two ALREADY-NORMALIZED levels under `Max` into canonical normal form.
    fn merge_normalized_max(&mut self, nx: LevelId, ny: LevelId) -> LevelId {
        if nx == ny {
            return nx;
        }
        if nx == LevelId::ZERO {
            return ny;
        }
        if ny == LevelId::ZERO {
            return nx;
        }
        let mut terms = Vec::with_capacity(8);
        self.collect_normalized_terms(nx, &mut terms);
        self.collect_normalized_terms(ny, &mut terms);
        self.build_max_from_terms(terms)
    }

    /// Combine two ALREADY-NORMALIZED levels `nx` and `ny` under `IMax` into canonical normal form.
    /// Precondition: `ny != LevelId::ZERO`.
    fn normalize_imax_normalized(&mut self, nx: LevelId, ny: LevelId) -> LevelId {
        debug_assert_ne!(ny, LevelId::ZERO);
        if self.is_nonzero(ny) {
            return self.merge_normalized_max(nx, ny);
        }
        if nx == LevelId::ZERO || self.is_const_one(nx) || nx == ny {
            return ny;
        }

        // Since `ny` is normalized, non-zero-constant, and NOT `is_nonzero`,
        // every top-level term in `ny` has offset 0 and is either `Param(p)` or `IMax(u, Param(p))`.
        let mut rhs_terms = Vec::with_capacity(4);
        self.collect_normalized_terms(ny, &mut rhs_terms);

        let mut out_terms = Vec::with_capacity(rhs_terms.len() * 2);
        for (atom, off) in rhs_terms {
            debug_assert_eq!(off, 0);
            match self.get(atom) {
                LevelNode::Param(_) => {
                    if nx == atom {
                        out_terms.push((atom, 0));
                    } else {
                        let im = self.intern_node(LevelNode::IMax(nx, atom));
                        out_terms.push((im, 0));
                    }
                }
                LevelNode::IMax(_, p_id) => {
                    // imax(nx, imax(u, p)) = max(imax(nx, p), imax(u, p))
                    out_terms.push((atom, 0));
                    if nx == p_id {
                        out_terms.push((p_id, 0));
                    } else {
                        let im = self.intern_node(LevelNode::IMax(nx, p_id));
                        out_terms.push((im, 0));
                    }
                }
                LevelNode::Zero => {}
                LevelNode::Succ(_) | LevelNode::Max(_, _) => {
                    unreachable!("normalized non-nonzero atom must be Param or IMax");
                }
            }
        }

        if out_terms.is_empty() {
            LevelId::ZERO
        } else {
            self.build_max_from_terms(out_terms)
        }
    }

    /// Canonicalize a non-empty list of `(atom, offset)` terms into a canonical normalized `LevelId`:
    /// 1. Sort canonically by `atom` (breaking ties by `offset`) and deduplicate, keeping max offset.
    /// 2. Drop any `(Param(p), k2)` dominated by `(IMax(_, Param(p)), k1)` with `k1 >= k2`.
    /// 3. Drop `(Zero, c)` if any non-`Zero` term has offset `>= c`.
    /// 4. Pull out common `min_k` as outer `Succ`s and right-fold the remaining `Max` terms.
    fn build_max_from_terms(&mut self, mut terms: Vec<(LevelId, u32)>) -> LevelId {
        if terms.is_empty() {
            return LevelId::ZERO;
        }

        // Step 1: sort by canonical structural order of `atom`, then ascending `offset`.
        terms.sort_by(|&(a1, k1), &(a2, k2)| {
            self.cmp_level_struct(a1, a2).then_with(|| k1.cmp(&k2))
        });

        // Deduplicate by `atom`, keeping the highest offset (which is last in each equal run).
        let mut dedup: Vec<(LevelId, u32)> = Vec::with_capacity(terms.len());
        for (atom, off) in terms {
            if let Some(last) = dedup.last_mut() {
                if last.0 == atom {
                    if off > last.1 {
                        last.1 = off;
                    }
                    continue;
                }
            }
            dedup.push((atom, off));
        }

        // Step 2: drop `(Param(p), k2)` dominated by `(IMax(_, p), k1)` when `k1 >= k2`.
        // Since `Zero < Param < IMax`, all `IMax` terms live in a suffix of `dedup`.
        let first_imax = dedup.partition_point(|&(a, _)| !matches!(self.get(a), LevelNode::IMax(_, _)));
        if first_imax < dedup.len() {
            let mut keep = vec![true; dedup.len()];
            for i in 0..first_imax {
                let (a, k2) = dedup[i];
                if matches!(self.get(a), LevelNode::Param(_)) {
                    for &(im_atom, k1) in &dedup[first_imax..] {
                        if let LevelNode::IMax(_, rhs) = self.get(im_atom) {
                            if rhs == a && k1 >= k2 {
                                keep[i] = false;
                                break;
                            }
                        }
                    }
                }
            }
            let mut idx = 0;
            dedup.retain(|_| {
                let k = keep[idx];
                idx += 1;
                k
            });
        }

        // Step 3: drop `(Zero, c)` if another term exists with offset >= c.
        if dedup.len() > 1 && dedup[0].0 == LevelId::ZERO {
            let zero_off = dedup[0].1;
            let max_non_zero_off = dedup[1..].iter().map(|&(_, k)| k).max().unwrap_or(0);
            if zero_off <= max_non_zero_off {
                dedup.remove(0);
            }
        }

        // Step 4: pull out common minimum offset `min_k` as outer `Succ`s.
        let min_k = dedup.iter().map(|&(_, k)| k).min().unwrap_or(0);

        let mut iter = dedup.into_iter().rev();
        let (last_atom, last_off) = iter.next().unwrap();
        let mut acc = self.add_offset(last_atom, last_off - min_k);
        for (atom, off) in iter {
            let term = self.add_offset(atom, off - min_k);
            acc = self.intern_node(LevelNode::Max(term, acc));
        }
        self.add_offset(acc, min_k)
    }

    /// Deterministic iterative structural comparator (`Zero < Param(NameId) < Succ < Max < IMax`).
    fn cmp_level_struct(&self, a: LevelId, b: LevelId) -> Ordering {
        if a == b {
            return Ordering::Equal;
        }
        let mut stack = vec![(a, b)];
        while let Some((x, y)) = stack.pop() {
            if x == y {
                continue;
            }
            let nx = self.get(x);
            let ny = self.get(y);
            let ord = node_rank(nx).cmp(&node_rank(ny));
            if ord != Ordering::Equal {
                return ord;
            }
            match (nx, ny) {
                (LevelNode::Zero, LevelNode::Zero) => {}
                (LevelNode::Param(p1), LevelNode::Param(p2)) => {
                    let o = p1.0.cmp(&p2.0);
                    if o != Ordering::Equal {
                        return o;
                    }
                }
                (LevelNode::Succ(s1), LevelNode::Succ(s2)) => {
                    stack.push((s1, s2));
                }
                (LevelNode::Max(x1, x2), LevelNode::Max(y1, y2)) => {
                    stack.push((x2, y2));
                    stack.push((x1, y1));
                }
                (LevelNode::IMax(x1, x2), LevelNode::IMax(y1, y2)) => {
                    // Compare RHS param first, then LHS.
                    stack.push((x1, y1));
                    stack.push((x2, y2));
                }
                _ => unreachable!("node_rank matched"),
            }
        }
        Ordering::Equal
    }

    /// Substitute universe parameters `params[i] -> args[i]` in `root` (iterative, DAG-memoized).
    ///
    /// If `params` has duplicate names, the first occurrence wins (matching Lean 4).
    /// Uses smart constructors (`mk_max`, `mk_imax`) on changed subtrees to prune immediately.
    pub fn instantiate_level_params(
        &mut self,
        root: LevelId,
        params: &[NameId],
        args: &[LevelId],
    ) -> LevelId {
        if params.is_empty() || args.is_empty() || root == LevelId::ZERO {
            return root;
        }
        let n = params.len().min(args.len());
        let params = &params[..n];
        let args = &args[..n];

        // Single-node fast path (avoids HashMap allocation for common `Param` / `Succ(Param)`).
        match self.get(root) {
            LevelNode::Zero => return LevelId::ZERO,
            LevelNode::Param(p) => {
                for i in 0..n {
                    if params[i] == p {
                        return args[i];
                    }
                }
                return root;
            }
            _ => {}
        }

        let mut memo: FxHashMap<LevelId, LevelId> = FxHashMap::default();
        let mut stack: Vec<(LevelId, bool)> = vec![(root, false)];

        while let Some((id, ready)) = stack.pop() {
            if memo.contains_key(&id) {
                continue;
            }
            if id == LevelId::ZERO {
                memo.insert(id, LevelId::ZERO);
                continue;
            }
            match self.get(id) {
                LevelNode::Zero => {
                    memo.insert(id, LevelId::ZERO);
                }
                LevelNode::Param(p) => {
                    let mut res = id;
                    for i in 0..n {
                        if params[i] == p {
                            res = args[i];
                            break;
                        }
                    }
                    memo.insert(id, res);
                }
                LevelNode::Succ(inner) => {
                    if !ready {
                        stack.push((id, true));
                        if !memo.contains_key(&inner) {
                            stack.push((inner, false));
                        }
                    } else {
                        let r = memo[&inner];
                        let out = if r == inner { id } else { self.mk_succ(r) };
                        memo.insert(id, out);
                    }
                }
                LevelNode::Max(x, y) => {
                    if !ready {
                        stack.push((id, true));
                        if !memo.contains_key(&y) {
                            stack.push((y, false));
                        }
                        if x != y && !memo.contains_key(&x) {
                            stack.push((x, false));
                        }
                    } else {
                        let rx = memo[&x];
                        let ry = memo[&y];
                        let out = if rx == x && ry == y {
                            id
                        } else {
                            self.mk_max(rx, ry)
                        };
                        memo.insert(id, out);
                    }
                }
                LevelNode::IMax(x, y) => {
                    if !ready {
                        stack.push((id, true));
                        if !memo.contains_key(&y) {
                            stack.push((y, false));
                        }
                        if x != y && !memo.contains_key(&x) {
                            stack.push((x, false));
                        }
                    } else {
                        let rx = memo[&x];
                        let ry = memo[&y];
                        let out = if rx == x && ry == y {
                            id
                        } else {
                            self.mk_imax(rx, ry)
                        };
                        memo.insert(id, out);
                    }
                }
            }
        }

        memo[&root]
    }

    /// Substitute a single universe parameter `param -> replacement` in `l`.
    #[inline]
    pub fn subst_param(&mut self, l: LevelId, param: NameId, replacement: LevelId) -> LevelId {
        self.instantiate_level_params(l, &[param], &[replacement])
    }

    /// Check `l1 <= l2` (`forall sigma, [[l1]]_sigma <= [[l2]]_sigma`).
    ///
    /// Implements Lean 4's exact `is_geq_core(l2, l1)` algorithm iteratively with
    /// `imax` parameter case-splitting (`p := 0` and `p := succ(p)`).
    #[inline]
    pub fn is_leq(&mut self, l1: LevelId, l2: LevelId) -> bool {
        self.is_geq(l2, l1)
    }

    /// Check `a >= b` (`forall sigma, [[a]]_sigma >= [[b]]_sigma`), iteratively with zero recursion.
    pub fn is_geq(&mut self, a_root: LevelId, b_root: LevelId) -> bool {
        // 1-instruction fast paths before touching any hash table.
        if a_root == b_root || b_root == LevelId::ZERO {
            return true;
        }

        let mut work: Vec<(LevelId, LevelId)> = vec![(a_root, b_root)];
        let mut proved: Option<FxHashSet<(LevelId, LevelId)>> = None;

        while let Some((raw_a, raw_b)) = work.pop() {
            if raw_a == raw_b || raw_b == LevelId::ZERO {
                continue;
            }
            let a = self.normalize(raw_a);
            let b = self.normalize(raw_b);
            if a == b || b == LevelId::ZERO {
                continue;
            }
            if a == LevelId::ZERO {
                return false;
            }
            if let Some(ref pset) = proved {
                if pset.contains(&(a, b)) {
                    continue;
                }
            }

            // Strip common outer Succ offsets: `a + m >= b + m <=> a >= b`.
            let (a0, ka) = self.to_offset(a);
            let (b0, kb) = self.to_offset(b);
            let common = ka.min(kb);
            let (a, b, ka, kb) = if common > 0 {
                let nka = ka - common;
                let nkb = kb - common;
                let na = self.add_offset(a0, nka);
                let nb = self.add_offset(b0, nkb);
                if na == nb || nb == LevelId::ZERO {
                    continue;
                }
                if na == LevelId::ZERO {
                    return false;
                }
                (na, nb, nka, nkb)
            } else {
                (a, b, ka, kb)
            };

            // Constant-on-left shortcut: since `b` is normalized, `const(ka) >= b`
            // iff `b` is a constant `<= ka`.
            if a0 == LevelId::ZERO {
                if b0 == LevelId::ZERO && ka >= kb {
                    continue;
                }
                return false;
            }

            // Split top-level `Max` on RHS: exact iff `a >= max(b1, b2) <=> a >= b1 && a >= b2`.
            if let LevelNode::Max(b1, b2) = self.get(b0) {
                let rb1 = self.add_offset(b1, kb);
                let rb2 = self.add_offset(b2, kb);
                work.push((a, rb2));
                work.push((a, rb1));
                continue;
            }

            // Sufficient branch-domination check on `a` against single RHS term `(b0, kb)`.
            // For `imax`-free normalized levels, this check is BOTH sound and complete!
            if self.branch_dominates_atom(a, b0, kb) {
                if let Some(ref mut pset) = proved {
                    pset.insert((a, b));
                }
                continue;
            }

            // Find an undetermined `imax` parameter in `b` or `a` and case-split on `p = 0` vs `p >= 1`.
            let split_param = self
                .find_imax_param(b)
                .or_else(|| self.find_imax_param(a));

            match split_param {
                Some(p) => {
                    if proved.is_none() {
                        proved = Some(FxHashSet::default());
                    }
                    let a_zero = self.subst_param(a, p, LevelId::ZERO);
                    let b_zero = self.subst_param(b, p, LevelId::ZERO);

                    let p_id = self.mk_param(p);
                    let p_succ = self.mk_succ(p_id);
                    let a_succ = self.subst_param(a, p, p_succ);
                    let b_succ = self.subst_param(b, p, p_succ);

                    // Check `p = 0` first (simplifies fastest and rejects counterexamples early).
                    work.push((a_succ, b_succ));
                    work.push((a_zero, b_zero));
                }
                None => {
                    // Both `a` and `b` are `imax`-free and normalized, `b` is an atom `(b0, kb)`,
                    // and no branch of `a` dominates `(b0, kb)` => guaranteed false!
                    return false;
                }
            }
        }

        true
    }

    /// Check whether some `Max`-branch `(t_base, t_off)` of normalized `a` syntactically
    /// dominates `(b0, kb)`.
    ///
    /// Sound for ALL normalized levels; complete whenever both `a` and `b` are `imax`-free.
    fn branch_dominates_atom(&self, a: LevelId, b0: LevelId, kb: u32) -> bool {
        let mut stack = vec![(a, 0u32)];
        while let Some((id, extra)) = stack.pop() {
            let (base, k) = self.to_offset(id);
            let off = extra.saturating_add(k);
            match self.get(base) {
                LevelNode::Max(x, y) => {
                    stack.push((y, off));
                    stack.push((x, off));
                }
                LevelNode::Zero => {
                    if b0 == LevelId::ZERO && off >= kb {
                        return true;
                    }
                }
                LevelNode::Param(_) => {
                    if (b0 == LevelId::ZERO || base == b0) && off >= kb {
                        return true;
                    }
                }
                LevelNode::IMax(_, rhs) => {
                    // `imax(u, p) >= 0` and `imax(u, p) >= p` always hold!
                    if (b0 == LevelId::ZERO || base == b0 || rhs == b0) && off >= kb {
                        return true;
                    }
                }
                LevelNode::Succ(_) => unreachable!("to_offset stripped Succ"),
            }
        }
        false
    }

    /// Find the first undetermined parameter occurring in the RHS of an `IMax` inside `l`.
    /// Because normalized levels always have bare `Param(p)` on the RHS of `IMax`, this returns
    /// `Some(p)` iff `l` contains any `IMax`.
    fn find_imax_param(&self, l: LevelId) -> Option<NameId> {
        if l == LevelId::ZERO {
            return None;
        }
        let mut stack = vec![l];
        let mut visited: Option<FxHashSet<LevelId>> = None;
        let mut steps: u32 = 0;

        while let Some(id) = stack.pop() {
            steps = steps.wrapping_add(1);
            if steps == 32 {
                visited = Some(FxHashSet::default());
            }
            if let Some(ref mut vis) = visited {
                if !vis.insert(id) {
                    continue;
                }
            }
            match self.get(id) {
                LevelNode::Zero | LevelNode::Param(_) => {}
                LevelNode::Succ(inner) => stack.push(inner),
                LevelNode::Max(x, y) => {
                    stack.push(y);
                    if x != y {
                        stack.push(x);
                    }
                }
                LevelNode::IMax(x, y) => {
                    if let LevelNode::Param(p) = self.get(y) {
                        return Some(p);
                    }
                    // Defensive fallback for unnormalized inputs: search `y` before `x`.
                    stack.push(x);
                    stack.push(y);
                }
            }
        }
        None
    }

    /// Check semantic equivalence: `forall sigma, [[l1]]_sigma == [[l2]]_sigma`.
    pub fn is_equiv(&mut self, l1: LevelId, l2: LevelId) -> bool {
        if l1 == l2 {
            return true;
        }
        let n1 = self.normalize(l1);
        let n2 = self.normalize(l2);
        if n1 == n2 {
            return true;
        }
        // For `imax`-free normalized levels, canonical normal form is unique!
        if !self.has_imax(n1) && !self.has_imax(n2) {
            return false;
        }
        self.is_geq(n1, n2) && self.is_geq(n2, n1)
    }

    /// Check pairwise semantic equivalence of two level argument slices.
    pub fn is_equiv_slice(&mut self, ls1: &[LevelId], ls2: &[LevelId]) -> bool {
        if ls1.len() != ls2.len() {
            return false;
        }
        for (&a, &b) in ls1.iter().zip(ls2.iter()) {
            if !self.is_equiv(a, b) {
                return false;
            }
        }
        true
    }
}

#[inline(always)]
fn node_rank(n: LevelNode) -> u8 {
    match n {
        LevelNode::Zero => 0,
        LevelNode::Param(_) => 1,
        LevelNode::Succ(_) => 2,
        LevelNode::Max(_, _) => 3,
        LevelNode::IMax(_, _) => 4,
    }
}

// ============================================================================
// Stateless read-only convenience wrappers operating directly on `&[LevelNode]`
// ============================================================================

/// Read-only exact semantic zero check on a `LevelNode` slice (e.g. `&arena.levels`).
#[inline]
pub fn is_zero(levels: &[LevelNode], l: LevelId) -> bool {
    LevelPool::from_slice(levels).is_zero(l)
}

/// Read-only exact semantic non-zero check on a `LevelNode` slice (e.g. `&arena.levels`).
#[inline]
pub fn is_nonzero(levels: &[LevelNode], l: LevelId) -> bool {
    LevelPool::from_slice(levels).is_nonzero(l)
}

/// Read-only check whether `l` syntactically contains any universe parameter.
#[inline]
pub fn has_param(levels: &[LevelNode], l: LevelId) -> bool {
    LevelPool::from_slice(levels).has_param(l)
}

/// Read-only semantic inequality check `l1 <= l2` on a `LevelNode` slice.
#[inline]
pub fn is_leq(levels: &[LevelNode], l1: LevelId, l2: LevelId) -> bool {
    if l1 == l2 || l1 == LevelId::ZERO {
        return true;
    }
    LevelPool::from_slice(levels).is_leq(l1, l2)
}

/// Read-only semantic inequality check `l1 >= l2` on a `LevelNode` slice.
#[inline]
pub fn is_geq(levels: &[LevelNode], l1: LevelId, l2: LevelId) -> bool {
    is_leq(levels, l2, l1)
}

/// Read-only semantic equivalence check `l1 == l2` on a `LevelNode` slice.
#[inline]
pub fn is_equiv(levels: &[LevelNode], l1: LevelId, l2: LevelId) -> bool {
    if l1 == l2 {
        return true;
    }
    LevelPool::from_slice(levels).is_equiv(l1, l2)
}

// ============================================================================
// Unit Tests (30+ cases covering imax splitting, normalization, deep chains,
// DAG sharing, param substitution, and negative counterexamples)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const U: NameId = NameId(1);
    const V: NameId = NameId(2);
    const W: NameId = NameId(3);
    const Z: NameId = NameId(4);

    fn pool_with_uvwz() -> (LevelPool<'static>, LevelId, LevelId, LevelId, LevelId) {
        let mut p = LevelPool::new();
        let u = p.mk_param(U);
        let v = p.mk_param(V);
        let w = p.mk_param(W);
        let z = p.mk_param(Z);
        (p, u, v, w, z)
    }

    #[test]
    fn test_01_zero_and_nonzero_basics() {
        let (mut p, u, v, _, _) = pool_with_uvwz();
        let zero = p.mk_zero();
        let one = p.mk_const(1);
        let su = p.mk_succ(u);

        assert!(p.is_zero(zero));
        assert!(!p.is_nonzero(zero));

        assert!(!p.is_zero(one));
        assert!(p.is_nonzero(one));

        assert!(!p.is_zero(u));
        assert!(!p.is_nonzero(u));

        assert!(!p.is_zero(su));
        assert!(p.is_nonzero(su));

        let raw_zero_max = p.mk_max_raw(zero, zero);
        assert!(p.is_zero(raw_zero_max));
        assert!(!p.is_nonzero(raw_zero_max));

        let raw_imax_zero = p.mk_imax_raw(su, zero);
        assert!(p.is_zero(raw_imax_zero));
        assert!(!p.is_nonzero(raw_imax_zero));

        let sv = p.mk_succ(v);
        let raw_imax_succ = p.mk_imax_raw(u, sv);
        assert!(!p.is_zero(raw_imax_succ));
        assert!(p.is_nonzero(raw_imax_succ));

        let raw_max_u_one = p.mk_max_raw(u, one);
        assert!(!p.is_zero(raw_max_u_one));
        assert!(p.is_nonzero(raw_max_u_one));
    }

    #[test]
    fn test_02_normalize_max_zero_and_idempotency() {
        let (mut p, u, _, _, _) = pool_with_uvwz();
        let zero = p.mk_zero();

        let m1 = p.mk_max_raw(zero, u);
        let m2 = p.mk_max_raw(u, zero);
        let m3 = p.mk_max_raw(u, u);
        assert_eq!(p.normalize(m1), u);
        assert_eq!(p.normalize(m2), u);
        assert_eq!(p.normalize(m3), u);
    }

    #[test]
    fn test_03_normalize_max_commutativity_and_associativity() {
        let (mut p, u, v, w, _) = pool_with_uvwz();
        let uv = p.mk_max_raw(u, v);
        let vu = p.mk_max_raw(v, u);
        let n_uv = p.normalize(uv);
        let n_vu = p.normalize(vu);
        assert_eq!(n_uv, n_vu);

        let wu = p.mk_max_raw(w, u);
        let lhs = p.mk_max_raw(wu, v);
        let vw = p.mk_max_raw(v, w);
        let rhs = p.mk_max_raw(u, vw);
        let n_lhs = p.normalize(lhs);
        let n_rhs = p.normalize(rhs);
        assert_eq!(n_lhs, n_rhs);
        assert!(p.is_equiv(lhs, rhs));
    }

    #[test]
    fn test_04_normalize_succ_absorption_and_common_offset_extraction() {
        let (mut p, u, v, _, _) = pool_with_uvwz();
        let u1 = p.mk_succ(u);
        let u3 = p.add_offset(u, 3);
        let v1 = p.mk_succ(v);
        let v2 = p.add_offset(v, 2);

        // max (u+1) (u+3) == u+3
        let m_same = p.mk_max_raw(u1, u3);
        assert_eq!(p.normalize(m_same), u3);

        // max (succ u) (succ v) == succ (max u v)
        let m_succ = p.mk_max_raw(u1, v1);
        let uv = p.mk_max_raw(u, v);
        let s_max = p.mk_succ(uv);
        let n_ms = p.normalize(m_succ);
        let n_sm = p.normalize(s_max);
        assert_eq!(n_ms, n_sm);

        // max (u+3) (v+2) == succ (succ (max (succ u) v))
        let m_off = p.mk_max_raw(u3, v2);
        let u1v = p.mk_max_raw(u1, v);
        let expected = p.add_offset(u1v, 2);
        let n_mo = p.normalize(m_off);
        let n_ex = p.normalize(expected);
        assert_eq!(n_mo, n_ex);
    }

    #[test]
    fn test_05_normalize_constant_subsumption() {
        let (mut p, u, _, _, _) = pool_with_uvwz();
        let one = p.mk_const(1);
        let two = p.mk_const(2);
        let three = p.mk_const(3);
        let u1 = p.mk_succ(u);
        let u2 = p.add_offset(u, 2);

        // max 1 (u + 1) == u + 1
        let m1u1 = p.mk_max_raw(one, u1);
        assert_eq!(p.normalize(m1u1), u1);
        // max 2 (u + 2) == u + 2
        let m2u2 = p.mk_max_raw(two, u2);
        assert_eq!(p.normalize(m2u2), u2);
        // max 3 (u + 1) != u + 1, equals succ (max 2 u)
        let m3u1 = p.mk_max_raw(three, u1);
        let m2u = p.mk_max_raw(two, u);
        let s_m2u = p.mk_succ(m2u);
        let n_m3u1 = p.normalize(m3u1);
        let n_sm2u = p.normalize(s_m2u);
        assert_eq!(n_m3u1, n_sm2u);
        assert!(!p.is_equiv(m3u1, u1));
        assert!(p.is_leq(u1, m3u1));
        assert!(!p.is_leq(m3u1, u1));
    }

    #[test]
    fn test_06_normalize_imax_basic_identities() {
        let (mut p, u, v, _, _) = pool_with_uvwz();
        let zero = p.mk_zero();
        let one = p.mk_const(1);
        let sv = p.mk_succ(v);

        // imax u 0 = 0
        let im_u0 = p.mk_imax_raw(u, zero);
        assert_eq!(p.normalize(im_u0), zero);
        // imax (succ u) 0 = 0
        let su = p.mk_succ(u);
        let im_su0 = p.mk_imax_raw(su, zero);
        assert_eq!(p.normalize(im_su0), zero);
        // imax 0 v = v
        let im_0v = p.mk_imax_raw(zero, v);
        assert_eq!(p.normalize(im_0v), v);
        // imax 1 v = v (Sort 1 = Type 0 into Sort v)
        let im_1v = p.mk_imax_raw(one, v);
        assert_eq!(p.normalize(im_1v), v);
        // imax u u = u
        let im_uu = p.mk_imax_raw(u, u);
        assert_eq!(p.normalize(im_uu), u);
        // imax u (succ v) = max u (succ v)
        let im_sv = p.mk_imax_raw(u, sv);
        let mx_sv = p.mk_max_raw(u, sv);
        let n_im = p.normalize(im_sv);
        let n_mx = p.normalize(mx_sv);
        assert_eq!(n_im, n_mx);
    }

    #[test]
    fn test_07_normalize_imax_two_not_simplified() {
        let (mut p, u, _, _, _) = pool_with_uvwz();
        let two = p.mk_const(2);
        // imax 2 u != u (at u = 1: imax 2 1 = 2 != 1) and != 2 (at u = 0: imax 2 0 = 0 != 2)
        let im = p.mk_imax_raw(two, u);
        assert!(!p.is_equiv(im, u));
        assert!(!p.is_equiv(im, two));
        assert!(p.is_leq(u, im));
        assert!(!p.is_leq(im, u));
        assert!(!p.is_leq(two, im));
        assert!(!p.is_leq(im, two));
    }

    #[test]
    fn test_08_imax_leq_max_core_split() {
        let (mut p, u, v, _, _) = pool_with_uvwz();
        let im = p.mk_imax_raw(u, v);
        let mx = p.mk_max_raw(u, v);

        // Classic case-splitting check: imax u v <= max u v, NOT max u v <= imax u v!
        assert!(p.is_leq(im, mx));
        assert!(!p.is_leq(mx, im));
        assert!(!p.is_equiv(im, mx));
    }

    #[test]
    fn test_09_imax_succ_u_u_boundary() {
        let (mut p, u, _, _, _) = pool_with_uvwz();
        let su = p.mk_succ(u);
        let im = p.mk_imax_raw(su, u);

        // u <= imax (succ u) u <= succ u, both strict!
        assert!(p.is_leq(u, im));
        assert!(!p.is_leq(im, u)); // at u = 1: im = 2 > 1
        assert!(p.is_leq(im, su));
        assert!(!p.is_leq(su, im)); // at u = 0: su = 1 > 0 = im
    }

    #[test]
    fn test_10_imax_u_succ_u_collapses_to_succ_u() {
        let (mut p, u, _, _, _) = pool_with_uvwz();
        let su = p.mk_succ(u);
        let im = p.mk_imax_raw(u, su);
        assert_eq!(p.normalize(im), su);
        assert!(p.is_equiv(im, su));
    }

    #[test]
    fn test_11_imax_monotonicity_in_both_args() {
        let (mut p, u, v, w, _) = pool_with_uvwz();
        let su = p.mk_succ(u);
        let sv = p.mk_succ(v);
        let muw = p.mk_max_raw(u, w);
        let mvw = p.mk_max_raw(v, w);

        let im_uv = p.mk_imax_raw(u, v);
        let im_su_v = p.mk_imax_raw(su, v);
        let im_u_sv = p.mk_imax_raw(u, sv);
        let im_muw_v = p.mk_imax_raw(muw, v);
        let im_u_mvw = p.mk_imax_raw(u, mvw);

        assert!(p.is_leq(im_uv, im_su_v));
        assert!(!p.is_leq(im_su_v, im_uv));

        assert!(p.is_leq(im_uv, im_u_sv));
        assert!(!p.is_leq(im_u_sv, im_uv));

        assert!(p.is_leq(im_uv, im_muw_v));
        assert!(!p.is_leq(im_muw_v, im_uv));

        assert!(p.is_leq(im_uv, im_u_mvw));
        assert!(!p.is_leq(im_u_mvw, im_uv));
    }

    #[test]
    fn test_12_imax_shift_vs_outer_succ() {
        let (mut p, u, v, _, _) = pool_with_uvwz();
        let su = p.mk_succ(u);
        let lhs = p.mk_imax_raw(su, v);
        let im_uv = p.mk_imax_raw(u, v);
        let rhs = p.mk_succ(im_uv);

        // imax (u+1) v <= succ (imax u v) ALWAYS
        // Converse fails at v = 0: succ 0 = 1 > 0 = imax (u+1) 0
        assert!(p.is_leq(lhs, rhs));
        assert!(!p.is_leq(rhs, lhs));
    }

    #[test]
    fn test_13_imax_symmetric_max_equivalence() {
        let (mut p, u, v, _, _) = pool_with_uvwz();
        // max (imax u v) (imax v u) == max u v for ALL u, v!
        let im_uv = p.mk_imax_raw(u, v);
        let im_vu = p.mk_imax_raw(v, u);
        let lhs = p.mk_max_raw(im_uv, im_vu);
        let rhs = p.mk_max_raw(u, v);

        assert!(p.is_leq(lhs, rhs));
        assert!(p.is_leq(rhs, lhs));
        assert!(p.is_equiv(lhs, rhs));
    }

    #[test]
    fn test_14_imax_non_associativity() {
        let (mut p, u, v, w, _) = pool_with_uvwz();
        // imax (imax u v) w <= imax u (imax v w), NOT equal (counterexample: u=5, v=0, w=1)!
        let im_uv = p.mk_imax_raw(u, v);
        let lhs = p.mk_imax_raw(im_uv, w);
        let im_vw = p.mk_imax_raw(v, w);
        let rhs = p.mk_imax_raw(u, im_vw);

        assert!(p.is_leq(lhs, rhs));
        assert!(!p.is_leq(rhs, lhs));
        assert!(!p.is_equiv(lhs, rhs));
    }

    #[test]
    fn test_15_imax_right_distributivity_over_max_and_imax() {
        let (mut p, u, v, w, _) = pool_with_uvwz();

        // imax u (max v w) == max (imax u v) (imax u w)
        let mvw = p.mk_max_raw(v, w);
        let lhs1 = p.mk_imax_raw(u, mvw);
        let im_uv = p.mk_imax_raw(u, v);
        let im_uw = p.mk_imax_raw(u, w);
        let rhs1 = p.mk_max_raw(im_uv, im_uw);
        let n_lhs1 = p.normalize(lhs1);
        let n_rhs1 = p.normalize(rhs1);
        assert_eq!(n_lhs1, n_rhs1);
        assert!(p.is_equiv(lhs1, rhs1));

        // imax u (imax v w) == max (imax u w) (imax v w)
        let im_vw = p.mk_imax_raw(v, w);
        let lhs2 = p.mk_imax_raw(u, im_vw);
        let rhs2 = p.mk_max_raw(im_uw, im_vw);
        let n_lhs2 = p.normalize(lhs2);
        let n_rhs2 = p.normalize(rhs2);
        assert_eq!(n_lhs2, n_rhs2);
        assert!(p.is_equiv(lhs2, rhs2));
    }

    #[test]
    fn test_16_imax_left_distributivity_over_max() {
        let (mut p, u, v, w, _) = pool_with_uvwz();
        // imax (max u v) w == max (imax u w) (imax v w)
        let muv = p.mk_max_raw(u, v);
        let lhs = p.mk_imax_raw(muv, w);
        let im_uw = p.mk_imax_raw(u, w);
        let im_vw = p.mk_imax_raw(v, w);
        let rhs = p.mk_max_raw(im_uw, im_vw);
        assert!(p.is_equiv(lhs, rhs));
    }

    #[test]
    fn test_17_imax_absorbs_rhs_param_in_lhs() {
        let (mut p, u, v, _, _) = pool_with_uvwz();
        // imax (max u v) v == imax u v
        let muv = p.mk_max_raw(u, v);
        let lhs = p.mk_imax_raw(muv, v);
        let rhs = p.mk_imax_raw(u, v);
        assert!(p.is_equiv(lhs, rhs));

        // max (imax u v) v == imax u v
        let lhs2 = p.mk_max_raw(rhs, v);
        let n_lhs2 = p.normalize(lhs2);
        let n_rhs = p.normalize(rhs);
        assert_eq!(n_lhs2, n_rhs);
        assert!(p.is_equiv(lhs2, rhs));
    }

    #[test]
    fn test_18_imax_three_way_splitting() {
        let (mut p, u, v, w, z) = pool_with_uvwz();
        // max (imax u v) (max (imax v w) (imax w z)) <= max u (max v (max w z))
        let im_uv = p.mk_imax_raw(u, v);
        let im_vw = p.mk_imax_raw(v, w);
        let im_wz = p.mk_imax_raw(w, z);
        let m_im_vw_wz = p.mk_max_raw(im_vw, im_wz);
        let lhs = p.mk_max_raw(im_uv, m_im_vw_wz);

        let mwz = p.mk_max_raw(w, z);
        let mvwz = p.mk_max_raw(v, mwz);
        let rhs = p.mk_max_raw(u, mvwz);
        assert!(p.is_leq(lhs, rhs));
        assert!(!p.is_leq(rhs, lhs)); // counterexample: u=5, v=0, w=0, z=0 => lhs=0, rhs=5
    }

    #[test]
    fn test_19_max_offset_counterexamples() {
        let (mut p, u, v, _, _) = pool_with_uvwz();
        let su = p.mk_succ(u);
        let sv = p.mk_succ(v);
        let m1 = p.mk_max_raw(su, v);
        let m2 = p.mk_max_raw(u, sv);
        assert!(!p.is_leq(m1, m2));
        assert!(!p.is_leq(m2, m1));
        assert!(!p.is_equiv(m1, m2));

        let m3 = p.mk_max_raw(su, sv);
        assert!(p.is_leq(m1, m3));
        assert!(p.is_leq(m2, m3));
        assert!(!p.is_leq(m3, m1));
        assert!(!p.is_leq(m3, m2));
    }

    #[test]
    fn test_20_constants_and_params_ordering() {
        let (mut p, u, v, _, _) = pool_with_uvwz();
        let zero = p.mk_zero();
        let c1 = p.mk_const(1);
        let c5 = p.mk_const(5);
        let c10 = p.mk_const(10);

        assert!(p.is_leq(zero, zero));
        assert!(p.is_leq(zero, c5));
        assert!(p.is_leq(zero, u));
        assert!(p.is_leq(c1, c5));
        assert!(p.is_leq(c5, c10));
        assert!(!p.is_leq(c10, c5));
        assert!(!p.is_leq(c1, zero));

        // Constant vs param: 5 <= u+5, NOT 5 <= u+4, NOT u <= 10
        let u4 = p.add_offset(u, 4);
        let u5 = p.add_offset(u, 5);
        assert!(p.is_leq(c5, u5));
        assert!(!p.is_leq(c5, u4));
        assert!(!p.is_leq(u, c10));
        assert!(!p.is_leq(u, v));
        assert!(!p.is_leq(v, u));
    }

    #[test]
    fn test_21_instantiate_level_params_basic_and_simultaneous() {
        let (mut p, u, v, w, _) = pool_with_uvwz();
        let su = p.mk_succ(u);
        let expr = p.mk_imax_raw(su, v);

        // Substitute v := 0 -> imax (succ u) 0 = 0
        let r_zero = p.instantiate_level_params(expr, &[V], &[LevelId::ZERO]);
        assert_eq!(p.normalize(r_zero), LevelId::ZERO);

        // Substitute v := succ w -> max (succ u) (succ w)
        let sw = p.mk_succ(w);
        let r_sw = p.instantiate_level_params(expr, &[V], &[sw]);
        let muw = p.mk_max_raw(u, w);
        let expected = p.mk_succ(muw);
        assert!(p.is_equiv(r_sw, expected));

        // Simultaneous swap u <-> v (must NOT sequentially overwrite!)
        let uv_asym = p.mk_max_raw(su, v);
        let swapped = p.instantiate_level_params(uv_asym, &[U, V], &[v, u]);
        let sv = p.mk_succ(v);
        let expected_swap = p.mk_max_raw(sv, u);
        assert!(p.is_equiv(swapped, expected_swap));
        assert!(!p.is_equiv(swapped, uv_asym));
    }

    #[test]
    fn test_22_instantiate_level_params_duplicate_and_unused() {
        let (mut p, u, v, w, _) = pool_with_uvwz();
        let c3 = p.mk_const(3);
        let c7 = p.mk_const(7);

        // Duplicate param: first wins
        let r = p.instantiate_level_params(u, &[U, U], &[c3, c7]);
        assert_eq!(r, c3);

        // Unbound param untouched
        let muw = p.mk_max_raw(u, w);
        let r2 = p.instantiate_level_params(muw, &[V], &[c7]);
        assert!(p.is_equiv(r2, muw));

        // Empty param list is identity
        let orig = p.mk_imax_raw(u, v);
        assert_eq!(p.instantiate_level_params(orig, &[], &[]), orig);
    }

    #[test]
    fn test_23_collect_and_query_params() {
        let (mut p, u, v, w, _) = pool_with_uvwz();
        let sw = p.mk_succ(w);
        let mvu = p.mk_max_raw(v, u);
        let im = p.mk_imax_raw(u, mvu);
        let l = p.mk_max_raw(sw, im);
        assert!(p.has_param(l));
        assert!(p.contains_param(l, U));
        assert!(p.contains_param(l, V));
        assert!(p.contains_param(l, W));
        assert!(!p.contains_param(l, Z));

        let mut params = Vec::new();
        p.collect_params(l, &mut params);
        assert_eq!(params, vec![U, V, W]);

        let c5 = p.mk_const(5);
        assert!(!p.has_param(c5));
    }

    #[test]
    fn test_24_deep_succ_chain_no_stack_overflow() {
        let mut p = LevelPool::new();
        let u = p.mk_param(U);
        let deep_10k = p.add_offset(u, 10_000);
        let deep_10k_1 = p.mk_succ(deep_10k);

        assert_eq!(p.to_offset(deep_10k), (u, 10_000));
        assert!(p.is_nonzero(deep_10k));
        assert!(!p.is_zero(deep_10k));
        assert!(p.has_param(deep_10k));
        assert!(p.is_leq(deep_10k, deep_10k_1));
        assert!(!p.is_leq(deep_10k_1, deep_10k));

        let zero_10k = p.instantiate_level_params(deep_10k, &[U], &[LevelId::ZERO]);
        assert_eq!(p.to_offset(zero_10k), (LevelId::ZERO, 10_000));
    }

    #[test]
    fn test_25_deep_diamond_dag_no_exponential_blowup() {
        let mut p = LevelPool::new();
        let u = p.mk_param(U);
        let v = p.mk_param(V);

        // Build a 500-deep diamond DAG: d_{k+1} = max(d_k, d_k) -> 2^500 tree paths!
        let base_uv = p.mk_max_raw(u, v);
        let mut d = base_uv;
        for _ in 0..500 {
            d = p.mk_max_raw(d, d);
        }
        assert!(!p.is_zero(d));
        assert!(!p.is_nonzero(d));
        assert!(p.has_param(d));
        let norm_d = p.normalize(d);
        let norm_base = p.normalize(base_uv);
        assert_eq!(norm_d, norm_base);

        let subst_d = p.instantiate_level_params(d, &[U, V], &[LevelId::ZERO, LevelId::ZERO]);
        assert!(p.is_zero(subst_d));
    }

    #[test]
    fn test_26_deep_left_skewed_max_and_imax_chain_no_stack_overflow() {
        let mut p = LevelPool::new();
        let u = p.mk_param(U);

        // 5,000-deep nested Max chain
        let mut acc = LevelId::ZERO;
        for i in 0..5_000u32 {
            let term = if i % 100 == 0 { u } else { LevelId::ZERO };
            acc = p.mk_max_raw(acc, term);
        }
        assert_eq!(p.normalize(acc), u);

        // 5,000-deep nested IMax(IMax(...), u) chain
        let c2 = p.mk_const(2);
        let mut im_acc = c2;
        for _ in 0..5_000 {
            im_acc = p.mk_imax_raw(im_acc, u);
        }
        let expected = p.mk_imax_raw(c2, u);
        assert!(p.is_equiv(im_acc, expected));
    }

    #[test]
    fn test_27_two_tier_global_arena_view() {
        let mut arena = GlobalArena::new();
        // Manually populate GlobalArena::levels as Role 1's parser would:
        // 0: Zero
        // 1: Param(U)
        // 2: Param(V)
        // 3: Succ(2)
        // 4: IMax(1, 3)  -- unnormalized imax u (succ v)
        // 5: Max(3, 1)   -- unnormalized max (succ v) u
        arena.levels.push(LevelNode::Param(U)); // 1
        arena.levels.push(LevelNode::Param(V)); // 2
        arena.levels.push(LevelNode::Succ(LevelId(2))); // 3
        arena.levels.push(LevelNode::IMax(LevelId(1), LevelId(3))); // 4
        arena.levels.push(LevelNode::Max(LevelId(3), LevelId(1))); // 5

        // Stateless convenience wrappers on `&arena.levels`
        assert!(is_nonzero(&arena.levels, LevelId(4)));
        assert!(!is_zero(&arena.levels, LevelId(4)));
        assert!(has_param(&arena.levels, LevelId(4)));
        assert!(is_equiv(&arena.levels, LevelId(4), LevelId(5)));
        assert!(is_leq(&arena.levels, LevelId(1), LevelId(4)));
        assert!(is_leq(&arena.levels, LevelId(3), LevelId(4)));
        assert!(!is_leq(&arena.levels, LevelId(4), LevelId(1)));

        // Two-tier LevelPool borrowing `&arena`
        let mut pool = LevelPool::from_arena(&arena);
        assert!(pool.is_equiv(LevelId(4), LevelId(5)));
        assert!(pool.is_equiv_slice(&[LevelId(4), LevelId(1)], &[LevelId(5), LevelId(1)]));
        assert!(!pool.is_equiv_slice(&[LevelId(4), LevelId(1)], &[LevelId(5), LevelId(2)]));
        pool.clear_scratch();
        assert_eq!(pool.scratch_len(), 0);
        assert!(pool.is_equiv(LevelId(4), LevelId(5)));
    }

    #[test]
    fn test_28_prop_impredicativity_pi_levels() {
        // Lean 4 Pi typing rule: `(x : Sort u) -> Sort v : Sort (imax u v)`
        // When codomain is Prop (v = 0), `(x : Sort u) -> Prop : Prop` regardless of `u`!
        let (mut p, u, v, _, _) = pool_with_uvwz();
        let prop = p.mk_zero();
        let type0 = p.mk_const(1);
        let type_u = p.mk_succ(u);

        // (x : Type u) -> Prop : Sort (imax (u+1) 0) == Prop
        let pi_into_prop = p.mk_imax(type_u, prop);
        assert_eq!(pi_into_prop, prop);

        // (x : Prop) -> Type 0 : Sort (imax 0 1) == Type 0
        let prop_to_type0 = p.mk_imax(prop, type0);
        assert_eq!(prop_to_type0, type0);

        // (x : Type 0) -> Sort v : Sort (imax 1 v) == Sort v
        let type0_to_v = p.mk_imax(type0, v);
        assert_eq!(type0_to_v, v);
    }

    #[test]
    fn test_29_exhaustive_semantic_oracle_small_assignments() {
        // Property-based oracle: evaluate every level expression on all assignments in {0,1,2,3}^3
        // and verify `is_leq` & `is_equiv` agree 100% with the mathematical semantics!
        fn eval(p: &LevelPool<'_>, l: LevelId, env: [u32; 3]) -> u32 {
            match p.get(l) {
                LevelNode::Zero => 0,
                LevelNode::Param(NameId(1)) => env[0],
                LevelNode::Param(NameId(2)) => env[1],
                LevelNode::Param(NameId(3)) => env[2],
                LevelNode::Param(_) => 0,
                LevelNode::Succ(a) => eval(p, a, env) + 1,
                LevelNode::Max(a, b) => eval(p, a, env).max(eval(p, b, env)),
                LevelNode::IMax(a, b) => {
                    let bv = eval(p, b, env);
                    if bv == 0 { 0 } else { eval(p, a, env).max(bv) }
                }
            }
        }

        let (mut p, u, v, w, _) = pool_with_uvwz();
        let zero = p.mk_zero();
        let one = p.mk_const(1);
        let two = p.mk_const(2);
        let su = p.mk_succ(u);
        let sv = p.mk_succ(v);

        let m_uv = p.mk_max_raw(u, v);
        let m_su_v = p.mk_max_raw(su, v);
        let m_u_1 = p.mk_max_raw(u, one);
        let m_u_2 = p.mk_max_raw(u, two);
        let im_uv = p.mk_imax_raw(u, v);
        let im_vu = p.mk_imax_raw(v, u);
        let im_su_v = p.mk_imax_raw(su, v);
        let im_su_u = p.mk_imax_raw(su, u);
        let im_2_u = p.mk_imax_raw(two, u);
        let s_im_uv = p.mk_succ(im_uv);
        let im_im_uv_w = p.mk_imax_raw(im_uv, w);
        let im_vw = p.mk_imax_raw(v, w);
        let im_u_im_vw = p.mk_imax_raw(u, im_vw);
        let m_im_uv_vu = p.mk_max_raw(im_uv, im_vu);
        let im_m_uv_w = p.mk_imax_raw(m_uv, w);

        let exprs = vec![
            zero,
            one,
            two,
            u,
            v,
            su,
            sv,
            m_uv,
            m_su_v,
            m_u_1,
            m_u_2,
            im_uv,
            im_vu,
            im_su_v,
            im_su_u,
            im_2_u,
            s_im_uv,
            im_im_uv_w,
            im_u_im_vw,
            m_im_uv_vu,
            im_m_uv_w,
        ];

        // First verify normalization preserves semantics on all 4^3 = 64 assignments
        // and is genuinely idempotent (even after clearing norm_cache).
        for &e in &exprs {
            let n = p.normalize(e);
            p.norm_cache.clear();
            let n2 = p.normalize(n);
            assert_eq!(n, n2, "normalize must be idempotent");
            for a in 0..4 {
                for b in 0..4 {
                    for c in 0..4 {
                        assert_eq!(
                            eval(&p, e, [a, b, c]),
                            eval(&p, n, [a, b, c]),
                            "normalize altered semantics"
                        );
                    }
                }
            }
        }

        // Next verify `is_leq` and `is_equiv` match semantic oracle on ALL 21 x 21 = 441 pairs!
        // (For degree <= 2 offsets over 3 vars, domain {0..=4} is complete for refutation.)
        for &e1 in &exprs {
            for &e2 in &exprs {
                let mut sem_leq = true;
                let mut sem_eq = true;
                for a in 0..5 {
                    for b in 0..5 {
                        for c in 0..5 {
                            let v1 = eval(&p, e1, [a, b, c]);
                            let v2 = eval(&p, e2, [a, b, c]);
                            if v1 > v2 {
                                sem_leq = false;
                            }
                            if v1 != v2 {
                                sem_eq = false;
                            }
                        }
                    }
                }
                let actual_leq = p.is_leq(e1, e2);
                assert_eq!(
                    actual_leq,
                    sem_leq,
                    "is_leq mismatch for {:?} vs {:?}",
                    p.get(e1),
                    p.get(e2)
                );
                let actual_eq = p.is_equiv(e1, e2);
                assert_eq!(
                    actual_eq,
                    sem_eq,
                    "is_equiv mismatch for {:?} vs {:?}",
                    p.get(e1),
                    p.get(e2)
                );
            }
        }
    }

    #[test]
    fn test_30_normalize_idempotency_and_subsumption_with_imax_and_const() {
        let (mut p, u, v, _, _) = pool_with_uvwz();
        let one = p.mk_const(1);
        let im_uv = p.mk_imax_raw(u, v);
        // max 1 (max (imax u v) v): v is subsumed by imax u v, 1 is NOT subsumed (at v=0, max=1)
        let m_im_v = p.mk_max_raw(im_uv, v);
        let e1 = p.mk_max_raw(one, m_im_v);
        let e2 = p.mk_max_raw(one, im_uv);
        let n1 = p.normalize(e1);
        let n2 = p.normalize(e2);
        assert_eq!(n1, n2);
        assert!(p.is_equiv(e1, e2));

        // max 1 (max (succ (imax u v)) v): BOTH 1 and v are subsumed by succ (imax u v)!
        let s_im = p.mk_succ(im_uv);
        let m_sim_v = p.mk_max_raw(s_im, v);
        let e3 = p.mk_max_raw(one, m_sim_v);
        let n3 = p.normalize(e3);
        let n4 = p.normalize(s_im);
        assert_eq!(n3, n4);
        assert!(p.is_equiv(e3, s_im));
    }
}
