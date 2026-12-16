//! Demand-Driven Call-by-Need Closed Scalar Evaluator (`Nat` / `Bool` / Symbolic Bits / Verified Prelude).
//!
//! Pure-core (`#![forbid(unsafe_code)]`, zero I/O, `--no-default-features` compatible) accelerator
//! invoked from `defeq.rs` when observing closed scalar values (`Nat` literals or `Bool.true` /
//! `Bool.false`).
//!
//! Soundness invariants:
//! - Returns `Option<ScalarResult>`: ANY stuck term, open variable (`FVar`/`BVar`), universe
//!   parameter, unverified primitive, forged declaration, fuel exhaustion, or memory cap returns
//!   `None` and falls back to the general `defeq` checker.
//! - NEVER unfolds `Decl::Theorem`, `Decl::Opaque`, `Decl::Axiom`, or non-`Safe` `Decl::Definition`.
//! - Strictly enforces `tc.decl_cutoff` (`env.get_registered(tc.decl_cutoff, name)`) and universe
//!   level arity on every constant dispatch.
//! - Prelude shortcuts (`ite`, `dite`, `List.length`, `List.get`) and binary operator wrappers
//!   (`HAdd.hAdd`, `HMul.hMul`, `HShiftRight.hShiftRight`, etc.) are ONLY enabled after
//!   machine-checked symbolic probes against the actual registered definitions at `decl_cutoff`.
//! - Enforces `MAX_NAT_RESULT_BITS` (`1 << 24`) on all bit shifts, powers, and big integers.

use std::borrow::Cow;

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use rustc_hash::FxHashMap;

use crate::arena::intern::{expr_uses, NativeNatBinOp};
use crate::kernel::expr_pool::SCRATCH_EXPR_BIT;
use crate::kernel::nat_fast::{
    add_big_ref, add_big_small_ref, big_rem_u64, big_shr_to_u64, div_big_ref, div_big_u64_ref,
    gcd_big_ref, gcd_u64, masked_shr, mul_big_ref, mul_big_small_ref, pow_big_u32_ref, rem_big_ref,
    shift_left_big_u32_checked, shifted_land_big, sub_big_ref, sub_big_small_ref, NatVal,
    SparseFactors, MAX_NAT_RESULT_BITS,
};
use crate::kernel::whnf::{self, NbeVal, EMPTY_ENV, EMPTY_LEVEL_SLICE, EMPTY_SPINE};
use crate::kernel::{ExprStore, KernelEnv, TcState};
use crate::types::{
    expr_flags, Decl, DeclId, DefinitionSafety, EnvId, ExprId, ExprTag, NameId, QuotKind, ValId,
};

/// Closed scalar observation result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ScalarResult {
    NatSmall(u64),
    NatBig(BigUint),
    Bool(bool),
}

// ============================================================================
// Compact 32-bit Tagged Values (`T`) & Heap Cells
// ============================================================================

type T = u32;
const KIND: u32 = 3 << 30;
const ID: u32 = !KIND;
const SYM: u32 = 1 << 30;
const NUM: u32 = 2 << 30;
const RAW: u32 = 3 << 30;

const COPIED_ALL: u32 = 1 << 31;

/// Maximum reduction steps for one demanded scalar evaluation before falling back to `defeq`.
const MAX_DEMAND_FUEL: u64 = 250_000_000;
/// Maximum live cells retained after GC before falling back to `defeq`.
const MAX_LIVE_CELLS: usize = 8_000_000;
/// Initial GC cell threshold (1M cells).
const INITIAL_CELL_THRESHOLD: usize = 1 << 20;
/// Minimum allowance for new BigUint payloads between collections.
const INITIAL_BYTE_TARGET: usize = 4 << 20;
/// Preserve the old headroom for computations with large object graphs.
const MAX_BYTE_GROWTH: usize = 80 << 20;
/// Maximum byte target for BigUint heap (384 MiB).
const MAX_BYTE_TARGET: usize = 384 << 20;

/// Contiguous constructor field span in `packed` (stored in argument-stack order: last field at offset 0).
#[derive(Clone, Copy, Debug, Default)]
struct Fields {
    start: u32,
    len: u32,
}

impl Fields {
    #[inline(always)]
    fn slice(self, packed: &[T]) -> &[T] {
        &packed[self.start as usize..self.start as usize + self.len as usize]
    }

    #[inline(always)]
    fn append(packed: &mut Vec<T>, xs: &[T]) -> Option<Self> {
        let start = u32::try_from(packed.len()).ok()?;
        let len = u32::try_from(xs.len()).ok()?;
        packed.extend_from_slice(xs);
        Some(Self { start, len })
    }
}

#[derive(Clone, Copy, Debug)]
enum Cell {
    Empty,
    Busy,
    Alias(T),
    Moved(T),
    Thunk(ExprId, T),
    Lam(ExprId, T),
    App(T, T),
    Proj(u32, T),
    Data(NameId, Fields),
    /// Monomorphic `Nat -> Sort _` inductive family (e.g., `Fin n`) for `Eq.rec` K-reduction.
    Family(NameId, T),
    Wide(u64),
    Big(u32),
    /// Symbolic `base >> offset` over a `Big` cell.
    Shifted(T, u32),
    /// Symbolic `1 << exp` (`exp < MAX_NAT_RESULT_BITS`).
    Power(u32),
    /// Symbolic `(1 << width) - 1` (`width <= MAX_NAT_RESULT_BITS`).
    Ones(u32),
    /// Symbolic `((1 << width) - 1) ^ base` (bitwise complement at width).
    Inverted(T, u32),
}

#[derive(Clone, Copy, Debug)]
enum Control {
    Atom(T),
    Code(ExprId, T),
}

use Control::{Atom, Code};

#[derive(Clone, Copy, Debug)]
enum IndexMode {
    Plain,
    Optional,
    Inhabited(T),
}

#[derive(Clone, Copy, Debug)]
enum Need {
    Memo,
    Succ,
    Left(NativeNatBinOp),
    Right(NativeNatBinOp, T),
    /// Only this frame can reach the freshly allocated left operand.
    OwnedRight(NativeNatBinOp, T),
    Project(u32),
    Rec(DeclId),
    Quot,
    KLeft,
    KRight(T),
    FieldLeft(T),
    Branch(bool),
    Length(T, u32),
    GetFin,
    GetVal(IndexMode),
    Index(u32, IndexMode),
}

#[derive(Clone, Copy, Debug)]
struct Frame {
    need: Need,
    base: usize,
    update: T,
}

// ============================================================================
// Verified Prelude Shortcut Cache (Per-TcState, Monotonic Cutoff Safe)
// ============================================================================

#[derive(Clone, Copy, Debug)]
struct VerifiedEntry {
    /// Minimum `tc.decl_cutoff` at which this shortcut is valid (strictly `>` max `DeclId` probed).
    min_cutoff: u32,
    /// Verified active (or `false` if probed and rejected for this arena).
    ok: bool,
}

/// Per-worker cache of machine-checked prelude shortcuts & symbolic binary operators.
/// Never trusts names alone; every shortcut is proven against the actual registered definitions.
#[derive(Debug, Default)]
pub(crate) struct ScalarPrimsCache {
    dite: Option<VerifiedEntry>,
    ite: Option<VerifiedEntry>,
    list_brec_on: Option<VerifiedEntry>,
    list_length: Option<VerifiedEntry>,
    list_get: Option<VerifiedEntry>,
    list_get_opt: Option<VerifiedEntry>,
    list_get_bang: Option<VerifiedEntry>,
    /// Closed global `ExprId -> (min_cutoff, Option<NativeNatBinOp>)` verified by symbolic probe.
    binary_ops: FxHashMap<ExprId, (u32, Option<NativeNatBinOp>)>,
}

impl ScalarPrimsCache {
    pub(crate) fn shrink_if_bloated(&mut self) {
        if self.binary_ops.capacity() > 1024 {
            self.binary_ops.clear();
            self.binary_ops.shrink_to(256);
        }
    }
}

/// Weak entries survive only until the next copying collection. Keep the
/// full keys densely packed and probe a small array of fingerprints and
/// 16-bit offsets. A fingerprint is never sufficient to reuse a thunk.
#[derive(Debug, Default)]
struct WeakThunks {
    index: Vec<u32>,
    entries: Vec<([u32; 4], T)>,
}

impl WeakThunks {
    const LIMIT: usize = 1 << 16;
    const TAG: u32 = 0xffff_0000;

    #[inline]
    fn hash([e, x, y, z]: [u32; 4]) -> u32 {
        let a = (u64::from(e) << 32) | u64::from(x);
        let b = (u64::from(y) << 32) | u64::from(z);
        let h = a ^ b.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let h = (h ^ (h >> 32)).wrapping_mul(0xd6e8_feb8_6659_fd93);
        // Zero denotes an empty slot, including for entry zero.
        ((h >> 32) as u32) | (1 << 31)
    }

    #[cold]
    fn grow(&mut self) {
        let size = (self.index.len() * 2).max(32);
        let mut index = vec![0; size];
        for (i, &(key, _)) in self.entries.iter().enumerate() {
            let hash = Self::hash(key);
            let mut p = hash as usize & (size - 1);
            while index[p] != 0 {
                p = (p + 1) & (size - 1);
            }
            index[p] = (hash & Self::TAG) | i as u32;
        }
        self.index = index;
    }

    #[inline]
    fn clear(&mut self) {
        if !self.entries.is_empty() {
            self.index.fill(0);
            self.entries.clear();
        }
    }

    #[inline]
    fn lookup(&self, key: [u32; 4], hash: u32) -> Result<T, usize> {
        let mask = self.index.len() - 1;
        let mut p = hash as usize & mask;
        loop {
            let slot = self.index[p];
            if slot == 0 {
                return Err(p);
            }
            if (slot ^ hash) & Self::TAG == 0 {
                let (saved, t) = self.entries[slot as u16 as usize];
                if saved == key {
                    return Ok(t);
                }
            }
            p = (p + 1) & mask;
        }
    }

    #[inline]
    fn get_or_insert(&mut self, key: [u32; 4], make: impl FnOnce() -> Option<T>) -> Option<T> {
        let hash = Self::hash(key);
        if self.index.is_empty() {
            self.grow();
        }
        let mut p = match self.lookup(key, hash) {
            Ok(t) => return Some(t),
            Err(p) => p,
        };
        let t = make()?;
        let i = self.entries.len();
        if i < Self::LIMIT {
            if i * 2 == self.index.len() {
                self.grow();
                p = self.lookup(key, hash).unwrap_err();
            }
            self.entries.push((key, t));
            self.index[p] = (hash & Self::TAG) | i as u32;
        }
        Some(t)
    }
}

/// One-based environment handles are independent of value handles. A zero
/// parent ends the chain. Only the collector tags parent links.
#[derive(Clone, Copy, Debug)]
struct Binding {
    value: T,
    parent: T,
}

/// Reusable heap & stack buffers for `ScalarMachine`, avoiding per-call allocations.
#[derive(Debug, Default)]
pub(crate) struct ScalarEvalScratch {
    cells: Vec<Cell>,
    bindings: Vec<Binding>,
    packed: Vec<T>,
    bigs: Vec<Option<BigUint>>,
    args: Vec<T>,
    frames: Vec<Frame>,
    closed: FxHashMap<ExprId, T>,
    weak: WeakThunks,
    captured: FxHashMap<(ExprId, T), T>,
    lengths: FxHashMap<T, u32>,
    mask_cache: FxHashMap<ExprId, u32>,
    val_map: FxHashMap<ValId, T>,
    env_map: FxHashMap<EnvId, T>,
}

impl ScalarEvalScratch {
    #[inline]
    fn reset_for_run(&mut self) {
        self.cells.clear();
        self.bindings.clear();
        self.cells.push(Cell::Empty);
        self.packed.clear();
        self.bigs.clear();
        self.args.clear();
        self.frames.clear();
        self.closed.clear();
        self.weak.clear();
        self.captured.clear();
        self.lengths.clear();
        self.mask_cache.clear();
        self.val_map.clear();
        self.env_map.clear();
    }

    pub(crate) fn shrink_if_bloated(&mut self) {
        if self.cells.capacity() > 65_536 {
            self.cells = Vec::new();
        }
        if self.bindings.capacity() > 65_536 {
            self.bindings = Vec::new();
        }
        if self.packed.capacity() > 65_536 {
            self.packed = Vec::new();
        }
        if self.bigs.capacity() > 4_096 {
            self.bigs = Vec::new();
        }
        if self.args.capacity() > 8_192 {
            self.args = Vec::new();
        }
        if self.frames.capacity() > 8_192 {
            self.frames = Vec::new();
        }
        if self.closed.capacity() > 4_096 {
            self.closed = FxHashMap::default();
        }
        if self.weak.entries.capacity() > 4_096 {
            self.weak = WeakThunks::default();
        }
        if self.captured.capacity() > 1_024 {
            self.captured = FxHashMap::default();
        }
        if self.lengths.capacity() > 4_096 {
            self.lengths = FxHashMap::default();
        }
        if self.mask_cache.capacity() > 2_048 {
            self.mask_cache = FxHashMap::default();
        }
        if self.val_map.capacity() > 4_096 {
            self.val_map = FxHashMap::default();
        }
        if self.env_map.capacity() > 2_048 {
            self.env_map = FxHashMap::default();
        }
    }
}

// ============================================================================
// Public Entry Points for `defeq.rs`
// ============================================================================

#[inline]
fn is_verified_unit_ctor(env: &KernelEnv<'_>, cutoff: u32, name: NameId) -> bool {
    env.get_ctor(cutoff, name)
        .is_some_and(|c| !c.is_unsafe && c.num_params == 0 && c.num_fields == 0)
}

/// Returns `true` iff `val` is already an observed scalar (`LitNat`, `Bool.true`, `Bool.false`, or `Nat.zero`).
#[inline]
pub(crate) fn is_scalar_val(env: &KernelEnv<'_>, tc: &TcState<'_>, val: ValId) -> bool {
    match *tc.nbe.get_val(val) {
        NbeVal::LitNatSmall(_) | NbeVal::LitNatBig(_) => true,
        NbeVal::ConstLazy {
            name,
            levels,
            spine,
        } if levels == EMPTY_LEVEL_SLICE && spine == EMPTY_SPINE => {
            let n = Some(name);
            (n == env.well_known.bool_true
                || n == env.well_known.bool_false
                || n == env.well_known.nat_zero)
                && is_verified_unit_ctor(env, tc.decl_cutoff, name)
        }
        NbeVal::Sort(_)
        | NbeVal::Lam { .. }
        | NbeVal::Pi { .. }
        | NbeVal::ConstLazy { .. }
        | NbeVal::MemoConst { .. }
        | NbeVal::NeutralFVar { .. }
        | NbeVal::NeutralBVar { .. }
        | NbeVal::NeutralProj { .. }
        | NbeVal::LitStr(_)
        | NbeVal::Thunk { .. } => false,
    }
}

/// Fast O(1) eligibility filter for a closed reducible compound term before invoking `ScalarMachine`.
#[inline]
pub(crate) fn is_reducible_closed_candidate(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    val: ValId,
) -> bool {
    match *tc.nbe.get_val(val) {
        NbeVal::Thunk {
            expr,
            env: t_env,
            lsubst,
            ..
        } => {
            if !lsubst.is_empty() {
                return false;
            }
            let clean = tc.pool.strip_mdata(expr);
            let Some(hot) = tc.pool.get_expr(clean) else {
                return false;
            };
            if (hot.flags & (expr_flags::HAS_FVAR | expr_flags::HAS_LEVEL_PARAM)) != 0 {
                return false;
            }
            if t_env == EMPTY_ENV && hot.loose_bvar_range != 0 {
                return false;
            }
            matches!(
                hot.tag,
                ExprTag::App | ExprTag::LetE | ExprTag::Proj | ExprTag::Const
            )
        }
        NbeVal::ConstLazy { name, spine, .. } | NbeVal::MemoConst { name, spine, .. } => {
            if spine != EMPTY_SPINE {
                if env.has_ctor(tc.decl_cutoff, name) {
                    return Some(name) == env.well_known.nat_succ;
                }
                true
            } else {
                env.get_registered(tc.decl_cutoff, name).is_some_and(|did| {
                    matches!(
                        env.arena.get_decl(did),
                        Decl::Definition {
                            safety: DefinitionSafety::Safe,
                            ..
                        }
                    )
                })
            }
        }
        NbeVal::NeutralProj { .. } => true,
        NbeVal::Sort(_)
        | NbeVal::Lam { .. }
        | NbeVal::Pi { .. }
        | NbeVal::NeutralFVar { .. }
        | NbeVal::NeutralBVar { .. }
        | NbeVal::LitNatSmall(_)
        | NbeVal::LitNatBig(_)
        | NbeVal::LitStr(_) => false,
    }
}

/// Convert a `ScalarResult` back to a canonical `ValId` in `tc.nbe`.
pub(crate) fn scalar_to_nbe_val(
    env: &KernelEnv<'_>,
    tc: &mut TcState<'_>,
    res: ScalarResult,
) -> Option<ValId> {
    match res {
        ScalarResult::NatSmall(n) => Some(whnf::intern_val(tc, NbeVal::LitNatSmall(n))),
        ScalarResult::NatBig(b) => {
            if let Some(n) = b.to_u64() {
                Some(whnf::intern_val(tc, NbeVal::LitNatSmall(n)))
            } else {
                let idx = tc.scratch.alloc_big_nat(b);
                Some(tc.nbe.alloc_val(NbeVal::LitNatBig(idx)))
            }
        }
        ScalarResult::Bool(b) => {
            let name = if b {
                env.well_known.bool_true?
            } else {
                env.well_known.bool_false?
            };
            if !is_verified_unit_ctor(env, tc.decl_cutoff, name) {
                return None;
            }
            Some(whnf::intern_val(
                tc,
                NbeVal::ConstLazy {
                    name,
                    levels: EMPTY_LEVEL_SLICE,
                    spine: EMPTY_SPINE,
                },
            ))
        }
    }
}

/// Evaluate a closed `NbeVal` to a scalar (`Nat` literal or `Bool` constructor) on demand.
/// Returns `None` on any stuck/open/unverified/over-budget term so the caller falls back cleanly.
pub(crate) fn eval_val_to_scalar<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    val: ValId,
) -> Option<ScalarResult> {
    if !tc.temp_inds.is_empty() || !is_reducible_closed_candidate(env, tc, val) {
        return None;
    }
    let mut scratch = std::mem::take(&mut tc.scalar_scratch);
    let mut prims = std::mem::take(&mut tc.scalar_prims);
    let result = {
        scratch.reset_for_run();
        let mut vm = ScalarMachine::new(env, tc, &mut scratch, &mut prims);
        vm.translate_val(val, 0).and_then(|root| vm.run(root))
    };
    tc.scalar_prims = prims;
    tc.scalar_scratch = scratch;
    result
}

/// Direct expression entry point (for unit tests and closed `ExprId` scalar evaluation).
#[cfg(test)]
pub(crate) fn eval_expr_to_scalar<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    expr: ExprId,
) -> Option<ScalarResult> {
    let val = whnf::intern_expr_to_val(env, tc, expr).ok()?;
    eval_val_to_scalar(env, tc, val)
}

// ============================================================================
// Demand-Driven Machine Implementation
// ============================================================================

struct ActivePrims {
    dite: Option<NameId>,
    ite: Option<NameId>,
    list_length: Option<NameId>,
    list_get: Option<NameId>,
    list_get_opt: Option<NameId>,
    list_get_bang: Option<NameId>,
    bool_true: Option<NameId>,
    bool_false: Option<NameId>,
    nat_zero: Option<NameId>,
    nat_succ: Option<NameId>,
    list_nil: Option<NameId>,
    list_cons: Option<NameId>,
    fin_mk: Option<NameId>,
    option_none: Option<NameId>,
    option_some: Option<NameId>,
}

/// Decoded argument syntax, scoped to one machine with a fixed declaration
/// cutoff. No heap handles or captured values survive in these instructions.
#[derive(Clone, Copy)]
enum ArgPlan {
    Slot(u32),
    Immediate(T),
    Wide(ExprId),
    Shared(ExprId),
    Closed(ExprId),
    Open(ExprId),
    Capture(ExprId, u16),
}

const RUN: usize = 8;
const APP_SLOTS: usize = 256;
const APP_SETS: usize = APP_SLOTS / 4;

#[derive(Clone, Copy)]
enum AppHead {
    Code(ExprId),
    Slot(u32),
    Symbol(T),
    Binary(NativeNatBinOp, ExprId),
}

struct AppPlan {
    head: AppHead,
    len: u8,
    args: [ArgPlan; RUN],
}

// Keep four conflicting applications in place. Only the order byte
// changes on hits, never the arrays of instructions.
struct PlanSet {
    tags: [u32; 4],
    order: u8,
    plans: [Option<AppPlan>; 4],
}

impl Default for PlanSet {
    fn default() -> Self {
        Self { tags: [0; 4], order: 0b11_10_01_00, plans: [None, None, None, None] }
    }
}

impl PlanSet {
    #[inline]
    fn lookup(
        &mut self,
        e: ExprId,
        standalone: bool,
        decode: impl FnOnce() -> Option<AppPlan>,
    ) -> Option<&AppPlan> {
        // The set index already identifies the low bits. Preserve all
        // remaining bits and the argument state, reserving zero for empty.
        let tag = ((e.0 / APP_SETS as u32) << 1) + u32::from(standalone) + 1;
        let mut order = self.order;
        let mut rank = 0;
        while rank < 6 && self.tags[(order & 3) as usize] != tag {
            order >>= 2;
            rank += 2;
        }
        let idx = (order & 3) as usize;
        if rank == 6 && self.tags[idx] != tag {
            self.plans[idx] = Some(decode()?);
            self.tags[idx] = tag;
        }
        if rank != 0 {
            let mask = (1u8 << rank) - 1;
            // The low pair is the most recent. Move this index to the
            // front and shift only the more recent indices back one place.
            self.order = (self.order & !(mask | 3 << rank))
                | ((self.order & mask) << 2)
                | idx as u8;
        }
        self.plans[idx].as_ref()
    }
}

struct ScalarMachine<'a, 'b> {
    env: &'a KernelEnv<'a>,
    tc: &'b TcState<'a>,
    s: &'b mut ScalarEvalScratch,
    prims: &'b mut ScalarPrimsCache,
    active: ActivePrims,
    base: usize,
    update: T,
    fuel: u64,
    fuel_limit: u64,
    gc_count: u32,
    threshold: usize,
    big_bytes: usize,
    byte_target: usize,
    last: Control,
    sparse_factors: SparseFactors,
    /// Symbolic probe outputs (only used when `SYMBOLIC == true`).
    found_binop: Option<NativeNatBinOp>,
    max_decl_seen: u32,
}

#[inline]
fn decl_level_param_count(decl: &Decl) -> usize {
    match decl {
        Decl::Axiom { level_params, .. }
        | Decl::Definition { level_params, .. }
        | Decl::Theorem { level_params, .. }
        | Decl::Opaque { level_params, .. }
        | Decl::Quot { level_params, .. } => level_params.len(),
        Decl::Inductive(i) => i.level_params.len(),
        Decl::Constructor(c) => c.level_params.len(),
        Decl::Recursor(r) => r.level_params.len(),
    }
}

#[inline]
fn decl_type_expr(decl: &Decl) -> ExprId {
    match decl {
        Decl::Axiom { ty, .. }
        | Decl::Definition { ty, .. }
        | Decl::Theorem { ty, .. }
        | Decl::Opaque { ty, .. }
        | Decl::Quot { ty, .. } => *ty,
        Decl::Inductive(i) => i.ty,
        Decl::Constructor(c) => c.ty,
        Decl::Recursor(r) => r.ty,
    }
}

#[inline]
fn sym_of_name(name: NameId) -> Option<T> {
    if name.0 <= ID {
        Some(SYM | name.0)
    } else {
        None
    }
}

/// Extract `(a >> shift) & ((1 << width) - 1)` reading only the `ceil(width / 64)` relevant limbs.
fn slice_big_bits(a: &BigUint, shift: u64, width: u32) -> Option<BigUint> {
    if width == 0 || shift >= a.bits() {
        return Some(BigUint::zero());
    }
    if (width as u64) > MAX_NAT_RESULT_BITS {
        return None;
    }
    let avail = a.bits() - shift;
    let take_bits = avail.min(width as u64);
    let n_u32 = take_bits.div_ceil(32) as usize;
    let word_shift = usize::try_from(shift / 32).ok()?;
    let bit_shift = (shift % 32) as u32;
    let mut out = vec![0u32; n_u32];
    let mut src = a.iter_u32_digits().skip(word_shift);
    if bit_shift == 0 {
        for dst in &mut out {
            *dst = src.next().unwrap_or(0);
        }
    } else {
        let mut lo = src.next().unwrap_or(0);
        for dst in &mut out {
            let hi = src.next().unwrap_or(0);
            *dst = (lo >> bit_shift) | (hi << (32 - bit_shift));
            lo = hi;
        }
    }
    let rem_bits = (take_bits % 32) as u32;
    if rem_bits != 0 {
        if let Some(last) = out.last_mut() {
            *last &= (1u32 << rem_bits) - 1;
        }
    }
    Some(BigUint::new(out))
}

impl<'a, 'b> ScalarMachine<'a, 'b> {
    fn new(
        env: &'a KernelEnv<'a>,
        tc: &'b TcState<'a>,
        s: &'b mut ScalarEvalScratch,
        prims: &'b mut ScalarPrimsCache,
    ) -> Self {
        let cutoff = tc.decl_cutoff;
        let wk = &env.well_known;
        let bool_true = wk
            .bool_true
            .filter(|&n| is_verified_unit_ctor(env, cutoff, n));
        let bool_false = wk
            .bool_false
            .filter(|&n| is_verified_unit_ctor(env, cutoff, n));
        let nat_zero = wk
            .nat_zero
            .filter(|&n| is_verified_unit_ctor(env, cutoff, n));
        let nat_succ = wk.nat_succ.filter(|&n| {
            env.get_ctor(cutoff, n)
                .is_some_and(|c| !c.is_unsafe && c.num_params == 0 && c.num_fields == 1)
        });
        let list_nil = wk.list_nil.filter(|&n| {
            env.get_ctor(cutoff, n)
                .is_some_and(|c| !c.is_unsafe && c.num_params == 1 && c.num_fields == 0)
        });
        let list_cons = wk.list_cons.filter(|&n| {
            env.get_ctor(cutoff, n)
                .is_some_and(|c| !c.is_unsafe && c.num_params == 1 && c.num_fields == 2)
        });
        let fin_mk = wk.fin_mk.filter(|&n| {
            env.get_ctor(cutoff, n)
                .is_some_and(|c| !c.is_unsafe && c.num_params == 1 && c.num_fields == 2)
        });
        let option_none = wk.option_none.filter(|&n| {
            env.get_ctor(cutoff, n)
                .is_some_and(|c| !c.is_unsafe && c.num_params == 1 && c.num_fields == 0)
        });
        let option_some = wk.option_some.filter(|&n| {
            env.get_ctor(cutoff, n)
                .is_some_and(|c| !c.is_unsafe && c.num_params == 1 && c.num_fields == 1)
        });

        // Resolve lazily-verified prelude shortcuts for this `cutoff`.
        let dite_ok = ensure_verified_dite(env, tc, prims, bool_true, bool_false);
        let ite_ok = ensure_verified_ite(env, tc, prims, bool_true, bool_false);
        let brec_ok = ensure_verified_list_brec_on(env, tc, prims, list_nil, list_cons);
        let list_length_ok =
            brec_ok && ensure_verified_list_length(env, tc, prims, list_nil, list_cons);
        let list_get_ok =
            brec_ok && ensure_verified_list_get(env, tc, prims, list_nil, list_cons, fin_mk);
        let list_get_opt_ok = brec_ok
            && ensure_verified_list_get_opt(
                env,
                tc,
                prims,
                list_nil,
                list_cons,
                option_none,
                option_some,
            );
        let list_get_bang_ok =
            brec_ok && ensure_verified_list_get_bang(env, tc, prims, list_nil, list_cons);

        let active = ActivePrims {
            dite: dite_ok.then_some(wk.dite).flatten(),
            ite: ite_ok.then_some(wk.ite).flatten(),
            list_length: list_length_ok.then_some(wk.list_length).flatten(),
            list_get: list_get_ok.then_some(wk.list_get).flatten(),
            list_get_opt: list_get_opt_ok
                .then_some(wk.list_get_opt_internal)
                .flatten(),
            list_get_bang: list_get_bang_ok
                .then_some(wk.list_get_bang_internal)
                .flatten(),
            bool_true,
            bool_false,
            nat_zero,
            nat_succ,
            list_nil,
            list_cons,
            fin_mk,
            option_none,
            option_some,
        };

        Self {
            env,
            tc,
            s,
            prims,
            active,
            base: 0,
            update: 0,
            fuel: 0,
            fuel_limit: MAX_DEMAND_FUEL,
            gc_count: 0,
            threshold: INITIAL_CELL_THRESHOLD,
            big_bytes: 0,
            byte_target: INITIAL_BYTE_TARGET,
            last: Atom(0),
            sparse_factors: SparseFactors::default(),
            found_binop: None,
            max_decl_seen: 0,
        }
    }

    /// Lightweight standalone probe machine (used by `resolve_binary` and prelude verifiers).
    fn new_probe(
        env: &'a KernelEnv<'a>,
        tc: &'b TcState<'a>,
        s: &'b mut ScalarEvalScratch,
        prims: &'b mut ScalarPrimsCache,
        fuel_limit: u64,
    ) -> Self {
        let cutoff = tc.decl_cutoff;
        let wk = &env.well_known;
        let active = ActivePrims {
            dite: None,
            ite: None,
            list_length: None,
            list_get: None,
            list_get_opt: None,
            list_get_bang: None,
            bool_true: wk
                .bool_true
                .filter(|&n| is_verified_unit_ctor(env, cutoff, n)),
            bool_false: wk
                .bool_false
                .filter(|&n| is_verified_unit_ctor(env, cutoff, n)),
            nat_zero: wk
                .nat_zero
                .filter(|&n| is_verified_unit_ctor(env, cutoff, n)),
            nat_succ: wk.nat_succ.filter(|&n| {
                env.get_ctor(cutoff, n)
                    .is_some_and(|c| !c.is_unsafe && c.num_params == 0 && c.num_fields == 1)
            }),
            list_nil: wk.list_nil.filter(|&n| {
                env.get_ctor(cutoff, n)
                    .is_some_and(|c| !c.is_unsafe && c.num_params == 1 && c.num_fields == 0)
            }),
            list_cons: wk.list_cons.filter(|&n| {
                env.get_ctor(cutoff, n)
                    .is_some_and(|c| !c.is_unsafe && c.num_params == 1 && c.num_fields == 2)
            }),
            fin_mk: wk.fin_mk.filter(|&n| {
                env.get_ctor(cutoff, n)
                    .is_some_and(|c| !c.is_unsafe && c.num_params == 1 && c.num_fields == 2)
            }),
            option_none: wk.option_none.filter(|&n| {
                env.get_ctor(cutoff, n)
                    .is_some_and(|c| !c.is_unsafe && c.num_params == 1 && c.num_fields == 0)
            }),
            option_some: wk.option_some.filter(|&n| {
                env.get_ctor(cutoff, n)
                    .is_some_and(|c| !c.is_unsafe && c.num_params == 1 && c.num_fields == 1)
            }),
        };
        s.reset_for_run();
        Self {
            env,
            tc,
            s,
            prims,
            active,
            base: 0,
            update: 0,
            fuel: 0,
            fuel_limit,
            gc_count: 0,
            threshold: INITIAL_CELL_THRESHOLD,
            big_bytes: 0,
            byte_target: INITIAL_BYTE_TARGET,
            last: Atom(0),
            sparse_factors: SparseFactors::default(),
            found_binop: None,
            max_decl_seen: 0,
        }
    }

    #[inline(always)]
    fn alloc(&mut self, cell: Cell) -> Option<T> {
        Self::push_cell(&mut self.s.cells, cell)
    }

    #[inline(always)]
    fn push_cell(cells: &mut Vec<Cell>, cell: Cell) -> Option<T> {
        let idx = cells.len();
        if idx > ID as usize {
            return None;
        }
        cells.push(cell);
        Some(idx as T)
    }

    #[inline(always)]
    fn num(&mut self, n: u64) -> Option<T> {
        if n <= ID as u64 {
            Some(NUM | (n as u32))
        } else {
            self.alloc(Cell::Wide(n))
        }
    }

    #[inline]
    fn bigint(&mut self, n: BigUint) -> Option<T> {
        if let Some(k) = n.to_u64() {
            return self.num(k);
        }
        if n.bits() > MAX_NAT_RESULT_BITS {
            return None;
        }
        let id = u32::try_from(self.s.bigs.len()).ok()?;
        self.big_bytes = self
            .big_bytes
            .saturating_add((n.bits() as usize).div_ceil(8));
        self.s.bigs.push(Some(n));
        self.alloc(Cell::Big(id))
    }

    #[inline]
    fn nat_val_to_cell(&mut self, nv: NatVal) -> Option<T> {
        match nv {
            NatVal::Small(n) => self.num(n),
            NatVal::Big(b) => self.bigint(b),
        }
    }

    #[inline(always)]
    fn small(&self, t: T) -> Option<u64> {
        if (t & KIND) == NUM {
            return Some((t & ID) as u64);
        }
        if (t & KIND) == 0 {
            if let Cell::Wide(n) = self.s.cells[t as usize] {
                return Some(n);
            }
        }
        None
    }

    #[inline]
    fn big_ref(&self, t: T) -> Option<(&BigUint, u32)> {
        if (t & KIND) != 0 {
            return None;
        }
        let (v, shift) = match self.s.cells[t as usize] {
            Cell::Shifted(k, offset) => (k, offset),
            Cell::Empty
            | Cell::Busy
            | Cell::Alias(_)
            | Cell::Moved(_)
            | Cell::Thunk(..)
            | Cell::Lam(..)
            | Cell::App(..)
            | Cell::Proj(..)
            | Cell::Data(..)
            | Cell::Family(..)
            | Cell::Wide(_)
            | Cell::Big(_)
            | Cell::Power(_)
            | Cell::Ones(_)
            | Cell::Inverted(..) => (t, 0),
        };
        if (v & KIND) != 0 {
            return None;
        }
        if let Cell::Big(i) = self.s.cells[v as usize] {
            self.s.bigs[i as usize].as_ref().map(|b| (b, shift))
        } else {
            None
        }
    }

    /// Materialize a symbolic bit-vector cell (`Power`, `Ones`, `Shifted`, `Inverted`) into a dense `BigUint`.
    fn materialize_bits(&self, t: T) -> Option<BigUint> {
        if let Some(n) = self.small(t) {
            return Some(BigUint::from(n));
        }
        if (t & KIND) != 0 {
            return None;
        }
        match self.s.cells[t as usize] {
            Cell::Big(i) => self.s.bigs[i as usize].clone(),
            Cell::Shifted(k, offset) => {
                let (b, extra) = self.big_ref(k)?;
                let total = offset.checked_add(extra)? as u64;
                if total >= b.bits() {
                    Some(BigUint::zero())
                } else {
                    Some(b >> (total as usize))
                }
            }
            Cell::Power(k) => {
                if (k as u64) >= MAX_NAT_RESULT_BITS {
                    return None;
                }
                Some(BigUint::one() << (k as usize))
            }
            Cell::Ones(k) => {
                if (k as u64) > MAX_NAT_RESULT_BITS {
                    return None;
                }
                if k == 0 {
                    Some(BigUint::zero())
                } else {
                    Some((BigUint::one() << (k as usize)) - BigUint::one())
                }
            }
            Cell::Inverted(base, width) => {
                if (width as u64) > MAX_NAT_RESULT_BITS {
                    return None;
                }
                let mask = if width == 0 {
                    BigUint::zero()
                } else {
                    (BigUint::one() << (width as usize)) - BigUint::one()
                };
                let inner = self.operand(base)?;
                Some(mask ^ inner.as_ref())
            }
            Cell::Empty
            | Cell::Busy
            | Cell::Alias(_)
            | Cell::Moved(_)
            | Cell::Thunk(..)
            | Cell::Lam(..)
            | Cell::App(..)
            | Cell::Proj(..)
            | Cell::Data(..)
            | Cell::Family(..)
            | Cell::Wide(_) => None,
        }
    }

    fn operand(&self, t: T) -> Option<Cow<'_, BigUint>> {
        if let Some(x) = self.small(t) {
            return Some(Cow::Owned(BigUint::from(x)));
        }
        if let Some((b, shift)) = self.big_ref(t) {
            return if shift == 0 {
                Some(Cow::Borrowed(b))
            } else if (shift as u64) >= b.bits() {
                Some(Cow::Owned(BigUint::zero()))
            } else {
                Some(Cow::Owned(b >> (shift as usize)))
            };
        }
        self.materialize_bits(t).map(Cow::Owned)
    }

    #[inline]
    fn boolean(&self, yes: bool) -> Option<T> {
        let n = if yes {
            self.active.bool_true?
        } else {
            self.active.bool_false?
        };
        sym_of_name(n)
    }

    #[inline(always)]
    fn expr_uses_mask(&self, e: ExprId) -> u16 {
        if (e.0 & SCRATCH_EXPR_BIT) == 0 {
            self.env.arena.get_expr_uses(e)
        } else {
            match self.tc.pool.get_expr(e) {
                Some(h) if h.loose_bvar_range == 0 => {
                    if (h.flags & expr_flags::HAS_LEVEL_PARAM) != 0 {
                        expr_uses::OPEN_LEVELS
                    } else {
                        0
                    }
                }
                _ => expr_uses::UNKNOWN,
            }
        }
    }

    #[inline(always)]
    fn bind(&mut self, value: T, parent: T) -> Option<T> {
        if self.s.bindings.len() >= ID as usize {
            return None;
        }
        self.s.bindings.push(Binding { value, parent });
        Some(self.s.bindings.len() as T)
    }

    #[inline(always)]
    fn slot(&self, env: T, i: u32) -> Option<T> {
        self.slot_tail(env, i).map(|(x, _)| x)
    }

    #[inline(always)]
    fn slot_tail(&self, mut env: T, mut i: u32) -> Option<(T, T)> {
        loop {
            let &Binding { value, parent } =
                self.s.bindings.get(env.wrapping_sub(1) as usize)?;
            if i == 0 {
                return Some((value, parent));
            }
            i -= 1;
            env = parent;
        }
    }

    #[inline]
    fn shared(&mut self, e: ExprId) -> Option<T> {
        if let Some(&t) = self.s.closed.get(&e) {
            return Some(t);
        }
        let t = self.alloc(Cell::Thunk(e, 0))?;
        if self.s.closed.len() < 16_384 {
            self.s.closed.insert(e, t);
        }
        Some(t)
    }

    #[inline]
    fn same_atom(&self, x: T, y: T) -> bool {
        if x == 0 || x != y {
            return false;
        }
        match x & KIND {
            0 | NUM => true,
            SYM => {
                let n = NameId(x & ID);
                self.env
                    .get_registered(self.tc.decl_cutoff, n)
                    .is_some_and(|did| decl_level_param_count(self.env.arena.get_decl(did)) == 0)
            }
            _ => false,
        }
    }

    #[inline(always)]
    fn deref(&self, mut t: T) -> T {
        while t != 0 && (t & KIND) == 0 {
            if let Cell::Alias(x) = self.s.cells[t as usize] {
                t = x;
            } else {
                break;
            }
        }
        t
    }

    fn decode_arg(&self, e: ExprId) -> Option<ArgPlan> {
        let e = self.tc.pool.strip_mdata(e);
        let hot = self.tc.pool.get_expr(e)?;
        if (hot.flags & expr_flags::HAS_FVAR) != 0 {
            return None;
        }
        // Avoid allocating proof subtrees headed by Theorem/Opaque/Axiom.
        // If anything actually forces cell `0`, `drive()` returns `None` -> fallback to `defeq`.
        if hot.tag == ExprTag::App {
            let mut h = ExprId(hot.a);
            while let Some(hh) = self.tc.pool.get_expr(h) {
                if matches!(hh.tag, ExprTag::App | ExprTag::MData) {
                    h = ExprId(hh.a);
                } else {
                    if hh.tag == ExprTag::Const {
                        if let Some(did) = self.env.get_registered(self.tc.decl_cutoff, NameId(hh.a))
                        {
                            if matches!(
                                self.env.arena.get_decl(did),
                                Decl::Theorem { .. } | Decl::Opaque { .. } | Decl::Axiom { .. }
                            ) {
                                return Some(ArgPlan::Immediate(0));
                            }
                        }
                    }
                    break;
                }
            }
        }
        match hot.tag {
            ExprTag::BVar => Some(ArgPlan::Slot(hot.a)),
            ExprTag::LitNat if hot.c == 0 => {
                let n = (hot.a as u64) | ((hot.b as u64) << 32);
                Some(if n <= ID as u64 {
                    ArgPlan::Immediate(NUM | n as T)
                } else {
                    ArgPlan::Wide(e)
                })
            }
            ExprTag::Const => {
                let name = NameId(hot.a);
                let did = self.env.get_registered(self.tc.decl_cutoff, name)?;
                let decl = self.env.arena.get_decl(did);
                if (hot.c as usize) != decl_level_param_count(decl) {
                    return None;
                }
                if matches!(
                    decl,
                    Decl::Theorem { .. } | Decl::Opaque { .. } | Decl::Axiom { .. }
                ) {
                    return Some(ArgPlan::Immediate(0));
                }
                sym_of_name(name).map(ArgPlan::Immediate)
            }
            ExprTag::App
            | ExprTag::Lam
            | ExprTag::ForallE
            | ExprTag::LetE
            | ExprTag::Sort
            | ExprTag::LitNat
            | ExprTag::LitStr
            | ExprTag::Proj
            | ExprTag::MData
            | ExprTag::FVar => {
                let uses = self.expr_uses_mask(e);
                if uses == 0 && (e.0 & SCRATCH_EXPR_BIT) == 0 {
                    return Some(ArgPlan::Shared(e));
                }
                if (uses & (expr_uses::LOW_MASK | expr_uses::HIGH)) == 0 {
                    return Some(ArgPlan::Closed(e));
                }
                if hot.tag == ExprTag::App
                    && (uses & (expr_uses::OPEN_LEVELS | expr_uses::HIGH)) == 0
                    && uses.count_ones() <= 3
                {
                    return Some(ArgPlan::Capture(e, uses));
                }
                Some(ArgPlan::Open(e))
            }
        }
    }

    // Preserve the original batch boundary. In particular, a head reached
    // after exactly RUN applications belongs to the next fuel step.
    fn decode_app(
        &mut self,
        standalone: bool,
        a: ExprId,
        b: ExprId,
    ) -> Option<AppPlan> {
        let mut plan = AppPlan {
            head: AppHead::Code(a),
            len: 1,
            args: [ArgPlan::Immediate(0); RUN],
        };
        // Only an application with no pending arguments can start a
        // binary operation. This bit is part of the plan key.
        if standalone {
            if let Some(lh) = self.tc.pool.get_expr(self.tc.pool.strip_mdata(a)) {
                if lh.tag == ExprTag::App {
                    let bin_fn = self.tc.pool.strip_mdata(ExprId(lh.a));
                    if (bin_fn.0 & SCRATCH_EXPR_BIT) == 0
                        && self.expr_uses_mask(bin_fn) == 0
                        && self.tc.pool.get_expr(bin_fn).is_some_and(|fh| {
                            matches!(fh.tag, ExprTag::App | ExprTag::Const)
                                && fh.flags & (expr_flags::HAS_FVAR | expr_flags::HAS_LEVEL_PARAM) == 0
                        })
                    {
                        if let Some(op) = self.resolve_binary(bin_fn) {
                            plan.args[0] = self.decode_arg(b)?;
                            plan.head = AppHead::Binary(op, ExprId(lh.b));
                            return Some(plan);
                        }
                    }
                }
            }
        }
        plan.args[0] = self.decode_arg(b)?;
        let mut f = a;
        while (plan.len as usize) < RUN {
            f = self.tc.pool.strip_mdata(f);
            let fh = self.tc.pool.get_expr(f)?;
            if fh.flags & expr_flags::HAS_FVAR != 0 {
                return None;
            }
            match fh.tag {
                ExprTag::App => {
                    plan.args[plan.len as usize] = self.decode_arg(ExprId(fh.b))?;
                    plan.len += 1;
                    f = ExprId(fh.a);
                }
                ExprTag::Const => {
                    let name = NameId(fh.a);
                    let did = self.env.get_registered(self.tc.decl_cutoff, name)?;
                    let decl = self.env.arena.get_decl(did);
                    if fh.c as usize != decl_level_param_count(decl) {
                        return None;
                    }
                    plan.head = AppHead::Symbol(sym_of_name(name)?);
                    return Some(plan);
                }
                ExprTag::BVar => {
                    plan.head = AppHead::Slot(fh.a);
                    return Some(plan);
                }
                ExprTag::Sort
                | ExprTag::Lam
                | ExprTag::ForallE
                | ExprTag::LetE
                | ExprTag::LitNat
                | ExprTag::LitStr
                | ExprTag::Proj
                | ExprTag::MData
                | ExprTag::FVar => break,
            }
        }
        plan.head = AppHead::Code(f);
        Some(plan)
    }

    #[inline]
    fn suspend(&mut self, e: ExprId, env: T) -> Option<T> {
        let plan = self.decode_arg(e)?;
        self.execute_arg(plan, env)
    }

    #[inline(always)]
    fn execute_arg(&mut self, plan: ArgPlan, env: T) -> Option<T> {
        match plan {
            ArgPlan::Slot(i) => self.slot(env, i),
            ArgPlan::Immediate(t) => Some(t),
            ArgPlan::Wide(e) => {
                let hot = self.tc.pool.get_expr(e)?;
                self.num((hot.a as u64) | ((hot.b as u64) << 32))
            }
            ArgPlan::Shared(e) => self.shared(e),
            ArgPlan::Closed(e) => self.alloc(Cell::Thunk(e, 0)),
            ArgPlan::Open(e) => self.alloc(Cell::Thunk(e, env)),
            ArgPlan::Capture(e, uses) => {
                let mut key = [e.0, 0, 0, 0];
                let mut mask = uses & expr_uses::LOW_MASK;
                let mut k = 1usize;
                // Resolve captures in increasing index order. The tail
                // already points past the previous capture, so walk only
                // the gap. Preserve the original environment for misses.
                let mut tail = env;
                while mask != 0 {
                    let skip = mask.trailing_zeros();
                    let (v, rest) = self.slot_tail(tail, skip)?;
                    tail = rest;
                    if !self.same_atom(v, v) {
                        return self.alloc(Cell::Thunk(e, env));
                    }
                    key[k] = v;
                    k += 1;
                    mask = ((mask as u32) >> (skip + 1)) as u16;
                }
                if k == 2 {
                    if let Some(&t) = self.s.captured.get(&(e, key[1])) {
                        return Some(t);
                    }
                    if self.s.captured.len() < 512 && self.threshold <= INITIAL_CELL_THRESHOLD {
                        let t = self.alloc(Cell::Thunk(e, env))?;
                        self.s.captured.insert((e, key[1]), t);
                        return Some(t);
                    }
                }
                self.s.weak.get_or_insert(key, || {
                    Self::push_cell(&mut self.s.cells, Cell::Thunk(e, env))
                })
            }
        }
    }

    #[inline(always)]
    fn need(&mut self, need: Need) {
        self.s.frames.push(Frame {
            need,
            base: self.base,
            update: self.update,
        });
        self.base = self.s.args.len();
        self.update = 0;
    }

    #[inline]
    fn fields(&self, id: T) -> Option<(NameId, Fields)> {
        if (id & KIND) == SYM {
            return Some((NameId(id & ID), Fields::default()));
        }
        if id != 0 && (id & KIND) == 0 {
            if let Cell::Data(n, span) = self.s.cells[id as usize] {
                return Some((n, span));
            }
        }
        None
    }

    #[inline]
    fn element(&self, span: Fields, i: u32) -> Option<T> {
        span.slice(&self.s.packed).get(i as usize).copied()
    }

    #[inline]
    fn project(&self, id: T, i: u32) -> Option<T> {
        let (k, span) = self.fields(id)?;
        let ctor = self.env.get_ctor(self.tc.decl_cutoff, k)?;
        let rev_idx = ctor.num_fields.checked_sub(i.checked_add(1)?)?;
        self.element(span, rev_idx)
    }

    fn data(&mut self, n: NameId, reversed: &[T]) -> Option<T> {
        let fields = Fields::append(&mut self.s.packed, reversed)?;
        self.alloc(Cell::Data(n, fields))
    }

    /// Translate an entry `NbeVal` from `tc.nbe` into `ScalarMachine` cells.
    /// Rejects any `FVar`, `BVar`, `Sort`, `Pi`, `HAS_LEVEL_PARAM`, or invalid constant arity.
    fn translate_val(&mut self, val: ValId, depth: usize) -> Option<T> {
        if depth > 4096 {
            return None;
        }
        if let Some(&t) = self.s.val_map.get(&val) {
            return Some(t);
        }
        let r = match *self.tc.nbe.get_val(val) {
            NbeVal::LitNatSmall(n) => self.num(n)?,
            NbeVal::LitNatBig(idx) => {
                let b = self.tc.scratch.big_nats.get(idx as usize)?.clone();
                self.bigint(b)?
            }
            NbeVal::LitStr(e) => self.expand_string(e)?,
            NbeVal::ConstLazy {
                name,
                levels,
                spine,
            }
            | NbeVal::MemoConst {
                name,
                levels,
                spine,
                alloc_delta: _,
            } => {
                let did = self.env.get_registered(self.tc.decl_cutoff, name)?;
                let decl = self.env.arena.get_decl(did);
                if levels.len(&self.tc.scratch.nbe_levels) != decl_level_param_count(decl) {
                    return None;
                }
                if matches!(
                    decl,
                    Decl::Theorem { .. } | Decl::Opaque { .. } | Decl::Axiom { .. }
                ) {
                    return Some(0);
                }
                let mut cur = sym_of_name(name)?;
                if spine != EMPTY_SPINE {
                    let mut sp_args = Vec::new();
                    let mut sp = spine;
                    while sp != EMPTY_SPINE {
                        let node = *self.tc.nbe.get_spine(sp);
                        sp_args.push(node.arg);
                        sp = node.prev;
                    }
                    // `sp_args` is in outermost-first order (`sp_args[0]` is first arg applied to head).
                    for a_val in sp_args {
                        let a_cell = self.translate_val(a_val, depth + 1)?;
                        cur = self.alloc(Cell::App(cur, a_cell))?;
                    }
                }
                cur
            }
            NbeVal::NeutralProj {
                field_idx, pair, ..
            } => {
                let head = *self.tc.nbe.get_spine(pair);
                let sv = self.translate_val(head.arg, depth + 1)?;
                let mut cur = self.alloc(Cell::Proj(field_idx, sv))?;
                let mut sp = head.prev;
                while sp != EMPTY_SPINE {
                    let node = *self.tc.nbe.get_spine(sp);
                    let a_cell = self.translate_val(node.arg, depth + 1)?;
                    cur = self.alloc(Cell::App(cur, a_cell))?;
                    sp = node.prev;
                }
                cur
            }
            NbeVal::Thunk {
                expr,
                env: nbe_env,
                lsubst,
                ..
            } => {
                if !lsubst.is_empty() {
                    return None;
                }
                let clean = self.tc.pool.strip_mdata(expr);
                let hot = self.tc.pool.get_expr(clean)?;
                if (hot.flags & (expr_flags::HAS_FVAR | expr_flags::HAS_LEVEL_PARAM)) != 0 {
                    return None;
                }
                let cell_env = if hot.loose_bvar_range == 0 || nbe_env == EMPTY_ENV {
                    if hot.loose_bvar_range != 0 {
                        return None;
                    }
                    0
                } else {
                    self.translate_env(nbe_env, depth + 1)?
                };
                self.alloc(Cell::Thunk(clean, cell_env))?
            }
            NbeVal::Lam {
                expr,
                env: nbe_env,
                lsubst,
            } => {
                if !lsubst.is_empty() {
                    return None;
                }
                let clean = self.tc.pool.strip_mdata(expr);
                let hot = self.tc.pool.get_expr(clean)?;
                if hot.tag != ExprTag::Lam
                    || (hot.flags & (expr_flags::HAS_FVAR | expr_flags::HAS_LEVEL_PARAM)) != 0
                {
                    return None;
                }
                let cell_env = if hot.loose_bvar_range == 0 || nbe_env == EMPTY_ENV {
                    if hot.loose_bvar_range != 0 {
                        return None;
                    }
                    0
                } else {
                    self.translate_env(nbe_env, depth + 1)?
                };
                self.alloc(Cell::Lam(ExprId(hot.b), cell_env))?
            }
            NbeVal::Sort(_)
            | NbeVal::Pi { .. }
            | NbeVal::NeutralFVar { .. }
            | NbeVal::NeutralBVar { .. } => 0,
        };
        self.s.val_map.insert(val, r);
        Some(r)
    }

    fn translate_env(&mut self, nbe_env: EnvId, depth: usize) -> Option<T> {
        if nbe_env == EMPTY_ENV {
            return Some(0);
        }
        if let Some(&t) = self.s.env_map.get(&nbe_env) {
            return Some(t);
        }
        let mut pending = Vec::new();
        let mut cur = nbe_env;
        while cur != EMPTY_ENV && !self.s.env_map.contains_key(&cur) {
            pending.push(cur);
            cur = self.tc.nbe.get_env(cur).prev;
            if pending.len() > 8192 {
                return None;
            }
        }
        let mut top = if cur == EMPTY_ENV {
            0
        } else {
            self.s.env_map[&cur]
        };
        for &e in pending.iter().rev() {
            let v = self.tc.nbe.get_env(e).val;
            let cell = self.translate_val(v, depth + 1)?;
            top = self.bind(cell, top)?;
            self.s.env_map.insert(e, top);
        }
        Some(top)
    }

    fn expand_string(&mut self, str_expr: ExprId) -> Option<T> {
        let s = self.tc.pool.get_str(str_expr)?;
        let wk = &self.env.well_known;
        let cutoff = self.tc.decl_cutoff;
        let char_n = wk.char_?;
        let char_of_nat_n = wk.char_of_nat?;
        let list_nil_n = self.active.list_nil?;
        let list_cons_n = self.active.list_cons?;

        // Choose `String.ofList` (Lean 4.25+/4.36) if registered as Safe def, else `String.mk` ctor/def.
        let mk_name = wk
            .string_of_list
            .filter(|&n| {
                self.env.get_registered(cutoff, n).is_some_and(|did| {
                    matches!(
                        self.env.arena.get_decl(did),
                        Decl::Definition {
                            safety: DefinitionSafety::Safe,
                            ..
                        }
                    )
                })
            })
            .or_else(|| {
                wk.string_mk.filter(|&n| {
                    self.env.get_registered(cutoff, n).is_some_and(|did| {
                        matches!(
                            self.env.arena.get_decl(did),
                            Decl::Constructor(_)
                                | Decl::Definition {
                                    safety: DefinitionSafety::Safe,
                                    ..
                                }
                        )
                    })
                })
            })?;
        // Ensure Char and Char.ofNat are registered and safe.
        self.env.get_registered(cutoff, char_n)?;
        self.env.get_registered(cutoff, char_of_nat_n)?;

        let mk_sym = sym_of_name(mk_name)?;
        let char_of_nat_sym = sym_of_name(char_of_nat_n)?;

        // Build `List Char` directly as `Cell::Data(List.cons, [tail, Char.ofNat c])`!
        let mut tail = self.data(list_nil_n, &[])?;
        for ch in s.chars().rev() {
            let code = self.num(ch as u64)?;
            let ch_cell = self.alloc(Cell::App(char_of_nat_sym, code))?;
            // Fields stored in argument-stack order: `[tail, head]`!
            tail = self.data(list_cons_n, &[tail, ch_cell])?;
        }
        self.alloc(Cell::App(mk_sym, tail))
    }

    // ------------------------------------------------------------------------
    // Symbolic Bit-Vector & Native Nat Binary Arithmetic
    // ------------------------------------------------------------------------

    #[inline]
    fn op(&mut self, op: NativeNatBinOp, a: T, b: T) -> Option<T> {
        use NativeNatBinOp::*;
        if let (Some(x), Some(y)) = (self.small(a), self.small(b)) {
            let z = match op {
                Add => x.checked_add(y),
                Sub => Some(x.saturating_sub(y)),
                Mul => x.checked_mul(y),
                Div => Some(x.checked_div(y).unwrap_or(0)),
                Mod => Some(x.checked_rem(y).unwrap_or(x)),
                Pow if y <= u32::MAX as u64 => x.checked_pow(y as u32),
                Pow => None,
                Gcd => Some(gcd_u64(x, y)),
                Land => Some(x & y),
                Lor => Some(x | y),
                Xor => Some(x ^ y),
                ShiftLeft if y < 64 && y <= x.leading_zeros() as u64 => Some(x << y),
                ShiftLeft => None,
                ShiftRight => Some(if y >= 64 { 0 } else { x >> y }),
                Beq => return self.boolean(x == y),
                Ble => return self.boolean(x <= y),
            };
            if let Some(n) = z {
                return self.num(n);
            }
        }
        self.op_big(op, a, b)
    }

    // The result is still private only before it is published by a
    // thunk update. Transfer it directly to the pending binary frame.
    fn retain_temporary(&mut self, first_big: usize, value: T) -> Option<T> {
        use NativeNatBinOp::{Add, Xor};
        let frame = self.s.frames.last_mut()?;
        let Need::Left(op @ (Add | Xor)) = frame.need else {
            return None;
        };
        if self.update != 0 || self.s.args.len() != self.base || self.base <= frame.base {
            return None;
        }
        // Exclude returned operands and symbolic views of earlier values.
        let Cell::Big(i) = *self.s.cells.get(value as usize)? else {
            return None;
        };
        if i as usize != first_big {
            return None;
        }
        let right = self.s.args.pop()?;
        self.base = self.s.args.len();
        frame.need = Need::OwnedRight(op, value);
        Some(right)
    }

    fn consume_temporary(&mut self, op: NativeNatBinOp, a: T, b: T) -> Option<T> {
        use NativeNatBinOp::{Add, Xor};
        if let (Cell::Big(i), Some(&Cell::Big(j)), Add | Xor) =
            (self.s.cells[a as usize], self.s.cells.get(b as usize), op)
        {
            if i != j {
                let mut x = self.s.bigs[i as usize].take()?;
                self.big_bytes = self.big_bytes.checked_sub((x.bits() as usize).div_ceil(8))?;
                let y = self.s.bigs[j as usize].as_ref()?;
                if op == Add {
                    x += y;
                } else {
                    x ^= y;
                }
                return self.bigint(x);
            }
        }
        self.op(op, a, b)
    }

    fn op_bits(&mut self, op: NativeNatBinOp, a: T, b: T) -> Option<T> {
        use NativeNatBinOp::*;
        let ca = if (a & KIND) == 0 {
            Some(self.s.cells[a as usize])
        } else {
            None
        };
        let cb = if (b & KIND) == 0 {
            Some(self.s.cells[b as usize])
        } else {
            None
        };

        // Constructing symbolic `Power(k)` = `1 << k`
        if matches!(op, ShiftLeft) {
            if self.small(a) == Some(1) {
                if let Some(y) = self.small(b) {
                    if y < MAX_NAT_RESULT_BITS {
                        return self.alloc(Cell::Power(y as u32));
                    }
                    return None;
                }
            }
            if let (Some(Cell::Power(k)), Some(y)) = (ca, self.small(b)) {
                let sum = (k as u64).checked_add(y)?;
                if sum < MAX_NAT_RESULT_BITS {
                    return self.alloc(Cell::Power(sum as u32));
                }
                return None;
            }
        }
        if matches!(op, Pow) && self.small(a) == Some(2) {
            if let Some(y) = self.small(b) {
                if y < MAX_NAT_RESULT_BITS {
                    return self.alloc(Cell::Power(y as u32));
                }
                return None;
            }
        }
        // `Power(k) - 1 == Ones(k)`, `Ones(k) + 1 == Power(k)`
        if matches!(op, Sub) {
            if let (Some(Cell::Power(k)), Some(1)) = (ca, self.small(b)) {
                return if k <= 64 {
                    self.num(if k == 64 { u64::MAX } else { (1u64 << k) - 1 })
                } else {
                    self.alloc(Cell::Ones(k))
                };
            }
        }
        if matches!(op, Add) {
            if let (Some(Cell::Ones(k)), Some(1)) = (ca, self.small(b)) {
                return if k < 64 {
                    self.num(1u64 << k)
                } else if (k as u64) < MAX_NAT_RESULT_BITS {
                    self.alloc(Cell::Power(k))
                } else {
                    None
                };
            }
            if let (Some(1), Some(Cell::Ones(k))) = (self.small(a), cb) {
                return if k < 64 {
                    self.num(1u64 << k)
                } else if (k as u64) < MAX_NAT_RESULT_BITS {
                    self.alloc(Cell::Power(k))
                } else {
                    None
                };
            }
        }
        // `ShiftRight` on `Power(k)` / `Ones(k)`
        if matches!(op, ShiftRight) {
            if let Some(s) = self.small(b) {
                match ca {
                    Some(Cell::Power(k)) => {
                        if s > k as u64 {
                            return Some(NUM);
                        }
                        let rem = (k as u64) - s;
                        return if rem < 64 {
                            self.num(1u64 << rem)
                        } else {
                            self.alloc(Cell::Power(rem as u32))
                        };
                    }
                    Some(Cell::Ones(k)) => {
                        if s >= k as u64 {
                            return Some(NUM);
                        }
                        let rem = (k as u64) - s;
                        return if rem <= 64 {
                            self.num(if rem == 64 { u64::MAX } else { (1u64 << rem) - 1 })
                        } else {
                            self.alloc(Cell::Ones(rem as u32))
                        };
                    }
                    _ => {}
                }
            }
        }
        // `Xor` with `Ones(w)` creates `Inverted(base, w)` when `base` fits in `w` bits.
        if matches!(op, Xor) {
            if let (Some(Cell::Ones(w)), Some(x)) = (ca, self.small(b)) {
                if w > 64 {
                    return self.alloc(Cell::Inverted(b, w));
                }
                let mask = if w == 64 { u64::MAX } else { (1u64 << w) - 1 };
                return self.num(mask ^ x);
            }
            if let (Some(x), Some(Cell::Ones(w))) = (self.small(a), cb) {
                if w > 64 {
                    return self.alloc(Cell::Inverted(a, w));
                }
                let mask = if w == 64 { u64::MAX } else { (1u64 << w) - 1 };
                return self.num(mask ^ x);
            }
        }
        // `Land(x, Ones(k))` / `Mod(x, Power(k))` for `k <= 64` or small `x`.
        if matches!(op, Land) {
            if let Some(Cell::Ones(k)) = cb {
                if let Some(x) = self.small(a) {
                    if k >= 64 {
                        return Some(a);
                    }
                    return self.num(x & ((1u64 << k) - 1));
                }
                if let Some((x, offset)) = self.big_ref(a) {
                    if k <= 64 {
                        let mask = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
                        return self.num(big_shr_to_u64(x, offset as u64) & mask);
                    }
                    if let Some(sliced) = slice_big_bits(x, offset as u64, k) {
                        return self.bigint(sliced);
                    }
                }
            }
            if let Some(Cell::Ones(k)) = ca {
                if let Some(y) = self.small(b) {
                    if k >= 64 {
                        return Some(b);
                    }
                    return self.num(y & ((1u64 << k) - 1));
                }
                if let Some((y, offset)) = self.big_ref(b) {
                    if k <= 64 {
                        let mask = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
                        return self.num(big_shr_to_u64(y, offset as u64) & mask);
                    }
                    if let Some(sliced) = slice_big_bits(y, offset as u64, k) {
                        return self.bigint(sliced);
                    }
                }
            }
        }
        if matches!(op, Mod) {
            if let Some(Cell::Power(k)) = cb {
                if let Some(x) = self.small(a) {
                    if k >= 64 {
                        return Some(a);
                    }
                    return self.num(x & ((1u64 << k) - 1));
                }
                if let Some((x, offset)) = self.big_ref(a) {
                    if k <= 64 {
                        let mask = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
                        return self.num(big_shr_to_u64(x, offset as u64) & mask);
                    }
                    if let Some(sliced) = slice_big_bits(x, offset as u64, k) {
                        return self.bigint(sliced);
                    }
                }
            }
        }
        if matches!(op, Div) {
            if let Some(Cell::Power(k)) = cb {
                let shift_cell = self.num(k as u64)?;
                return self.op(ShiftRight, a, shift_cell);
            }
        }
        // Fast `Beq`/`Ble` between `Power`/`Ones`.
        match (op, ca, cb) {
            (Beq, Some(Cell::Power(k1)), Some(Cell::Power(k2))) => return self.boolean(k1 == k2),
            (Ble, Some(Cell::Power(k1)), Some(Cell::Power(k2))) => return self.boolean(k1 <= k2),
            (Beq, Some(Cell::Ones(k1)), Some(Cell::Ones(k2))) => return self.boolean(k1 == k2),
            (Ble, Some(Cell::Ones(k1)), Some(Cell::Ones(k2))) => return self.boolean(k1 <= k2),
            _ => {}
        }
        None
    }

    #[cold]
    fn op_big(&mut self, op: NativeNatBinOp, a: T, b: T) -> Option<T> {
        use NativeNatBinOp::*;
        if let Some(v) = self.op_bits(op, a, b) {
            return Some(v);
        }
        // Fast `(Big/Shifted, small)` shortcuts without allocating a shifted BigUint copy!
        if let (Some((x, offset)), Some(y)) = (self.big_ref(a), self.small(b)) {
            let rem_bits = x.bits().saturating_sub(offset as u64);
            match op {
                ShiftRight => {
                    if y >= rem_bits {
                        return Some(NUM);
                    }
                    let shift = offset.checked_add(u32::try_from(y).ok()?)?;
                    if x.bits().saturating_sub(shift as u64) <= 64 {
                        return self.num(big_shr_to_u64(x, shift as u64));
                    }
                    let base = if let Cell::Shifted(k, _) = self.s.cells[a as usize] {
                        k
                    } else {
                        a
                    };
                    return self.alloc(Cell::Shifted(base, shift));
                }
                Land => return self.num(big_shr_to_u64(x, offset as u64) & y),
                Mod if y == 0 => return Some(a),
                Mod if y.is_power_of_two() => {
                    return self.num(big_shr_to_u64(x, offset as u64) & (y - 1));
                }
                Mod if offset == 0 => return self.num(big_rem_u64(x, y)),
                Div if y == 0 => return Some(NUM),
                Div if y.is_power_of_two() => {
                    let amt = self.num(y.trailing_zeros() as u64)?;
                    return self.op_big(ShiftRight, a, amt);
                }
                Div if offset == 0 => {
                    let nv = div_big_u64_ref(x, y);
                    return self.nat_val_to_cell(nv);
                }
                Mul if y == 0 => return Some(NUM),
                Mul if y == 1 => return Some(a),
                Mul if offset == 0 => {
                    let prod = mul_big_small_ref(x, y);
                    return self.bigint(prod);
                }
                Add if y == 0 => return Some(a),
                Add if offset == 0 => {
                    let sum = add_big_small_ref(x, y);
                    return self.bigint(sum);
                }
                Sub if y == 0 => return Some(a),
                Sub if offset == 0 => {
                    let diff = sub_big_small_ref(x, y);
                    return self.nat_val_to_cell(diff);
                }
                Beq | Ble if rem_bits > 64 => return self.boolean(false),
                Add | Sub | Mul | Pow | Gcd | Mod | Div | Beq | Ble | Lor | Xor | ShiftLeft => {}
            }
        }
        // Fast `(small, Big/Shifted)` shortcuts.
        if let (Some(x), Some((y, offset))) = (self.small(a), self.big_ref(b)) {
            let rem_bits = y.bits().saturating_sub(offset as u64);
            match op {
                Beq if rem_bits > 64 => return self.boolean(false),
                Ble if rem_bits > 64 => return self.boolean(true),
                Mod if rem_bits > 64 => return Some(a),
                Div | Sub | ShiftRight if rem_bits > 64 => return Some(NUM),
                Land => return self.num(big_shr_to_u64(y, offset as u64) & x),
                Mul if x == 0 => return Some(NUM),
                Mul if x == 1 => return Some(b),
                Mul if offset == 0 => {
                    let prod = mul_big_small_ref(y, x);
                    return self.bigint(prod);
                }
                Add if x == 0 => return Some(b),
                Add if offset == 0 => {
                    let sum = add_big_small_ref(y, x);
                    return self.bigint(sum);
                }
                Add | Sub | Mul | Pow | Gcd | Mod | Div | Beq | Ble | Lor | Xor | ShiftLeft
                | ShiftRight => {}
            }
        }

        // Fast `(Shifted, Big)` masked right shift without copying unmasked upper limbs!
        if matches!(op, Land) {
            if let (Some((x, off_x)), Some((y, 0))) = (self.big_ref(a), self.big_ref(b)) {
                if off_x > 0 {
                    if let Some(res) = masked_shr(x, off_x as u64, y) {
                        return self.bigint(res);
                    }
                    let res = shifted_land_big(x, off_x as u64, y);
                    return self.bigint(res);
                }
            }
            if let (Some((x, 0)), Some((y, off_y))) = (self.big_ref(a), self.big_ref(b)) {
                if off_y > 0 {
                    if let Some(res) = masked_shr(y, off_y as u64, x) {
                        return self.bigint(res);
                    }
                    let res = shifted_land_big(y, off_y as u64, x);
                    return self.bigint(res);
                }
            }
        }

        // Fast `(Big, Big)` sparse multiplication via `nat_fast::SparseFactors`!
        if matches!(op, Mul) && (a & KIND) == 0 && (b & KIND) == 0 {
            if let (Cell::Big(ia), Cell::Big(ib)) =
                (self.s.cells[a as usize], self.s.cells[b as usize])
            {
                if let (Some(xa), Some(xb)) = (
                    self.s.bigs[ia as usize].as_ref(),
                    self.s.bigs[ib as usize].as_ref(),
                ) {
                    if xa.bits().saturating_add(xb.bits()) > MAX_NAT_RESULT_BITS {
                        return None;
                    }
                    let prod = self.sparse_factors.mul_refs(xa, xb, ia, ib);
                    return self.bigint(prod);
                }
            }
        }

        // General `BigUint` fallback using `nat_fast`.
        let left = self.operand(a)?;
        let right = self.operand(b)?;
        let (x, y) = (left.as_ref(), right.as_ref());
        match op {
            Add => self.bigint(add_big_ref(x, y)),
            Sub => self.nat_val_to_cell(sub_big_ref(x, y)),
            Mul => {
                if x.bits().saturating_add(y.bits()) > MAX_NAT_RESULT_BITS {
                    return None;
                }
                self.bigint(mul_big_ref(x, y))
            }
            Div => self.nat_val_to_cell(div_big_ref(x, y)),
            Mod => self.nat_val_to_cell(rem_big_ref(x, y)),
            Pow => {
                if y.is_zero() {
                    return Some(NUM | 1);
                }
                if x.is_zero() {
                    return Some(NUM);
                }
                if x.is_one() {
                    return Some(NUM | 1);
                }
                let e = y.to_u32()?;
                let res = pow_big_u32_ref(x, e)?;
                self.bigint(res)
            }
            Gcd => self.nat_val_to_cell(gcd_big_ref(x, y)),
            Land => self.bigint(x & y),
            Lor => self.bigint(x | y),
            Xor => self.bigint(x ^ y),
            ShiftLeft => {
                if x.is_zero() {
                    return Some(NUM);
                }
                let s = y.to_u32()?;
                let res = shift_left_big_u32_checked(x, s)?;
                self.bigint(res)
            }
            ShiftRight => {
                if let Some(s) = y.to_u64() {
                    if s >= x.bits() {
                        Some(NUM)
                    } else {
                        self.bigint(x >> (s as usize))
                    }
                } else {
                    Some(NUM)
                }
            }
            Beq => self.boolean(x == y),
            Ble => self.boolean(x <= y),
        }
    }

    // ------------------------------------------------------------------------
    // Recursor Iota & `Eq.rec` K-Reduction
    // ------------------------------------------------------------------------

    fn iota(&mut self, rec_did: DeclId, major: T) -> Option<Control> {
        let Decl::Recursor(rec) = self.env.arena.get_decl(rec_did) else {
            return None;
        };
        let (ctor_name, fields) = if let Some(n) = self.small(major) {
            if n == 0 {
                (self.active.nat_zero?, Fields::default())
            } else {
                let pred = self.num(n - 1)?;
                (
                    self.active.nat_succ?,
                    Fields::append(&mut self.s.packed, &[pred])?,
                )
            }
        } else if let Some(f) = self.fields(major) {
            f
        } else {
            let n = self.operand(major)?.into_owned();
            if n.is_zero() {
                (self.active.nat_zero?, Fields::default())
            } else {
                let pred = self.bigint(n - BigUint::one())?;
                (
                    self.active.nat_succ?,
                    Fields::append(&mut self.s.packed, &[pred])?,
                )
            }
        };

        let rule = rec.rules.iter().find(|r| r.ctor == ctor_name)?;
        if fields.len != rule.nfields {
            return None;
        }
        let mut e = self.tc.pool.strip_mdata(rule.rhs);
        let mut env = 0u32;
        let prefix = (rec.num_params + rec.num_motives + rec.num_minors) as usize;
        for _ in 0..prefix {
            let slot_val = self.s.args.pop()?;
            env = self.bind(slot_val, env)?;
            let hot = self.tc.pool.get_expr(e)?;
            if hot.tag != ExprTag::Lam {
                return None;
            }
            e = self.tc.pool.strip_mdata(ExprId(hot.b));
        }
        let drop_cnt = rec.num_indices as usize + 1;
        let new_len = self.s.args.len().checked_sub(drop_cnt)?;
        self.s.args.truncate(new_len);
        // Push constructor fields onto `args` in argument-stack order (last field first).
        let start = fields.start as usize;
        let end = start + fields.len as usize;
        self.s.args.extend_from_slice(&self.s.packed[start..end]);
        Some(Code(e, env))
    }

    fn same_endpoint(&self, x: T, y: T) -> bool {
        if self.same_atom(x, y) {
            return true;
        }
        if let (Some((n, a)), Some((m, b))) = (self.fields(x), self.fields(y)) {
            if n == m {
                if let Some(did) = self.env.get_registered(self.tc.decl_cutoff, n) {
                    if matches!(
                        self.env.arena.get_decl(did),
                        Decl::Quot {
                            kind: QuotKind::Ctor,
                            ..
                        }
                    ) {
                        return match (self.element(a, 0), self.element(b, 0)) {
                            (Some(lx), Some(ly)) => self.same_atom(lx, ly),
                            _ => false,
                        };
                    }
                }
            }
        }
        if let (Some(a), Some(b)) = (self.operand(x), self.operand(y)) {
            return a == b;
        }
        false
    }

    /// Recognizes a fully applied constant whose registered type ends syntactically in `Sort 0` (`Prop`).
    fn is_syntactic_prop_type(&self, mut ty: ExprId) -> bool {
        let mut args = 0usize;
        loop {
            ty = self.tc.pool.strip_mdata(ty);
            let Some(h) = self.tc.pool.get_expr(ty) else {
                return false;
            };
            if h.tag == ExprTag::App {
                ty = ExprId(h.a);
                args += 1;
            } else {
                break;
            }
        }
        let Some(head) = self.tc.pool.get_expr(ty) else {
            return false;
        };
        if head.tag != ExprTag::Const {
            return false;
        }
        let Some(did) = self
            .env
            .get_registered(self.tc.decl_cutoff, NameId(head.a))
        else {
            return false;
        };
        let mut cur = self.tc.pool.strip_mdata(decl_type_expr(self.env.arena.get_decl(did)));
        for _ in 0..args {
            let Some(h) = self.tc.pool.get_expr(cur) else {
                return false;
            };
            if h.tag != ExprTag::ForallE {
                return false;
            }
            cur = self.tc.pool.strip_mdata(ExprId(h.b));
        }
        self.tc
            .pool
            .get_expr(cur)
            .is_some_and(|h| h.tag == ExprTag::Sort && h.a == 0)
    }

    /// For `Eq.rec` K-reduction on wrappers such as `Fin n` (1 `Nat` field + `Prop` fields),
    /// extracts the pair of `Nat` field cells to compare.
    fn nat_wrapper_fields(&self, x: T, y: T) -> Option<(T, T)> {
        if x != 0 && y != 0 && (x & KIND) == 0 && (y & KIND) == 0 {
            if let (Cell::Family(n, a), Cell::Family(m, b)) =
                (self.s.cells[x as usize], self.s.cells[y as usize])
            {
                return (n == m).then_some((a, b));
            }
        }
        let nat_n = self.env.well_known.nat?;
        let (n, a) = self.fields(x)?;
        let (m, b) = self.fields(y)?;
        if n != m {
            return None;
        }
        let ctor = self.env.get_ctor(self.tc.decl_cutoff, n)?;
        let mut t = self.tc.pool.strip_mdata(ctor.ty);
        for _ in 0..ctor.num_params {
            let h = self.tc.pool.get_expr(t)?;
            if h.tag != ExprTag::ForallE {
                return None;
            }
            t = self.tc.pool.strip_mdata(ExprId(h.b));
        }
        let mut data_idx: Option<u32> = None;
        for i in 0..ctor.num_fields {
            let h = self.tc.pool.get_expr(t)?;
            if h.tag != ExprTag::ForallE {
                return None;
            }
            let dom = self.tc.pool.strip_mdata(ExprId(h.a));
            let dh = self.tc.pool.get_expr(dom)?;
            if data_idx.is_none() && dh.tag == ExprTag::Const && NameId(dh.a) == nat_n && dh.c == 0
            {
                data_idx = Some(ctor.num_fields - 1 - i);
            } else if !self.is_syntactic_prop_type(dom) {
                return None;
            }
            t = self.tc.pool.strip_mdata(ExprId(h.b));
        }
        let idx = data_idx?;
        Some((self.element(a, idx)?, self.element(b, idx)?))
    }

    // ------------------------------------------------------------------------
    // Symbolic Binary Operator Probe (e.g. `HAdd.hAdd Nat Nat Nat instHAdd` -> `Nat.add`)
    // ------------------------------------------------------------------------

    #[cold]
    fn resolve_binary(&mut self, f: ExprId) -> Option<NativeNatBinOp> {
        let cutoff = self.tc.decl_cutoff;
        if let Some(&(min_c, op)) = self.prims.binary_ops.get(&f) {
            if cutoff >= min_c {
                return op;
            }
        }
        if self.prims.binary_ops.len() >= 512 {
            return None;
        }
        let mut probe_scratch = ScalarEvalScratch::default();
        let mut probe_prims = ScalarPrimsCache::default();
        let mut test =
            ScalarMachine::new_probe(self.env, self.tc, &mut probe_scratch, &mut probe_prims, 128);
        // Reserve two opaque distinct cells `1` and `2`, push `[2, 1]` onto args (so first arg = 1, second arg = 2).
        test.s.cells.push(Cell::Empty); // 1
        test.s.cells.push(Cell::Empty); // 2
        test.s.args.push(2);
        test.s.args.push(1);
        test.drive::<true>(Code(f, 0));
        let found = test.found_binop;
        let min_c = test.max_decl_seen.saturating_add(1);
        self.prims.binary_ops.insert(f, (min_c, found));
        found
    }

    // ------------------------------------------------------------------------
    // Copying GC Over Active Continuations (Zero Unsafe, Uses-Trimmed Envs)
    // ------------------------------------------------------------------------

    fn refined_mask(&mut self, e: ExprId, depth: u8) -> u32 {
        let uses = self.expr_uses_mask(e);
        if (uses & expr_uses::HIGH) == 0 {
            return (uses & expr_uses::LOW_MASK) as u32;
        }
        if depth == 0 {
            return u32::MAX;
        }
        if let Some(&m) = self.s.mask_cache.get(&e) {
            return m;
        }
        let Some(hot) = self.tc.pool.get_expr(e) else {
            return u32::MAX;
        };
        let bound = |m: u32| if m == u32::MAX { m } else { m >> 1 };
        let r = match hot.tag {
            ExprTag::BVar => {
                if hot.a < 31 {
                    1u32 << hot.a
                } else {
                    u32::MAX
                }
            }
            ExprTag::App => {
                self.refined_mask(ExprId(hot.a), depth - 1)
                    | self.refined_mask(ExprId(hot.b), depth - 1)
            }
            ExprTag::Proj => self.refined_mask(ExprId(hot.c), depth - 1),
            ExprTag::MData => self.refined_mask(ExprId(hot.a), depth - 1),
            ExprTag::Lam | ExprTag::ForallE => {
                self.refined_mask(ExprId(hot.a), depth - 1)
                    | bound(self.refined_mask(ExprId(hot.b), depth - 1))
            }
            ExprTag::LetE => {
                self.refined_mask(ExprId(hot.a), depth - 1)
                    | self.refined_mask(ExprId(hot.b), depth - 1)
                    | bound(self.refined_mask(ExprId(hot.c), depth - 1))
            }
            ExprTag::Sort
            | ExprTag::Const
            | ExprTag::LitNat
            | ExprTag::LitStr
            | ExprTag::FVar => 0,
        };
        if self.s.mask_cache.len() < 4096 {
            self.s.mask_cache.insert(e, r);
        }
        r
    }

    #[cold]
    fn collect(&mut self, control: &mut Control) -> Option<()> {
        self.s.weak.clear();
        self.s.lengths.clear();
        self.sparse_factors.invalidate();
        // A small capture table can keep arbitrarily large transitive
        // payloads alive. Release these optional memo roots on byte pressure.
        if self.threshold > INITIAL_CELL_THRESHOLD || self.big_bytes > self.byte_target {
            self.s.captured.clear();
        }

        let mut from = std::mem::take(&mut self.s.cells);
        let old = from.as_mut_slice();
        let mut old_bindings = std::mem::take(&mut self.s.bindings);
        let mut bindings = BindingGc {
            from: &mut old_bindings,
            to: Vec::new(),
        };
        let mut live = Vec::with_capacity(1024);
        live.push(Cell::Empty);
        let mut new_packed: Vec<T> = Vec::new();
        let mut new_bigs: Vec<Option<BigUint>> = Vec::new();
        let mut bytes: usize = 0;

        match control {
            Atom(t) => gc_forward(old, &mut live, t),
            Code(e, env_t) => {
                let m = self.refined_mask(*e, 64);
                *env_t = bindings.copy_env(old, &mut live, *env_t, m)?;
            }
        }
        for t in &mut self.s.args {
            gc_forward(old, &mut live, t);
        }
        for f in &mut self.s.frames {
            gc_forward(old, &mut live, &mut f.update);
            match &mut f.need {
                Need::Right(_, t)
                | Need::OwnedRight(_, t)
                | Need::KRight(t)
                | Need::FieldLeft(t)
                | Need::Length(t, _)
                | Need::GetVal(IndexMode::Inhabited(t))
                | Need::Index(_, IndexMode::Inhabited(t)) => {
                    gc_forward(old, &mut live, t);
                }
                Need::Memo
                | Need::Succ
                | Need::Left(_)
                | Need::Project(_)
                | Need::Rec(_)
                | Need::Quot
                | Need::KLeft
                | Need::Branch(_)
                | Need::GetFin
                | Need::GetVal(IndexMode::Plain | IndexMode::Optional)
                | Need::Index(_, IndexMode::Plain | IndexMode::Optional) => {}
            }
        }
        gc_forward(old, &mut live, &mut self.update);
        for t in self.s.closed.values_mut() {
            gc_forward(old, &mut live, t);
        }
        if !self.s.captured.is_empty() {
            let mut next_cap = FxHashMap::with_capacity_and_hasher(
                self.s.captured.len(),
                Default::default(),
            );
            for ((e, mut x), mut t) in self.s.captured.drain() {
                gc_forward(old, &mut live, &mut x);
                gc_forward(old, &mut live, &mut t);
                next_cap.insert((e, x), t);
            }
            self.s.captured = next_cap;
        }

        let mut i = 1usize;
        while i < live.len() {
            let mut node = live[i];
            match &mut node {
                Cell::App(x, y) => {
                    gc_link(old, &mut live, x);
                    gc_link(old, &mut live, y);
                }
                Cell::Thunk(e, env_t) => {
                    let m = self.refined_mask(*e, 64);
                    *env_t = bindings.copy_env(old, &mut live, *env_t, m)?;
                }
                Cell::Lam(e, env_t) => {
                    let m = self.refined_mask(*e, 64);
                    let shifted = if m == u32::MAX { m } else { m >> 1 };
                    *env_t = bindings.copy_env(old, &mut live, *env_t, shifted)?;
                }
                Cell::Proj(_, x)
                | Cell::Family(_, x)
                | Cell::Alias(x)
                | Cell::Shifted(x, _)
                | Cell::Inverted(x, _) => {
                    gc_link(old, &mut live, x);
                }
                Cell::Data(_, span) => {
                    let start = span.start as usize;
                    let end = start + span.len as usize;
                    span.start = u32::try_from(new_packed.len()).ok()?;
                    for &orig in &self.s.packed[start..end] {
                        let mut t = orig;
                        gc_link(old, &mut live, &mut t);
                        new_packed.push(t);
                    }
                }
                Cell::Big(k) => {
                    let b = self.s.bigs[*k as usize].take()?;
                    bytes = bytes.saturating_add((b.bits() as usize).div_ceil(8));
                    *k = u32::try_from(new_bigs.len()).ok()?;
                    new_bigs.push(Some(b));
                }
                Cell::Wide(_) | Cell::Busy | Cell::Power(_) | Cell::Ones(_) => {}
                Cell::Empty | Cell::Moved(_) => return None,
            }
            live[i] = node;
            i += 1;
        }

        let live_count = live.len() + bindings.to.len();
        if live_count > MAX_LIVE_CELLS || bytes > MAX_BYTE_TARGET {
            return None;
        }
        // Short-lived reductions often leave only a tiny root set. Reuse
        // the already committed pages for the next allocation cycle, but
        // avoid a second large copy or pinning unusually large buffers.
        fn recycle<T: Copy>(mut from: Vec<T>, live: Vec<T>) -> Vec<T> {
            if from.capacity() <= INITIAL_CELL_THRESHOLD && live.len() <= from.len() / 8 {
                from.clear();
                from.extend_from_slice(&live);
                from
            } else {
                live
            }
        }
        let compact = bindings.finish()?;
        self.s.bindings = recycle(old_bindings, compact);
        let used = live_count + new_packed.len().div_ceil(4);
        self.threshold = (used + used.min(4 << 20)).max(INITIAL_CELL_THRESHOLD);
        self.s.cells = recycle(from, live);
        self.s.packed = new_packed;
        self.s.bigs = new_bigs;
        self.big_bytes = bytes;
        // The collector moves BigUint headers, not their backing limbs.
        // Scale the allocation allowance with the graph we just traced.
        let extra = used
            .saturating_mul(128)
            .clamp(INITIAL_BYTE_TARGET, MAX_BYTE_GROWTH);
        self.byte_target = (bytes + extra).min(MAX_BYTE_TARGET);
        self.gc_count += 1;
        Some(())
    }

    // ------------------------------------------------------------------------
    // Final Scalar Extraction & Main Evaluation Loop
    // ------------------------------------------------------------------------

    fn extract_scalar(&self, v: T) -> Option<ScalarResult> {
        if let Some(n) = self.small(v) {
            return Some(ScalarResult::NatSmall(n));
        }
        if let Some(bt) = self.active.bool_true {
            if Some(v) == sym_of_name(bt) {
                return Some(ScalarResult::Bool(true));
            }
        }
        if let Some(bf) = self.active.bool_false {
            if Some(v) == sym_of_name(bf) {
                return Some(ScalarResult::Bool(false));
            }
        }
        let b = self.operand(v)?.into_owned();
        if let Some(n) = b.to_u64() {
            Some(ScalarResult::NatSmall(n))
        } else {
            Some(ScalarResult::NatBig(b))
        }
    }

    fn run(&mut self, start: T) -> Option<ScalarResult> {
        self.drive::<false>(Atom(start))
    }

    fn drive<const SYMBOLIC: bool>(&mut self, initial: Control) -> Option<ScalarResult> {
        // Plans observe immutable syntax and registrations for this run only.
        // Collection can move values, so read every slot again on execution.
        let mut plans: Vec<PlanSet> = Vec::new();
        let batch = !SYMBOLIC;
        let mut next = initial;

        'run: loop {
            self.fuel += 1;
            if self.fuel > self.fuel_limit {
                return None;
            }
            if SYMBOLIC
                && (self.s.cells.len() + self.s.bindings.len() > 2048 || self.big_bytes > 0)
            {
                return None;
            }
            self.last = next;

            if !SYMBOLIC
                && (self.s.cells.len() + self.s.bindings.len() + self.s.packed.len().div_ceil(4)
                    > self.threshold
                    || self.big_bytes > self.byte_target)
            {
                self.collect(&mut next)?;
            }

            let mut value = match next {
                Code(raw_e, env) => {
                    let e = self.tc.pool.strip_mdata(raw_e);
                    let hot = self.tc.pool.get_expr(e)?;
                    if (hot.flags & expr_flags::HAS_FVAR) != 0 {
                        return None;
                    }
                    next = match hot.tag {
                        ExprTag::BVar => Atom(self.slot(env, hot.a)?),
                        ExprTag::Const => {
                            let name = NameId(hot.a);
                            let did = self.env.get_registered(self.tc.decl_cutoff, name)?;
                            let decl = self.env.arena.get_decl(did);
                            if (hot.c as usize) != decl_level_param_count(decl) {
                                return None;
                            }
                            if SYMBOLIC && did.0 > self.max_decl_seen {
                                self.max_decl_seen = did.0;
                            }
                            Atom(sym_of_name(name)?)
                        }
                        ExprTag::App => {
                            let a = ExprId(hot.a);
                            let b = ExprId(hot.b);
                            if !batch {
                                let arg = self.suspend(b, env)?;
                                self.s.args.push(arg);
                                Code(a, env)
                            } else {
                                let standalone = self.s.args.len() == self.base;
                                // Don't allocate a table for short reductions.
                                let short;
                                let plan = if self.fuel < 1024 {
                                    short = self.decode_app(standalone, a, b)?;
                                    &short
                                } else {
                                    if plans.is_empty() {
                                        plans.resize_with(APP_SETS, PlanSet::default);
                                    }
                                    let set = &mut plans[e.0 as usize & (APP_SETS - 1)];
                                    set.lookup(e, standalone, || self.decode_app(standalone, a, b))?
                                };
                                for &arg in &plan.args[..plan.len as usize] {
                                    let cell = self.execute_arg(arg, env)?;
                                    self.s.args.push(cell);
                                }
                                match plan.head {
                                    AppHead::Symbol(t) => Atom(t),
                                    AppHead::Slot(i) => Atom(self.slot(env, i)?),
                                    AppHead::Code(f) => Code(f, env),
                                    AppHead::Binary(op, left) => {
                                        self.need(Need::Left(op));
                                        Code(left, env)
                                    }
                                }
                            }
                        }
                        ExprTag::Lam => {
                            if self.s.args.len() == self.base {
                                return None;
                            }
                            let mut body = ExprId(hot.b);
                            let mut scope = env;
                            let mut count = 0usize;
                            loop {
                                let arg = self.s.args.pop()?;
                                let body_uses = self.expr_uses_mask(body);
                                scope = if (body_uses & (expr_uses::LOW_MASK | expr_uses::HIGH))
                                    == 0
                                {
                                    0
                                } else {
                                    self.bind(arg, scope)?
                                };
                                count += 1;
                                if !batch || count == RUN || self.s.args.len() == self.base {
                                    break;
                                }
                                let next_clean = self.tc.pool.strip_mdata(body);
                                let Some(ih) = self.tc.pool.get_expr(next_clean) else {
                                    break;
                                };
                                if ih.tag != ExprTag::Lam {
                                    break;
                                }
                                body = ExprId(ih.b);
                            }
                            Code(body, scope)
                        }
                        ExprTag::LetE => {
                            let v = self.suspend(ExprId(hot.b), env)?;
                            let next_env = self.bind(v, env)?;
                            Code(ExprId(hot.c), next_env)
                        }
                        ExprTag::LitNat => {
                            if hot.c == 0 {
                                let n = (hot.a as u64) | ((hot.b as u64) << 32);
                                Atom(self.num(n)?)
                            } else if !SYMBOLIC {
                                let big = self.tc.pool.get_bignat(e)?.clone();
                                Atom(self.bigint(big)?)
                            } else {
                                return None;
                            }
                        }
                        ExprTag::LitStr => {
                            if SYMBOLIC {
                                return None;
                            }
                            Atom(self.expand_string(e)?)
                        }
                        ExprTag::Proj => {
                            self.need(Need::Project(hot.b));
                            Code(ExprId(hot.c), env)
                        }
                        ExprTag::MData => Code(ExprId(hot.a), env),
                        ExprTag::Sort | ExprTag::ForallE | ExprTag::FVar => return None,
                    };
                    continue;
                }
                Atom(t) if (t & KIND) == SYM => {
                    let name = NameId(t & ID);
                    let did = self.env.get_registered(self.tc.decl_cutoff, name)?;
                    if SYMBOLIC && did.0 > self.max_decl_seen {
                        self.max_decl_seen = did.0;
                    }
                    let decl = self.env.arena.get_decl(did);
                    let arity = self.s.args.len().checked_sub(self.base)?;

                    // 1. Verified `ite` / `dite` shortcut (1-ctor `Decidable`).
                    if !SYMBOLIC
                        && arity >= 5
                        && (Some(name) == self.active.ite || Some(name) == self.active.dite)
                    {
                        let is_dite = Some(name) == self.active.dite;
                        let drop_to = self.s.args.len() - 2;
                        self.s.args.truncate(drop_to);
                        let h = self.s.args.pop()?;
                        if is_dite {
                            let proof = self.alloc(Cell::Proj(1, h))?;
                            self.s.args.push(proof);
                        }
                        self.need(Need::Branch(is_dite));
                        self.need(Need::Project(0));
                        next = Atom(h);
                        continue;
                    }
                    // 2. Verified `List.length` shortcut with sublist memoization.
                    if !SYMBOLIC && arity == 2 && Some(name) == self.active.list_length {
                        let _alpha = self.s.args.pop()?;
                        let xs = self.s.args.pop()?;
                        self.need(Need::Length(0, 0));
                        next = Atom(xs);
                        continue;
                    }
                    // 3. Verified `List.get` / `List.get?Internal` / `List.get!Internal` shortcuts.
                    if !SYMBOLIC && arity >= 3 && Some(name) == self.active.list_get {
                        let _alpha = self.s.args.pop()?;
                        let xs = self.s.args.pop()?;
                        let idx_fin = self.s.args.pop()?;
                        self.s.args.push(xs);
                        self.need(Need::GetFin);
                        next = Atom(idx_fin);
                        continue;
                    }
                    if !SYMBOLIC && arity >= 3 && Some(name) == self.active.list_get_opt {
                        let _alpha = self.s.args.pop()?;
                        let xs = self.s.args.pop()?;
                        let idx = self.s.args.pop()?;
                        self.s.args.push(xs);
                        self.need(Need::GetVal(IndexMode::Optional));
                        next = Atom(idx);
                        continue;
                    }
                    if !SYMBOLIC && arity >= 4 && Some(name) == self.active.list_get_bang {
                        let _alpha = self.s.args.pop()?;
                        let inst = self.s.args.pop()?;
                        let xs = self.s.args.pop()?;
                        let idx = self.s.args.pop()?;
                        self.s.args.push(xs);
                        self.need(Need::GetVal(IndexMode::Inhabited(inst)));
                        next = Atom(idx);
                        continue;
                    }
                    // 4. Native `Nat.zero`, `Nat.succ`, and 14 binary `Nat` ops.
                    if Some(name) == self.active.nat_zero && arity == 0 {
                        NUM
                    } else if Some(name) == self.active.nat_succ && arity == 1 {
                        if SYMBOLIC {
                            return None;
                        }
                        let arg = self.s.args.pop()?;
                        self.need(Need::Succ);
                        next = Atom(arg);
                        continue;
                    } else if arity == 2 && self.env.well_known.nat_bin_op(name).is_some() {
                        let op = self.env.well_known.nat_bin_op(name)?;
                        if SYMBOLIC {
                            if self.s.args == [2, 1]
                                && self.base == 0
                                && self.s.frames.is_empty()
                                && self.update == 0
                            {
                                self.found_binop = Some(op);
                            }
                            return None;
                        }
                        let left = self.s.args.pop()?;
                        self.need(Need::Left(op));
                        next = Atom(left);
                        continue;
                    } else {
                        match decl {
                            Decl::Definition {
                                val,
                                safety: DefinitionSafety::Safe,
                                ..
                            } => {
                                let rhs = *val;
                                next = if !SYMBOLIC
                                    && arity == 0
                                    && (rhs.0 & SCRATCH_EXPR_BIT) == 0
                                    && self.expr_uses_mask(rhs) == 0
                                {
                                    Atom(self.shared(rhs)?)
                                } else {
                                    Code(rhs, 0)
                                };
                                continue;
                            }
                            Decl::Inductive(ind) if ind.level_params.is_empty() && arity == 1 => {
                                // Monomorphic `Nat -> Sort _` inductive family (e.g. `Fin n`) for `Eq.rec` K.
                                let nat_n = self.env.well_known.nat?;
                                let ty = self.tc.pool.strip_mdata(ind.ty);
                                let th = self.tc.pool.get_expr(ty)?;
                                if th.tag != ExprTag::ForallE {
                                    return None;
                                }
                                let dom = self.tc.pool.strip_mdata(ExprId(th.a));
                                let dh = self.tc.pool.get_expr(dom)?;
                                let cod = self.tc.pool.strip_mdata(ExprId(th.b));
                                let ch = self.tc.pool.get_expr(cod)?;
                                if dh.tag != ExprTag::Const
                                    || NameId(dh.a) != nat_n
                                    || ch.tag != ExprTag::Sort
                                {
                                    return None;
                                }
                                let arg = self.s.args.pop()?;
                                self.alloc(Cell::Family(name, arg))?
                            }
                            Decl::Constructor(ctor) => {
                                if ctor.is_unsafe
                                    || arity != (ctor.num_params + ctor.num_fields) as usize
                                {
                                    return None;
                                }
                                let drop_params = self.s.args.len() - ctor.num_params as usize;
                                self.s.args.truncate(drop_params);
                                if ctor.num_fields == 0 && ctor.num_params == 0 {
                                    t
                                } else {
                                    let fields = Fields::append(
                                        &mut self.s.packed,
                                        &self.s.args[self.base..],
                                    )?;
                                    self.s.args.truncate(self.base);
                                    self.alloc(Cell::Data(name, fields))?
                                }
                            }
                            Decl::Recursor(rec) => {
                                if rec.is_unsafe {
                                    return None;
                                }
                                let major_idx = (rec.num_params
                                    + rec.num_motives
                                    + rec.num_minors
                                    + rec.num_indices)
                                    as usize;
                                if arity <= major_idx {
                                    return None;
                                }
                                // `Eq.rec` K-reduction: verify both endpoints equal concretely!
                                if !SYMBOLIC
                                    && rec.k
                                    && rec.num_params == 2
                                    && rec.num_indices == 1
                                    && rec.num_motives == 1
                                    && rec.num_minors == 1
                                    && rec.rules.len() == 1
                                    && Some(rec.rules[0].ctor) == self.env.well_known.eq_refl
                                {
                                    let x = self.s.args[self.s.args.len() - 2];
                                    self.need(Need::KLeft);
                                    next = Atom(x);
                                    continue;
                                }
                                let major = self.s.args[self.s.args.len() - 1 - major_idx];
                                self.need(Need::Rec(did));
                                next = Atom(major);
                                continue;
                            }
                            Decl::Quot {
                                kind: QuotKind::Ctor,
                                ..
                            } if !SYMBOLIC && arity == 3 => {
                                let arg = self.s.args[self.base];
                                self.s.args.truncate(self.base);
                                self.data(name, &[arg])?
                            }
                            Decl::Quot {
                                kind: kind @ (QuotKind::Lift | QuotKind::Ind),
                                ..
                            } if !SYMBOLIC => {
                                let major_pos = if matches!(kind, QuotKind::Lift) { 5 } else { 4 };
                                if arity <= major_pos {
                                    return None;
                                }
                                let arg = self.s.args[self.s.args.len() - 1 - major_pos];
                                let fun = self.s.args[self.s.args.len() - 4];
                                let new_len = self.s.args.len() - 1 - major_pos;
                                self.s.args.truncate(new_len);
                                self.s.args.push(fun);
                                self.need(Need::Quot);
                                next = Atom(arg);
                                continue;
                            }
                            Decl::Definition { .. }
                            | Decl::Theorem { .. }
                            | Decl::Opaque { .. }
                            | Decl::Axiom { .. }
                            | Decl::Inductive(_)
                            | Decl::Quot { .. } => return None,
                        }
                    }
                }
                Atom(t) if (t & KIND) == RAW => {
                    next = Code(ExprId(t & ID), 0);
                    continue;
                }
                Atom(t) if (t & KIND) == NUM => t,
                Atom(t) => match self.s.cells[t as usize] {
                    Cell::App(f, a) => {
                        self.s.args.push(a);
                        next = Atom(f);
                        continue;
                    }
                    Cell::Proj(i, s) => {
                        self.need(Need::Project(i));
                        next = Atom(s);
                        continue;
                    }
                    Cell::Thunk(e, env) => {
                        if self.s.args.len() == self.base {
                            if self.update != 0 {
                                self.need(Need::Memo);
                            }
                            self.s.cells[t as usize] = Cell::Busy;
                            self.update = t;
                        }
                        next = Code(e, env);
                        continue;
                    }
                    Cell::Lam(e, env) => {
                        if self.s.args.len() == self.base {
                            return None;
                        }
                        let x = self.s.args.pop()?;
                        let next_env = self.bind(x, env)?;
                        next = Code(e, next_env);
                        continue;
                    }
                    Cell::Alias(v) => {
                        next = Atom(v);
                        continue;
                    }
                    Cell::Family(..)
                    | Cell::Data(..)
                    | Cell::Big(_)
                    | Cell::Wide(_)
                    | Cell::Shifted(..)
                    | Cell::Power(_)
                    | Cell::Ones(_)
                    | Cell::Inverted(..) => t,
                    Cell::Empty | Cell::Busy | Cell::Moved(_) => return None,
                },
            };

            // Value return & continuation dispatch loop.
            loop {
                if self.s.args.len() != self.base {
                    return None;
                }
                if self.update != 0 {
                    if self.update == value {
                        return None;
                    }
                    self.s.cells[self.update as usize] = Cell::Alias(value);
                }
                let Some(frame) = self.s.frames.pop() else {
                    if SYMBOLIC {
                        self.last = Atom(value);
                    }
                    return self.extract_scalar(value);
                };
                self.update = frame.update;
                self.base = frame.base;
                match frame.need {
                    Need::Memo => {}
                    Need::Branch(dependent) => {
                        let proof = if dependent {
                            Some(self.s.args.pop()?)
                        } else {
                            None
                        };
                        let yes = self.s.args.pop()?;
                        let no = self.s.args.pop()?;
                        let bt = sym_of_name(self.active.bool_true?)?;
                        let bf = sym_of_name(self.active.bool_false?)?;
                        let branch = if value == bt {
                            yes
                        } else if value == bf {
                            no
                        } else {
                            return None;
                        };
                        if let Some(p) = proof {
                            self.s.args.push(p);
                        }
                        next = Atom(branch);
                        continue 'run;
                    }
                    Need::Project(i) => {
                        next = Atom(self.project(value, i)?);
                        continue 'run;
                    }
                    Need::Succ => {
                        value = self.op(NativeNatBinOp::Add, value, NUM | 1)?;
                    }
                    Need::Left(op) => {
                        let right = self.s.args.pop()?;
                        self.need(Need::Right(op, value));
                        next = Atom(right);
                        continue 'run;
                    }
                    Need::Right(op, left_val) => {
                        let first_big = self.s.bigs.len();
                        value = self.op(op, left_val, value)?;
                        if !SYMBOLIC && self.s.bigs.len() != first_big {
                            if let Some(right) = self.retain_temporary(first_big, value) {
                                next = Atom(right);
                                continue 'run;
                            }
                        }
                    }
                    Need::OwnedRight(op, left_val) => {
                        value = self.consume_temporary(op, left_val, value)?;
                    }
                    Need::Rec(rec_did) => {
                        next = self.iota(rec_did, value)?;
                        continue 'run;
                    }
                    Need::Quot => {
                        let (qname, span) = self.fields(value)?;
                        let qdid = self.env.get_registered(self.tc.decl_cutoff, qname)?;
                        if !matches!(
                            self.env.arena.get_decl(qdid),
                            Decl::Quot {
                                kind: QuotKind::Ctor,
                                ..
                            }
                        ) {
                            return None;
                        }
                        let fun = self.s.args.pop()?;
                        let inner = self.element(span, 0)?;
                        self.s.args.push(inner);
                        next = Atom(fun);
                        continue 'run;
                    }
                    Need::KLeft => {
                        let y = self.s.args[self.s.args.len() - 5];
                        self.need(Need::KRight(value));
                        next = Atom(y);
                        continue 'run;
                    }
                    Need::FieldLeft(y) => {
                        self.need(Need::KRight(value));
                        next = Atom(y);
                        continue 'run;
                    }
                    Need::KRight(x) => {
                        if !self.same_endpoint(x, value) {
                            let (fa, fb) = self.nat_wrapper_fields(x, value)?;
                            self.need(Need::FieldLeft(fb));
                            next = Atom(fa);
                            continue 'run;
                        }
                        let minor = self.s.args[self.s.args.len() - 4];
                        let drop_to = self.s.args.len().checked_sub(6)?;
                        self.s.args.truncate(drop_to);
                        next = Atom(minor);
                        continue 'run;
                    }
                    Need::Length(first, n) => {
                        let (h, span) = self.fields(value)?;
                        let mut total = n;
                        if Some(h) == self.active.list_cons {
                            if let Some(&m) = self.s.lengths.get(&value) {
                                total = n.checked_add(m)?;
                            } else {
                                let head_key = if n == 0 { value } else { first };
                                self.need(Need::Length(head_key, n.checked_add(1)?));
                                // Tail is the second field (at offset 0 in reversed argument-stack order).
                                next = Atom(self.element(span, 0)?);
                                continue 'run;
                            }
                        } else if Some(h) != self.active.list_nil {
                            return None;
                        }
                        if n != 0 && self.s.lengths.len() < 131_072 {
                            self.s.lengths.insert(first, total);
                        }
                        value = self.num(total as u64)?;
                    }
                    Need::GetFin => {
                        let (h, span) = self.fields(value)?;
                        if Some(h) != self.active.fin_mk {
                            return None;
                        }
                        // `Fin.mk val isLt`: `val` is field 0 -> offset `2 - 1 - 0 = 1`.
                        self.need(Need::GetVal(IndexMode::Plain));
                        next = Atom(self.element(span, 1)?);
                        continue 'run;
                    }
                    Need::GetVal(mode) => {
                        let remaining = u32::try_from(self.small(value)?).ok()?;
                        let xs = self.s.args.pop()?;
                        self.need(Need::Index(remaining, mode));
                        next = Atom(xs);
                        continue 'run;
                    }
                    Need::Index(remaining, mode) => {
                        let (h, span) = self.fields(value)?;
                        if Some(h) == self.active.list_nil {
                            match mode {
                                IndexMode::Plain => return None,
                                IndexMode::Optional => {
                                    let none_n = self.active.option_none?;
                                    value = self.data(none_n, &[])?;
                                }
                                IndexMode::Inhabited(inst) => {
                                    self.need(Need::Project(0));
                                    next = Atom(inst);
                                    continue 'run;
                                }
                            }
                        } else if Some(h) != self.active.list_cons {
                            return None;
                        } else if remaining == 0 {
                            // Head is field 0 -> offset 1 in reversed order.
                            let item = self.element(span, 1)?;
                            match mode {
                                IndexMode::Optional => {
                                    let some_n = self.active.option_some?;
                                    value = self.data(some_n, &[item])?;
                                }
                                IndexMode::Plain | IndexMode::Inhabited(_) => {
                                    next = Atom(item);
                                    continue 'run;
                                }
                            }
                        } else {
                            self.need(Need::Index(remaining - 1, mode));
                            // Tail is field 1 -> offset 0 in reversed order.
                            next = Atom(self.element(span, 0)?);
                            continue 'run;
                        }
                    }
                }
            }
        }
    }
}

// ============================================================================
// Copying GC Helpers
// ============================================================================

#[inline]
fn gc_link(src: &mut [Cell], dest: &mut Vec<Cell>, t: &mut T) {
    while *t != 0 && (*t & KIND) == 0 {
        if let Cell::Alias(x) = src[*t as usize] {
            *t = x;
        } else {
            break;
        }
    }
    gc_forward(src, dest, t);
}

#[inline]
fn gc_forward(src: &mut [Cell], dest: &mut Vec<Cell>, t: &mut T) {
    if *t == 0 || (*t & KIND) != 0 {
        return;
    }
    let old = *t as usize;
    if let Cell::Moved(id) = src[old] {
        *t = id;
        return;
    }
    let new_id = dest.len() as T;
    *t = new_id;
    dest.push(std::mem::replace(&mut src[old], Cell::Moved(new_id)));
}

/// During tracing each visited source link points to its copy. The copy
/// keeps the original parent until all closures have contributed their masks.
/// This lets two closures demand disjoint variables from the same chain.
struct BindingGc<'a> {
    from: &'a mut [Binding],
    to: Vec<Binding>,
}

impl BindingGc<'_> {
    const FORWARDED: T = 1 << 30;
    const FOLLOW: T = 1 << 31;

    fn copy_env(
        &mut self,
        old: &mut [Cell],
        dest: &mut Vec<Cell>,
        mut env: T,
        mut mask: u32,
    ) -> Option<T> {
        let mut head = 0;
        while mask != 0 && env != 0 {
            let src = self.from.get_mut((env - 1) as usize)?;
            if src.parent & Self::FORWARDED == 0 {
                if self.to.len() >= ID as usize {
                    return None;
                }
                self.to.push(Binding {
                    value: 0,
                    parent: src.parent,
                });
                src.parent = Self::FORWARDED | self.to.len() as T;
            }
            let id = src.parent & ID;
            if head == 0 {
                head = id;
            }
            if src.parent & COPIED_ALL != 0 {
                break;
            }
            let dst = &mut self.to[(id - 1) as usize];
            if mask & 1 != 0 {
                dst.value = src.value;
                gc_link(old, dest, &mut dst.value);
            }
            if mask == u32::MAX {
                src.parent |= COPIED_ALL;
            } else {
                mask >>= 1;
            }
            env = dst.parent & ID;
            if mask != 0 {
                dst.parent |= Self::FOLLOW;
            }
        }
        Some(head)
    }

    fn finish(mut self) -> Option<Vec<Binding>> {
        for dst in &mut self.to {
            let parent = dst.parent & ID;
            dst.parent = if dst.parent & Self::FOLLOW != 0 && parent != 0 {
                let link = self.from.get((parent - 1) as usize)?.parent;
                if link & Self::FORWARDED == 0 {
                    return None;
                }
                link & ID
            } else {
                0
            };
        }
        Some(self.to)
    }
}

// ============================================================================
// Machine-Checked Prelude Shortcut Verifiers (100% Sound Against Forgery!)
// ============================================================================

fn check_single_ctor_decidable(
    env: &KernelEnv<'_>,
    cutoff: u32,
) -> Option<(NameId, u32)> {
    let dec_n = env.well_known.decidable?;
    let dec_did = env.get_registered(cutoff, dec_n)?;
    let Decl::Inductive(ind) = env.arena.get_decl(dec_did) else {
        return None;
    };
    if ind.is_unsafe || ind.num_params != 1 || ind.num_indices != 0 || ind.ctors.len() != 1 {
        return None;
    }
    let ctor_n = ind.ctors[0];
    let ctor_did = env.get_registered(cutoff, ctor_n)?;
    let ctor = env.get_ctor(cutoff, ctor_n)?;
    if ctor.is_unsafe || ctor.num_params != 1 || ctor.num_fields != 2 {
        return None;
    }
    Some((ctor_n, dec_did.0.max(ctor_did.0)))
}

#[cold]
fn ensure_verified_dite(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    prims: &mut ScalarPrimsCache,
    bool_true: Option<NameId>,
    bool_false: Option<NameId>,
) -> bool {
    let cutoff = tc.decl_cutoff;
    if let Some(v) = prims.dite {
        return v.ok && cutoff >= v.min_cutoff;
    }
    let Some(dite_n) = env.well_known.dite else {
        return false;
    };
    let Some(dite_did) = env.get_registered(cutoff, dite_n) else {
        return false;
    };
    if !matches!(
        env.arena.get_decl(dite_did),
        Decl::Definition {
            safety: DefinitionSafety::Safe,
            ..
        }
    ) {
        prims.dite = Some(VerifiedEntry {
            min_cutoff: dite_did.0 + 1,
            ok: false,
        });
        return false;
    }
    let (Some(bt), Some(bf)) = (bool_true, bool_false) else {
        return false;
    };
    let Some((dec_ctor, dec_max)) = check_single_ctor_decidable(env, cutoff) else {
        prims.dite = Some(VerifiedEntry {
            min_cutoff: dite_did.0 + 1,
            ok: false,
        });
        return false;
    };

    let (ok, max_d) = verify_branch_def(env, tc, dite_n, dec_ctor, bt, bf, true);
    let min_cutoff = max_d.max(dec_max).max(dite_did.0).saturating_add(1);
    prims.dite = Some(VerifiedEntry { min_cutoff, ok });
    ok && cutoff >= min_cutoff
}

#[cold]
fn ensure_verified_ite(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    prims: &mut ScalarPrimsCache,
    bool_true: Option<NameId>,
    bool_false: Option<NameId>,
) -> bool {
    let cutoff = tc.decl_cutoff;
    if let Some(v) = prims.ite {
        return v.ok && cutoff >= v.min_cutoff;
    }
    let Some(ite_n) = env.well_known.ite else {
        return false;
    };
    let Some(ite_did) = env.get_registered(cutoff, ite_n) else {
        return false;
    };
    if !matches!(
        env.arena.get_decl(ite_did),
        Decl::Definition {
            safety: DefinitionSafety::Safe,
            ..
        }
    ) {
        prims.ite = Some(VerifiedEntry {
            min_cutoff: ite_did.0 + 1,
            ok: false,
        });
        return false;
    }
    let (Some(bt), Some(bf)) = (bool_true, bool_false) else {
        return false;
    };
    let Some((dec_ctor, dec_max)) = check_single_ctor_decidable(env, cutoff) else {
        prims.ite = Some(VerifiedEntry {
            min_cutoff: ite_did.0 + 1,
            ok: false,
        });
        return false;
    };

    let (ok, max_d) = verify_branch_def(env, tc, ite_n, dec_ctor, bt, bf, false);
    let min_cutoff = max_d.max(dec_max).max(ite_did.0).saturating_add(1);
    prims.ite = Some(VerifiedEntry { min_cutoff, ok });
    ok && cutoff >= min_cutoff
}

/// Symbolically prove `dite`/`ite` on opaque cells `[e=2, t=1, Decidable.intro(b, proof=3), c=4, α=5]`.
fn verify_branch_def(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    fn_name: NameId,
    dec_ctor: NameId,
    bool_true: NameId,
    bool_false: NameId,
    dependent: bool,
) -> (bool, u32) {
    let Some(fn_sym) = sym_of_name(fn_name) else {
        return (false, 0);
    };
    let (Some(bt_sym), Some(bf_sym)) = (sym_of_name(bool_true), sym_of_name(bool_false)) else {
        return (false, 0);
    };
    let mut max_seen = 0u32;
    for (b_sym, expected_branch) in [(bt_sym, 1u32), (bf_sym, 2u32)] {
        let mut s = ScalarEvalScratch::default();
        let mut p = ScalarPrimsCache::default();
        let mut m = ScalarMachine::new_probe(env, tc, &mut s, &mut p, 128);
        // Reserve 5 opaque distinct cells: 1=t, 2=e, 3=proof, 4=c, 5=alpha.
        for _ in 0..5 {
            m.s.cells.push(Cell::Empty);
        }
        // `Decidable.intro` fields in reversed stack order: `[field1=proof(3), field0=b_sym]`.
        let Some(dec_val) = m.data(dec_ctor, &[3, b_sym]) else {
            return (false, 0);
        };
        // Args in stack order (last arg pushed first): `[e=2, t=1, h=dec_val, c=4, alpha=5]`.
        m.s.args.extend([2, 1, dec_val, 4, 5]);
        m.drive::<true>(Atom(fn_sym));
        max_seen = max_seen.max(m.max_decl_seen);
        // Check `dite` / `ite` proof argument (NOTE: `Decidable.reflects_decide` is a `Theorem`
        // whose body is `fun p h => Proj(Decidable, 1, h)`, so `suspend` erases it to `0`!).
        let matches_expected = if dependent {
            if matches!(m.last, Atom(x) if x == expected_branch)
                && m.s.frames.is_empty()
                && m.s.args.len() == 1
            {
                let proof_arg = m.deref(m.s.args[0]);
                if proof_arg == 3 {
                    true
                } else if proof_arg == 0 {
                    // Verify directly from `dite`'s AST that its 5-lambda body passes
                    // `App(App(Const(thm), #3), #2)` where `thm` is `fun _ h => Proj(dec_ind, 1, h)`!
                    verify_dite_proof_proj_ast(env, tc, fn_name, dec_ctor, &mut max_seen)
                } else {
                    m.s.args.clear();
                    m.base = 0;
                    m.update = 0;
                    m.drive::<true>(Atom(proof_arg));
                    max_seen = max_seen.max(m.max_decl_seen);
                    matches!(m.last, Atom(3)) && m.s.frames.is_empty() && m.s.args.is_empty()
                }
            } else {
                false
            }
        } else {
            matches!(m.last, Atom(x) if x == expected_branch)
                && m.s.frames.is_empty()
                && m.s.args.is_empty()
        };
        if !matches_expected {
            return (false, max_seen);
        }
    }
    (true, max_seen)
}

/// Verify that `dite`'s 5-lambda body passes a proof argument equal to `Proj(Decidable, 1, #2)`.
fn verify_dite_proof_proj_ast(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    dite_name: NameId,
    dec_ctor: NameId,
    max_seen: &mut u32,
) -> bool {
    let cutoff = tc.decl_cutoff;
    let Some(dec_ind) = env.get_ctor(cutoff, dec_ctor).map(|c| c.indep_ind) else {
        return false;
    };
    let Some(did) = env.get_registered(cutoff, dite_name) else {
        return false;
    };
    let Decl::Definition {
        val,
        safety: DefinitionSafety::Safe,
        ..
    } = env.arena.get_decl(did)
    else {
        return false;
    };
    let mut body = tc.pool.strip_mdata(*val);
    for _ in 0..5 {
        let Some(h) = tc.pool.get_expr(body) else {
            return false;
        };
        if h.tag != ExprTag::Lam {
            return false;
        }
        body = tc.pool.strip_mdata(ExprId(h.b));
    }
    // Outermost application's last argument is the proof passed to `Bool.casesOn` (`#2` is `h : Decidable c`).
    let Some(app_h) = tc.pool.get_expr(body) else {
        return false;
    };
    if app_h.tag != ExprTag::App {
        return false;
    }
    let proof_e = tc.pool.strip_mdata(ExprId(app_h.b));
    let Some(ph) = tc.pool.get_expr(proof_e) else {
        return false;
    };
    // Direct `Proj(Decidable, 1, #2)`.
    if ph.tag == ExprTag::Proj && NameId(ph.a) == dec_ind && ph.b == 1 {
        return tc
            .pool
            .get_expr(tc.pool.strip_mdata(ExprId(ph.c)))
            .is_some_and(|bh| bh.tag == ExprTag::BVar && bh.a == 2);
    }
    // Wrapper `App(App(Const(thm), #3), #2)` where `thm` is `fun _ h => Proj(Decidable, 1, h)`.
    if ph.tag != ExprTag::App {
        return false;
    }
    let last_arg = tc.pool.strip_mdata(ExprId(ph.b));
    if !tc
        .pool
        .get_expr(last_arg)
        .is_some_and(|bh| bh.tag == ExprTag::BVar && bh.a == 2)
    {
        return false;
    }
    let mut fn_e = tc.pool.strip_mdata(ExprId(ph.a));
    let mut n_args = 1usize;
    while let Some(fh) = tc.pool.get_expr(fn_e) {
        if fh.tag == ExprTag::App {
            fn_e = tc.pool.strip_mdata(ExprId(fh.a));
            n_args += 1;
        } else {
            break;
        }
    }
    let Some(ch) = tc.pool.get_expr(fn_e) else {
        return false;
    };
    if ch.tag != ExprTag::Const {
        return false;
    }
    let Some(thm_did) = env.get_registered(cutoff, NameId(ch.a)) else {
        return false;
    };
    *max_seen = (*max_seen).max(thm_did.0);
    let thm_val = match env.arena.get_decl(thm_did) {
        Decl::Theorem { val, .. }
        | Decl::Definition {
            val,
            safety: DefinitionSafety::Safe,
            ..
        } => *val,
        Decl::Axiom { .. }
        | Decl::Definition { .. }
        | Decl::Opaque { .. }
        | Decl::Quot { .. }
        | Decl::Inductive(_)
        | Decl::Constructor(_)
        | Decl::Recursor(_) => return false,
    };
    let mut tbody = tc.pool.strip_mdata(thm_val);
    for _ in 0..n_args {
        let Some(lh) = tc.pool.get_expr(tbody) else {
            return false;
        };
        if lh.tag != ExprTag::Lam {
            return false;
        }
        tbody = tc.pool.strip_mdata(ExprId(lh.b));
    }
    tc.pool.get_expr(tbody).is_some_and(|proj_h| {
        proj_h.tag == ExprTag::Proj
            && NameId(proj_h.a) == dec_ind
            && proj_h.b == 1
            && tc
                .pool
                .get_expr(tc.pool.strip_mdata(ExprId(proj_h.c)))
                .is_some_and(|bh| bh.tag == ExprTag::BVar && bh.a == 0)
    })
}

/// Structurally verify `List.brecOn` as the canonical course-of-values recursor built on `List.rec`.
#[cold]
fn ensure_verified_list_brec_on(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    prims: &mut ScalarPrimsCache,
    list_nil: Option<NameId>,
    list_cons: Option<NameId>,
) -> bool {
    let cutoff = tc.decl_cutoff;
    if let Some(v) = prims.list_brec_on {
        return v.ok && cutoff >= v.min_cutoff;
    }
    let (Some(brec_n), Some(rec_n), Some(nil_n), Some(cons_n), Some(pprod_mk_n), Some(punit_u_n)) = (
        env.well_known.list_brec_on,
        env.well_known.list_rec,
        list_nil,
        list_cons,
        env.well_known.pprod_mk,
        env.well_known.punit_unit,
    ) else {
        return false;
    };
    let (Some(brec_did), Some(rec_did), Some(pprod_did), Some(punit_did)) = (
        env.get_registered(cutoff, brec_n),
        env.get_registered(cutoff, rec_n),
        env.get_registered(cutoff, pprod_mk_n),
        env.get_registered(cutoff, punit_u_n),
    ) else {
        return false;
    };
    let mut max_d = brec_did.0.max(rec_did.0).max(pprod_did.0).max(punit_did.0);
    let ok = (|| -> Option<bool> {
        let Decl::Definition {
            val: brec_val,
            safety: DefinitionSafety::Safe,
            ..
        } = env.arena.get_decl(brec_did)
        else {
            return Some(false);
        };
        let Decl::Recursor(rec) = env.arena.get_decl(rec_did) else {
            return Some(false);
        };
        if rec.is_unsafe
            || rec.k
            || rec.num_params != 1
            || rec.num_motives != 1
            || rec.num_minors != 2
            || rec.num_indices != 0
            || rec.all.first().copied() != env.well_known.list
        {
            return Some(false);
        }
        let pprod_ctor = env.get_ctor(cutoff, pprod_mk_n)?;
        if pprod_ctor.is_unsafe || pprod_ctor.num_params != 2 || pprod_ctor.num_fields != 2 {
            return Some(false);
        }
        let punit_ctor = env.get_ctor(cutoff, punit_u_n)?;
        if punit_ctor.is_unsafe || punit_ctor.num_params != 0 || punit_ctor.num_fields != 0 {
            return Some(false);
        }

        // Peel 4 leading lambdas `(α=#3, motive=#2, t=#1, F=#0)` of `List.brecOn`.
        let mut body = tc.pool.strip_mdata(*brec_val);
        for _ in 0..4 {
            let h = tc.pool.get_expr(body)?;
            if h.tag != ExprTag::Lam {
                return Some(false);
            }
            body = tc.pool.strip_mdata(ExprId(h.b));
        }
        // Body must be `Proj(PProd, 0, inner)` where `inner` is either
        // `App^5(List.rec, #3, _motive, minor_nil, minor_cons, #1)` directly, OR
        // `App^4(List.brecOn.go, #3, #2, #1, #0)` whose body is that `List.rec` application.
        let ph = tc.pool.get_expr(body)?;
        if ph.tag != ExprTag::Proj || ph.b != 0 || NameId(ph.a) != pprod_ctor.indep_ind {
            return Some(false);
        }
        let is_bvar = |e: ExprId, idx: u32| {
            tc.pool
                .get_expr(e)
                .is_some_and(|h| h.tag == ExprTag::BVar && h.a == idx)
        };
        let unwrap_apps = |mut e: ExprId| -> (ExprId, Vec<ExprId>) {
            let mut sp = Vec::new();
            while let Some(h) = tc.pool.get_expr(e) {
                if h.tag == ExprTag::App {
                    sp.push(tc.pool.strip_mdata(ExprId(h.b)));
                    e = tc.pool.strip_mdata(ExprId(h.a));
                } else {
                    break;
                }
            }
            sp.reverse();
            (e, sp)
        };
        let (mut cur, mut spine) = unwrap_apps(tc.pool.strip_mdata(ExprId(ph.c)));
        let mut head = tc.pool.get_expr(cur)?;
        if head.tag == ExprTag::Const && NameId(head.a) != rec_n && spine.len() == 4 {
            if !is_bvar(spine[0], 3)
                || !is_bvar(spine[1], 2)
                || !is_bvar(spine[2], 1)
                || !is_bvar(spine[3], 0)
            {
                return Some(false);
            }
            let go_did = env.get_registered(cutoff, NameId(head.a))?;
            max_d = max_d.max(go_did.0);
            let Decl::Definition {
                val: go_val,
                safety: DefinitionSafety::Safe,
                ..
            } = env.arena.get_decl(go_did)
            else {
                return Some(false);
            };
            let mut go_body = tc.pool.strip_mdata(*go_val);
            for _ in 0..4 {
                let h = tc.pool.get_expr(go_body)?;
                if h.tag != ExprTag::Lam {
                    return Some(false);
                }
                go_body = tc.pool.strip_mdata(ExprId(h.b));
            }
            let (nc, ns) = unwrap_apps(go_body);
            cur = nc;
            spine = ns;
            head = tc.pool.get_expr(cur)?;
        }
        if head.tag != ExprTag::Const || NameId(head.a) != rec_n || spine.len() != 5 {
            return Some(false);
        }
        // Arg 0 = α (#3), Arg 4 = t (#1).
        if !is_bvar(spine[0], 3) || !is_bvar(spine[4], 1) {
            return Some(false);
        }

        // Check `List.brecOn α m (List.nil α) F` reduces symbolically to `F (List.nil α) PUnit.unit`.
        let brec_sym = sym_of_name(brec_n)?;
        {
            let mut s = ScalarEvalScratch::default();
            let mut p = ScalarPrimsCache::default();
            let mut m = ScalarMachine::new_probe(env, tc, &mut s, &mut p, 128);
            // 1=F, 2=m, 3=alpha
            for _ in 0..3 {
                m.s.cells.push(Cell::Empty);
            }
            let nil_val = m.data(nil_n, &[])?;
            m.s.args.extend([1, nil_val, 2, 3]);
            m.drive::<true>(Atom(brec_sym));
            max_d = max_d.max(m.max_decl_seen);
            if !matches!(m.last, Atom(1)) || !m.s.frames.is_empty() || m.s.args.len() != 2 {
                return Some(false);
            }
            let below_arg = m.deref(m.s.args[0]);
            let nil_arg = m.deref(m.s.args[1]);
            // Force `nil_arg` — must be `List.nil`.
            m.s.args.clear();
            m.base = 0;
            m.update = 0;
            m.drive::<true>(Atom(nil_arg));
            max_d = max_d.max(m.max_decl_seen);
            let nil_forced = match m.last {
                Atom(v) => v,
                Code(..) => return Some(false),
            };
            if m.fields(nil_forced).map(|(n, _)| n) != Some(nil_n) {
                return Some(false);
            }
            // Force `below_arg` — must be `PUnit.unit`.
            m.s.args.clear();
            m.base = 0;
            m.update = 0;
            m.drive::<true>(Atom(below_arg));
            max_d = max_d.max(m.max_decl_seen);
            if m.fields(match m.last {
                Atom(v) => v,
                Code(..) => return Some(false),
            })
            .map(|(n, _)| n)
                != Some(punit_u_n)
            {
                return Some(false);
            }
        }

        // Check `minor_cons` (spine[3]) in environment `[F=1, t=4, m=2, alpha=3]` applied to `(h=5, tl=6, ih=7)`:
        // Its `Proj(0)` must reduce to `F (List.cons h tl) (PProd.mk ih ...)`? Wait: `minor_cons` returns
        // `PProd.mk (F (cons h tl) (PProd.mk ih.1 ih.2)) (PProd.mk ih.1 ih.2)` == `PProd.mk (F (cons h tl) ih) ih`!
        {
            let mut s = ScalarEvalScratch::default();
            let mut p = ScalarPrimsCache::default();
            let mut m = ScalarMachine::new_probe(env, tc, &mut s, &mut p, 128);
            // 1=F, 2=m, 3=alpha, 4=t, 5=h, 6=tl, 7=ih
            for _ in 0..7 {
                m.s.cells.push(Cell::Empty);
            }
            // Build env `[F=1, t=4, m=2, alpha=3]` (BVar 0 = F, BVar 1 = t, BVar 2 = m, BVar 3 = alpha).
            let mut env_c = 0u32;
            for v in [3u32, 2, 4, 1] {
                env_c = m.bind(v, env_c)?;
            }
            m.need(Need::Project(0));
            m.s.args.extend([7, 6, 5]);
            m.drive::<true>(Code(spine[3], env_c));
            max_d = max_d.max(m.max_decl_seen);
            if !matches!(m.last, Atom(1)) || !m.s.frames.is_empty() || m.s.args.len() != 2 {
                return Some(false);
            }
            let below_arg = m.deref(m.s.args[0]);
            let cons_arg = m.deref(m.s.args[1]);
            // `cons_arg` must force to `Data(List.cons, [tl=6, h=5])`.
            m.s.args.clear();
            m.drive::<true>(Atom(cons_arg));
            let cons_val = match m.last {
                Atom(v) => v,
                Code(..) => return Some(false),
            };
            let (cn, cspan) = m.fields(cons_val)?;
            if cn != cons_n
                || m.element(cspan, 0).map(|v| m.deref(v)) != Some(6)
                || m.element(cspan, 1).map(|v| m.deref(v)) != Some(5)
            {
                return Some(false);
            }
            // `below_arg` is either `ih` directly (cell 7) or `PProd.mk (ih.0) (ih.1)`.
            if below_arg != 7 {
                m.s.args.clear();
                m.need(Need::Project(0));
                m.drive::<true>(Atom(below_arg));
                // Must demand `Proj(0)` on `ih` (cell 7)!
                if !matches!(m.last, Atom(7))
                    || m.s.frames.len() != 1
                    || !matches!(m.s.frames[0].need, Need::Project(0))
                {
                    return Some(false);
                }
            }
        }
        Some(true)
    })()
    .unwrap_or(false);

    let min_cutoff = max_d.saturating_add(1);
    prims.list_brec_on = Some(VerifiedEntry { min_cutoff, ok });
    ok && cutoff >= min_cutoff
}

/// Verify `List.length` by proving `List.length α xs = List.brecOn α _ xs step` with
/// `step α [] () = 0` and `step α (h :: tl) (ih, rest) = ih + 1` (or `1 + ih` / `Nat.succ ih`).
#[cold]
fn ensure_verified_list_length(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    prims: &mut ScalarPrimsCache,
    list_nil: Option<NameId>,
    list_cons: Option<NameId>,
) -> bool {
    let cutoff = tc.decl_cutoff;
    if let Some(v) = prims.list_length {
        return v.ok && cutoff >= v.min_cutoff;
    }
    let (Some(len_n), Some(brec_n), Some(nil_n), Some(cons_n), Some(pprod_mk_n), Some(punit_u_n)) = (
        env.well_known.list_length,
        env.well_known.list_brec_on,
        list_nil,
        list_cons,
        env.well_known.pprod_mk,
        env.well_known.punit_unit,
    ) else {
        return false;
    };
    let Some(len_did) = env.get_registered(cutoff, len_n) else {
        return false;
    };
    let mut max_d = len_did.0;
    let ok = (|| -> Option<bool> {
        let Decl::Definition {
            val,
            safety: DefinitionSafety::Safe,
            ..
        } = env.arena.get_decl(len_did)
        else {
            return Some(false);
        };
        let mut body = tc.pool.strip_mdata(*val);
        for _ in 0..2 {
            let h = tc.pool.get_expr(body)?;
            if h.tag != ExprTag::Lam {
                return Some(false);
            }
            body = tc.pool.strip_mdata(ExprId(h.b));
        }
        let mut spine = Vec::new();
        let mut cur = body;
        while let Some(h) = tc.pool.get_expr(cur) {
            if h.tag == ExprTag::App {
                spine.push(tc.pool.strip_mdata(ExprId(h.b)));
                cur = tc.pool.strip_mdata(ExprId(h.a));
            } else {
                break;
            }
        }
        spine.reverse();
        let head = tc.pool.get_expr(cur)?;
        if head.tag != ExprTag::Const || NameId(head.a) != brec_n || spine.len() != 4 {
            return Some(false);
        }
        // spine = [α=#1, motive, xs=#0, step]
        let is_bvar = |e: ExprId, idx: u32| {
            tc.pool
                .get_expr(e)
                .is_some_and(|h| h.tag == ExprTag::BVar && h.a == idx)
        };
        if !is_bvar(spine[0], 1) || !is_bvar(spine[2], 0) {
            return Some(false);
        }
        // `step` must not reference `#0` (`xs` directly) or any bvar `>= 2`; only `#1` (`α`).
        let step_uses = env.arena.get_expr_uses(spine[3]);
        if (step_uses & (1 | expr_uses::HIGH)) != 0
            || tc.pool.get_expr(spine[3])?.loose_bvar_range > 2
        {
            return Some(false);
        }

        // Probe 1: `step` on `(nil, PUnit.unit)` must evaluate to `0`.
        {
            let mut s = ScalarEvalScratch::default();
            let mut p = ScalarPrimsCache::default();
            let mut m = ScalarMachine::new_probe(env, tc, &mut s, &mut p, 128);
            m.s.cells.push(Cell::Empty); // 1=alpha
            m.s.cells.push(Cell::Empty); // 2=dummy_xs
            let mut env_c = 0u32;
            env_c = m.bind(1, env_c)?; // #1 = alpha
            env_c = m.bind(2, env_c)?; // #0 = dummy
            let nil_val = m.data(nil_n, &[])?;
            let unit_val = m.data(punit_u_n, &[])?;
            m.s.args.extend([unit_val, nil_val]);
            let res = m.drive::<true>(Code(spine[3], env_c));
            max_d = max_d.max(m.max_decl_seen);
            if res != Some(ScalarResult::NatSmall(0)) {
                return Some(false);
            }
        }

        // Probe 2: `step` on `(cons h tl, PProd.mk ih rest)` must reduce to `Nat.succ ih`,
        // `Nat.add ih 1`, or `Nat.add 1 ih`.
        {
            let mut s = ScalarEvalScratch::default();
            let mut p = ScalarPrimsCache::default();
            let mut m = ScalarMachine::new_probe(env, tc, &mut s, &mut p, 256);
            // 1=alpha, 2=dummy, 3=h, 4=tl, 5=ih, 6=rest
            for _ in 0..6 {
                m.s.cells.push(Cell::Empty);
            }
            let mut env_c = 0u32;
            env_c = m.bind(1, env_c)?;
            env_c = m.bind(2, env_c)?;
            let cons_val = m.data(cons_n, &[4, 3])?;
            let below_val = m.data(pprod_mk_n, &[6, 5])?;
            m.s.args.extend([below_val, cons_val]);
            m.drive::<true>(Code(spine[3], env_c));
            max_d = max_d.max(m.max_decl_seen);
            if !m.s.frames.is_empty() || m.base != 0 || m.update != 0 {
                return Some(false);
            }
            let head_name = match m.last {
                Atom(t) if (t & KIND) == SYM => NameId(t & ID),
                Atom(_) | Code(..) => return Some(false),
            };
            let is_ih_cell = |m: &mut ScalarMachine<'_, '_>, cell: T| -> bool {
                m.s.frames.clear();
                m.s.args.clear();
                m.base = 0;
                m.update = 0;
                m.drive::<true>(Atom(cell));
                matches!(m.last, Atom(5)) && m.s.frames.is_empty() && m.s.args.is_empty()
            };
            let is_one_cell = |m: &mut ScalarMachine<'_, '_>, cell: T| -> bool {
                m.s.frames.clear();
                m.s.args.clear();
                m.base = 0;
                m.update = 0;
                m.drive::<true>(Atom(cell)) == Some(ScalarResult::NatSmall(1))
            };
            let step_ok = if Some(head_name) == env.well_known.nat_succ && m.s.args.len() == 1 {
                let a0 = m.s.args[0];
                let ok_ih = is_ih_cell(&mut m, a0);
                max_d = max_d.max(m.max_decl_seen);
                ok_ih
            } else if env.well_known.nat_bin_op(head_name) == Some(NativeNatBinOp::Add)
                && m.s.args.len() == 2
            {
                let a0 = m.s.args[1]; // lhs
                let a1 = m.s.args[0]; // rhs
                let ok1 = is_ih_cell(&mut m, a0) && is_one_cell(&mut m, a1);
                let ok2 = !ok1 && is_one_cell(&mut m, a0) && is_ih_cell(&mut m, a1);
                max_d = max_d.max(m.max_decl_seen);
                ok1 || ok2
            } else {
                false
            };
            if !step_ok {
                return Some(false);
            }
        }
        Some(true)
    })()
    .unwrap_or(false);

    let brec_min = prims.list_brec_on.map_or(0, |v| v.min_cutoff);
    let min_cutoff = max_d.saturating_add(1).max(brec_min);
    prims.list_length = Some(VerifiedEntry { min_cutoff, ok });
    ok && cutoff >= min_cutoff
}

/// Verify `List.get` by proving `List.get α xs i = List.brecOn α _ xs step i` with
/// `step α (h :: tl) (ih, rest) (Fin.mk 0 p) = h` and
/// `step α (h :: tl) (ih, rest) (Fin.mk (succ k) p) = ih (Fin.mk k _)`.
#[cold]
fn ensure_verified_list_get(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    prims: &mut ScalarPrimsCache,
    list_nil: Option<NameId>,
    list_cons: Option<NameId>,
    fin_mk: Option<NameId>,
) -> bool {
    let cutoff = tc.decl_cutoff;
    if let Some(v) = prims.list_get {
        return v.ok && cutoff >= v.min_cutoff;
    }
    let (Some(get_n), Some(brec_n), Some(_nil_n), Some(cons_n), Some(fin_n), Some(pprod_mk_n), Some(succ_n)) = (
        env.well_known.list_get,
        env.well_known.list_brec_on,
        list_nil,
        list_cons,
        fin_mk,
        env.well_known.pprod_mk,
        env.well_known.nat_succ,
    ) else {
        return false;
    };
    let Some(get_did) = env.get_registered(cutoff, get_n) else {
        return false;
    };
    let mut max_d = get_did.0;
    let ok = (|| -> Option<bool> {
        let Decl::Definition {
            val,
            safety: DefinitionSafety::Safe,
            ..
        } = env.arena.get_decl(get_did)
        else {
            return Some(false);
        };
        let mut body = tc.pool.strip_mdata(*val);
        for _ in 0..3 {
            let h = tc.pool.get_expr(body)?;
            if h.tag != ExprTag::Lam {
                return Some(false);
            }
            body = tc.pool.strip_mdata(ExprId(h.b));
        }
        let mut spine = Vec::new();
        let mut cur = body;
        while let Some(h) = tc.pool.get_expr(cur) {
            if h.tag == ExprTag::App {
                spine.push(tc.pool.strip_mdata(ExprId(h.b)));
                cur = tc.pool.strip_mdata(ExprId(h.a));
            } else {
                break;
            }
        }
        spine.reverse();
        let head = tc.pool.get_expr(cur)?;
        // `List.brecOn α motive xs step i` -> 5 args: [α=#2, motive, xs=#1, step, i=#0]
        if head.tag != ExprTag::Const || NameId(head.a) != brec_n || spine.len() != 5 {
            return Some(false);
        }
        let is_bvar = |e: ExprId, idx: u32| {
            tc.pool
                .get_expr(e)
                .is_some_and(|h| h.tag == ExprTag::BVar && h.a == idx)
        };
        if !is_bvar(spine[0], 2) || !is_bvar(spine[2], 1) || !is_bvar(spine[4], 0) {
            return Some(false);
        }
        // `step` must only mention `#2` (`α`), not `#1` (`xs`), `#0` (`i`), or any higher bvar.
        let step_uses = env.arena.get_expr_uses(spine[3]);
        if (step_uses & (0b11 | expr_uses::HIGH)) != 0
            || tc.pool.get_expr(spine[3])?.loose_bvar_range > 3
        {
            return Some(false);
        }

        // Probe 1: `step` on `(cons h tl, PProd.mk ih rest, Fin.mk 0 p)` -> `h`.
        {
            let mut s = ScalarEvalScratch::default();
            let mut p = ScalarPrimsCache::default();
            let mut m = ScalarMachine::new_probe(env, tc, &mut s, &mut p, 256);
            // 1=alpha, 2=dummy1, 3=dummy0, 4=h, 5=tl, 6=ih, 7=rest, 8=p
            for _ in 0..8 {
                m.s.cells.push(Cell::Empty);
            }
            let mut env_c = 0u32;
            for v in [1u32, 2, 3] {
                env_c = m.bind(v, env_c)?;
            }
            let cons_val = m.data(cons_n, &[5, 4])?;
            let below_val = m.data(pprod_mk_n, &[7, 6])?;
            let fin0 = m.data(fin_n, &[8, NUM])?;
            m.s.args.extend([fin0, below_val, cons_val]);
            m.drive::<true>(Code(spine[3], env_c));
            max_d = max_d.max(m.max_decl_seen);
            if !matches!(m.last, Atom(4)) || !m.s.frames.is_empty() || !m.s.args.is_empty() {
                return Some(false);
            }
        }

        // Probe 2: `step` on `(cons h tl, PProd.mk ih rest, Fin.mk (Nat.succ k) p)` -> `ih (Fin.mk k _)`.
        {
            let mut s = ScalarEvalScratch::default();
            let mut p = ScalarPrimsCache::default();
            let mut m = ScalarMachine::new_probe(env, tc, &mut s, &mut p, 256);
            // 1=alpha, 2=dummy1, 3=dummy0, 4=h, 5=tl, 6=ih, 7=rest, 8=p, 9=k
            for _ in 0..9 {
                m.s.cells.push(Cell::Empty);
            }
            let mut env_c = 0u32;
            for v in [1u32, 2, 3] {
                env_c = m.bind(v, env_c)?;
            }
            let cons_val = m.data(cons_n, &[5, 4])?;
            let below_val = m.data(pprod_mk_n, &[7, 6])?;
            let succ_k = m.data(succ_n, &[9])?;
            let fin_sk = m.data(fin_n, &[8, succ_k])?;
            m.s.args.extend([fin_sk, below_val, cons_val]);
            m.drive::<true>(Code(spine[3], env_c));
            max_d = max_d.max(m.max_decl_seen);
            if !matches!(m.last, Atom(6)) || !m.s.frames.is_empty() || m.s.args.len() != 1 {
                return Some(false);
            }
            let next_fin = m.s.args[0];
            m.s.args.clear();
            m.base = 0;
            m.update = 0;
            m.need(Need::Project(0));
            m.drive::<true>(Atom(next_fin));
            max_d = max_d.max(m.max_decl_seen);
            if !matches!(m.last, Atom(9)) || !m.s.frames.is_empty() || !m.s.args.is_empty() {
                return Some(false);
            }
        }
        Some(true)
    })()
    .unwrap_or(false);

    let brec_min = prims.list_brec_on.map_or(0, |v| v.min_cutoff);
    let min_cutoff = max_d.saturating_add(1).max(brec_min);
    prims.list_get = Some(VerifiedEntry { min_cutoff, ok });
    ok && cutoff >= min_cutoff
}

/// Verify `List.get?Internal` (`fun α xs i => List.brecOn α _ xs step i`) via 3 symbolic probes:
/// `nil` -> `Option.none`, `(cons h tl, 0)` -> `Option.some h`, `(cons h tl, succ k)` -> `ih k`.
#[cold]
fn ensure_verified_list_get_opt(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    prims: &mut ScalarPrimsCache,
    list_nil: Option<NameId>,
    list_cons: Option<NameId>,
    option_none: Option<NameId>,
    option_some: Option<NameId>,
) -> bool {
    let cutoff = tc.decl_cutoff;
    if let Some(v) = prims.list_get_opt {
        return v.ok && cutoff >= v.min_cutoff;
    }
    let (
        Some(opt_n),
        Some(brec_n),
        Some(nil_n),
        Some(cons_n),
        Some(none_n),
        Some(some_n),
        Some(pprod_mk_n),
        Some(punit_u_n),
        Some(succ_n),
    ) = (
        env.well_known.list_get_opt_internal,
        env.well_known.list_brec_on,
        list_nil,
        list_cons,
        option_none,
        option_some,
        env.well_known.pprod_mk,
        env.well_known.punit_unit,
        env.well_known.nat_succ,
    )
    else {
        return false;
    };
    let Some(opt_did) = env.get_registered(cutoff, opt_n) else {
        return false;
    };
    let mut max_d = opt_did.0;
    let ok = (|| -> Option<bool> {
        let Decl::Definition {
            val,
            safety: DefinitionSafety::Safe,
            ..
        } = env.arena.get_decl(opt_did)
        else {
            return Some(false);
        };
        let mut body = tc.pool.strip_mdata(*val);
        for _ in 0..3 {
            let h = tc.pool.get_expr(body)?;
            if h.tag != ExprTag::Lam {
                return Some(false);
            }
            body = tc.pool.strip_mdata(ExprId(h.b));
        }
        let mut spine = Vec::new();
        let mut cur = body;
        while let Some(h) = tc.pool.get_expr(cur) {
            if h.tag == ExprTag::App {
                spine.push(tc.pool.strip_mdata(ExprId(h.b)));
                cur = tc.pool.strip_mdata(ExprId(h.a));
            } else {
                break;
            }
        }
        spine.reverse();
        let head = tc.pool.get_expr(cur)?;
        if head.tag != ExprTag::Const || NameId(head.a) != brec_n || spine.len() != 5 {
            return Some(false);
        }
        let is_bvar = |e: ExprId, idx: u32| {
            tc.pool
                .get_expr(e)
                .is_some_and(|h| h.tag == ExprTag::BVar && h.a == idx)
        };
        if !is_bvar(spine[0], 2) || !is_bvar(spine[2], 1) || !is_bvar(spine[4], 0) {
            return Some(false);
        }
        let step_uses = env.arena.get_expr_uses(spine[3]);
        if (step_uses & (0b11 | expr_uses::HIGH)) != 0
            || tc.pool.get_expr(spine[3])?.loose_bvar_range > 3
        {
            return Some(false);
        }

        // Probe 1: `(nil, PUnit.unit, k)` -> `Option.none` (checked on 0 and `Nat.succ k`).
        for idx_is_succ in [false, true] {
            let mut s = ScalarEvalScratch::default();
            let mut p = ScalarPrimsCache::default();
            let mut m = ScalarMachine::new_probe(env, tc, &mut s, &mut p, 256);
            for _ in 0..4 {
                m.s.cells.push(Cell::Empty); // 1=alpha, 2=d1, 3=d0, 4=k
            }
            let mut env_c = 0u32;
            for v in [1u32, 2, 3] {
                env_c = m.bind(v, env_c)?;
            }
            let nil_val = m.data(nil_n, &[])?;
            let unit_val = m.data(punit_u_n, &[])?;
            let idx_val = if idx_is_succ {
                m.data(succ_n, &[4])?
            } else {
                NUM
            };
            m.s.args.extend([idx_val, unit_val, nil_val]);
            m.drive::<true>(Code(spine[3], env_c));
            max_d = max_d.max(m.max_decl_seen);
            let res_v = match m.last {
                Atom(v) => v,
                Code(..) => return Some(false),
            };
            if m.fields(res_v).map(|(n, _)| n) != Some(none_n) || !m.s.frames.is_empty() {
                return Some(false);
            }
        }

        // Probe 2: `(cons h tl, PProd.mk ih rest, 0)` -> `Option.some h`.
        {
            let mut s = ScalarEvalScratch::default();
            let mut p = ScalarPrimsCache::default();
            let mut m = ScalarMachine::new_probe(env, tc, &mut s, &mut p, 256);
            for _ in 0..7 {
                m.s.cells.push(Cell::Empty); // 1=alpha,2=d1,3=d0,4=h,5=tl,6=ih,7=rest
            }
            let mut env_c = 0u32;
            for v in [1u32, 2, 3] {
                env_c = m.bind(v, env_c)?;
            }
            let cons_val = m.data(cons_n, &[5, 4])?;
            let below_val = m.data(pprod_mk_n, &[7, 6])?;
            m.s.args.extend([NUM, below_val, cons_val]);
            m.drive::<true>(Code(spine[3], env_c));
            max_d = max_d.max(m.max_decl_seen);
            let res_v = match m.last {
                Atom(v) => v,
                Code(..) => return Some(false),
            };
            let (sn, span) = m.fields(res_v)?;
            if sn != some_n || m.element(span, 0).map(|v| m.deref(v)) != Some(4) {
                return Some(false);
            }
        }

        // Probe 3: `(cons h tl, PProd.mk ih rest, Nat.succ k)` -> `ih k`.
        {
            let mut s = ScalarEvalScratch::default();
            let mut p = ScalarPrimsCache::default();
            let mut m = ScalarMachine::new_probe(env, tc, &mut s, &mut p, 256);
            for _ in 0..8 {
                m.s.cells.push(Cell::Empty); // 1..7 + 8=k
            }
            let mut env_c = 0u32;
            for v in [1u32, 2, 3] {
                env_c = m.bind(v, env_c)?;
            }
            let cons_val = m.data(cons_n, &[5, 4])?;
            let below_val = m.data(pprod_mk_n, &[7, 6])?;
            let succ_k = m.data(succ_n, &[8])?;
            m.s.args.extend([succ_k, below_val, cons_val]);
            m.drive::<true>(Code(spine[3], env_c));
            max_d = max_d.max(m.max_decl_seen);
            if !matches!(m.last, Atom(6))
                || !m.s.frames.is_empty()
                || m.s.args.len() != 1
                || m.deref(m.s.args[0]) != 8
            {
                return Some(false);
            }
        }
        Some(true)
    })()
    .unwrap_or(false);

    let brec_min = prims.list_brec_on.map_or(0, |v| v.min_cutoff);
    let min_cutoff = max_d.saturating_add(1).max(brec_min);
    prims.list_get_opt = Some(VerifiedEntry { min_cutoff, ok });
    ok && cutoff >= min_cutoff
}

/// Verify `List.get!Internal` (`fun α inst xs i => List.brecOn α _ xs step i`) via 3 symbolic probes:
/// `nil` -> `Proj(0, inst)`, `(cons h tl, 0)` -> `h`, `(cons h tl, succ k)` -> `ih k`.
#[cold]
fn ensure_verified_list_get_bang(
    env: &KernelEnv<'_>,
    tc: &TcState<'_>,
    prims: &mut ScalarPrimsCache,
    list_nil: Option<NameId>,
    list_cons: Option<NameId>,
) -> bool {
    let cutoff = tc.decl_cutoff;
    if let Some(v) = prims.list_get_bang {
        return v.ok && cutoff >= v.min_cutoff;
    }
    let (Some(bang_n), Some(brec_n), Some(nil_n), Some(cons_n), Some(pprod_mk_n), Some(punit_u_n), Some(succ_n)) = (
        env.well_known.list_get_bang_internal,
        env.well_known.list_brec_on,
        list_nil,
        list_cons,
        env.well_known.pprod_mk,
        env.well_known.punit_unit,
        env.well_known.nat_succ,
    ) else {
        return false;
    };
    let Some(bang_did) = env.get_registered(cutoff, bang_n) else {
        return false;
    };
    let mut max_d = bang_did.0;
    let ok = (|| -> Option<bool> {
        let Decl::Definition {
            val,
            safety: DefinitionSafety::Safe,
            ..
        } = env.arena.get_decl(bang_did)
        else {
            return Some(false);
        };
        let mut body = tc.pool.strip_mdata(*val);
        for _ in 0..4 {
            let h = tc.pool.get_expr(body)?;
            if h.tag != ExprTag::Lam {
                return Some(false);
            }
            body = tc.pool.strip_mdata(ExprId(h.b));
        }
        let mut spine = Vec::new();
        let mut cur = body;
        while let Some(h) = tc.pool.get_expr(cur) {
            if h.tag == ExprTag::App {
                spine.push(tc.pool.strip_mdata(ExprId(h.b)));
                cur = tc.pool.strip_mdata(ExprId(h.a));
            } else {
                break;
            }
        }
        spine.reverse();
        let head = tc.pool.get_expr(cur)?;
        // `List.brecOn α=#3 motive xs=#1 step i=#0`
        if head.tag != ExprTag::Const || NameId(head.a) != brec_n || spine.len() != 5 {
            return Some(false);
        }
        let is_bvar = |e: ExprId, idx: u32| {
            tc.pool
                .get_expr(e)
                .is_some_and(|h| h.tag == ExprTag::BVar && h.a == idx)
        };
        if !is_bvar(spine[0], 3) || !is_bvar(spine[2], 1) || !is_bvar(spine[4], 0) {
            return Some(false);
        }
        // `step` must not mention `#1` (`xs`), `#0` (`i`), or `>= 4`.
        let step_uses = env.arena.get_expr_uses(spine[3]);
        if (step_uses & (0b11 | expr_uses::HIGH)) != 0
            || tc.pool.get_expr(spine[3])?.loose_bvar_range > 4
        {
            return Some(false);
        }

        // Probe 1: `(nil, PUnit.unit, 0/succ k)` -> demands `Proj(0)` on `inst` (cell 2).
        for idx_is_succ in [false, true] {
            let mut s = ScalarEvalScratch::default();
            let mut p = ScalarPrimsCache::default();
            let mut m = ScalarMachine::new_probe(env, tc, &mut s, &mut p, 256);
            // 1=alpha, 2=inst, 3=d1, 4=d0, 5=k
            for _ in 0..5 {
                m.s.cells.push(Cell::Empty);
            }
            let mut env_c = 0u32;
            for v in [1u32, 2, 3, 4] {
                env_c = m.bind(v, env_c)?;
            }
            let nil_val = m.data(nil_n, &[])?;
            let unit_val = m.data(punit_u_n, &[])?;
            let idx_val = if idx_is_succ {
                m.data(succ_n, &[5])?
            } else {
                NUM
            };
            m.s.args.extend([idx_val, unit_val, nil_val]);
            m.drive::<true>(Code(spine[3], env_c));
            max_d = max_d.max(m.max_decl_seen);
            if !matches!(m.last, Atom(2))
                || m.s.frames.len() != 1
                || !matches!(m.s.frames[0].need, Need::Project(0))
                || !m.s.args.is_empty()
            {
                return Some(false);
            }
        }

        // Probe 2: `(cons h tl, PProd.mk ih rest, 0)` -> `h`.
        {
            let mut s = ScalarEvalScratch::default();
            let mut p = ScalarPrimsCache::default();
            let mut m = ScalarMachine::new_probe(env, tc, &mut s, &mut p, 256);
            // 1=alpha, 2=inst, 3=d1, 4=d0, 5=h, 6=tl, 7=ih, 8=rest
            for _ in 0..8 {
                m.s.cells.push(Cell::Empty);
            }
            let mut env_c = 0u32;
            for v in [1u32, 2, 3, 4] {
                env_c = m.bind(v, env_c)?;
            }
            let cons_val = m.data(cons_n, &[6, 5])?;
            let below_val = m.data(pprod_mk_n, &[8, 7])?;
            m.s.args.extend([NUM, below_val, cons_val]);
            m.drive::<true>(Code(spine[3], env_c));
            max_d = max_d.max(m.max_decl_seen);
            if !matches!(m.last, Atom(5)) || !m.s.frames.is_empty() || !m.s.args.is_empty() {
                return Some(false);
            }
        }

        // Probe 3: `(cons h tl, PProd.mk ih rest, Nat.succ k)` -> `ih k`.
        {
            let mut s = ScalarEvalScratch::default();
            let mut p = ScalarPrimsCache::default();
            let mut m = ScalarMachine::new_probe(env, tc, &mut s, &mut p, 256);
            // 1..8 + 9=k
            for _ in 0..9 {
                m.s.cells.push(Cell::Empty);
            }
            let mut env_c = 0u32;
            for v in [1u32, 2, 3, 4] {
                env_c = m.bind(v, env_c)?;
            }
            let cons_val = m.data(cons_n, &[6, 5])?;
            let below_val = m.data(pprod_mk_n, &[8, 7])?;
            let succ_k = m.data(succ_n, &[9])?;
            m.s.args.extend([succ_k, below_val, cons_val]);
            m.drive::<true>(Code(spine[3], env_c));
            max_d = max_d.max(m.max_decl_seen);
            if !matches!(m.last, Atom(7))
                || !m.s.frames.is_empty()
                || m.s.args.len() != 1
                || m.deref(m.s.args[0]) != 9
            {
                return Some(false);
            }
        }
        Some(true)
    })()
    .unwrap_or(false);

    let brec_min = prims.list_brec_on.map_or(0, |v| v.min_cutoff);
    let min_cutoff = max_d.saturating_add(1).max(brec_min);
    prims.list_get_bang = Some(VerifiedEntry { min_cutoff, ok });
    ok && cutoff >= min_cutoff
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::intern::{ExprInput, GlobalArena, InductiveBlockSpan};
    use crate::kernel::decl::check_arena;
    use crate::kernel::defeq::is_def_eq;
    use crate::kernel::ParallelEnv;
    use crate::types::{
        BinderInfo, ConstructorInfo, InductiveInfo, KernelOutcome, LevelId, LevelNode,
        RecursorInfo, RecursorRule, ReducibilityHints,
    };

    fn mk_name(a: &mut GlobalArena, path: &[&str]) -> NameId {
        let mut cur = NameId::ANONYMOUS;
        for &seg in path {
            cur = a.intern_name_str(cur, seg);
        }
        cur
    }

    fn build_nat_bool_arena() -> GlobalArena {
        let mut a = GlobalArena::new();
        let l1 = a.intern_level(LevelNode::Succ(LevelId::ZERO));
        let type0 = a.intern_expr(ExprInput::Sort(l1));

        // inductive Nat : Type 0 | zero : Nat | succ : Nat -> Nat
        let nat_n = mk_name(&mut a, &["Nat"]);
        let zero_n = mk_name(&mut a, &["Nat", "zero"]);
        let succ_n = mk_name(&mut a, &["Nat", "succ"]);
        let nat_rec_n = mk_name(&mut a, &["Nat", "rec"]);
        let nat_c = a.intern_expr(ExprInput::Const {
            name: nat_n,
            levels: &[],
        });
        let nat_to_nat = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: nat_c,
            body: nat_c,
            binder_info: BinderInfo::Default,
        });
        let u_name = mk_name(&mut a, &["u"]);
        let u_lvl = a.intern_level(LevelNode::Param(u_name));
        let sort_u = a.intern_expr(ExprInput::Sort(u_lvl));
        let bvar0 = a.intern_expr(ExprInput::BVar(0));
        let bvar1 = a.intern_expr(ExprInput::BVar(1));
        let bvar2 = a.intern_expr(ExprInput::BVar(2));
        let bvar3 = a.intern_expr(ExprInput::BVar(3));
        let zero_c = a.intern_expr(ExprInput::Const {
            name: zero_n,
            levels: &[],
        });
        let succ_c = a.intern_expr(ExprInput::Const {
            name: succ_n,
            levels: &[],
        });

        let motive_ty = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: nat_c,
            body: sort_u,
            binder_info: BinderInfo::Default,
        });
        let m_zero = a.intern_expr(ExprInput::App {
            fn_id: bvar0,
            arg_id: zero_c,
        });
        let m_succ_bvar1 = {
            let s1 = a.intern_expr(ExprInput::App {
                fn_id: succ_c,
                arg_id: bvar1,
            });
            a.intern_expr(ExprInput::App {
                fn_id: bvar3,
                arg_id: s1,
            })
        };
        let m_n = a.intern_expr(ExprInput::App {
            fn_id: bvar2,
            arg_id: bvar0,
        });
        let minor_succ_inner = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: m_n,
            body: m_succ_bvar1,
            binder_info: BinderInfo::Default,
        });
        let minor_succ_ty = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: nat_c,
            body: minor_succ_inner,
            binder_info: BinderInfo::Default,
        });
        let m_major = a.intern_expr(ExprInput::App {
            fn_id: bvar3,
            arg_id: bvar0,
        });
        let pi_major = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: nat_c,
            body: m_major,
            binder_info: BinderInfo::Default,
        });
        let pi_ms = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: minor_succ_ty,
            body: pi_major,
            binder_info: BinderInfo::Default,
        });
        let pi_mz = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: m_zero,
            body: pi_ms,
            binder_info: BinderInfo::Default,
        });
        let nat_rec_ty = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: motive_ty,
            body: pi_mz,
            binder_info: BinderInfo::Implicit,
        });

        let rule_zero_rhs = {
            let l2 = a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: minor_succ_ty,
                body: bvar1,
                binder_info: BinderInfo::Default,
            });
            let l1 = a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: m_zero,
                body: l2,
                binder_info: BinderInfo::Default,
            });
            a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: motive_ty,
                body: l1,
                binder_info: BinderInfo::Implicit,
            })
        };
        let rule_succ_rhs = {
            let rec_c = a.intern_expr(ExprInput::Const {
                name: nat_rec_n,
                levels: &[u_lvl],
            });
            let r1 = a.intern_expr(ExprInput::App {
                fn_id: rec_c,
                arg_id: bvar3,
            });
            let r2 = a.intern_expr(ExprInput::App {
                fn_id: r1,
                arg_id: bvar2,
            });
            let r3 = a.intern_expr(ExprInput::App {
                fn_id: r2,
                arg_id: bvar1,
            });
            let ih = a.intern_expr(ExprInput::App {
                fn_id: r3,
                arg_id: bvar0,
            });
            let ms_n = a.intern_expr(ExprInput::App {
                fn_id: bvar1,
                arg_id: bvar0,
            });
            let body = a.intern_expr(ExprInput::App {
                fn_id: ms_n,
                arg_id: ih,
            });
            let l3 = a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: nat_c,
                body,
                binder_info: BinderInfo::Default,
            });
            let l2 = a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: minor_succ_ty,
                body: l3,
                binder_info: BinderInfo::Default,
            });
            let l1 = a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: m_zero,
                body: l2,
                binder_info: BinderInfo::Default,
            });
            a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: motive_ty,
                body: l1,
                binder_info: BinderInfo::Implicit,
            })
        };

        let ts = a.decls.len() as u32;
        a.push_decl(Decl::Inductive(InductiveInfo {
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
        }));
        let cs = a.decls.len() as u32;
        a.push_decl(Decl::Constructor(ConstructorInfo {
            name: zero_n,
            level_params: Box::new([]),
            ty: nat_c,
            indep_ind: nat_n,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }));
        a.push_decl(Decl::Constructor(ConstructorInfo {
            name: succ_n,
            level_params: Box::new([]),
            ty: nat_to_nat,
            indep_ind: nat_n,
            cidx: 1,
            num_params: 0,
            num_fields: 1,
            is_unsafe: false,
        }));
        let rs = a.decls.len() as u32;
        a.push_decl(Decl::Recursor(RecursorInfo {
            name: nat_rec_n,
            level_params: Box::new([u_name]),
            ty: nat_rec_ty,
            all: Box::new([nat_n]),
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 2,
            rules: Box::new([
                RecursorRule {
                    ctor: zero_n,
                    nfields: 0,
                    rhs: rule_zero_rhs,
                },
                RecursorRule {
                    ctor: succ_n,
                    nfields: 1,
                    rhs: rule_succ_rhs,
                },
            ]),
            k: false,
            is_unsafe: false,
        }));
        let re = a.decls.len() as u32;
        a.inductive_blocks.push(InductiveBlockSpan {
            types_start: ts,
            types_end: cs,
            ctors_start: cs,
            ctors_end: rs,
            recs_start: rs,
            recs_end: re,
        });

        // inductive Bool : Type 0 | false : Bool | true : Bool
        let bool_n = mk_name(&mut a, &["Bool"]);
        let bfalse_n = mk_name(&mut a, &["Bool", "false"]);
        let btrue_n = mk_name(&mut a, &["Bool", "true"]);
        let bool_rec_n = mk_name(&mut a, &["Bool", "rec"]);
        let bool_c = a.intern_expr(ExprInput::Const {
            name: bool_n,
            levels: &[],
        });
        let bfalse_c = a.intern_expr(ExprInput::Const {
            name: bfalse_n,
            levels: &[],
        });
        let btrue_c = a.intern_expr(ExprInput::Const {
            name: btrue_n,
            levels: &[],
        });
        let bm_ty = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: bool_c,
            body: sort_u,
            binder_info: BinderInfo::Default,
        });
        let bm_f = a.intern_expr(ExprInput::App {
            fn_id: bvar0,
            arg_id: bfalse_c,
        });
        let bm_t = a.intern_expr(ExprInput::App {
            fn_id: bvar1,
            arg_id: btrue_c,
        });
        let bm_maj = a.intern_expr(ExprInput::App {
            fn_id: bvar3,
            arg_id: bvar0,
        });
        let bpi_maj = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: bool_c,
            body: bm_maj,
            binder_info: BinderInfo::Default,
        });
        let bpi_t = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: bm_t,
            body: bpi_maj,
            binder_info: BinderInfo::Default,
        });
        let bpi_f = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: bm_f,
            body: bpi_t,
            binder_info: BinderInfo::Default,
        });
        let bool_rec_ty = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: bm_ty,
            body: bpi_f,
            binder_info: BinderInfo::Implicit,
        });
        let b_rhs = |a: &mut GlobalArena, body: ExprId| {
            let l2 = a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: bm_t,
                body,
                binder_info: BinderInfo::Default,
            });
            let l1 = a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: bm_f,
                body: l2,
                binder_info: BinderInfo::Default,
            });
            a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: bm_ty,
                body: l1,
                binder_info: BinderInfo::Implicit,
            })
        };
        let bf_rhs = b_rhs(&mut a, bvar1);
        let bt_rhs = b_rhs(&mut a, bvar0);

        let bts = a.decls.len() as u32;
        a.push_decl(Decl::Inductive(InductiveInfo {
            name: bool_n,
            level_params: Box::new([]),
            ty: type0,
            num_params: 0,
            num_indices: 0,
            all: Box::new([bool_n]),
            ctors: Box::new([bfalse_n, btrue_n]),
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }));
        let bcs = a.decls.len() as u32;
        a.push_decl(Decl::Constructor(ConstructorInfo {
            name: bfalse_n,
            level_params: Box::new([]),
            ty: bool_c,
            indep_ind: bool_n,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }));
        a.push_decl(Decl::Constructor(ConstructorInfo {
            name: btrue_n,
            level_params: Box::new([]),
            ty: bool_c,
            indep_ind: bool_n,
            cidx: 1,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }));
        let brs = a.decls.len() as u32;
        a.push_decl(Decl::Recursor(RecursorInfo {
            name: bool_rec_n,
            level_params: Box::new([u_name]),
            ty: bool_rec_ty,
            all: Box::new([bool_n]),
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 2,
            rules: Box::new([
                RecursorRule {
                    ctor: bfalse_n,
                    nfields: 0,
                    rhs: bf_rhs,
                },
                RecursorRule {
                    ctor: btrue_n,
                    nfields: 0,
                    rhs: bt_rhs,
                },
            ]),
            k: false,
            is_unsafe: false,
        }));
        let bre = a.decls.len() as u32;
        a.inductive_blocks.push(InductiveBlockSpan {
            types_start: bts,
            types_end: bcs,
            ctors_start: bcs,
            ctors_end: brs,
            recs_start: brs,
            recs_end: bre,
        });

        // Register canonical Nat.add / Nat.sub / Nat.shiftLeft / Nat.shiftRight / Nat.land / Nat.beq
        let nat_bin_ty = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: nat_c,
            body: nat_to_nat,
            binder_info: BinderInfo::Default,
        });
        let nat_to_bool = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: nat_c,
            body: bool_c,
            binder_info: BinderInfo::Default,
        });
        let nat_cmp_ty = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: nat_c,
            body: nat_to_bool,
            binder_info: BinderInfo::Default,
        });
        let zero_lit = a.intern_expr(ExprInput::LitNatU64(0));
        let dummy_bin = {
            let l1 = a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: nat_c,
                body: zero_lit,
                binder_info: BinderInfo::Default,
            });
            a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: nat_c,
                body: l1,
                binder_info: BinderInfo::Default,
            })
        };
        let dummy_cmp = {
            let l1 = a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: nat_c,
                body: bfalse_c,
                binder_info: BinderInfo::Default,
            });
            a.intern_expr(ExprInput::Lam {
                binder_name: NameId::ANONYMOUS,
                domain_ty: nat_c,
                body: l1,
                binder_info: BinderInfo::Default,
            })
        };
        for op_name in ["add", "sub", "mul", "shiftLeft", "shiftRight", "land", "xor"] {
            let n = mk_name(&mut a, &["Nat", op_name]);
            a.push_decl(Decl::Definition {
                name: n,
                level_params: Box::new([]),
                ty: nat_bin_ty,
                val: dummy_bin,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: Box::new([n]),
            });
        }
        for cmp_name in ["beq", "ble"] {
            let n = mk_name(&mut a, &["Nat", cmp_name]);
            a.push_decl(Decl::Definition {
                name: n,
                level_params: Box::new([]),
                ty: nat_cmp_ty,
                val: dummy_cmp,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: Box::new([n]),
            });
        }

        // Wrapper `myAdd (x y : Nat) : Nat := Nat.add x y` to test `resolve_binary`!
        let my_add_n = mk_name(&mut a, &["myAdd"]);
        let nat_add_n = mk_name(&mut a, &["Nat", "add"]);
        let add_c = a.intern_expr(ExprInput::Const {
            name: nat_add_n,
            levels: &[],
        });
        let add_1 = a.intern_expr(ExprInput::App {
            fn_id: add_c,
            arg_id: bvar1,
        });
        let add_1_0 = a.intern_expr(ExprInput::App {
            fn_id: add_1,
            arg_id: bvar0,
        });
        let my_add_l1 = a.intern_expr(ExprInput::Lam {
            binder_name: NameId::ANONYMOUS,
            domain_ty: nat_c,
            body: add_1_0,
            binder_info: BinderInfo::Default,
        });
        let my_add_val = a.intern_expr(ExprInput::Lam {
            binder_name: NameId::ANONYMOUS,
            domain_ty: nat_c,
            body: my_add_l1,
            binder_info: BinderInfo::Default,
        });
        a.push_decl(Decl::Definition {
            name: my_add_n,
            level_params: Box::new([]),
            ty: nat_bin_ty,
            val: my_add_val,
            hints: ReducibilityHints::Regular(2),
            safety: DefinitionSafety::Safe,
            all: Box::new([my_add_n]),
        });

        a
    }

    #[test]
    fn private_bigint_survives_collection_before_rhs_and_is_consumed_once() {
        use NativeNatBinOp::{Add, Mul, Xor};
        let a = &mut GlobalArena::new();
        let key = a.intern_bvar(0);
        let env = KernelEnv::new(a);
        let tc = TcState::new(a);
        let mut s = ScalarEvalScratch::default();
        let mut prims = ScalarPrimsCache::default();
        for op in [Add, Xor] {
            let mut m = ScalarMachine::new_probe(&env, &tc, &mut s, &mut prims, 1000);
            let x = (BigUint::one() << 192usize) - 1u32;
            let y = &x * 3u32;
            let left = m.bigint(x).unwrap();
            let right = m.bigint(y.clone()).unwrap();
            m.s.captured.insert((key, NUM), left);
            m.s.closed.insert(key, right);
            m.s.args.push(right);
            m.need(Need::Left(op));
            m.s.args.push(NUM | 3);
            m.need(Need::Left(Mul));
            m.byte_target = m.big_bytes;
            let expected = if op == Add {
                ScalarResult::NatBig(&y + &y)
            } else {
                ScalarResult::NatSmall(0)
            };
            assert_eq!(m.run(left), Some(expected));
            assert_eq!(m.gc_count, 1);
            assert!(m.s.captured.is_empty());
            assert_eq!(m.big_ref(m.s.closed[&key]).unwrap().0, &y);
            assert_eq!(m.s.bigs.iter().filter(|v| v.is_none()).count(), 1);
            assert_eq!(m.big_bytes, if op == Add { 50 } else { 25 });
        }
    }

    #[test]
    fn shared_and_returned_left_operands_are_never_consumed() {
        use NativeNatBinOp::{Mul, Xor};
        let a = &GlobalArena::new();
        let env = KernelEnv::new(a);
        let tc = TcState::new(a);
        let mut s = ScalarEvalScratch::default();
        let mut prims = ScalarPrimsCache::default();
        for factor in [1u32, 3] {
            let mut m = ScalarMachine::new_probe(&env, &tc, &mut s, &mut prims, 1000);
            let x = BigUint::one() << 128usize;
            let y = &x * factor;
            let left = m.bigint(x.clone()).unwrap();
            let right = m.bigint(y.clone()).unwrap();
            m.s.args.push(right);
            m.need(Need::Left(Xor));
            let shared = if factor == 1 {
                left
            } else {
                m.update = m.alloc(Cell::Busy).unwrap();
                m.update
            };
            m.s.args.push(NUM | factor);
            m.need(Need::Left(Mul));
            assert_eq!(m.run(left), Some(ScalarResult::NatSmall(0)));
            assert_eq!(m.big_ref(m.deref(shared)).unwrap().0, &y);
            assert_eq!(m.big_ref(left).unwrap().0, &x);
            assert!(m.s.bigs.iter().all(Option::is_some));
        }
    }

    #[test]
    fn owned_add_preserves_shift_views_and_result_bit_limit() {
        use NativeNatBinOp::{Add, ShiftRight};
        let a = &GlobalArena::new();
        let env = KernelEnv::new(a);
        let tc = TcState::new(a);
        let mut s = ScalarEvalScratch::default();
        let mut prims = ScalarPrimsCache::default();
        let mut m = ScalarMachine::new_probe(&env, &tc, &mut s, &mut prims, 1000);
        let n = BigUint::one() << (MAX_NAT_RESULT_BITS - 1);
        let x = m.bigint(n.clone()).unwrap();
        let y = m.bigint(n.clone()).unwrap();
        let view = m.op(ShiftRight, y, NUM | 8).unwrap();
        let sum = m.consume_temporary(Add, x, view).unwrap();
        assert_eq!(m.big_ref(sum).unwrap().0, &(&n + (&n >> 8usize)));
        assert_eq!(m.consume_temporary(Add, x, y), None);
        assert_eq!(m.big_ref(view).unwrap(), (&n, 8));
    }

    #[test]
    fn binding_gc_merges_masks_and_trims_unrequested_tails() {
        assert_eq!(std::mem::size_of::<Binding>(), 8);
        let a = &mut GlobalArena::new();
        let b0 = a.intern_bvar(0);
        let b2 = a.intern_bvar(2);
        let env = KernelEnv::new(a);
        let tc = TcState::new(a);
        let mut s = ScalarEvalScratch::default();
        let mut prims = ScalarPrimsCache::default();
        let mut m = ScalarMachine::new_probe(&env, &tc, &mut s, &mut prims, 1000);
        for (first, second) in [(b0, b2), (b2, b0)] {
            // The first collection can recycle both allocations. The
            // second follows the compact-buffer path.
            for _ in 0..64 {
                m.alloc(Cell::Wide(1 << 36)).unwrap();
                m.bind(NUM, 0).unwrap();
            }
            let dead = m.alloc(Cell::Wide(u64::MAX)).unwrap();
            let value = m.alloc(Cell::Wide(1 << 40)).unwrap();
            let alias = m.alloc(Cell::Alias(value)).unwrap();
            let mut root = 0;
            for v in [dead, alias, dead, NUM | 7] {
                root = m.bind(v, root).unwrap();
            }
            let t = m.alloc(Cell::Thunk(second, root)).unwrap();
            m.s.args.push(t);
            let mut control = Code(first, root);
            for _ in 0..2 {
                m.collect(&mut control).unwrap();
                let Code(_, head) = control else { panic!() };
                assert_eq!(m.s.bindings.len(), 3);
                assert_eq!(m.s.cells.len(), 3);
                assert_eq!(m.slot(head, 0), Some(NUM | 7));
                assert_eq!(m.slot(head, 1), Some(0));
                assert_eq!(m.small(m.slot(head, 2).unwrap()), Some(1 << 40));
                assert_eq!(m.slot(head, 3), None);
                let t = m.s.args[0];
                assert!(matches!(m.s.cells[t as usize], Cell::Thunk(_, h) if h == head));
            }
            m.s.args.clear();
        }
    }

    #[test]
    fn binding_gc_can_extend_a_partial_copy_to_the_entire_chain() {
        let mut from = (0..64)
            .map(|parent| Binding { value: NUM | parent, parent })
            .collect::<Vec<_>>();
        let mut gc = BindingGc { from: &mut from, to: Vec::new() };
        let mut live = vec![Cell::Empty];
        assert_eq!(gc.copy_env(&mut [], &mut live, 64, 0), Some(0));
        for mask in [1, 4, u32::MAX, 8, u32::MAX] {
            assert_eq!(gc.copy_env(&mut [], &mut live, 64, mask), Some(1));
        }
        let copied = gc.finish().unwrap();
        assert_eq!(copied.len(), 64);
        for (i, b) in copied.iter().enumerate() {
            assert_eq!(b.value, NUM | (63 - i as T));
            assert_eq!(b.parent, if i == 63 { 0 } else { i as T + 2 });
        }
    }

    #[test]
    fn weak_thunks_keep_full_keys_across_collisions_growth_and_saturation() {
        let mut table = WeakThunks::default();
        let key = |i: u32| [i.rotate_left(16), NUM | i, SYM | (i ^ 127), i + 1];
        assert_eq!(table.get_or_insert(key(0), || None), None);
        // Generate two distinct keys with an identical full hash.
        let a = [7, NUM | 3, 0, 0];
        let mix = 0x9e37_79b9_7f4a_7c15u64;
        let b = [a[0] ^ (mix >> 32) as u32, a[1] ^ mix as u32, 0, 1];
        assert_eq!(WeakThunks::hash(a), WeakThunks::hash(b));
        assert_eq!(table.get_or_insert(a, || Some(5)), Some(5));
        assert_eq!(table.get_or_insert(b, || Some(6)), Some(6));
        assert_eq!(table.get_or_insert(a, || None), Some(5));
        assert_eq!(table.get_or_insert(b, || None), Some(6));
        table.clear();
        for i in 0..WeakThunks::LIMIT as u32 {
            let k = key(i);
            assert_eq!(table.get_or_insert(k, || Some(i + 1)), Some(i + 1));
        }
        assert_eq!(table.entries.len(), WeakThunks::LIMIT);
        let extra = key(WeakThunks::LIMIT as u32);
        assert_eq!(table.get_or_insert(extra, || Some(19)), Some(19));
        assert_eq!(table.get_or_insert(extra, || Some(37)), Some(37));
        for i in (0..WeakThunks::LIMIT as u32).rev() {
            assert_eq!(table.get_or_insert(key(i), || None), Some(i + 1));
        }
        table.clear();
        assert!(table.entries.is_empty());
        for i in 0..128 {
            assert_eq!(table.get_or_insert(key(i), || Some(i + 99)), Some(i + 99));
        }
    }

    #[test]
    fn application_set_rejects_aliases_and_evicts_only_the_oldest_plan() {
        let mut set = PlanSet::default();
        let step = APP_SETS as u32;
        let make = |i| Some(AppPlan {
            head: AppHead::Slot(i),
            args: [ArgPlan::Immediate(0); RUN],
            len: 1,
        });
        // The first two keys differ only by the pending argument state.
        let keys = [(0, false), (0, true), (step, true), (!(step - 1), true)];
        for (i, &(raw, state)) in keys.iter().enumerate() {
            assert!(set.lookup(ExprId(raw), state, || make(i as u32)).is_some());
        }
        for i in [2, 0, 3, 2, 0] {
            let (raw, state) = keys[i];
            let plan = set.lookup(ExprId(raw), state, || panic!("unexpected miss")).unwrap();
            assert!(matches!(plan.head, AppHead::Slot(j) if j == i as u32));
        }
        // Failed decoding must leave even the least recent entry intact.
        assert!(set.lookup(ExprId(2 * step), false, || None).is_none());
        assert!(set.lookup(ExprId(0), true, || None).is_some());
        assert!(set.lookup(ExprId(2 * step), false, || make(4)).is_some());
        assert!(set.lookup(ExprId(keys[3].0), true, || None).is_none());
        assert!(set.lookup(ExprId(0), false, || None).is_some());
        assert!(set.lookup(ExprId(0), true, || None).is_some());
        assert!(set.lookup(ExprId(step), true, || None).is_some());
    }

    #[test]
    fn decoded_application_preserves_order_batch_boundary_and_current_slots() {
        let mut a = GlobalArena::new();
        let slot = a.intern_bvar(0);
        let wide = a.intern_nat_u64(u64::MAX);
        let inner = a.intern_app(slot, wide);
        let marked = a.intern_mdata(slot);
        let mut chain = slot;
        let mut left = slot;
        for _ in 0..RUN {
            left = chain;
            chain = a.intern_app(left, slot);
        }
        let env = KernelEnv::new(&a);
        let tc = TcState::new(&a);
        let mut s = ScalarEvalScratch::default();
        let mut prims = ScalarPrimsCache::default();
        let mut m = ScalarMachine::new_probe(&env, &tc, &mut s, &mut prims, 4096);
        let p = m.decode_app(true, inner, marked).unwrap();
        assert_eq!(p.len, 2);
        assert!(matches!(p.head, AppHead::Slot(0)));
        for n in [3, 17] {
            let scope = m.bind(NUM | n, 0).unwrap();
            assert_eq!(m.execute_arg(p.args[0], scope), Some(NUM | n));
            let cell = m.execute_arg(p.args[1], scope).unwrap();
            assert_eq!(m.small(cell), Some(u64::MAX));
            m.collect(&mut Atom(NUM)).unwrap();
        }
        assert_eq!(m.execute_arg(p.args[0], 0), None);
        let p = m.decode_app(false, left, slot).unwrap();
        assert_eq!(p.len as usize, RUN);
        assert!(matches!(p.head, AppHead::Code(e) if e == slot));
    }

    #[test]
    fn decoded_application_respects_registration_and_universe_arity() {
        let mut a = build_nat_bool_arena();
        let name = mk_name(&mut a, &["Nat", "succ"]);
        let good = a.intern_expr(ExprInput::Const { name, levels: &[] });
        let bad = a.intern_expr(ExprInput::Const { name, levels: &[LevelId::ZERO] });
        let arg = a.intern_nat_u64(7);
        let root = a.intern_app(good, arg);
        // Force the outer and inner applications into the same plan slot.
        for n in 1..APP_SLOTS {
            a.intern_nat_u64(100_000 + n as u64);
        }
        let collision = a.intern_app(good, root);
        assert_eq!(collision.0 - root.0, APP_SLOTS as u32);
        let penv = ParallelEnv::new(&a);
        let env = KernelEnv::new_parallel(&a, &penv, None, crate::kernel::CheckPolicy::StrictArena);
        let mut tc = TcState::new(&a);
        let mut s = ScalarEvalScratch::default();
        let mut prims = ScalarPrimsCache::default();
        for cutoff in [a.decls.len() as u32, 0] {
            tc.set_decl_context(cutoff, DeclId(cutoff));
            let mut m = ScalarMachine::new_probe(&env, &tc, &mut s, &mut prims, 4096);
            assert!(m.decode_app(true, bad, arg).is_none());
            assert_eq!(m.decode_app(true, good, arg).is_some(), cutoff != 0);
            m.fuel = 1024;
            assert_eq!(
                m.drive::<false>(Code(collision, 0)),
                (cutoff != 0).then_some(ScalarResult::NatSmall(9))
            );
        }
    }

    #[test]
    fn sparse_capture_walk_uses_gaps_and_keeps_original_environment() {
        let mut a = GlobalArena::new();
        let b0 = a.intern_bvar(0);
        let b3 = a.intern_bvar(3);
        let b13 = a.intern_bvar(13);
        let pair = a.intern_app(b3, b0);
        let expr = a.intern_app(pair, b13);
        let env = KernelEnv::new(&a);
        let tc = TcState::new(&a);
        let mut s = ScalarEvalScratch::default();
        s.reset_for_run();
        let mut prims = ScalarPrimsCache::default();
        let mut m = ScalarMachine::new_probe(&env, &tc, &mut s, &mut prims, 1000);
        let mut tail = 0;
        for i in (0..14).rev() {
            tail = m.bind(NUM | i, tail).unwrap();
        }
        let t = m.suspend(expr, tail).unwrap();
        let key = [expr.0, NUM, NUM | 3, NUM | 13];
        assert_eq!(m.s.weak.lookup(key, WeakThunks::hash(key)), Ok(t));
        assert!(matches!(m.s.cells[t as usize], Cell::Thunk(e, root) if e == expr && root == tail));
        let length = m.s.cells.len();
        assert_eq!(m.suspend(expr, tail), Some(t));
        assert_eq!(m.s.cells.len(), length);
        assert_eq!(m.suspend(expr, 0), None);
        let different = m.bind(NUM | 99, tail).unwrap();
        assert_ne!(m.suspend(expr, different), Some(t));

        // The weak table must neither root the closure nor reuse a
        // stale handle when the copying collector renumbers cells.
        let mut control = Atom(NUM);
        m.collect(&mut control).unwrap();
        assert_eq!(m.s.cells.len(), 1);
        assert!(m.s.weak.entries.is_empty());
        let mut fresh = 0;
        for i in (0..14).rev() {
            fresh = m.bind(NUM | i, fresh).unwrap();
        }
        let v = m.suspend(expr, fresh).unwrap();
        assert!(matches!(m.s.cells[v as usize], Cell::Thunk(e, root) if e == expr && root == fresh));
    }

    #[test]
    fn p4_scalar_eval_bit_shift_cascade_and_binary_wrapper() {
        let mut a = build_nat_bool_arena();
        let out = check_arena(&a);
        assert!(matches!(out, KernelOutcome::Accepted), "setup: {out:?}");

        let shl_n = mk_name(&mut a, &["Nat", "shiftLeft"]);
        let shr_n = mk_name(&mut a, &["Nat", "shiftRight"]);
        let sub_n = mk_name(&mut a, &["Nat", "sub"]);
        let land_n = mk_name(&mut a, &["Nat", "land"]);
        let my_add_n = mk_name(&mut a, &["myAdd"]);
        let beq_n = mk_name(&mut a, &["Nat", "beq"]);
        let btrue_n = mk_name(&mut a, &["Bool", "true"]);

        let shl_c = a.intern_expr(ExprInput::Const {
            name: shl_n,
            levels: &[],
        });
        let shr_c = a.intern_expr(ExprInput::Const {
            name: shr_n,
            levels: &[],
        });
        let sub_c = a.intern_expr(ExprInput::Const {
            name: sub_n,
            levels: &[],
        });
        let land_c = a.intern_expr(ExprInput::Const {
            name: land_n,
            levels: &[],
        });
        let my_add_c = a.intern_expr(ExprInput::Const {
            name: my_add_n,
            levels: &[],
        });
        let beq_c = a.intern_expr(ExprInput::Const {
            name: beq_n,
            levels: &[],
        });
        let btrue_c = a.intern_expr(ExprInput::Const {
            name: btrue_n,
            levels: &[],
        });

        let one = a.intern_expr(ExprInput::LitNatU64(1));
        let k1000 = a.intern_expr(ExprInput::LitNatU64(1000));
        let k996 = a.intern_expr(ExprInput::LitNatU64(996));
        let mask4 = a.intern_expr(ExprInput::LitNatU64(0xF));
        let lit7 = a.intern_expr(ExprInput::LitNatU64(7));
        let lit22 = a.intern_expr(ExprInput::LitNatU64(22));

        // ((1 <<< 1000) - 1) >>> 996 &&& 0xF == 15, then myAdd(15, 7) == 22!
        let p1000 = {
            let t = a.intern_expr(ExprInput::App {
                fn_id: shl_c,
                arg_id: one,
            });
            a.intern_expr(ExprInput::App {
                fn_id: t,
                arg_id: k1000,
            })
        };
        let ones1000 = {
            let t = a.intern_expr(ExprInput::App {
                fn_id: sub_c,
                arg_id: p1000,
            });
            a.intern_expr(ExprInput::App {
                fn_id: t,
                arg_id: one,
            })
        };
        let shifted = {
            let t = a.intern_expr(ExprInput::App {
                fn_id: shr_c,
                arg_id: ones1000,
            });
            a.intern_expr(ExprInput::App {
                fn_id: t,
                arg_id: k996,
            })
        };
        let masked = {
            let t = a.intern_expr(ExprInput::App {
                fn_id: land_c,
                arg_id: shifted,
            });
            a.intern_expr(ExprInput::App {
                fn_id: t,
                arg_id: mask4,
            })
        };
        let sum = {
            let t = a.intern_expr(ExprInput::App {
                fn_id: my_add_c,
                arg_id: masked,
            });
            a.intern_expr(ExprInput::App {
                fn_id: t,
                arg_id: lit7,
            })
        };
        let eq_check = {
            let t = a.intern_expr(ExprInput::App {
                fn_id: beq_c,
                arg_id: sum,
            });
            a.intern_expr(ExprInput::App {
                fn_id: t,
                arg_id: lit22,
            })
        };

        let penv = ParallelEnv::new(&a);
        let env = KernelEnv::new_parallel(&a, &penv, None, crate::kernel::CheckPolicy::StrictArena);
        let mut tc = TcState::new(&a);
        tc.set_decl_context(a.decls.len() as u32, DeclId(a.decls.len() as u32));

        assert_eq!(eval_expr_to_scalar(&env, &mut tc, sum), Some(ScalarResult::NatSmall(22)));
        assert_eq!(eval_expr_to_scalar(&env, &mut tc, eq_check), Some(ScalarResult::Bool(true)));
        assert!(is_def_eq(&env, &mut tc, sum, lit22).unwrap());
        assert!(is_def_eq(&env, &mut tc, eq_check, btrue_c).unwrap());
    }

    #[test]
    fn p4_scalar_eval_respects_cutoff_and_never_unfolds_opaque_or_forged_prelude() {
        let mut a = build_nat_bool_arena();
        let nat_n = mk_name(&mut a, &["Nat"]);
        let nat_c = a.intern_expr(ExprInput::Const {
            name: nat_n,
            levels: &[],
        });
        let lit42 = a.intern_expr(ExprInput::LitNatU64(42));
        let opq_n = mk_name(&mut a, &["secretOpaque"]);
        a.push_decl(Decl::Opaque {
            name: opq_n,
            level_params: Box::new([]),
            ty: nat_c,
            val: lit42,
            is_unsafe: false,
            all: Box::new([opq_n]),
        });
        // Forged `ite` returning `42` directly — verifier MUST reject shortcut and run exact delta!
        let ite_n = mk_name(&mut a, &["ite"]);
        a.push_decl(Decl::Definition {
            name: ite_n,
            level_params: Box::new([]),
            ty: nat_c,
            val: lit42,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: Box::new([ite_n]),
        });
        let def_n = mk_name(&mut a, &["laterDef"]);
        let later_idx = a.decls.len() as u32;
        a.push_decl(Decl::Definition {
            name: def_n,
            level_params: Box::new([]),
            ty: nat_c,
            val: lit42,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: Box::new([def_n]),
        });

        let opq_c = a.intern_expr(ExprInput::Const {
            name: opq_n,
            levels: &[],
        });
        let ite_c = a.intern_expr(ExprInput::Const {
            name: ite_n,
            levels: &[],
        });
        let def_c = a.intern_expr(ExprInput::Const {
            name: def_n,
            levels: &[],
        });

        let penv = ParallelEnv::new(&a);
        let env = KernelEnv::new_parallel(&a, &penv, None, crate::kernel::CheckPolicy::StrictArena);
        let mut tc = TcState::new(&a);
        // Cutoff BEFORE `laterDef` -> must NOT unfold `laterDef`!
        tc.set_decl_context(later_idx, DeclId(later_idx));
        assert_eq!(eval_expr_to_scalar(&env, &mut tc, def_c), None);
        // Cutoff AFTER `laterDef` -> unfolds `laterDef`, NEVER unfolds `secretOpaque`,
        // and forged `ite` evaluates faithfully via delta (42) without activating shortcut!
        tc.set_decl_context(a.decls.len() as u32, DeclId(a.decls.len() as u32));
        assert_eq!(eval_expr_to_scalar(&env, &mut tc, opq_c), None);
        assert_eq!(eval_expr_to_scalar(&env, &mut tc, def_c), Some(ScalarResult::NatSmall(42)));
        assert_eq!(eval_expr_to_scalar(&env, &mut tc, ite_c), Some(ScalarResult::NatSmall(42)));
        assert!(tc.scalar_prims.ite.is_some_and(|v| !v.ok));
    }

    #[test]
    fn p4_literal_eta_accepts_rebuilt_struct_without_unfolding_and_rejects_swapped_fields() {
        let mut a = build_nat_bool_arena();
        let nat_n = mk_name(&mut a, &["Nat"]);
        let nat_c = a.intern_expr(ExprInput::Const {
            name: nat_n,
            levels: &[],
        });
        let type0_lvl = a.intern_level(LevelNode::Succ(LevelId::ZERO));
        let type0 = a.intern_expr(ExprInput::Sort(type0_lvl));
        // structure Pair : Type 0 | mk : Nat -> Nat -> Pair
        let pair_n = mk_name(&mut a, &["Pair"]);
        let mk_n = mk_name(&mut a, &["Pair", "mk"]);
        let pair_c = a.intern_expr(ExprInput::Const {
            name: pair_n,
            levels: &[],
        });
        let mk_c = a.intern_expr(ExprInput::Const {
            name: mk_n,
            levels: &[],
        });
        let nat_to_pair = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: nat_c,
            body: pair_c,
            binder_info: BinderInfo::Default,
        });
        let mk_ty = a.intern_expr(ExprInput::ForallE {
            binder_name: NameId::ANONYMOUS,
            domain_ty: nat_c,
            body: nat_to_pair,
            binder_info: BinderInfo::Default,
        });
        let ts = a.decls.len() as u32;
        let pair_ind = InductiveInfo {
            name: pair_n,
            level_params: Box::new([]),
            ty: type0,
            num_params: 0,
            num_indices: 0,
            all: Box::new([pair_n]),
            ctors: Box::new([mk_n]),
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        };
        a.push_decl(Decl::Inductive(pair_ind.clone()));
        let cs = a.decls.len() as u32;
        a.push_decl(Decl::Constructor(ConstructorInfo {
            name: mk_n,
            level_params: Box::new([]),
            ty: mk_ty,
            indep_ind: pair_n,
            cidx: 0,
            num_params: 0,
            num_fields: 2,
            is_unsafe: false,
        }));
        let rs = a.decls.len() as u32;
        a.inductive_blocks.push(InductiveBlockSpan {
            types_start: ts,
            types_end: cs,
            ctors_start: cs,
            ctors_end: rs,
            recs_start: rs,
            recs_end: rs,
        });

        // def p_def : Pair := Pair.mk 1 2  (and axiom p_ax : Pair)
        let lit1 = a.intern_expr(ExprInput::LitNatU64(1));
        let lit2 = a.intern_expr(ExprInput::LitNatU64(2));
        let p_body = {
            let t = a.intern_expr(ExprInput::App {
                fn_id: mk_c,
                arg_id: lit1,
            });
            a.intern_expr(ExprInput::App {
                fn_id: t,
                arg_id: lit2,
            })
        };
        let p_def_n = mk_name(&mut a, &["pDef"]);
        a.push_decl(Decl::Definition {
            name: p_def_n,
            level_params: Box::new([]),
            ty: pair_c,
            val: p_body,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: Box::new([p_def_n]),
        });
        let p_n = mk_name(&mut a, &["pAx"]);
        a.push_decl(Decl::Axiom {
            name: p_n,
            level_params: Box::new([]),
            ty: pair_c,
            is_unsafe: false,
        });
        let p_def_c = a.intern_expr(ExprInput::Const {
            name: p_def_n,
            levels: &[],
        });
        let p_c = a.intern_expr(ExprInput::Const {
            name: p_n,
            levels: &[],
        });
        let mk_rebuilt = |a: &mut GlobalArena, target: ExprId, swap: bool| {
            let f0 = a.intern_expr(ExprInput::Proj {
                struct_name: pair_n,
                field_idx: if swap { 1 } else { 0 },
                struct_expr: target,
            });
            let f1 = a.intern_expr(ExprInput::Proj {
                struct_name: pair_n,
                field_idx: if swap { 0 } else { 1 },
                struct_expr: target,
            });
            let t = a.intern_expr(ExprInput::App {
                fn_id: mk_c,
                arg_id: f0,
            });
            a.intern_expr(ExprInput::App {
                fn_id: t,
                arg_id: f1,
            })
        };
        let rebuilt_def = mk_rebuilt(&mut a, p_def_c, false);
        let swapped_def = mk_rebuilt(&mut a, p_def_c, true);
        let rebuilt_ax = mk_rebuilt(&mut a, p_c, false);
        let swapped_ax = mk_rebuilt(&mut a, p_c, true);

        let penv = ParallelEnv::new(&a);
        let struct_eta = crate::kernel::inductive::compute_structure_eta_info(
            &a,
            &pair_ind,
            Some(2),
            type0_lvl,
            false,
            0,
        );
        let meta = crate::kernel::inductive::InductiveMetadata {
            name: pair_n,
            level_params: Box::new([]),
            all: Box::new([pair_n]),
            ctors: Box::new([mk_n]),
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            result_level: type0_lvl,
            is_rec: false,
            is_reflexive: false,
            is_prop: false,
            can_elim_to_type: true,
            is_k: false,
            is_unsafe: false,
            structure_eta: struct_eta,
        };
        let ext = crate::kernel::inductive::ExternalInductiveView {
            name: pair_n,
            level_params: Box::new([]),
            num_params: 0,
            num_indices: 0,
            is_unsafe: false,
            positive_params: Some(Box::new([])),
        };
        penv.publish_inductive(DeclId(ts), meta, ext);
        let env = KernelEnv::new_parallel(&a, &penv, None, crate::kernel::CheckPolicy::StrictArena);
        let mut tc = TcState::new(&a);
        tc.set_decl_context(a.decls.len() as u32, DeclId(a.decls.len() as u32));

        assert!(is_def_eq(&env, &mut tc, rebuilt_def, p_def_c).unwrap());
        assert!(is_def_eq(&env, &mut tc, p_def_c, rebuilt_def).unwrap());
        assert!(!is_def_eq(&env, &mut tc, swapped_def, p_def_c).unwrap());
        assert!(is_def_eq(&env, &mut tc, rebuilt_ax, p_c).unwrap());
        assert!(!is_def_eq(&env, &mut tc, swapped_ax, p_c).unwrap());
    }
}
