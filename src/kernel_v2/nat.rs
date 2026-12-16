//! Native `Nat` arithmetic & `Nat`/`String` literal expansion for `kernel_v2`.
//!
//! Strictly implements Lean 4's exact 14 native binary `Nat` operations plus
//! `Nat.succ` (never accelerating `Nat.log2` or `Nat.pred` on the regular
//! conversion path). Delegates heavy big-integer arithmetic directly to
//! `crate::kernel::nat_fast` (64-bit Karatsuba/NTT/GCD/div/rem, zero extra crates).

use num_bigint::BigUint;
use num_traits::ToPrimitive;
use rustc_hash::FxHashMap as Map;

use super::source::{DeclKind, List, Name, ProgramView, SrcExpr, TAG_APP, TAG_BVAR, TAG_CONST, TAG_PI};
use super::{Check, V2Error, Val, R, V};
use crate::kernel::nat_fast::{self, NatVal};

/// Matches Lean 4's `LEAN_NAT_MAX_SIZE` (128 MiB = 2^30 bits).
pub(crate) const MAX_BYTES: u64 = 128 << 20;
pub(crate) const MAX_BITS: u64 = 8 * MAX_BYTES;

#[inline]
fn size_bytes(bits: u64) -> u64 {
    bits.div_ceil(64).max(1) * 8
}

#[inline]
pub(crate) fn shift_count(bits: u64, count: u64) -> Option<u32> {
    if bits == 0 {
        return Some(0);
    }
    let k = u32::try_from(count).ok()?;
    (size_bytes(bits).saturating_add(count / 8) < MAX_BYTES).then_some(k)
}

#[inline]
pub(crate) fn power_count(bits: u64, count: u32) -> Option<u32> {
    (bits <= 1 || count == 0 || size_bytes(bits) <= MAX_BYTES / u64::from(count)).then_some(count)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NatOp {
    Add,
    Sub,
    Mul,
    Pow,
    Div,
    Mod,
    Gcd,
    Beq,
    Ble,
    And,
    Or,
    Xor,
    Shl,
    Shr,
}

#[derive(Clone)]
pub(crate) struct Primitives {
    pub(crate) nat: Name,
    pub(crate) zero: Name,
    pub(crate) succ: Name,
    pub(crate) string: Name,
    pub(crate) char_ty: Name,
    pub(crate) char_of_nat: Name,
    pub(crate) list_nil: Name,
    pub(crate) list_cons: Name,
    pub(crate) string_of_list: Name,
    pub(crate) yes: Name,
    pub(crate) no: Name,
    pub(crate) eq_refl: Name,
    pub(crate) ops: Map<Name, NatOp>,
}

impl Primitives {
    pub(crate) fn new(p: &ProgramView<'_>) -> Self {
        let wk = &p.well_known;
        let id = |opt: Option<crate::types::NameId>| opt.map_or(0, |n| n.0);

        let mut ops = Map::default();
        let pairs = [
            (wk.nat_add, NatOp::Add),
            (wk.nat_sub, NatOp::Sub),
            (wk.nat_mul, NatOp::Mul),
            (wk.nat_pow, NatOp::Pow),
            (wk.nat_div, NatOp::Div),
            (wk.nat_mod, NatOp::Mod),
            (wk.nat_gcd, NatOp::Gcd),
            (wk.nat_beq, NatOp::Beq),
            (wk.nat_ble, NatOp::Ble),
            (wk.nat_land, NatOp::And),
            (wk.nat_lor, NatOp::Or),
            (wk.nat_xor, NatOp::Xor),
            (wk.nat_shift_left, NatOp::Shl),
            (wk.nat_shift_right, NatOp::Shr),
        ];
        for (opt, op) in pairs {
            if let Some(n) = opt {
                ops.insert(n.0, op);
            }
        }

        // Verify `Eq.refl` syntactic shape before allowing shortcut recognition.
        let eq = id(wk.eq);
        let refl_cand = id(wk.eq_refl);
        let eq_refl = (|| -> Option<Name> {
            if eq == 0 || refl_cand == 0 {
                return None;
            }
            let ctor = p.ctor(refl_cand)?;
            if ctor.induct != eq || ctor.params != 2 || ctor.fields != 0 {
                return None;
            }
            let mut t = p.get(refl_cand)?.ty;
            for _ in 0..2 {
                let pi = p.expr(t);
                if pi.tag() != TAG_PI {
                    return None;
                }
                t = pi.b();
            }
            for var in [0u32, 0, 1] {
                let node = p.expr(t);
                if node.tag() != TAG_APP || p.expr(node.b()) != SrcExpr::new(TAG_BVAR, 0, var) {
                    return None;
                }
                t = node.a();
            }
            let head = p.expr(t);
            (head.tag() == TAG_CONST && head.a() == eq).then_some(refl_cand)
        })()
        .unwrap_or(0);

        Self {
            nat: id(wk.nat),
            zero: id(wk.nat_zero),
            succ: id(wk.nat_succ),
            string: id(wk.string),
            char_ty: id(wk.char_),
            char_of_nat: id(wk.char_of_nat),
            list_nil: id(wk.list_nil),
            list_cons: id(wk.list_cons),
            string_of_list: id(wk.string_of_list),
            yes: id(wk.bool_true),
            no: id(wk.bool_false),
            eq_refl,
            ops,
        }
    }
}

impl Check<'_> {
    pub(crate) fn validate_nat(&self) -> R<()> {
        if self.prim.nat == 0 {
            return Err(V2Error::invalid(
                "MISSING_NAT",
                "literal requires Nat declaration",
            ));
        }
        let d = self.decl(self.prim.nat)?;
        let Some(info) = self.p.ind(d.name) else {
            return Err(V2Error::invalid(
                "INVALID_NAT",
                "Nat must be an inductive type",
            ));
        };
        if info.ctors.as_ref() != [self.prim.zero, self.prim.succ]
            || info.params != 0
            || info.indices != 0
            || d.params != 0
        {
            return Err(V2Error::invalid("INVALID_NAT", "invalid Nat shape"));
        }
        Ok(())
    }

    pub(crate) fn intern_big(&mut self, n: BigUint) -> R<V> {
        if n.bits() > MAX_BITS {
            return Err(V2Error::invalid("NAT_OVERFLOW", "numeral size limit"));
        }
        if let Some(k) = n.to_u64() {
            return Ok(self.v(Val::Small(k)));
        }
        let idx = u32::try_from(self.h.big.len()).expect("worker big-int table overflow");
        self.h.big_bytes += (n.bits() as usize).div_ceil(8);
        self.h.big.push(n);
        Ok(self.v(Val::Big(idx)))
    }

    fn intern_nat_val(&mut self, nv: NatVal) -> R<V> {
        match nv {
            NatVal::Small(k) => Ok(self.v(Val::Small(k))),
            NatVal::Big(b) => self.intern_big(b),
        }
    }

    #[inline]
    pub(crate) fn boolean(&mut self, b: bool) -> R<V> {
        let n = if b { self.prim.yes } else { self.prim.no };
        if n == 0 {
            return Err(V2Error::invalid("MISSING_BOOL", "missing Bool constructor"));
        }
        let d = self.decl(n)?;
        if !matches!(d.kind, DeclKind::Ctor(_)) {
            return Err(V2Error::invalid("INVALID_BOOL", "expected Bool constructor"));
        }
        Ok(self.v(Val::Const(n, 0)))
    }

    fn number(&mut self, x: V) -> R<Option<V>> {
        let try_compute = self.h.memo[x as usize].wh == 0
            && self.top(x) == 0
            && matches!(
                self.node(x),
                Val::Const(k, _)
                    if matches!(self.p.get(k).map(|d| d.kind), Some(DeclKind::Def { .. }))
            );
        let n = if try_compute {
            if let Some(t) = self.compute(x)? {
                t
            } else {
                self.whnf(x)?
            }
        } else {
            self.whnf(x)?
        };
        Ok(match self.node(n) {
            Val::Small(_) | Val::Big(_) => Some(n),
            Val::Const(k, _) if k == self.prim.zero && k != 0 => Some(self.v(Val::Small(0))),
            Val::Sort(_)
            | Val::Local(..)
            | Val::Const(..)
            | Val::App(..)
            | Val::Pi(..)
            | Val::Lam(..)
            | Val::Let(..)
            | Val::Proj(..)
            | Val::Str(_) => None,
        })
    }

    fn as_nat_val(&self, n: V) -> NatVal {
        match self.node(n) {
            Val::Small(x) => NatVal::Small(x),
            Val::Big(i) => NatVal::Big(self.big(i).clone()),
            Val::Sort(_)
            | Val::Local(..)
            | Val::Const(..)
            | Val::App(..)
            | Val::Pi(..)
            | Val::Lam(..)
            | Val::Let(..)
            | Val::Proj(..)
            | Val::Str(_) => unreachable!("as_nat_val requires Small or Big"),
        }
    }

    fn big_op(&mut self, op: NatOp, a: V, b: V) -> R<V> {
        let x = self.as_nat_val(a);
        let y = self.as_nat_val(b);
        match op {
            NatOp::Beq => self.boolean(x.beq(&y)),
            NatOp::Ble => self.boolean(x.ble(&y)),
            NatOp::Add => self.intern_nat_val(x.add(&y)),
            NatOp::Sub => self.intern_nat_val(x.sub(&y)),
            NatOp::Mul => self.intern_nat_val(x.mul(&y)),
            NatOp::Div => self.intern_nat_val(x.div(&y)),
            NatOp::Mod => self.intern_nat_val(x.mod_(&y)),
            NatOp::Gcd => self.intern_nat_val(x.gcd(&y)),
            NatOp::And => self.intern_nat_val(x.land(&y)),
            NatOp::Or => self.intern_nat_val(x.lor(&y)),
            NatOp::Xor => self.intern_nat_val(x.xor(&y)),
            NatOp::Shr => self.intern_nat_val(x.shift_right(&y)),
            NatOp::Shl => {
                let xb = x.bit_len();
                if xb == 0 {
                    return Ok(self.v(Val::Small(0)));
                }
                let count = match &y {
                    NatVal::Small(k) => *k,
                    NatVal::Big(_) => {
                        return Err(V2Error::invalid("NAT_SHIFT_LIMIT", "Nat.shiftLeft limit"));
                    }
                };
                let Some(bits) = shift_count(xb, count) else {
                    return Err(V2Error::invalid("NAT_SHIFT_LIMIT", "Nat.shiftLeft limit"));
                };
                let shifted = match x {
                    NatVal::Small(k) => {
                        if bits < 64 && u64::from(bits) <= k.leading_zeros() as u64 {
                            NatVal::Small(k << bits)
                        } else {
                            let big = BigUint::from(k) << (bits as usize);
                            NatVal::from_biguint(big)
                        }
                    }
                    NatVal::Big(big) => {
                        let Some(res) = nat_fast::shift_left_big_u32_checked(&big, bits) else {
                            return Err(V2Error::invalid("NAT_SHIFT_LIMIT", "Nat.shiftLeft limit"));
                        };
                        NatVal::from_biguint(res)
                    }
                };
                self.intern_nat_val(shifted)
            }
            NatOp::Pow => {
                let xb = x.bit_len();
                let exp = match &y {
                    NatVal::Small(k) => u32::try_from(*k)
                        .ok()
                        .and_then(|e| power_count(xb, e)),
                    NatVal::Big(_) => None,
                }
                .ok_or_else(|| V2Error::invalid("NAT_POW_LIMIT", "Nat.pow limit"))?;
                if xb == 0 {
                    return Ok(self.v(Val::Small(u64::from(exp == 0))));
                }
                if xb == 1 {
                    return Ok(self.v(Val::Small(1)));
                }
                let res = x
                    .checked_pow(&NatVal::Small(u64::from(exp)))
                    .ok_or_else(|| V2Error::invalid("NAT_POW_LIMIT", "Nat.pow limit"))?;
                self.intern_nat_val(res)
            }
        }
    }

    pub(crate) fn binary_nat(&mut self, op: NatOp, a: V, b: V) -> R<V> {
        let (Val::Small(x), Val::Small(y)) = (self.node(a), self.node(b)) else {
            return self.big_op(op, a, b);
        };
        let r = match op {
            NatOp::Add => x.checked_add(y),
            NatOp::Sub => Some(x.saturating_sub(y)),
            NatOp::Mul => x.checked_mul(y),
            NatOp::Div => Some(x.checked_div(y).unwrap_or(0)),
            NatOp::Mod => Some(x.checked_rem(y).unwrap_or(x)),
            NatOp::Pow if y <= u64::from(u32::MAX) => x.checked_pow(y as u32),
            NatOp::Pow => None,
            NatOp::Gcd => Some(nat_fast::gcd_u64(x, y)),
            NatOp::And => Some(x & y),
            NatOp::Or => Some(x | y),
            NatOp::Xor => Some(x ^ y),
            NatOp::Shl => {
                if y < 64 && y <= u64::from(x.leading_zeros()) {
                    Some(x << y)
                } else {
                    None
                }
            }
            NatOp::Shr => Some(if y >= 64 { 0 } else { x >> y }),
            NatOp::Beq => return self.boolean(x == y),
            NatOp::Ble => return self.boolean(x <= y),
        };
        if let Some(z) = r {
            Ok(self.v(Val::Small(z)))
        } else {
            self.big_op(op, a, b)
        }
    }

    #[inline(always)]
    pub(crate) fn numeric(&self, v: V) -> bool {
        let Val::App(f, _, n) = self.node(v) else {
            return false;
        };
        matches!(
            self.node(f),
            Val::Const(k, 0)
                if (n == 1 && k == self.prim.succ && k != 0)
                    || (n == 2 && self.prim.ops.contains_key(&k))
        )
    }

    #[inline]
    pub(crate) fn is_scalar(&self, v: V) -> bool {
        match self.node(v) {
            Val::Small(_) | Val::Big(_) => true,
            Val::Const(k, 0) if k != 0 && (k == self.prim.yes || k == self.prim.no || k == self.prim.zero) => {
                true
            }
            Val::Sort(_)
            | Val::Local(..)
            | Val::Const(..)
            | Val::App(..)
            | Val::Pi(..)
            | Val::Lam(..)
            | Val::Let(..)
            | Val::Proj(..)
            | Val::Str(_) => false,
        }
    }

    /// Fused `(x >> s) & mask` without materializing a huge shifted intermediate copy.
    fn masked_shift(&mut self, a: V, b: V) -> R<Option<V>> {
        let Val::App(f, _, 2) = self.node(a) else {
            return Ok(None);
        };
        let Val::Const(k, 0) = self.node(f) else {
            return Ok(None);
        };
        if !matches!(self.prim.ops.get(&k), Some(NatOp::Shr)) {
            return Ok(None);
        }
        let Some(x) = self.number(self.slice(a)[0])? else {
            return Ok(None);
        };
        let Val::Big(i) = self.node(x) else {
            return Ok(None);
        };
        let Some(shift) = self.number(self.slice(a)[1])? else {
            return Ok(None);
        };
        let Val::Small(s) = self.node(shift) else {
            return Ok(None);
        };
        let Ok(s_u32) = u32::try_from(s) else {
            return Ok(None);
        };
        let Some(mask) = self.number(b)? else {
            return Ok(None);
        };
        let Val::Big(j) = self.node(mask) else {
            return Ok(None);
        };
        let x_digits = self.big(i).to_u32_digits();
        let m_digits = self.big(j).to_u32_digits();
        let word_shift = (s_u32 / 32) as usize;
        let bit_shift = s_u32 % 32;
        if word_shift >= x_digits.len() {
            return Ok(Some(self.v(Val::Small(0))));
        }
        let out_len = m_digits.len().min(x_digits.len() - word_shift);
        let mut out = Vec::with_capacity(out_len);
        for idx in 0..out_len {
            let lo = x_digits[idx + word_shift] >> bit_shift;
            let hi = if bit_shift != 0 && idx + word_shift + 1 < x_digits.len() {
                x_digits[idx + word_shift + 1] << (32 - bit_shift)
            } else {
                0
            };
            out.push((lo | hi) & m_digits[idx]);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        if out.is_empty() {
            return Ok(Some(self.v(Val::Small(0))));
        }
        self.intern_big(BigUint::new(out)).map(Some)
    }

    pub(crate) fn reduce_nat(&mut self, v: V) -> R<Option<V>> {
        let Val::App(f, _, len) = self.node(v) else {
            return Ok(None);
        };
        match (self.node(f), len) {
            (Val::Const(n, 0), 1) if n == self.prim.succ && n != 0 => {
                // Iteratively peel consecutive `Nat.succ` chains so arbitrarily deep
                // Peano numerals reduce in O(1) OS stack frames.
                let mut count = 1u64;
                let mut cur = self.slice(v)[0];
                while let Val::App(sf, _, 1) = self.node(cur) {
                    if matches!(self.node(sf), Val::Const(sn, 0) if sn == self.prim.succ) {
                        count = count.saturating_add(1);
                        cur = self.slice(cur)[0];
                    } else {
                        break;
                    }
                }
                let Some(y) = self.number(cur)? else {
                    return Ok(None);
                };
                if let Val::Small(k) = self.node(y) {
                    if let Some(sum) = k.checked_add(count) {
                        return Ok(Some(self.v(Val::Small(sum))));
                    }
                }
                let big = match self.node(y) {
                    Val::Small(k) => BigUint::from(k) + count,
                    Val::Big(i) => nat_fast::add_big_small_ref(self.big(i), count),
                    Val::Sort(_)
                    | Val::Local(..)
                    | Val::Const(..)
                    | Val::App(..)
                    | Val::Pi(..)
                    | Val::Lam(..)
                    | Val::Let(..)
                    | Val::Proj(..)
                    | Val::Str(_) => unreachable!(),
                };
                Ok(Some(self.intern_big(big)?))
            }
            (Val::Const(n, 0), 2) => {
                let a = self.slice(v)[0];
                let b = self.slice(v)[1];
                let Some(&op) = self.prim.ops.get(&n) else {
                    return Ok(None);
                };
                if op == NatOp::And {
                    if let Some(res) = self.masked_shift(a, b)? {
                        return Ok(Some(res));
                    }
                }
                // `Nat.add a b` is structurally recursive on `b`: when `a` is not already
                // a concrete literal, evaluate `b` first (matching Lean's recursion order).
                // If `b` reduces to a small literal (`<= 8`) and `a` is not a pure arithmetic
                // term, defer to lazy delta unfolding so `whnf` never forces an expensive `a`.
                if op == NatOp::Add
                    && !self.is_nat_lit(a)
                    && self.top(a) == 0
                    && self.top(b) == 0
                {
                    let Some(y) = self.number(b)? else {
                        return Ok(None);
                    };
                    if matches!(self.node(y), Val::Small(k) if k <= 8) && !self.is_pure_nat_val(a) {
                        return Ok(None);
                    }
                    let Some(x) = self.number(a)? else {
                        return Ok(None);
                    };
                    return Ok(Some(self.binary_nat(op, x, y)?));
                }
                let Some(x) = self.number(a)? else {
                    return Ok(None);
                };
                let Some(y) = self.number(b)? else {
                    return Ok(None);
                };
                Ok(Some(self.binary_nat(op, x, y)?))
            }
            (
                Val::Sort(_)
                | Val::Local(..)
                | Val::Const(..)
                | Val::App(..)
                | Val::Pi(..)
                | Val::Lam(..)
                | Val::Let(..)
                | Val::Proj(..)
                | Val::Small(_)
                | Val::Big(_)
                | Val::Str(_),
                _,
            ) => Ok(None),
        }
    }

    fn require_builtin(&mut self, name: Name, label: &str, us: List) -> R<V> {
        if name == 0 {
            return Err(V2Error::invalid(
                "MISSING_PRIMITIVE",
                format!("missing primitive {label}"),
            ));
        }
        self.decl(name)?;
        Ok(self.v(Val::Const(name, us)))
    }

    /// O(1) check whether `v` is already a concrete `Nat` literal (`Small`, `Big`, or `Nat.zero`).
    #[inline]
    pub(crate) fn is_nat_lit(&self, mut v: V) -> bool {
        while let Val::Let(_, _, b) = self.node(v) {
            v = b;
        }
        match self.node(v) {
            Val::Small(_) | Val::Big(_) => true,
            Val::Const(n, 0) => n == self.prim.zero && n != 0,
            Val::Sort(_)
            | Val::Local(..)
            | Val::Const(..)
            | Val::App(..)
            | Val::Pi(..)
            | Val::Lam(..)
            | Val::Let(..)
            | Val::Proj(..)
            | Val::Str(_) => false,
        }
    }

    /// True iff `reduce_nat(term)` is safe to run before delta unfolding when comparing
    /// `term` against `other`:
    /// - If `other` is already a `Nat` literal, always allow `reduce_nat`.
    /// - For `Nat.succ x`, avoid forcing an unreduced non-literal `x` prematurely when
    ///   `other` is not a literal (structural `Nat.succ` peeling or delta on `other` is cheaper).
    /// - All binary `NatOp`s (`Nat.add`/`mul`/`pow`/`div`/`beq`/...) run `reduce_nat`
    ///   directly (with `reduce_nat` itself deferring small-RHS `Nat.add` on non-pure LHS).
    #[inline]
    pub(crate) fn allow_reduce_nat(&self, term: V, other: V) -> bool {
        if self.is_nat_lit(other) {
            return true;
        }
        let Val::App(f, _, len) = self.node(term) else {
            return true;
        };
        if len == 1 && matches!(self.node(f), Val::Const(n, 0) if n == self.prim.succ && n != 0) {
            return self.is_nat_lit(self.slice(term)[0]);
        }
        true
    }

    /// Returns `true` if `v` is a closed numeric/struct literal or non-recursive arithmetic
    /// expression containing no `DeclKind::Rec` (or free locals/lambdas). Used in `equality.rs`
    /// to avoid eagerly forcing expensive recursive operands into `Nat` literals before
    /// trying cheap delta unfolding (e.g., `Nat.add (slow + 1) (1 + 0)`).
    pub(crate) fn is_pure_nat_val(&self, root: V) -> bool {
        enum Work {
            Val(V),
            Src(super::source::E),
        }

        let mut cur = root;
        while let Val::Let(_, _, b) = self.node(cur) {
            cur = b;
        }
        match self.node(cur) {
            Val::Small(_) | Val::Big(_) | Val::Sort(_) => return true,
            Val::Local(..) | Val::Lam(..) | Val::Pi(..) | Val::Str(_) => return false,
            Val::Const(n, _) => {
                if n == self.prim.zero && n != 0 {
                    return true;
                }
            }
            Val::App(..) | Val::Proj(..) => {}
            Val::Let(..) => unreachable!(),
        }

        let mut stack: [Work; 64] = [const { Work::Val(0) }; 64];
        let mut sp = 1usize;
        stack[0] = Work::Val(cur);
        let mut visited_vals: [V; 32] = [0; 32];
        let mut visited_vals_len = 0usize;
        let mut visited_defs: [Name; 24] = [0; 24];
        let mut visited_defs_len = 0usize;
        let mut budget = 256usize;
        let mut def_hops = 0usize;

        while sp > 0 {
            sp -= 1;
            if budget == 0 {
                return false;
            }
            budget -= 1;

            match stack[sp] {
                Work::Val(mut v) => {
                    while let Val::Let(_, _, b) = self.node(v) {
                        v = b;
                    }
                    if visited_vals[..visited_vals_len].contains(&v) {
                        continue;
                    }
                    if visited_vals_len < visited_vals.len() {
                        visited_vals[visited_vals_len] = v;
                        visited_vals_len += 1;
                    }
                    match self.node(v) {
                        Val::Small(_) | Val::Big(_) | Val::Sort(_) => {}
                        Val::Local(..) | Val::Lam(..) | Val::Pi(..) | Val::Str(_) => return false,
                        Val::Proj(_, _, x) => {
                            if sp >= stack.len() {
                                return false;
                            }
                            stack[sp] = Work::Val(x);
                            sp += 1;
                        }
                        Val::Const(n, _) => {
                            if n == self.prim.zero
                                || n == self.prim.succ
                                || self.prim.ops.contains_key(&n)
                            {
                                continue;
                            }
                            let Some(d) = self.p.get(n) else {
                                return false;
                            };
                            match d.kind {
                                super::source::DeclKind::Rec(_) => return false,
                                super::source::DeclKind::Thm(_)
                                | super::source::DeclKind::Ctor(_)
                                | super::source::DeclKind::Ind(_)
                                | super::source::DeclKind::Axiom
                                | super::source::DeclKind::Opaque(_)
                                | super::source::DeclKind::Quot(_) => {}
                                super::source::DeclKind::Def { rhs, .. } => {
                                    if visited_defs[..visited_defs_len].contains(&n) {
                                        continue;
                                    }
                                    if def_hops >= 24 || sp >= stack.len() {
                                        return false;
                                    }
                                    def_hops += 1;
                                    if visited_defs_len < visited_defs.len() {
                                        visited_defs[visited_defs_len] = n;
                                        visited_defs_len += 1;
                                    }
                                    stack[sp] = Work::Src(rhs);
                                    sp += 1;
                                }
                            }
                        }
                        Val::App(f, _, _) => {
                            // Theorem applications are proof fields; skip their arguments.
                            if let Val::Const(n, _) = self.node(f) {
                                if matches!(
                                    self.p.get(n).map(|d| d.kind),
                                    Some(super::source::DeclKind::Thm(_))
                                ) {
                                    continue;
                                }
                            }
                            let args = self.slice(v);
                            if sp + 1 + args.len() > stack.len() {
                                return false;
                            }
                            stack[sp] = Work::Val(f);
                            sp += 1;
                            for &a in args {
                                stack[sp] = Work::Val(a);
                                sp += 1;
                            }
                        }
                        Val::Let(..) => unreachable!(),
                    }
                }
                Work::Src(e) => {
                    let node = self.p.expr(e);
                    match node.tag() {
                        super::source::TAG_BVAR
                        | super::source::TAG_SORT
                        | super::source::TAG_NAT => {}
                        super::source::TAG_STR | super::source::TAG_FVAR => return false,
                        super::source::TAG_PI => {}
                        super::source::TAG_LAM => {
                            if sp >= stack.len() {
                                return false;
                            }
                            stack[sp] = Work::Src(node.b());
                            sp += 1;
                        }
                        super::source::TAG_PROJ => {
                            if sp >= stack.len() {
                                return false;
                            }
                            stack[sp] = Work::Src(node.b());
                            sp += 1;
                        }
                        super::source::TAG_APP => {
                            if sp + 2 > stack.len() {
                                return false;
                            }
                            stack[sp] = Work::Src(node.a());
                            stack[sp + 1] = Work::Src(node.b());
                            sp += 2;
                        }
                        super::source::TAG_LET => {
                            let (_, val_e) = self.p.lets[node.a() as usize];
                            if sp + 2 > stack.len() {
                                return false;
                            }
                            stack[sp] = Work::Src(val_e);
                            stack[sp + 1] = Work::Src(node.b());
                            sp += 2;
                        }
                        super::source::TAG_CONST => {
                            let n = node.a();
                            if n == self.prim.zero
                                || n == self.prim.succ
                                || self.prim.ops.contains_key(&n)
                            {
                                continue;
                            }
                            let Some(d) = self.p.get(n) else {
                                return false;
                            };
                            match d.kind {
                                super::source::DeclKind::Rec(_) => return false,
                                super::source::DeclKind::Thm(_)
                                | super::source::DeclKind::Ctor(_)
                                | super::source::DeclKind::Ind(_)
                                | super::source::DeclKind::Axiom
                                | super::source::DeclKind::Opaque(_)
                                | super::source::DeclKind::Quot(_) => {}
                                super::source::DeclKind::Def { rhs, .. } => {
                                    if visited_defs[..visited_defs_len].contains(&n) {
                                        continue;
                                    }
                                    if def_hops >= 24 || sp >= stack.len() {
                                        return false;
                                    }
                                    def_hops += 1;
                                    if visited_defs_len < visited_defs.len() {
                                        visited_defs[visited_defs_len] = n;
                                        visited_defs_len += 1;
                                    }
                                    stack[sp] = Work::Src(rhs);
                                    sp += 1;
                                }
                            }
                        }
                        _ => return false,
                    }
                }
            }
        }
        true
    }

    pub(crate) fn expand_literal(&mut self, v: V) -> R<V> {
        let pred = match self.node(v) {
            Val::Small(0) => {
                if self.prim.zero == 0 {
                    return Err(V2Error::invalid("MISSING_NAT_ZERO", "missing Nat.zero"));
                }
                self.decl(self.prim.zero)?;
                return Ok(self.v(Val::Const(self.prim.zero, 0)));
            }
            Val::Small(k) => self.v(Val::Small(k - 1)),
            Val::Big(i) => {
                let sub = nat_fast::sub_big_small_ref(self.big(i), 1);
                self.intern_nat_val(sub)?
            }
            Val::Str(i) => {
                let ch = self.require_builtin(self.prim.char_ty, "Char", 0)?;
                let of_nat = self.require_builtin(self.prim.char_of_nat, "Char.ofNat", 0)?;
                let level = self.h.levels.lists.intern(&[0]);
                let nil = self.require_builtin(self.prim.list_nil, "List.nil", level)?;
                let cons = self.require_builtin(self.prim.list_cons, "List.cons", level)?;
                let mk = self.require_builtin(self.prim.string_of_list, "String.ofList", 0)?;
                let mut tail = self.app(nil, ch);
                let text = self.p.strings[i as usize].as_ref();
                for c in text.chars().rev() {
                    let n = self.v(Val::Small(u64::from(c as u32)));
                    let value = self.app(of_nat, n);
                    tail = self.apps(cons, &[ch, value, tail]);
                }
                let s = self.app(mk, tail);
                return self.whnf(s);
            }
            Val::Sort(_)
            | Val::Local(..)
            | Val::Const(..)
            | Val::App(..)
            | Val::Pi(..)
            | Val::Lam(..)
            | Val::Let(..)
            | Val::Proj(..) => return Ok(v),
        };
        if self.prim.succ == 0 {
            return Err(V2Error::invalid("MISSING_NAT_SUCC", "missing Nat.succ"));
        }
        self.decl(self.prim.succ)?;
        let succ = self.v(Val::Const(self.prim.succ, 0));
        Ok(self.app(succ, pred))
    }
}
