//! Fast Nat arithmetic: inline u64 register fast-path + BigUint overflow fallback.
//! OWNER: Role 2 (`nbe-defeq`).
//!
//! Semantics strictly match the Lean 4 kernel (`src/kernel/type_checker.cpp` `reduce_nat`
//! and `Init/Prelude.lean` / `Init/Data/Nat/`):
//! - Truncating subtraction: `a - b = 0` when `a <= b`; `pred 0 = 0`
//! - Total division by zero: `a / 0 = 0`
//! - Total modulo by zero: `a % 0 = a` (preserving `b * (a / b) + a % b = a`)
//! - Total exponentiation at zero: `0 ^ 0 = 1`, `0 ^ n = 0` (`n >= 1`), `1 ^ n = 1`
//! - Canonical representation invariant: `NatVal::Big(b)` ALWAYS satisfies `b > u64::MAX`.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};

use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};

/// Natural number with inline `u64` fast-path and `BigUint` overflow fallback.
///
/// Canonical invariant: `NatVal::Big(b)` strictly satisfies `b > u64::MAX`.
/// Every constructor and operation demotes results `<= u64::MAX` back to `NatVal::Small`.
#[derive(Clone, Debug)]
pub enum NatVal {
    Small(u64),
    Big(BigUint),
}

impl Default for NatVal {
    #[inline]
    fn default() -> Self {
        Self::ZERO
    }
}

impl NatVal {
    pub const ZERO: Self = Self::Small(0);
    pub const ONE: Self = Self::Small(1);

    /// Construct from `u64` (zero-cost).
    #[inline(always)]
    pub const fn from_u64(v: u64) -> Self {
        Self::Small(v)
    }

    /// Construct from `u128`, preserving the canonical invariant.
    #[inline]
    pub fn from_u128(v: u128) -> Self {
        if v <= u64::MAX as u128 {
            Self::Small(v as u64)
        } else {
            Self::Big(BigUint::from(v))
        }
    }

    /// Construct from `BigUint`, demoting to `Small(u64)` whenever it fits.
    #[inline]
    pub fn from_biguint(b: BigUint) -> Self {
        match b.to_u64() {
            Some(v) => Self::Small(v),
            None => Self::Big(b),
        }
    }

    /// Decode directly from `ExprHot` `LitNat` layout (`a = low32`, `b = high32`,
    /// `c == 0` => inline `u64`, else `c - 1` => index in `cold_bignats`).
    #[inline]
    pub fn from_lit_parts(a: u32, b: u32, c: u32, cold_bignats: &[BigUint]) -> Self {
        if c == 0 {
            Self::Small((a as u64) | ((b as u64) << 32))
        } else {
            Self::from_biguint(cold_bignats[(c - 1) as usize].clone())
        }
    }

    /// Parse an ASCII decimal byte slice (e.g. `b"0"`, `b"18446744073709551616"`).
    ///
    /// Returns `None` on empty input or any non-ASCII-digit byte.
    /// Fast-paths all `<= 19`-digit values in a single `u64` register with zero overflow checks,
    /// handles 20-digit boundary against `u64::MAX`, and chunks longer inputs by `10^19`.
    pub fn from_decimal_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.is_empty() {
            return None;
        }

        // Skip leading ASCII zeros; if all bytes were '0', return 0.
        let mut start = 0usize;
        while start < bytes.len() && bytes[start] == b'0' {
            start += 1;
        }
        if start == bytes.len() {
            return Some(Self::ZERO);
        }

        let trimmed = &bytes[start..];
        let len = trimmed.len();

        // <= 19 digits: strictly < 10^19 < u64::MAX, cannot overflow u64.
        if len <= 19 {
            let mut acc: u64 = 0;
            for &b in trimmed {
                let d = b.wrapping_sub(b'0');
                if d > 9 {
                    return None;
                }
                acc = acc * 10 + d as u64;
            }
            return Some(Self::Small(acc));
        }

        // Exactly 20 digits: may fit in u64 (up to 18_446_744_073_709_551_615).
        if len == 20 {
            let mut acc: u64 = 0;
            for &b in &trimmed[..19] {
                let d = b.wrapping_sub(b'0');
                if d > 9 {
                    return None;
                }
                acc = acc * 10 + d as u64;
            }
            let last = trimmed[19].wrapping_sub(b'0');
            if last > 9 {
                return None;
            }
            return match acc.checked_mul(10).and_then(|v| v.checked_add(last as u64)) {
                Some(v) => Some(Self::Small(v)),
                None => Some(Self::Big(BigUint::from(acc) * 10u64 + (last as u64))),
            };
        }

        // > 20 significant digits: guaranteed > u64::MAX. Accumulate in 19-digit u64 chunks.
        const POW10_19: u64 = 10_000_000_000_000_000_000;
        let mut chunks = trimmed.chunks(19);
        let first = chunks.next().unwrap();
        let mut first_val: u64 = 0;
        for &b in first {
            let d = b.wrapping_sub(b'0');
            if d > 9 {
                return None;
            }
            first_val = first_val * 10 + d as u64;
        }
        let mut big = BigUint::from(first_val);

        for chunk in chunks {
            let mut chunk_val: u64 = 0;
            for &b in chunk {
                let d = b.wrapping_sub(b'0');
                if d > 9 {
                    return None;
                }
                chunk_val = chunk_val * 10 + d as u64;
            }
            let mul = if chunk.len() == 19 {
                POW10_19
            } else {
                10u64.pow(chunk.len() as u32)
            };
            big = big * mul + chunk_val;
        }

        debug_assert!(big.to_u64().is_none());
        Some(Self::Big(big))
    }

    #[inline(always)]
    pub const fn is_zero(&self) -> bool {
        matches!(self, Self::Small(0))
    }

    #[inline(always)]
    pub const fn is_one(&self) -> bool {
        matches!(self, Self::Small(1))
    }

    #[inline(always)]
    pub const fn is_small(&self) -> bool {
        matches!(self, Self::Small(_))
    }

    #[inline(always)]
    pub const fn to_u64(&self) -> Option<u64> {
        match self {
            Self::Small(v) => Some(*v),
            Self::Big(_) => None,
        }
    }

    #[inline]
    pub fn to_u128(&self) -> Option<u128> {
        match self {
            Self::Small(v) => Some(*v as u128),
            Self::Big(b) => b.to_u128(),
        }
    }

    #[inline(always)]
    pub const fn to_u32_parts(&self) -> Option<(u32, u32)> {
        match self {
            Self::Small(v) => Some((*v as u32, (*v >> 32) as u32)),
            Self::Big(_) => None,
        }
    }

    #[inline]
    pub fn to_biguint(&self) -> BigUint {
        match self {
            Self::Small(v) => BigUint::from(*v),
            Self::Big(b) => b.clone(),
        }
    }

    #[inline]
    pub fn into_biguint(self) -> BigUint {
        match self {
            Self::Small(v) => BigUint::from(v),
            Self::Big(b) => b,
        }
    }

    /// Number of bits required to represent `self` (`0` for `0`).
    #[inline]
    pub fn bit_len(&self) -> u64 {
        match self {
            Self::Small(v) => (64 - v.leading_zeros()) as u64,
            Self::Big(b) => b.bits(),
        }
    }

    /// `Nat.succ n = n + 1`.
    #[inline]
    pub fn succ(&self) -> Self {
        match self {
            Self::Small(a) => match a.checked_add(1) {
                Some(s) => Self::Small(s),
                None => Self::Big(BigUint::from(u64::MAX as u128 + 1)),
            },
            Self::Big(a) => Self::Big(a + 1u64),
        }
    }

    /// `Nat.pred n = max(0, n - 1)` (saturates at `0`, demotes `2^64 - 1` to `Small(u64::MAX)`).
    #[inline]
    pub fn pred(&self) -> Self {
        match self {
            Self::Small(a) => Self::Small(a.saturating_sub(1)),
            Self::Big(a) => Self::from_biguint(a - 1u64),
        }
    }

    /// `Nat.add a b = a + b`.
    #[inline]
    pub fn add(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Small(a), Self::Small(b)) => match a.checked_add(*b) {
                Some(s) => Self::Small(s),
                None => Self::Big(BigUint::from(*a as u128 + *b as u128)),
            },
            (Self::Small(0), Self::Big(b)) => Self::Big(b.clone()),
            (Self::Big(a), Self::Small(0)) => Self::Big(a.clone()),
            (Self::Small(a), Self::Big(b)) => Self::Big(b + *a),
            (Self::Big(a), Self::Small(b)) => Self::Big(a + *b),
            (Self::Big(a), Self::Big(b)) => Self::Big(a + b),
        }
    }

    /// `Nat.sub a b = max(0, a - b)` (truncating subtraction).
    #[inline]
    pub fn sub(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Small(a), Self::Small(b)) => Self::Small(a.saturating_sub(*b)),
            // Canonical invariant: Small <= u64::MAX < Big, so Small - Big == 0.
            (Self::Small(_), Self::Big(_)) => Self::ZERO,
            (Self::Big(a), Self::Small(0)) => Self::Big(a.clone()),
            (Self::Big(a), Self::Small(b)) => Self::from_biguint(a - *b),
            (Self::Big(a), Self::Big(b)) => {
                if a <= b {
                    Self::ZERO
                } else {
                    Self::from_biguint(a - b)
                }
            }
        }
    }

    /// `Nat.mul a b = a * b`.
    #[inline]
    pub fn mul(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Small(a), Self::Small(b)) => {
                let prod = (*a as u128) * (*b as u128);
                if prod <= u64::MAX as u128 {
                    Self::Small(prod as u64)
                } else {
                    Self::Big(BigUint::from(prod))
                }
            }
            (Self::Small(0), Self::Big(_)) | (Self::Big(_), Self::Small(0)) => Self::ZERO,
            (Self::Small(1), Self::Big(b)) => Self::Big(b.clone()),
            (Self::Big(a), Self::Small(1)) => Self::Big(a.clone()),
            (Self::Small(a), Self::Big(b)) => Self::Big(b * *a),
            (Self::Big(a), Self::Small(b)) => Self::Big(a * *b),
            (Self::Big(a), Self::Big(b)) => Self::Big(a * b),
        }
    }

    /// `Nat.div a b`: Euclidean quotient with Lean 4's total rule `a / 0 = 0`.
    #[inline]
    pub fn div(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Small(_), Self::Small(0)) | (Self::Big(_), Self::Small(0)) => Self::ZERO,
            (Self::Small(a), Self::Small(b)) => Self::Small(*a / *b),
            // Canonical invariant: Small < Big, so Small / Big == 0.
            (Self::Small(_), Self::Big(_)) => Self::ZERO,
            (Self::Big(a), Self::Small(1)) => Self::Big(a.clone()),
            (Self::Big(a), Self::Small(b)) => Self::from_biguint(a / *b),
            (Self::Big(a), Self::Big(b)) => {
                if a < b {
                    Self::ZERO
                } else {
                    Self::from_biguint(a / b)
                }
            }
        }
    }

    /// `Nat.mod a b`: Euclidean remainder with Lean 4's total rule `a % 0 = a`.
    #[inline]
    pub fn mod_(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Small(a), Self::Small(0)) => Self::Small(*a),
            (Self::Big(a), Self::Small(0)) => Self::Big(a.clone()),
            (Self::Small(a), Self::Small(b)) => Self::Small(*a % *b),
            // Canonical invariant: Small < Big, so Small % Big == Small.
            (Self::Small(a), Self::Big(_)) => Self::Small(*a),
            (Self::Big(_), Self::Small(1)) => Self::ZERO,
            (Self::Big(a), Self::Small(b)) => Self::from_biguint(a % *b),
            (Self::Big(a), Self::Big(b)) => {
                if a < b {
                    Self::Big(a.clone())
                } else {
                    Self::from_biguint(a % b)
                }
            }
        }
    }

    /// Checked `Nat.pow self exp` matching Lean 4 C++ kernel `nat_pow`:
    /// - `a ^ 0 = 1` (including `0 ^ 0 = 1`)
    /// - `0 ^ e = 0` for all `e >= 1` (even huge `Big` exponents)
    /// - `1 ^ e = 1` for all `e` (even huge `Big` exponents)
    /// - For `self >= 2`, returns `None` if `exp > u32::MAX` (prevents OOM DoS in kernel).
    pub fn checked_pow(&self, exp: &Self) -> Option<Self> {
        if exp.is_zero() {
            return Some(Self::ONE);
        }
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        if self.is_one() {
            return Some(Self::ONE);
        }
        if exp.is_one() {
            return Some(self.clone());
        }

        let e_u64 = exp.to_u64()?;
        let e = u32::try_from(e_u64).ok()?;

        match self {
            Self::Small(a) => {
                if *a == 2 && e < 64 {
                    return Some(Self::Small(1u64 << e));
                }
                if let Some(res) = a.checked_pow(e) {
                    return Some(Self::Small(res));
                }
                let big = BigUint::from(*a).pow(e);
                debug_assert!(big.to_u64().is_none());
                Some(Self::Big(big))
            }
            Self::Big(a) => {
                let big = a.pow(e);
                debug_assert!(big.to_u64().is_none());
                Some(Self::Big(big))
            }
        }
    }

    /// `Nat.pow self exp`.
    ///
    /// Panics if `self >= 2` and `exp > u32::MAX` (use [`Self::checked_pow`] in kernel WHNF).
    #[inline]
    pub fn pow(&self, exp: &Self) -> Self {
        self.checked_pow(exp)
            .expect("NatVal::pow: exponent exceeds u32::MAX for base >= 2")
    }

    /// `Nat.gcd a b`: register-level Binary GCD (Stein's algorithm) for `u64`,
    /// single-step Euclidean reduction to `u64` for mixed `Big`/`Small`,
    /// and Euclidean loop with instant `u64` drop-in for `Big`/`Big`.
    pub fn gcd(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Small(a), Self::Small(b)) => Self::Small(gcd_u64(*a, *b)),
            (Self::Small(0), Self::Big(b)) => Self::Big(b.clone()),
            (Self::Big(a), Self::Small(0)) => Self::Big(a.clone()),
            (Self::Small(a), Self::Big(b)) => {
                let r = (b % *a).to_u64().expect("remainder < u64 fits in u64");
                Self::Small(gcd_u64(*a, r))
            }
            (Self::Big(a), Self::Small(b)) => {
                let r = (a % *b).to_u64().expect("remainder < u64 fits in u64");
                Self::Small(gcd_u64(*b, r))
            }
            (Self::Big(a), Self::Big(b)) => {
                let mut x = a.clone();
                let mut y = b.clone();
                while !y.is_zero() {
                    if let (Some(xu), Some(yu)) = (x.to_u64(), y.to_u64()) {
                        return Self::Small(gcd_u64(xu, yu));
                    }
                    let r = &x % &y;
                    x = y;
                    y = r;
                }
                Self::from_biguint(x)
            }
        }
    }

    /// `Nat.beq a b` (`a == b`).
    #[inline(always)]
    pub fn beq(&self, rhs: &Self) -> bool {
        self == rhs
    }

    /// `Nat.ble a b` (`a <= b`).
    #[inline(always)]
    pub fn ble(&self, rhs: &Self) -> bool {
        self <= rhs
    }

    /// `Nat.land a b` (bitwise AND).
    ///
    /// Fast-paths `Small & Big` by masking only the least-significant 64-bit digit of `Big`
    /// with zero heap allocation!
    #[inline]
    pub fn land(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Small(a), Self::Small(b)) => Self::Small(*a & *b),
            (Self::Small(a), Self::Big(b)) | (Self::Big(b), Self::Small(a)) => {
                let lo = b.iter_u64_digits().next().unwrap_or(0);
                Self::Small(*a & lo)
            }
            (Self::Big(a), Self::Big(b)) => Self::from_biguint(a & b),
        }
    }

    /// `Nat.lor a b` (bitwise OR).
    #[inline]
    pub fn lor(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Small(a), Self::Small(b)) => Self::Small(*a | *b),
            (Self::Small(0), Self::Big(b)) | (Self::Big(b), Self::Small(0)) => {
                Self::Big(b.clone())
            }
            (Self::Small(a), Self::Big(b)) | (Self::Big(b), Self::Small(a)) => {
                Self::Big(b | &BigUint::from(*a))
            }
            (Self::Big(a), Self::Big(b)) => Self::Big(a | b),
        }
    }

    /// `Nat.xor a b` (bitwise XOR).
    #[inline]
    pub fn xor(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Small(a), Self::Small(b)) => Self::Small(*a ^ *b),
            (Self::Small(0), Self::Big(b)) | (Self::Big(b), Self::Small(0)) => {
                Self::Big(b.clone())
            }
            // Big has at least one bit at position >= 64; XOR with Small leaves all bits >= 64 intact.
            (Self::Small(a), Self::Big(b)) | (Self::Big(b), Self::Small(a)) => {
                Self::Big(b ^ &BigUint::from(*a))
            }
            (Self::Big(a), Self::Big(b)) => Self::from_biguint(a ^ b),
        }
    }

    /// Checked `Nat.shiftLeft self rhs` matching Lean 4 C++ kernel `nat_shiftl`:
    /// - `0 << anything = 0` (even for huge `Big` shifts)
    /// - `a << 0 = a`
    /// - For `self > 0`, returns `None` if `rhs > u32::MAX` (prevents OOM DoS in kernel).
    pub fn checked_shift_left(&self, rhs: &Self) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        if rhs.is_zero() {
            return Some(self.clone());
        }
        let s_u64 = rhs.to_u64()?;
        let s_u32 = u32::try_from(s_u64).ok()?;

        match self {
            Self::Small(a) => {
                if s_u32 < 64 && a.leading_zeros() >= s_u32 {
                    Some(Self::Small(*a << s_u32))
                } else {
                    let big = BigUint::from(*a) << (s_u32 as usize);
                    debug_assert!(big.to_u64().is_none());
                    Some(Self::Big(big))
                }
            }
            Self::Big(a) => {
                let big = a << (s_u32 as usize);
                debug_assert!(big.to_u64().is_none());
                Some(Self::Big(big))
            }
        }
    }

    /// `Nat.shiftLeft self rhs`.
    ///
    /// Panics if `self > 0` and `rhs > u32::MAX` (use [`Self::checked_shift_left`] in kernel WHNF).
    #[inline]
    pub fn shift_left(&self, rhs: &Self) -> Self {
        self.checked_shift_left(rhs)
            .expect("NatVal::shift_left: shift amount exceeds u32::MAX for non-zero value")
    }

    /// `Nat.shiftRight self rhs` (logical right shift; never panics on `rhs >= 64` or `Big`).
    #[inline]
    pub fn shift_right(&self, rhs: &Self) -> Self {
        if rhs.is_zero() {
            return self.clone();
        }
        match (self, rhs) {
            (Self::Small(a), Self::Small(s)) => {
                if *s >= 64 {
                    Self::ZERO
                } else {
                    Self::Small(*a >> *s)
                }
            }
            (Self::Small(_), Self::Big(_)) => Self::ZERO,
            (Self::Big(a), Self::Small(s)) => {
                if *s >= a.bits() {
                    Self::ZERO
                } else {
                    Self::from_biguint(a >> (*s as usize))
                }
            }
            // BigUint::bits() returns u64, and rhs > u64::MAX >= a.bits(), so shift yields 0.
            (Self::Big(_), Self::Big(_)) => Self::ZERO,
        }
    }
}

/// Binary GCD (Stein's algorithm) on `u64` registers — zero division instructions.
#[inline]
pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

impl PartialEq for NatVal {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a == b,
            (Self::Big(a), Self::Big(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for NatVal {}

impl PartialOrd for NatVal {
    #[inline(always)]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for NatVal {
    #[inline(always)]
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a.cmp(b),
            (Self::Small(_), Self::Big(_)) => Ordering::Less,
            (Self::Big(_), Self::Small(_)) => Ordering::Greater,
            (Self::Big(a), Self::Big(b)) => a.cmp(b),
        }
    }
}

impl Hash for NatVal {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Self::Small(v) => {
                0u8.hash(state);
                v.hash(state);
            }
            Self::Big(b) => {
                1u8.hash(state);
                b.hash(state);
            }
        }
    }
}

impl fmt::Display for NatVal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Small(v) => write!(f, "{v}"),
            Self::Big(b) => write!(f, "{b}"),
        }
    }
}

impl From<u64> for NatVal {
    #[inline(always)]
    fn from(v: u64) -> Self {
        Self::Small(v)
    }
}

impl From<u128> for NatVal {
    #[inline]
    fn from(v: u128) -> Self {
        Self::from_u128(v)
    }
}

impl From<BigUint> for NatVal {
    #[inline]
    fn from(b: BigUint) -> Self {
        Self::from_biguint(b)
    }
}

// ============================================================================
// Unit Tests (25 cases covering 0, 1, u64::MAX, BigUint overflow/demotion,
// div/mod by 0, pow/shift bounds, bitwise ops, GCD, and decimal parsing)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn n(v: u64) -> NatVal {
        NatVal::Small(v)
    }

    fn n128(v: u128) -> NatVal {
        NatVal::from_u128(v)
    }

    fn dec(s: &str) -> NatVal {
        NatVal::from_decimal_bytes(s.as_bytes()).expect("valid decimal")
    }

    #[test]
    fn test_01_canonical_invariant_and_conversions() {
        let max = n(u64::MAX);
        assert!(max.is_small());
        assert_eq!(max.to_u64(), Some(u64::MAX));
        assert_eq!(max.to_u32_parts(), Some((u32::MAX, u32::MAX)));

        let max_from_big = NatVal::from_biguint(BigUint::from(u64::MAX));
        assert!(max_from_big.is_small());
        assert_eq!(max_from_big, max);

        let two64 = n128(1u128 << 64);
        assert!(!two64.is_small());
        assert_eq!(two64.to_u64(), None);
        assert_eq!(two64.to_u128(), Some(1u128 << 64));
        assert_eq!(two64.bit_len(), 65);
        assert_eq!(NatVal::ZERO.bit_len(), 0);
        assert_eq!(NatVal::ONE.bit_len(), 1);
    }

    #[test]
    fn test_02_succ_and_pred_boundaries() {
        assert_eq!(NatVal::ZERO.pred(), NatVal::ZERO);
        assert_eq!(NatVal::ZERO.succ(), NatVal::ONE);
        assert_eq!(NatVal::ONE.pred(), NatVal::ZERO);

        let max = n(u64::MAX);
        let two64 = max.succ();
        assert!(!two64.is_small());
        assert_eq!(two64, n128(u64::MAX as u128 + 1));

        // Demotion back to Small(u64::MAX)
        let back = two64.pred();
        assert!(back.is_small());
        assert_eq!(back, max);

        // Big succ stays Big
        let two64_plus_1 = two64.succ();
        assert!(!two64_plus_1.is_small());
        assert_eq!(two64_plus_1.pred(), two64);
    }

    #[test]
    fn test_03_add_small_and_overflow_to_big() {
        assert_eq!(n(0).add(&n(0)), n(0));
        assert_eq!(n(123).add(&n(456)), n(579));
        assert_eq!(n(u64::MAX).add(&n(0)), n(u64::MAX));

        // Overflow u64::MAX + 1 -> 2^64 (Big)
        let r1 = n(u64::MAX).add(&n(1));
        assert!(!r1.is_small());
        assert_eq!(r1, n128(1u128 << 64));

        // u64::MAX + u64::MAX = 2^65 - 2
        let r2 = n(u64::MAX).add(&n(u64::MAX));
        assert_eq!(r2, n128((u64::MAX as u128) * 2));

        // Mixed Small/Big and Big/Big
        assert_eq!(r1.add(&n(0)), r1);
        assert_eq!(n(0).add(&r1), r1);
        assert_eq!(n(5).add(&r1), n128((1u128 << 64) + 5));
        assert_eq!(r1.add(&r1), n128(1u128 << 65));
    }

    #[test]
    fn test_04_sub_truncating_and_demotion() {
        assert_eq!(n(0).sub(&n(0)), n(0));
        assert_eq!(n(0).sub(&n(1)), n(0));
        assert_eq!(n(5).sub(&n(10)), n(0));
        assert_eq!(n(10).sub(&n(3)), n(7));
        assert_eq!(n(u64::MAX).sub(&n(u64::MAX)), n(0));

        let two64 = n128(1u128 << 64);
        let two64_plus_5 = n128((1u128 << 64) + 5);

        // Small - Big == 0 always
        assert_eq!(n(u64::MAX).sub(&two64), n(0));

        // Big - Small demoting to Small
        let d1 = two64.sub(&n(1));
        assert!(d1.is_small());
        assert_eq!(d1, n(u64::MAX));

        // Big - Big demoting to Small
        let d2 = two64_plus_5.sub(&two64);
        assert!(d2.is_small());
        assert_eq!(d2, n(5));

        // Big - bigger Big == 0
        assert_eq!(two64.sub(&two64_plus_5), n(0));
        assert_eq!(two64.sub(&two64), n(0));
    }

    #[test]
    fn test_05_mul_small_overflow_and_zero_identities() {
        assert_eq!(n(0).mul(&n(u64::MAX)), n(0));
        assert_eq!(n(u64::MAX).mul(&n(0)), n(0));
        assert_eq!(n(1).mul(&n(u64::MAX)), n(u64::MAX));
        assert_eq!(n(1u64 << 32).mul(&n((1u64 << 32) - 1)), n((1u64 << 32) * ((1u64 << 32) - 1)));

        // Exact overflow boundary: 2^32 * 2^32 = 2^64 (Big)
        let r = n(1u64 << 32).mul(&n(1u64 << 32));
        assert!(!r.is_small());
        assert_eq!(r, n128(1u128 << 64));

        // u64::MAX * u64::MAX
        let sq = n(u64::MAX).mul(&n(u64::MAX));
        assert_eq!(sq, n128((u64::MAX as u128) * (u64::MAX as u128)));

        // Big * 0 == 0, Big * 1 == Big, Big * Big
        assert_eq!(r.mul(&n(0)), n(0));
        assert_eq!(n(0).mul(&r), n(0));
        assert_eq!(r.mul(&n(1)), r);
        assert_eq!(n(1).mul(&r), r);
        assert_eq!(r.mul(&r), dec("340282366920938463463374607431768211456")); // 2^128
    }

    #[test]
    fn test_06_div_by_zero_returns_zero() {
        assert_eq!(n(0).div(&n(0)), n(0));
        assert_eq!(n(1).div(&n(0)), n(0));
        assert_eq!(n(u64::MAX).div(&n(0)), n(0));

        let big = dec("123456789012345678901234567890");
        assert_eq!(big.div(&n(0)), n(0));
    }

    #[test]
    fn test_07_mod_by_zero_returns_dividend() {
        assert_eq!(n(0).mod_(&n(0)), n(0));
        assert_eq!(n(42).mod_(&n(0)), n(42));
        assert_eq!(n(u64::MAX).mod_(&n(0)), n(u64::MAX));

        let big = dec("9999999999999999999999999999999");
        assert_eq!(big.mod_(&n(0)), big);
    }

    #[test]
    fn test_08_div_and_mod_euclidean_identity() {
        let two64 = n128(1u128 << 64);
        let big_a = dec("340282366920938463463374607431768211457"); // 2^128 + 1
        let big_b = dec("18446744073709551619"); // 2^64 + 3

        let pairs = [
            (n(0), n(5)),
            (n(17), n(5)),
            (n(u64::MAX), n(1)),
            (n(u64::MAX), n(u64::MAX)),
            (n(42), two64.clone()),
            (two64.clone(), n(2)),
            (two64.clone(), n(3)),
            (big_a.clone(), n(0)),
            (big_a.clone(), n(1)),
            (big_a.clone(), n(97)),
            (big_a.clone(), big_b.clone()),
            (big_b.clone(), big_a.clone()),
        ];

        for (a, b) in pairs {
            let q = a.div(&b);
            let r = a.mod_(&b);
            // Lean 4 fundamental theorem `Nat.div_add_mod`: b * (a / b) + a % b = a (even when b = 0!)
            assert_eq!(b.mul(&q).add(&r), a, "div_add_mod failed for {a}, {b}");
            if !b.is_zero() {
                assert!(r < b, "remainder must be < divisor for {a}, {b}");
            }
        }

        // Verify demotion on Big / Small: 2^64 / 2 = 2^63 (Small)
        let half = two64.div(&n(2));
        assert!(half.is_small());
        assert_eq!(half, n(1u64 << 63));
    }

    #[test]
    fn test_09_pow_zero_one_and_overflow() {
        // 0 ^ 0 == 1 in Lean 4!
        assert_eq!(n(0).pow(&n(0)), n(1));
        assert_eq!(n(1).pow(&n(0)), n(1));
        assert_eq!(n(u64::MAX).pow(&n(0)), n(1));

        // 0 ^ k == 0 for k >= 1, even huge Big exponent
        let huge = dec("999999999999999999999999999999999999999999");
        assert_eq!(n(0).pow(&n(1)), n(0));
        assert_eq!(n(0).pow(&huge), n(0));

        // 1 ^ k == 1 for any k, even huge Big exponent
        assert_eq!(n(1).pow(&huge), n(1));

        // Powers of 2 across u64 boundary
        assert_eq!(n(2).pow(&n(63)), n(1u64 << 63));
        assert!(n(2).pow(&n(63)).is_small());
        let p64 = n(2).pow(&n(64));
        assert!(!p64.is_small());
        assert_eq!(p64, n128(1u128 << 64));

        // 3 ^ 40 fits in u64; 3 ^ 41 overflows u64 into Big
        assert!(n(3).pow(&n(40)).is_small());
        let p3_41 = n(3).pow(&n(41));
        assert!(!p3_41.is_small());
        assert_eq!(p3_41, n(3).pow(&n(40)).mul(&n(3)));

        // Big ^ 2
        assert_eq!(p64.pow(&n(2)), n(2).pow(&n(128)));

        // checked_pow rejects > u32::MAX for base >= 2 (kernel DoS guard)
        assert_eq!(n(2).checked_pow(&n(u32::MAX as u64 + 1)), None);
        assert_eq!(n(2).checked_pow(&huge), None);
    }

    #[test]
    fn test_10_gcd_small_mixed_and_big() {
        assert_eq!(n(0).gcd(&n(0)), n(0));
        assert_eq!(n(0).gcd(&n(17)), n(17));
        assert_eq!(n(17).gcd(&n(0)), n(17));
        assert_eq!(n(48).gcd(&n(18)), n(6));
        assert_eq!(n(18).gcd(&n(48)), n(6));
        assert_eq!(n(17).gcd(&n(31)), n(1));
        assert_eq!(n(u64::MAX).gcd(&n(u64::MAX)), n(u64::MAX));
        assert_eq!(n(u64::MAX).gcd(&n(u64::MAX - 1)), n(1));

        // Big with 0
        let big = n(2).pow(&n(100));
        assert_eq!(big.gcd(&n(0)), big);
        assert_eq!(n(0).gcd(&big), big);

        // Mixed Big & Small
        assert_eq!(big.gcd(&n(1u64 << 40)), n(1u64 << 40));
        assert_eq!(n(1u64 << 40).gcd(&big), n(1u64 << 40));
        assert_eq!(big.add(&n(1)).gcd(&n(2)), n(1));

        // Big & Big: gcd(6 * 2^80, 9 * 2^70) = 3 * 2^70 (still Big!)
        let g1 = n(6).mul(&n(2).pow(&n(80)));
        let g2 = n(9).mul(&n(2).pow(&n(70)));
        let expected_big = n(3).mul(&n(2).pow(&n(70)));
        assert_eq!(g1.gcd(&g2), expected_big);

        // Big & Big demoting to Small:
        // 2^80 ≡ 6 (mod 10), so 2^80 + 9 ≡ 5 (mod 10) and 2^80 + 19 ≡ 5 (mod 10);
        // difference is 10, both odd and divisible by 5 => gcd == 5!
        let h1 = n(2).pow(&n(80)).add(&n(9));
        let h2 = n(2).pow(&n(80)).add(&n(19));
        let res = h1.gcd(&h2);
        assert!(res.is_small());
        assert_eq!(res, n(5));
    }

    #[test]
    fn test_11_beq_and_ble_total_order() {
        let vals = [
            n(0),
            n(1),
            n(42),
            n(u64::MAX - 1),
            n(u64::MAX),
            n128(1u128 << 64),
            n128((1u128 << 64) + 1),
            n(2).pow(&n(128)),
        ];

        for (i, a) in vals.iter().enumerate() {
            for (j, b) in vals.iter().enumerate() {
                assert_eq!(a.beq(b), i == j);
                assert_eq!(a.ble(b), i <= j);
            }
        }
    }

    #[test]
    fn test_12_bitwise_land_small_mixed_big() {
        assert_eq!(n(0b1100).land(&n(0b1010)), n(0b1000));
        assert_eq!(n(u64::MAX).land(&n(0)), n(0));
        assert_eq!(n(u64::MAX).land(&n(u64::MAX)), n(u64::MAX));

        // Small & Big: zero-alloc low-64 fast path
        let big = n128((0xDEAD_BEEFu128 << 64) | 0xF0F0_1234u128);
        assert_eq!(n(0xFFFF_00FF).land(&big), n(0xF0F0_0034));
        assert_eq!(big.land(&n(0xFFFF_00FF)), n(0xF0F0_0034));

        // Big & Big demoting to Small
        let b1 = n128((1u128 << 64) | 0xAA);
        let b2 = n128((2u128 << 64) | 0xFF);
        let r = b1.land(&b2);
        assert!(r.is_small());
        assert_eq!(r, n(0xAA));

        // Big & Big staying Big
        let b3 = n128((3u128 << 64) | 0x0F);
        let r2 = b1.land(&b3);
        assert!(!r2.is_small());
        assert_eq!(r2, n128((1u128 << 64) | 0x0A));
    }

    #[test]
    fn test_13_bitwise_lor_small_mixed_big() {
        assert_eq!(n(0b1100).lor(&n(0b1010)), n(0b1110));
        assert_eq!(n(0).lor(&n(u64::MAX)), n(u64::MAX));

        let two64 = n128(1u128 << 64);
        assert_eq!(two64.lor(&n(0)), two64);
        assert_eq!(n(0).lor(&two64), two64);
        assert_eq!(two64.lor(&n(0x1234)), n128((1u128 << 64) | 0x1234));
        assert_eq!(n(0x1234).lor(&two64), n128((1u128 << 64) | 0x1234));
        assert_eq!(two64.lor(&n128(2u128 << 64)), n128(3u128 << 64));
    }

    #[test]
    fn test_14_bitwise_xor_small_mixed_big_and_demotion() {
        assert_eq!(n(0b1100).xor(&n(0b1010)), n(0b0110));
        assert_eq!(n(u64::MAX).xor(&n(u64::MAX)), n(0));

        let b1 = n128((1u128 << 64) | 0xF0);
        let b2 = n128((1u128 << 64) | 0x0F);

        // Mixed Big ^ Small always stays Big
        let m = b1.xor(&n(0xFF));
        assert!(!m.is_small());
        assert_eq!(m, b2);
        assert_eq!(n(0xFF).xor(&b1), b2);

        // Big ^ Big cancelling top bit MUST demote to Small!
        let d = b1.xor(&b2);
        assert!(d.is_small());
        assert_eq!(d, n(0xFF));

        // Big ^ same Big == 0 (Small)
        let z = b1.xor(&b1);
        assert!(z.is_small());
        assert_eq!(z, n(0));
    }

    #[test]
    fn test_15_shift_left_boundaries_and_overflow() {
        let huge = dec("99999999999999999999999999999");
        // 0 << anything == 0
        assert_eq!(n(0).shift_left(&n(0)), n(0));
        assert_eq!(n(0).shift_left(&n(100)), n(0));
        assert_eq!(n(0).shift_left(&huge), n(0));

        // x << 0 == x
        assert_eq!(n(u64::MAX).shift_left(&n(0)), n(u64::MAX));
        assert_eq!(n128(1u128 << 64).shift_left(&n(0)), n128(1u128 << 64));

        // Exact u64 bit-width edge: 1 << 63 fits in u64; 1 << 64 overflows to Big
        let s63 = n(1).shift_left(&n(63));
        assert!(s63.is_small());
        assert_eq!(s63, n(1u64 << 63));

        let s64 = n(1).shift_left(&n(64));
        assert!(!s64.is_small());
        assert_eq!(s64, n128(1u128 << 64));

        // 3 << 62 fits in u64; 3 << 63 overflows to Big
        assert!(n(3).shift_left(&n(62)).is_small());
        assert_eq!(n(3).shift_left(&n(62)), n(3u64 << 62));
        assert!(!n(3).shift_left(&n(63)).is_small());
        assert_eq!(n(3).shift_left(&n(63)), n128(3u128 << 63));

        // u64::MAX << 1 overflows to Big
        assert_eq!(n(u64::MAX).shift_left(&n(1)), n128((u64::MAX as u128) << 1));

        // Big << 64
        assert_eq!(s64.shift_left(&n(64)), n(2).pow(&n(128)));

        // checked_shift_left DoS guard
        assert_eq!(n(1).checked_shift_left(&n(u32::MAX as u64 + 1)), None);
        assert_eq!(n(1).checked_shift_left(&huge), None);
    }

    #[test]
    fn test_16_shift_right_boundaries_and_demotion() {
        let huge = dec("99999999999999999999999999999");

        // Small >> s with s >= 64 or Big must yield 0 without panic!
        assert_eq!(n(u64::MAX).shift_right(&n(0)), n(u64::MAX));
        assert_eq!(n(u64::MAX).shift_right(&n(1)), n(u64::MAX >> 1));
        assert_eq!(n(u64::MAX).shift_right(&n(63)), n(1));
        assert_eq!(n(u64::MAX).shift_right(&n(64)), n(0));
        assert_eq!(n(u64::MAX).shift_right(&n(1000)), n(0));
        assert_eq!(n(u64::MAX).shift_right(&n(u64::MAX)), n(0));
        assert_eq!(n(u64::MAX).shift_right(&huge), n(0));

        // Big >> s demoting to Small
        let two64 = n128(1u128 << 64);
        let half = two64.shift_right(&n(1));
        assert!(half.is_small());
        assert_eq!(half, n(1u64 << 63));
        assert_eq!(two64.shift_right(&n(64)), n(1));
        assert_eq!(two64.shift_right(&n(65)), n(0));
        assert_eq!(two64.shift_right(&n(u64::MAX)), n(0));
        assert_eq!(two64.shift_right(&huge), n(0));
    }

    #[test]
    fn test_17_from_decimal_bytes_valid_edges() {
        assert_eq!(NatVal::from_decimal_bytes(b"0"), Some(n(0)));
        assert_eq!(NatVal::from_decimal_bytes(b"0000"), Some(n(0)));
        assert_eq!(NatVal::from_decimal_bytes(b"007"), Some(n(7)));
        assert_eq!(NatVal::from_decimal_bytes(b"1"), Some(n(1)));
        assert_eq!(
            NatVal::from_decimal_bytes(b"9999999999999999999"),
            Some(n(9_999_999_999_999_999_999))
        );

        // Exact u64::MAX (20 digits) -> Small
        let max = NatVal::from_decimal_bytes(b"18446744073709551615").unwrap();
        assert!(max.is_small());
        assert_eq!(max, n(u64::MAX));

        // u64::MAX + 1 (20 digits) -> Big
        let max_p1 = NatVal::from_decimal_bytes(b"18446744073709551616").unwrap();
        assert!(!max_p1.is_small());
        assert_eq!(max_p1, n128(1u128 << 64));

        // 21 digits (10^20) -> Big
        let p20 = NatVal::from_decimal_bytes(b"100000000000000000000").unwrap();
        assert!(!p20.is_small());
        assert_eq!(p20, n(10).pow(&n(20)));

        // Leading zeros + 40-digit number
        let big40 = NatVal::from_decimal_bytes(b"0001234567890123456789012345678901234567890").unwrap();
        assert_eq!(big40.to_string(), "1234567890123456789012345678901234567890");
    }

    #[test]
    fn test_18_from_decimal_bytes_invalid_inputs() {
        assert_eq!(NatVal::from_decimal_bytes(b""), None);
        assert_eq!(NatVal::from_decimal_bytes(b" "), None);
        assert_eq!(NatVal::from_decimal_bytes(b"-1"), None);
        assert_eq!(NatVal::from_decimal_bytes(b"+1"), None);
        assert_eq!(NatVal::from_decimal_bytes(b"12a34"), None);
        assert_eq!(NatVal::from_decimal_bytes(b"00a"), None);
        assert_eq!(NatVal::from_decimal_bytes(b"1844674407370955161a"), None);
        assert_eq!(NatVal::from_decimal_bytes(b"1234567890123456789012345x"), None);
        assert_eq!(NatVal::from_decimal_bytes(b"123\n"), None);
    }

    #[test]
    fn test_19_from_lit_parts_inline_and_cold_bignat() {
        let cold = vec![BigUint::from(1u128 << 64), BigUint::from(42u64)];
        // Inline u64: c == 0
        let v_inline = NatVal::from_lit_parts(0xDEAD_BEEF, 0x1234_5678, 0, &cold);
        assert_eq!(v_inline, n(0x1234_5678_DEAD_BEEF));

        // Cold BigNat: c == 1 -> cold[0] = 2^64 (stays Big)
        let v_big = NatVal::from_lit_parts(0, 0, 1, &cold);
        assert!(!v_big.is_small());
        assert_eq!(v_big, n128(1u128 << 64));

        // Cold BigNat that fits in u64: c == 2 -> cold[1] = 42 (demoted to Small)
        let v_demoted = NatVal::from_lit_parts(0, 0, 2, &cold);
        assert!(v_demoted.is_small());
        assert_eq!(v_demoted, n(42));
    }

    #[test]
    fn test_20_hash_and_eq_consistency() {
        use rustc_hash::FxHashMap;
        let mut map = FxHashMap::default();
        let a = n(u64::MAX);
        let b = n128(1u128 << 64);
        map.insert(a.clone(), "max");
        map.insert(b.clone(), "two64");

        // Reconstructed via arithmetic must hash & compare identically
        assert_eq!(map.get(&b.pred()), Some(&"max"));
        assert_eq!(map.get(&a.succ()), Some(&"two64"));
        assert_eq!(map.get(&n(2).pow(&n(64))), Some(&"two64"));
    }

    #[test]
    fn test_21_display_roundtrip_with_from_decimal_bytes() {
        let samples = [
            n(0),
            n(1),
            n(999_999),
            n(u64::MAX),
            n128(1u128 << 64),
            n(10).pow(&n(50)).sub(&n(1)),
            n(2).pow(&n(256)),
        ];
        for v in samples {
            let s = v.to_string();
            let parsed = NatVal::from_decimal_bytes(s.as_bytes()).unwrap();
            assert_eq!(parsed, v);
        }
    }

    #[test]
    fn test_22_shift_div_mul_identities_across_boundary() {
        // For all x and k: (x << k) >> k == x, x << k == x * 2^k, x >> k == x / 2^k
        let xs = [n(0), n(1), n(0xABCD_1234), n(u64::MAX), n(2).pow(&n(70)).add(&n(12345))];
        for x in &xs {
            for k in [0u64, 1, 7, 32, 63, 64, 65, 100] {
                let kv = n(k);
                let two_k = n(2).pow(&kv);
                let shl = x.shift_left(&kv);
                assert_eq!(shl, x.mul(&two_k));
                assert_eq!(shl.shift_right(&kv), *x);
                assert_eq!(x.shift_right(&kv), x.div(&two_k));
            }
        }
    }

    #[test]
    fn test_23_bitwise_de_morgan_and_identities_big() {
        let a = dec("1234567890123456789012345678901234567890");
        let b = dec("9876543210987654321098765432109876543210");
        // (a & b) + (a | b) == a + b
        assert_eq!(a.land(&b).add(&a.lor(&b)), a.add(&b));
        // (a ^ b) + 2 * (a & b) == a + b
        assert_eq!(a.xor(&b).add(&a.land(&b).mul(&n(2))), a.add(&b));
        // (a ^ b) ^ b == a
        assert_eq!(a.xor(&b).xor(&b), a);
    }

    #[test]
    fn test_24_gcd_divisibility_and_coprimality_big() {
        let a = dec("314159265358979323846264338327950288");
        let b = dec("271828182845904523536028747135266249");
        let g = a.gcd(&b);
        assert_eq!(a.mod_(&g), n(0));
        assert_eq!(b.mod_(&g), n(0));
        // (a / g) and (b / g) must be coprime!
        assert_eq!(a.div(&g).gcd(&b.div(&g)), n(1));
    }

    #[test]
    fn test_25_large_multi_chunk_decimal_parsing() {
        // 100-digit decimal string (tests 6 chunks of 19 + remainder)
        let s = "9876543210".repeat(10);
        let v = NatVal::from_decimal_bytes(s.as_bytes()).unwrap();
        assert!(!v.is_small());
        assert_eq!(v.to_string(), s);
        // Verify arithmetic on 100-digit value: (v + 1) - 1 == v
        assert_eq!(v.succ().pred(), v);
    }
}
