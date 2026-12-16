//! Black-box boundary & regression tests for `fast_lean_kernel::kernel::level`
//! and `fast_lean_kernel::kernel::nat_fast`.

use std::cmp::Ordering;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use fast_lean_kernel::kernel::level::{Levels, U as LId};
use fast_lean_kernel::kernel::nat_fast::{gcd_u64, NatVal};
use num_bigint::BigUint;

fn nat(v: u64) -> NatVal {
    NatVal::from_u64(v)
}

fn nat128(v: u128) -> NatVal {
    NatVal::from_u128(v)
}

fn dec(s: &str) -> NatVal {
    NatVal::from_decimal_bytes(s.as_bytes()).expect("valid decimal literal")
}

fn hash_of<T: Hash>(val: &T) -> u64 {
    let mut h = DefaultHasher::new();
    val.hash(&mut h);
    h.finish()
}

// ============================================================================
// NatVal Boundary Tests
// ============================================================================

#[test]
fn nat_u64_max_promotion_to_big_across_ops() {
    let max = nat(u64::MAX);
    assert!(max.is_small());
    assert!(!max.is_zero());
    assert!(!max.is_one());
    assert_eq!(max.to_u64(), Some(u64::MAX));
    assert_eq!(max.to_u128(), Some(u64::MAX as u128));
    assert_eq!(max.to_u32_parts(), Some((u32::MAX, u32::MAX)));
    assert_eq!(max.bit_len(), 64);

    let expected_2_64 = nat128((u64::MAX as u128) + 1);
    assert!(!expected_2_64.is_small());
    assert_eq!(expected_2_64.to_u64(), None);
    assert_eq!(expected_2_64.to_u32_parts(), None);
    assert_eq!(expected_2_64.to_u128(), Some(1u128 << 64));
    assert_eq!(expected_2_64.bit_len(), 65);

    // succ(u64::MAX) -> Big(2^64)
    let from_succ = max.succ();
    assert!(!from_succ.is_small());
    assert_eq!(from_succ, expected_2_64);

    // add(u64::MAX, 1) -> Big(2^64)
    let from_add = max.add(&NatVal::ONE);
    assert!(!from_add.is_small());
    assert_eq!(from_add, expected_2_64);

    // mul(2^32, 2^32 - 1) stays Small; mul(2^32, 2^32) -> Big(2^64)
    let two32 = nat(1u64 << 32);
    let below = two32.mul(&nat((1u64 << 32) - 1));
    assert!(below.is_small());
    let from_mul = two32.mul(&two32);
    assert!(!from_mul.is_small());
    assert_eq!(from_mul, expected_2_64);

    // pow(2, 63) stays Small; pow(2, 64) -> Big(2^64)
    let p63 = nat(2).pow(&nat(63));
    assert!(p63.is_small());
    assert_eq!(p63, nat(1u64 << 63));
    let from_pow = nat(2).pow(&nat(64));
    assert!(!from_pow.is_small());
    assert_eq!(from_pow, expected_2_64);

    // shift_left(1, 63) stays Small; shift_left(1, 64) -> Big(2^64)
    let shl63 = NatVal::ONE.shift_left(&nat(63));
    assert!(shl63.is_small());
    let from_shl = NatVal::ONE.shift_left(&nat(64));
    assert!(!from_shl.is_small());
    assert_eq!(from_shl, expected_2_64);

    // Decimal boundary: 18446744073709551615 (Small) vs 18446744073709551616 (Big)
    let dec_max = dec("18446744073709551615");
    assert!(dec_max.is_small());
    assert_eq!(dec_max, max);
    let dec_max_p1 = dec("18446744073709551616");
    assert!(!dec_max_p1.is_small());
    assert_eq!(dec_max_p1, expected_2_64);
}

#[test]
fn nat_demotion_back_to_small_on_sub_div_mod_xor_shift_right_and_more() {
    let max = nat(u64::MAX);
    let two64 = nat128(1u128 << 64);
    let two64_plus_42 = nat128((1u128 << 64) + 42);

    // pred(2^64) -> Small(u64::MAX)
    let pred_res = two64.pred();
    assert!(pred_res.is_small());
    assert_eq!(pred_res, max);

    // sub: Big - Small and Big - Big demote to Small when <= u64::MAX
    let sub_small = two64.sub(&NatVal::ONE);
    assert!(sub_small.is_small());
    assert_eq!(sub_small, max);

    let sub_big = two64_plus_42.sub(&two64);
    assert!(sub_big.is_small());
    assert_eq!(sub_big, nat(42));

    let sub_eq = two64.sub(&two64);
    assert!(sub_eq.is_small());
    assert_eq!(sub_eq, NatVal::ZERO);

    // div: Big / Small and Big / Big demote to Small when <= u64::MAX
    let div_small = two64.div(&nat(2));
    assert!(div_small.is_small());
    assert_eq!(div_small, nat(1u64 << 63));

    let div_big = two64_plus_42.div(&two64);
    assert!(div_big.is_small());
    assert_eq!(div_big, NatVal::ONE);

    let div_smaller = max.div(&two64);
    assert!(div_smaller.is_small());
    assert_eq!(div_smaller, NatVal::ZERO);

    // mod_: Big % Small and Big % Big demote to Small
    let mod_small = two64_plus_42.mod_(&nat(100));
    assert!(mod_small.is_small());
    assert_eq!(
        mod_small,
        nat((two64_plus_42.to_u128().unwrap() % 100) as u64)
    );

    let mod_big = two64_plus_42.mod_(&two64);
    assert!(mod_big.is_small());
    assert_eq!(mod_big, nat(42));

    let mod_one = two64.mod_(&NatVal::ONE);
    assert!(mod_one.is_small());
    assert_eq!(mod_one, NatVal::ZERO);

    // xor: Big ^ Big canceling high bits demotes to Small
    let b1 = nat128((1u128 << 64) | 0xA5A5_00FF);
    let b2 = nat128((1u128 << 64) | 0x5A5A_00F0);
    let xor_res = b1.xor(&b2);
    assert!(xor_res.is_small());
    assert_eq!(xor_res, nat(0xFFFF_000F));

    let xor_self = two64.xor(&two64);
    assert!(xor_self.is_small());
    assert_eq!(xor_self, NatVal::ZERO);

    // Mixed Small ^ Big stays Big
    let xor_mixed = b1.xor(&nat(0xFF));
    assert!(!xor_mixed.is_small());
    assert_eq!(xor_mixed, nat128((1u128 << 64) | 0xA5A5_0000));

    // shift_right: Big >> k demotes to Small
    let shr1 = two64.shift_right(&NatVal::ONE);
    assert!(shr1.is_small());
    assert_eq!(shr1, nat(1u64 << 63));

    let shr64 = two64.shift_right(&nat(64));
    assert!(shr64.is_small());
    assert_eq!(shr64, NatVal::ONE);

    let shr65 = two64.shift_right(&nat(65));
    assert!(shr65.is_small());
    assert_eq!(shr65, NatVal::ZERO);

    // land: Big & Big canceling high bits and Small & Big demote to Small
    let and_big = nat128((1u128 << 64) | 0xFF).land(&nat128((2u128 << 64) | 0x0F));
    assert!(and_big.is_small());
    assert_eq!(and_big, nat(0x0F));
    let and_mixed = max.land(&two64);
    assert!(and_mixed.is_small());
    assert_eq!(and_mixed, NatVal::ZERO);

    // gcd: Big & Big with small gcd demotes to Small
    let g1 = nat(2).pow(&nat(80)).add(&nat(9));
    let g2 = nat(2).pow(&nat(80)).add(&nat(19));
    let g = g1.gcd(&g2);
    assert!(g.is_small());
    assert_eq!(g, nat(5));

    // Constructors demote <= u64::MAX
    let from_big = NatVal::from_biguint(BigUint::from(u64::MAX));
    assert!(from_big.is_small());
    assert_eq!(from_big, max);

    let cold = vec![BigUint::from(42u64), BigUint::from(1u128 << 64)];
    let lit_demoted = NatVal::from_lit_parts(0, 0, 1, &cold);
    assert!(lit_demoted.is_small());
    assert_eq!(lit_demoted, nat(42));
    let lit_big = NatVal::from_lit_parts(0, 0, 2, &cold);
    assert!(!lit_big.is_small());
    assert_eq!(lit_big, two64);
}

#[test]
fn nat_total_div_mod_zero_and_truncating_sub() {
    let big = dec("340282366920938463463374607431768211457"); // 2^128 + 1
    let two64 = nat128(1u128 << 64);

    // div(x, 0) == 0
    assert_eq!(NatVal::ZERO.div(&NatVal::ZERO), NatVal::ZERO);
    assert_eq!(NatVal::ONE.div(&NatVal::ZERO), NatVal::ZERO);
    assert_eq!(nat(u64::MAX).div(&NatVal::ZERO), NatVal::ZERO);
    assert_eq!(two64.div(&NatVal::ZERO), NatVal::ZERO);
    assert_eq!(big.div(&NatVal::ZERO), NatVal::ZERO);

    // mod_(x, 0) == x
    assert_eq!(NatVal::ZERO.mod_(&NatVal::ZERO), NatVal::ZERO);
    assert_eq!(NatVal::ONE.mod_(&NatVal::ZERO), NatVal::ONE);
    assert_eq!(nat(u64::MAX).mod_(&NatVal::ZERO), nat(u64::MAX));
    assert_eq!(two64.mod_(&NatVal::ZERO), two64);
    assert_eq!(big.mod_(&NatVal::ZERO), big);

    // sub(0, x) == 0 and pred(0) == 0
    assert_eq!(NatVal::ZERO.pred(), NatVal::ZERO);
    assert_eq!(NatVal::ZERO.sub(&NatVal::ZERO), NatVal::ZERO);
    assert_eq!(NatVal::ZERO.sub(&NatVal::ONE), NatVal::ZERO);
    assert_eq!(NatVal::ZERO.sub(&nat(u64::MAX)), NatVal::ZERO);
    assert_eq!(NatVal::ZERO.sub(&two64), NatVal::ZERO);
    assert_eq!(NatVal::ZERO.sub(&big), NatVal::ZERO);
    assert_eq!(nat(u64::MAX).sub(&two64), NatVal::ZERO);
    assert_eq!(two64.sub(&big), NatVal::ZERO);

    // Euclidean identity b * (a / b) + (a % b) == a across zero and non-zero divisors
    let samples = [
        NatVal::ZERO,
        NatVal::ONE,
        nat(7),
        nat(u64::MAX),
        two64.clone(),
        big.clone(),
    ];
    for a in &samples {
        for b in &samples {
            let q = a.div(b);
            let r = a.mod_(b);
            assert_eq!(b.mul(&q).add(&r), *a);
            if !b.is_zero() {
                assert!(r < *b);
            }
        }
    }
}

#[test]
fn nat_pow_and_checked_pow_boundaries() {
    let huge = dec("99999999999999999999999999999999999999");
    let over_u32 = nat(u32::MAX as u64 + 1);

    // pow(0, 0) == 1
    assert_eq!(NatVal::ZERO.pow(&NatVal::ZERO), NatVal::ONE);
    assert_eq!(NatVal::ZERO.checked_pow(&NatVal::ZERO), Some(NatVal::ONE));

    // pow(0, k >= 1) == 0
    assert_eq!(NatVal::ZERO.pow(&NatVal::ONE), NatVal::ZERO);
    assert_eq!(NatVal::ZERO.pow(&nat(u64::MAX)), NatVal::ZERO);
    assert_eq!(NatVal::ZERO.pow(&huge), NatVal::ZERO);
    assert_eq!(NatVal::ZERO.checked_pow(&over_u32), Some(NatVal::ZERO));

    // pow(1, k) == 1 for all k including u64::MAX and Big
    assert_eq!(NatVal::ONE.pow(&NatVal::ZERO), NatVal::ONE);
    assert_eq!(NatVal::ONE.pow(&nat(u64::MAX)), NatVal::ONE);
    assert_eq!(NatVal::ONE.pow(&huge), NatVal::ONE);
    assert_eq!(NatVal::ONE.checked_pow(&nat(u64::MAX)), Some(NatVal::ONE));
    assert_eq!(NatVal::ONE.checked_pow(&huge), Some(NatVal::ONE));

    // x^0 == 1 and x^1 == x
    assert_eq!(nat(u64::MAX).pow(&NatVal::ZERO), NatVal::ONE);
    assert_eq!(huge.pow(&NatVal::ZERO), NatVal::ONE);
    assert_eq!(huge.pow(&NatVal::ONE), huge);

    // checked_pow DoS bound: base >= 2 with exp > u32::MAX -> None
    assert_eq!(nat(2).checked_pow(&over_u32), None);
    assert_eq!(nat(u64::MAX).checked_pow(&over_u32), None);
    assert_eq!(huge.checked_pow(&over_u32), None);
    assert_eq!(nat(2).checked_pow(&nat(u64::MAX)), None);
    assert_eq!(nat(2).checked_pow(&huge), None);
}

#[test]
fn nat_checked_shift_left_and_shift_right_boundaries() {
    let over_u32 = nat(u32::MAX as u64 + 1);
    let huge = dec("99999999999999999999999999999999999999");
    let two64 = nat128(1u128 << 64);

    // checked_shift_left(0, anything) == Some(Small(0))
    let z0 = NatVal::ZERO.checked_shift_left(&NatVal::ZERO);
    assert_eq!(z0, Some(NatVal::Small(0)));
    let zmax = NatVal::ZERO.checked_shift_left(&nat(u64::MAX));
    assert_eq!(zmax, Some(NatVal::Small(0)));
    assert!(zmax.unwrap().is_small());
    assert_eq!(
        NatVal::ZERO.checked_shift_left(&huge),
        Some(NatVal::Small(0))
    );

    // checked_shift_left(x > 0, > u32::MAX) == None
    assert_eq!(NatVal::ONE.checked_shift_left(&over_u32), None);
    assert_eq!(nat(u64::MAX).checked_shift_left(&over_u32), None);
    assert_eq!(two64.checked_shift_left(&over_u32), None);
    assert_eq!(NatVal::ONE.checked_shift_left(&huge), None);

    // x << 0 == x
    assert_eq!(
        nat(u64::MAX).checked_shift_left(&NatVal::ZERO),
        Some(nat(u64::MAX))
    );
    assert_eq!(two64.checked_shift_left(&NatVal::ZERO), Some(two64.clone()));

    // Bit-width edge for Small -> Big promotion
    assert!(nat(3).shift_left(&nat(62)).is_small());
    let s3_63 = nat(3).shift_left(&nat(63));
    assert!(!s3_63.is_small());
    assert_eq!(s3_63, nat128(3u128 << 63));

    // shift_right boundaries (never panics on huge shift amounts)
    assert_eq!(nat(u64::MAX).shift_right(&NatVal::ZERO), nat(u64::MAX));
    assert_eq!(nat(u64::MAX).shift_right(&nat(63)), NatVal::ONE);
    assert_eq!(nat(u64::MAX).shift_right(&nat(64)), NatVal::ZERO);
    assert_eq!(nat(u64::MAX).shift_right(&nat(u64::MAX)), NatVal::ZERO);
    assert_eq!(nat(u64::MAX).shift_right(&huge), NatVal::ZERO);
    assert_eq!(two64.shift_right(&nat(u64::MAX)), NatVal::ZERO);
    assert_eq!(two64.shift_right(&huge), NatVal::ZERO);
}

#[test]
fn nat_remaining_ops_gcd_cmp_bitwise_hash_display_decimal() {
    // gcd & gcd_u64
    assert_eq!(gcd_u64(0, 0), 0);
    assert_eq!(gcd_u64(0, u64::MAX), u64::MAX);
    assert_eq!(gcd_u64(u64::MAX, u64::MAX - 1), 1);
    assert_eq!(nat(48).gcd(&nat(18)), nat(6));
    let big = nat(2).pow(&nat(100));
    assert_eq!(big.gcd(&NatVal::ZERO), big);
    assert_eq!(NatVal::ZERO.gcd(&big), big);
    assert_eq!(big.gcd(&nat(1u64 << 32)), nat(1u64 << 32));
    assert_eq!(nat(1u64 << 32).gcd(&big), nat(1u64 << 32));

    // beq, ble, Ord, PartialOrd
    let two64 = nat128(1u128 << 64);
    assert!(nat(u64::MAX).ble(&two64));
    assert!(!two64.ble(&nat(u64::MAX)));
    assert!(two64.beq(&nat(u64::MAX).succ()));
    assert!(!two64.beq(&nat(u64::MAX)));
    assert_eq!(nat(u64::MAX).cmp(&two64), Ordering::Less);
    assert_eq!(two64.cmp(&nat(u64::MAX)), Ordering::Greater);
    assert_eq!(two64.partial_cmp(&two64), Some(Ordering::Equal));

    // lor & land & xor identities
    let a = dec("123456789012345678901234567890");
    let b = dec("987654321098765432109876543210");
    assert_eq!(a.land(&b).add(&a.lor(&b)), a.add(&b));
    assert_eq!(a.xor(&b).add(&a.land(&b).mul(&nat(2))), a.add(&b));
    assert_eq!(two64.lor(&NatVal::ZERO), two64);
    assert_eq!(NatVal::ZERO.lor(&two64), two64);

    // Hash consistency across promotion/demotion
    assert_eq!(hash_of(&nat(u64::MAX)), hash_of(&two64.pred()));
    assert_eq!(hash_of(&two64), hash_of(&nat(u64::MAX).succ()));

    // Default, From, Display, into_biguint, to_biguint
    assert_eq!(NatVal::default(), NatVal::ZERO);
    assert_eq!(NatVal::from(42u64), nat(42));
    assert_eq!(NatVal::from(1u128 << 64), two64);
    assert_eq!(NatVal::from(BigUint::from(u64::MAX)), nat(u64::MAX));
    assert_eq!(two64.to_string(), "18446744073709551616");
    assert_eq!(two64.to_biguint(), two64.clone().into_biguint());

    // from_decimal_bytes edge cases
    assert_eq!(NatVal::from_decimal_bytes(b""), None);
    assert_eq!(NatVal::from_decimal_bytes(b"0000"), Some(NatVal::ZERO));
    assert_eq!(
        NatVal::from_decimal_bytes(b"00018446744073709551615"),
        Some(nat(u64::MAX))
    );
    assert_eq!(NatVal::from_decimal_bytes(b"1844674407370955161a"), None);
}

// ============================================================================
// Levels Boundary Tests
// ============================================================================

const U_ID: u32 = 1;
const V_ID: u32 = 2;
const W_ID: u32 = 3;
const Z_ID: u32 = 4;

fn add_offset(p: &mut Levels, mut base: LId, k: u32) -> LId {
    for _ in 0..k {
        base = p.succ(base);
    }
    base
}

#[test]
fn level_imax_zero_and_succ_identities() {
    let mut p = Levels::new();
    let zero = 0;
    let one = p.succ(zero);
    let u = p.param(U_ID);
    let v = p.param(V_ID);
    let su = p.succ(u);
    let sv = p.succ(v);

    // imax(u, 0) == 0
    assert_eq!(p.imax(u, zero), zero);
    assert_eq!(p.imax(su, zero), zero);
    assert!(!p.nonzero(zero));
    assert!(!p.nonzero(u));

    // imax(u, succ(v)) == max(u, succ(v))
    let im_sv = p.imax(u, sv);
    let mx_sv = p.max(u, sv);
    assert_eq!(im_sv, mx_sv);
    assert!(p.is_eq(im_sv, mx_sv).unwrap());
    assert!(p.nonzero(im_sv));

    // imax(u, succ(u)) == succ(u)
    assert_eq!(p.imax(u, su), su);

    // imax(0, v) == v, imax(1, v) == v, imax(u, u) == u
    assert_eq!(p.imax(zero, v), v);
    let im_1v = p.imax(one, v);
    assert!(p.is_eq(im_1v, v).unwrap());
    assert_eq!(p.imax(u, u), u);
}

#[test]
fn level_max_idempotency_zero_and_offset_subsumption() {
    let mut p = Levels::default();
    let zero = 0;
    let c2 = add_offset(&mut p, zero, 2);
    let u = p.param(U_ID);
    let v = p.param(V_ID);
    let su = p.succ(u);
    let sv = p.succ(v);
    let u2 = add_offset(&mut p, u, 2);
    let u5 = add_offset(&mut p, u, 5);

    // max(u, u) == u
    assert_eq!(p.max(u, u), u);

    // max(0, u) == u == max(u, 0)
    assert_eq!(p.max(zero, u), u);
    assert_eq!(p.max(u, zero), u);

    // Offset subsumption: max(u + 2, u + 5) == u + 5, max(2, u + 2) == u + 2
    let m_u2_u5 = p.max(u2, u5);
    let m_u5_u2 = p.max(u5, u2);
    let m_c2_u2 = p.max(c2, u2);
    let m_u2_c2 = p.max(u2, c2);
    assert!(p.is_eq(m_u2_u5, u5).unwrap());
    assert!(p.is_eq(m_u5_u2, u5).unwrap());
    assert!(p.is_eq(m_c2_u2, u2).unwrap());
    assert!(p.is_eq(m_u2_c2, u2).unwrap());

    // Common outer Succ extraction: max(succ(u), succ(v)) == succ(max(u, v))
    let m_su_sv = p.max(su, sv);
    let m_uv = p.max(u, v);
    let s_m_uv = p.succ(m_uv);
    assert!(p.is_eq(m_su_sv, s_m_uv).unwrap());
}

#[test]
fn level_is_leq_with_imax_parameter_case_splitting() {
    let mut p = Levels::new();
    let u = p.param(U_ID);
    let v = p.param(V_ID);
    let w = p.param(W_ID);
    let z = p.param(Z_ID);
    let su = p.succ(u);

    // u <= succ(u), not succ(u) <= u
    assert!(p.is_leq(u, su).unwrap());
    assert!(!p.is_leq(su, u).unwrap());

    // imax(u, v) <= max(u, v), NOT max(u, v) <= imax(u, v)
    let im_uv = p.imax(u, v);
    let mx_uv = p.max(u, v);
    assert!(p.is_leq(im_uv, mx_uv).unwrap());
    assert!(!p.is_leq(mx_uv, im_uv).unwrap());
    assert!(!p.is_eq(im_uv, mx_uv).unwrap());

    // u <= imax(succ(u), u) <= succ(u), both strict
    let im_su_u = p.imax(su, u);
    assert!(p.is_leq(u, im_su_u).unwrap());
    assert!(!p.is_leq(im_su_u, u).unwrap());
    assert!(p.is_leq(im_su_u, su).unwrap());
    assert!(!p.is_leq(su, im_su_u).unwrap());

    // Symmetric max equivalence: max(imax(u, v), imax(v, u)) == max(u, v)
    let im_vu = p.imax(v, u);
    let sym = p.max(im_uv, im_vu);
    assert!(p.is_leq(sym, mx_uv).unwrap());
    assert!(p.is_leq(mx_uv, sym).unwrap());
    assert!(p.is_eq(sym, mx_uv).unwrap());

    // Non-associativity of imax: imax(imax(u, v), w) <= imax(u, imax(v, w)), strict
    let im_vw = p.imax(v, w);
    let lhs_assoc = p.imax(im_uv, w);
    let rhs_assoc = p.imax(u, im_vw);
    assert!(p.is_leq(lhs_assoc, rhs_assoc).unwrap());
    assert!(!p.is_leq(rhs_assoc, lhs_assoc).unwrap());

    // Distributivity laws under eq
    let mx_vw = p.max(v, w);
    let im_uw = p.imax(u, w);
    let rdist_lhs = p.imax(u, mx_vw);
    let rdist_rhs = p.max(im_uv, im_uw);
    assert!(p.is_eq(rdist_lhs, rdist_rhs).unwrap());

    let ldist_lhs = p.imax(mx_uv, w);
    let ldist_rhs = p.max(im_uw, im_vw);
    assert!(p.is_eq(ldist_lhs, ldist_rhs).unwrap());

    // Multi-parameter splitting: max(imax(u,v), max(imax(v,w), imax(w,z))) <= max(u, max(v, max(w, z)))
    let im_wz = p.imax(w, z);
    let im_vw_wz = p.max(im_vw, im_wz);
    let chain_im = p.max(im_uv, im_vw_wz);
    let mx_wz = p.max(w, z);
    let mx_vwz = p.max(v, mx_wz);
    let chain_mx = p.max(u, mx_vwz);
    assert!(p.is_leq(chain_im, chain_mx).unwrap());
    assert!(!p.is_leq(chain_mx, chain_im).unwrap());
}

#[test]
fn level_deep_chains_and_diamond_dag() {
    let mut p = Levels::new();
    let u = p.param(U_ID);
    let v = p.param(V_ID);
    let c2 = add_offset(&mut p, 0, 2);

    // 4,000-deep Succ chain (within depth limit 8192)
    let deep_4k = add_offset(&mut p, u, 4_000);
    let deep_4k_1 = p.succ(deep_4k);
    assert!(p.nonzero(deep_4k));
    assert!(p.is_leq(deep_4k, deep_4k_1).unwrap());
    assert!(!p.is_leq(deep_4k_1, deep_4k).unwrap());

    // 10,000-deep Max chain collapses to `u`
    let mut max_chain = 0;
    for i in 0..10_000u32 {
        let term = if i % 250 == 0 { u } else { 0 };
        max_chain = p.max(max_chain, term);
    }
    assert!(p.is_eq(max_chain, u).unwrap());

    // 1,000-deep IMax chain: imax(...imax(2, u)..., u) == imax(2, u)
    let mut imax_chain = c2;
    for _ in 0..1_000 {
        imax_chain = p.imax(imax_chain, u);
    }
    let im_2_u = p.imax(c2, u);
    assert!(p.is_eq(imax_chain, im_2_u).unwrap());
    let mx_2_u = p.max(c2, u);
    assert!(p.is_leq(imax_chain, mx_2_u).unwrap());

    // 1,000-deep diamond DAG (2^1000 paths)
    let base = p.max(u, v);
    let mut dag = base;
    for _ in 0..1_000 {
        dag = p.max(dag, dag);
    }
    assert!(!p.nonzero(dag));
    assert!(p.is_eq(dag, base).unwrap());
}
