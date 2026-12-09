use super::*;
use crate::types::{Int, Uint};
use crate::types::{IntExt, UintExt};
use proptest::prelude::*;
use std::collections::HashMap;

#[test]
fn test_is_valid_mod_8() {
    // 1 and 3 mod 8 are valid
    assert!(1u64.is_valid_mod_8());
    assert!(3u64.is_valid_mod_8());
    assert!(9u64.is_valid_mod_8());
    assert!(11u64.is_valid_mod_8());

    // 0, 2, 4, 5, 6, 7 mod 8 are invalid
    assert!(!0u64.is_valid_mod_8());
    assert!(!2u64.is_valid_mod_8());
    assert!(!4u64.is_valid_mod_8());
    assert!(!5u64.is_valid_mod_8());
    assert!(!6u64.is_valid_mod_8());
    assert!(!7u64.is_valid_mod_8());

    // Test u32, u128, and Uint impls
    assert!(3u32.is_valid_mod_8());
    assert!(!5u32.is_valid_mod_8());
    assert!(11u128.is_valid_mod_8());
    assert!(!13u128.is_valid_mod_8());

    let uint_1 = Uint::from_u64(1);
    let uint_3 = Uint::from_u64(3);
    let uint_5 = Uint::from_u64(5);
    assert!(uint_1.is_valid_mod_8());
    assert!(uint_3.is_valid_mod_8());
    assert!(!uint_5.is_valid_mod_8());
}

#[test]
fn test_cyclotomic_integration() {
    assert_eq!(small_divisors_pub(0), Vec::<u32>::new());
    assert_eq!(small_divisors_pub(1), vec![1]);
    assert_eq!(small_divisors_pub(12), vec![1, 2, 3, 4, 6, 12]);
    assert_eq!(small_divisors_pub(13), vec![1, 13]);

    match factor_sigma_cyclotomic(3, 2) {
        FactorizationResult::Complete(facs) => {
            assert_eq!(facs.to_vec(), vec![Uint::from_u64(13)]);
        }
        _ => panic!("Expected complete factorization"),
    }

    match factor_sigma_cyclotomic(2, 4) {
        FactorizationResult::Complete(facs) => {
            assert_eq!(facs.to_vec(), vec![Uint::from_u64(31)]);
        }
        _ => panic!("Expected complete factorization"),
    }

    match factor_sigma_cyclotomic(3, 4) {
        FactorizationResult::Complete(facs) => {
            assert_eq!(facs.to_vec(), vec![Uint::from_u64(11), Uint::from_u64(11)]);
        }
        _ => panic!("Expected complete factorization"),
    }

    match factor_sigma_cyclotomic(2, 5) {
        FactorizationResult::Complete(facs) => {
            assert_eq!(
                facs.to_vec(),
                vec![Uint::from_u64(3), Uint::from_u64(3), Uint::from_u64(7)]
            );
        }
        _ => panic!("Expected complete factorization"),
    }

    match factor_sigma_cyclotomic(5, 0) {
        FactorizationResult::Complete(facs) => {
            assert_eq!(facs.to_vec(), Vec::<Uint>::new());
        }
        _ => panic!("Expected complete factorization"),
    }
}

#[test]
fn test_mod_negate_big() {
    let m = Int::from_u32(10);
    assert_eq!(mod_negate_big(Int::from_u32(3), m), Int::from_u32(7));
    assert_eq!(mod_negate_big(Int::from_u32(0), m), Int::from_u32(0));
    assert_eq!(mod_negate_big(Int::from_u32(10), m), Int::from_u32(0));
    assert_eq!(mod_negate_big(Int::from_u32(13), m), Int::from_u32(7));
}

#[test]
fn test_solve_mod_2_k_custom() {
    let n = Int::from_u32(1);
    let roots = solve_mod_2_k(n, 3);
    assert_eq!(roots.len(), 4);
}

#[test]
fn test_verified_is_prime_edge_cases() {
    assert!(!verified_is_prime(Uint::zero()));
    assert!(!verified_is_prime(Uint::one()));
    assert!(verified_is_prime(Uint::from_u32(2)));
    assert!(verified_is_prime(Uint::from_u32(3)));
    assert!(!verified_is_prime(Uint::from_u32(4)));
    assert!(verified_is_prime(Uint::from_u32(5)));
    assert!(!verified_is_prime(Uint::from_u32(9)));
    assert!(verified_is_prime(Uint::from_u32(71)));
    assert!(!verified_is_prime(Uint::from_u32(72)));

    assert!(verified_is_prime(Uint::from_u128(1_000_000_000_039)));
    assert!(!verified_is_prime(Uint::from_u128(1_000_000_000_039 * 5)));

    let prime_under_2_64 = Uint::from_u128(18446744073709551557_u128);
    assert!(verified_is_prime(prime_under_2_64));

    let composite_under_2_64 = Uint::from_u128(18446744073709551558_u128);
    assert!(!verified_is_prime(composite_under_2_64));

    let prime_over_2_64 = Uint::from_u128(18446744073709551629_u128);
    assert!(verified_is_prime(prime_over_2_64));

    let composite_over_2_64 = Uint::from_u128(18446744073709551617_u128);
    assert!(!verified_is_prime(composite_over_2_64));
}

#[test]
fn test_pocklington() {
    let p = Uint::from_str_radix("1000000000039", 10).unwrap();
    assert!(generate_and_verify_pocklington(p));

    let composite = Uint::from_str_radix("1000000000037", 10).unwrap();
    assert!(!generate_and_verify_pocklington(composite));
}

#[test]
fn test_bls_fallback() {
    let n_str = "2379738973818137587966091241708611381752917711408835932379608374701813936555867387813613052614017647793415905146965240226643968001";
    let n = Uint::from_str_radix(n_str, 10).unwrap();
    assert!(generate_and_verify_pocklington(n));
    assert!(verified_is_prime(n));
}

#[test]
fn test_sigma_cached_large_prime() {
    let prime_over_2_64 = Uint::from_u128(18446744073709551629_u128);
    let cache = HashMap::new();
    let expected = prime_over_2_64
        .checked_mul(prime_over_2_64)
        .unwrap()
        .checked_add(prime_over_2_64)
        .unwrap()
        .checked_add(Uint::one())
        .unwrap();
    let computed = sigma_cached(&cache, prime_over_2_64, 2);
    assert_eq!(computed, expected);
}

#[test]
fn test_solve_mod_2_k_custom_5() {
    let n = Int::from_u32(17);
    let roots = solve_mod_2_k(n, 5);
    assert_eq!(roots.len(), 4);
}

#[test]
fn test_solve_crt_128bit() {
    crate::lean_ffi::initialize_lean_runtime();
    let m1 = Int::from_u128(0xFFFFFFFFFFFFFFFF);
    let m2 = Int::from_u128(0xFFFFFFFFFFFFFFFE);
    let r1 = Int::from_u128(12345);
    let r2 = Int::from_u128(67890);
    let res = solve_crt(&[r1, r2], &[m1, m2]).expect("CRT should find a solution");
    assert_eq!(res % m1, r1);
    assert_eq!(res % m2, r2);
}

#[test]
fn test_mul_mod_u128_overflow() {
    // Edge case: m = 1
    assert_eq!(mul_mod_u128(10, 20, 1), 0);

    // Edge case: zero operands
    assert_eq!(mul_mod_u128(0, 100, 17), 0);
    assert_eq!(mul_mod_u128(100, 0, 17), 0);

    // Fast-path checked multiplication (no overflow)
    assert_eq!(mul_mod_u128(10, 20, 7), (10 * 20) % 7);

    // 128-bit product overflow test:
    // a = 2^70, b = 2^70, m = 2^120 + 1.
    // a * b = 2^140, which exceeds u128::MAX (2^128 - 1).
    // (2^140) % (2^120 + 1):
    // 2^120 = -1 (mod 2^120 + 1)
    // 2^140 = 2^20 * (2^120) = -2^20 = m - 2^20 (mod m).
    let a = 1u128 << 70;
    let b = 1u128 << 70;
    let m = (1u128 << 120) + 1;
    let expected = m - (1u128 << 20);
    let res = mul_mod_u128(a, b, m);
    assert_eq!(res, expected);

    // Operands near u128::MAX
    let max_a = u128::MAX - 1;
    let max_b = u128::MAX - 2;
    let max_m = u128::MAX - 5;
    let res_max = mul_mod_u128(max_a, max_b, max_m);
    // (u128::MAX - 1) % (u128::MAX - 5) = 4
    // (u128::MAX - 2) % (u128::MAX - 5) = 3
    // (4 * 3) % (u128::MAX - 5) = 12
    assert_eq!(res_max, 12);
}

#[test]
fn test_mul_mod_u512_overflow() {
    // Construct 512-bit numbers that overflow when multiplied directly.
    // a = 2^300, b = 2^300, m = 2^500 + 1.
    let a = Uint::one() << 300;
    let b = Uint::one() << 300;
    let m = (Uint::one() << 500) + Uint::one();

    // a * b = 2^600, which overflows Uint (U512).
    // (2^600) % (2^500 + 1):
    // 2^500 = -1 (mod 2^500 + 1)
    // 2^600 = 2^100 * (2^500) = -2^100 = m - 2^100 (mod m).
    let expected = m - (Uint::one() << 100);
    let res = mul_mod_u512(a, b, m);
    assert_eq!(res, expected);
}

#[test]
fn test_solve_crt_512bit_overflow() {
    // Product of moduli exceeds 512 bits.
    let m1 = Int::from_u128(1) << 250;
    let m2 = Int::from_u128(1) << 250;
    let m3 = Int::from_u128(1) << 250;
    let r1 = Int::from_u32(1);
    let r2 = Int::from_u32(2);
    let r3 = Int::from_u32(3);

    // total_mod = 2^750 > 2^512, which overflows 512-bit integer capacity.
    assert_eq!(solve_crt(&[r1, r2, r3], &[m1, m2, m3]), None);
}

#[test]
fn test_solve_crt_wide_intermediate() {
    // Test 200-bit moduli where total_mod is ~400 bits.
    // Intermediate term1 * m_i can be ~600 bits, which overflows 512-bit arithmetic.
    // Intermediate 1024-bit arithmetic must prevent truncation.
    let m1 = (Int::one() << 200) - Int::from_u32(1);
    let m2 = (Int::one() << 200) - Int::from_u32(3);
    let r1 = Int::from_u128(987654321);
    let r2 = Int::from_u128(123456789);

    let res = solve_crt(&[r1, r2], &[m1, m2]).expect("CRT solution should exist");
    assert!(res >= Int::zero());
    assert_eq!(res % m1, r1 % m1);
    assert_eq!(res % m2, r2 % m2);
}

#[test]
fn test_solve_crt_negative_residues_and_normalization() {
    let m1 = Int::from_u32(7);
    let m2 = Int::from_u32(11);
    let r1 = Int::from_u32(3) - m1; // -4 (equiv to 3 mod 7)
    let r2 = Int::from_u32(5) - m2; // -6 (equiv to 5 mod 11)

    let res = solve_crt(&[r1, r2], &[m1, m2]).expect("CRT solution should exist");
    assert!(res >= Int::zero());
    assert!(res < m1 * m2);
    assert_eq!((res % m1 + m1) % m1, Int::from_u32(3));
    assert_eq!((res % m2 + m2) % m2, Int::from_u32(5));
}

#[test]
fn test_hensels_lift_basic() {
    crate::lean_ffi::initialize_lean_runtime();
    let root = Int::from_u128(3);
    let n = Int::from_u128(2);
    let p = Int::from_u128(7);
    let k = 2;
    let lifted = hensels_lift(root, n, p, k).unwrap();
    assert_eq!(lifted, Int::from_u128(10));
}

#[test]
fn test_hensels_lift_k3() {
    crate::lean_ffi::initialize_lean_runtime();
    let root = Int::from_u128(3);
    let n = Int::from_u128(2);
    let p = Int::from_u128(7);
    let k = 3;
    let lifted = hensels_lift(root, n, p, k).unwrap();
    assert_eq!(lifted, Int::from_u128(108));
}

#[test]
fn test_quick_factor_u256_large_composite_remainder() {
    // 10007 and 10009 are primes > 10,000.
    // Their product 100160063 is > 10^8 (100,000,000).
    // Trial division in quick_factor_u256 stops at d = 10000,
    // leaving remaining = 100160063 >= 10^8.
    // quick_factor_u256 must invoke Pollard's rho / ECM fallback to completely factor it.
    let composite = Uint::from_u128(100160063);
    match quick_factor_u256(composite) {
        FactorizationResult::Complete(factors) => {
            assert_eq!(
                factors.to_vec(),
                vec![Uint::from_u128(10007), Uint::from_u128(10009)]
            );
        }
        res => panic!(
            "Expected complete factorization for 100160063, got {:?}",
            res
        ),
    }
}

#[test]
fn test_hensels_lift_residue_failure() {
    crate::lean_ffi::initialize_lean_runtime();
    let root = Int::from_u128(1);
    let n = Int::from_u128(1);
    let p = Int::from_u128(2);
    let k = 3;
    assert_eq!(hensels_lift(root, n, p, k), None);
}

#[test]
fn test_tonelli_shanks_large_two_adicity() {
    // p = 3 * 2^36 + 1 = 206,158,430,209 (two-adicity s = 36)
    let p1 = Int::from_u128(206158430209);
    let n1 = p1 - Int::one(); // -1 mod p, triggers m - i - 1 = 34
    let root1 = tonelli_shanks(n1, p1).expect("Square root of -1 mod p1 should exist");
    let sq1 = mul_mod_u256(root1.as_uint(), root1.as_uint(), p1.as_uint()).as_int();
    assert_eq!(sq1, n1);

    // p = 3 * 2^41 + 1 = 6,597,069,766,657 (two-adicity s = 41)
    let p2 = Int::from_u128(6597069766657);
    let n2 = p2 - Int::one(); // triggers m - i - 1 = 39
    let root2 = tonelli_shanks(n2, p2).expect("Square root of -1 mod p2 should exist");
    let sq2 = mul_mod_u256(root2.as_uint(), root2.as_uint(), p2.as_uint()).as_int();
    assert_eq!(sq2, n2);

    // Test a basic square n = 25
    let n3 = Int::from_u32(25);
    let root3 = tonelli_shanks(n3, p1).expect("Square root of 25 mod p1 should exist");
    let sq3 = mul_mod_u256(root3.as_uint(), root3.as_uint(), p1.as_uint()).as_int();
    assert_eq!(sq3, n3);

    // Test a non-quadratic residue (e.g. n = 11 mod p1)
    let n4 = Int::from_u32(11);
    assert_eq!(tonelli_shanks(n4, p1), None);
}

#[test]
fn test_try_as_conversions_uint() {
    let u_zero = Uint::zero();
    assert_eq!(u_zero.try_as_u128(), Some(0));
    assert_eq!(u_zero.try_as_u64(), Some(0));
    assert_eq!(u_zero.try_as_u32(), Some(0));
    assert_eq!(u_zero.try_as_usize(), Some(0));

    let u32_max = Uint::from_u32(u32::MAX);
    assert_eq!(u32_max.try_as_u32(), Some(u32::MAX));
    assert_eq!(u32_max.try_as_u64(), Some(u32::MAX as u64));
    assert_eq!(u32_max.try_as_u128(), Some(u32::MAX as u128));

    let u32_overflow = u32_max + Uint::one();
    assert_eq!(u32_overflow.try_as_u32(), None);
    assert_eq!(u32_overflow.try_as_u64(), Some((u32::MAX as u64) + 1));

    let u64_max = Uint::from_u64(u64::MAX);
    assert_eq!(u64_max.try_as_u64(), Some(u64::MAX));
    assert_eq!(u64_max.try_as_u32(), None);
    assert_eq!(u64_max.try_as_u128(), Some(u64::MAX as u128));

    let u64_overflow = u64_max + Uint::one();
    assert_eq!(u64_overflow.try_as_u64(), None);

    let u128_max = Uint::from_u128(u128::MAX);
    assert_eq!(u128_max.try_as_u128(), Some(u128::MAX));
    assert_eq!(u128_max.try_as_u64(), None);

    let u128_overflow = u128_max + Uint::one();
    assert_eq!(u128_overflow.try_as_u128(), None);
}

#[test]
fn test_try_as_conversions_int() {
    let i_zero = Int::zero();
    assert_eq!(i_zero.try_as_u128(), Some(0));
    assert_eq!(i_zero.try_as_u64(), Some(0));
    assert_eq!(i_zero.try_as_u32(), Some(0));
    assert_eq!(i_zero.try_as_usize(), Some(0));

    let i128_max = Int::from_u128(u128::MAX);
    assert_eq!(i128_max.try_as_u128(), Some(u128::MAX));

    let i128_overflow = i128_max + Int::one();
    assert_eq!(i128_overflow.try_as_u128(), None);
}

#[test]
fn test_rho_factor_u256_large_candidate() {
    // 1. Power of two exceeding 128 bits (2^128)
    let candidate_128 = Uint::one() << 128;
    let res_128 = rho_factor_u256(candidate_128);
    match res_128 {
        FactorizationResult::Complete(factors) => {
            assert_eq!(factors.len(), 128);
            let mut prod = Uint::one();
            for f in factors {
                prod *= f;
            }
            assert_eq!(prod, candidate_128);
        }
        _ => panic!("Expected complete factorization for 2^128"),
    }

    // 2. Odd integer exceeding 256 bits (2^300 + 1)
    let candidate_300 = (Uint::one() << 300) + Uint::one();
    let res_300 = rho_factor_u256(candidate_300);
    match res_300 {
        FactorizationResult::Partial { remaining, .. } => {
            assert_eq!(remaining, candidate_300);
        }
        _ => panic!("Expected partial factorization for 2^300 + 1 exceeding 256-bit limit"),
    }
}

#[test]
fn test_raw_limb_ffi_parity() {
    let a = Uint::from_u64(17);
    let m = Uint::from_u64(101);
    let inv = crate::lean_ffi::compute_mod_inverse(&a, false, &m);
    assert!(inv.is_some());
    let inv_val = inv.unwrap();
    assert_eq!((a * inv_val) % m, Uint::one());

    let a_neg = Uint::from_u64(17);
    let inv_neg = crate::lean_ffi::compute_mod_inverse(&a_neg, true, &m);
    assert!(inv_neg.is_some());
    let inv_neg_val = inv_neg.unwrap();
    let a_effective = m - a_neg;
    assert_eq!((a_effective * inv_neg_val) % m, Uint::one());

    let z = Uint::from_u64(12);
    let xl = Uint::from_u64(144);
    assert!(crate::lean_ffi::check_crt_1155(&z, &xl));
}

fn uint_to_biguint(val: Uint) -> num_bigint::BigUint {
    num_bigint::BigUint::from_bytes_le(&val.to_le_bytes())
}

fn biguint_to_uint(val: &num_bigint::BigUint) -> Uint {
    let bytes = val.to_bytes_le();
    assert!(bytes.len() <= 64, "BigUint exceeds 512 bits");
    let mut buf = [0u8; 64];
    buf[..bytes.len()].copy_from_slice(&bytes);
    Uint::from_le_bytes(buf)
}

fn reference_mul_mod_u512(a: Uint, b: Uint, m: Uint) -> Uint {
    let a_big = uint_to_biguint(a);
    let b_big = uint_to_biguint(b);
    let m_big = uint_to_biguint(m);
    biguint_to_uint(&((a_big * b_big) % m_big))
}

#[test]
fn test_mul_mod_fast_paths_comprehensive() {
    let u256_max =
        <Uint as bnum::cast::CastFrom<bnum::types::U256>>::cast_from(bnum::types::U256::MAX);
    let u256_max_plus_one = u256_max + Uint::one();

    // 128-bit fast path (reduced and unreduced)
    let a_128 = Uint::from_u128(123456789012345678901234567890_u128);
    let b_128 = Uint::from_u128(987654321098765432109876543210_u128);
    let m_128 = Uint::from_u128(1000000000000000000000000000007_u128);
    let res_256 = mul_mod_u256(a_128, b_128, m_128);
    let res_512 = mul_mod_u512(a_128, b_128, m_128);
    let expected_128 = mul_mod_u128(a_128.as_u128(), b_128.as_u128(), m_128.as_u128());
    assert_eq!(res_256, Uint::from_u128(expected_128));
    assert_eq!(res_512, Uint::from_u128(expected_128));
    assert_eq!(res_512, reference_mul_mod_u512(a_128, b_128, m_128));

    // 256-bit fast path (product exceeds 256 bits but fits in 512 bits)
    let a_256 = Uint::one() << 200;
    let b_256 = Uint::one() << 200;
    let m_256 = (Uint::one() << 250) + Uint::from_u64(1);
    let res_256_path = mul_mod_u256(a_256, b_256, m_256);
    // (2^200 * 2^200) % (2^250 + 1) = 2^400 % (2^250 + 1)
    // 2^250 = -1 (mod 2^250 + 1) => 2^400 = 2^150 * (2^250) = -2^150 = m_256 - 2^150
    let expected_256 = m_256 - (Uint::one() << 150);
    assert_eq!(res_256_path, expected_256);

    // 256-bit fast path where product fits within U256 (a_256 * b_256 < 2^256)
    let a_256_small = (Uint::one() << 120) + Uint::from_u64(12345);
    let b_256_small = (Uint::one() << 120) + Uint::from_u64(67890);
    assert_eq!(
        mul_mod_u512(a_256_small, b_256_small, m_256),
        reference_mul_mod_u512(a_256_small, b_256_small, m_256)
    );

    // Operands > 256 bits (uses U1024 fallback)
    let a_512 = Uint::one() << 300;
    let b_512 = Uint::one() << 300;
    let m_512 = (Uint::one() << 500) + Uint::from_u64(1);
    let res_512_path = mul_mod_u512(a_512, b_512, m_512);
    let expected_512 = m_512 - (Uint::one() << 100);
    assert_eq!(res_512_path, expected_512);

    // Modulus > 256 bits where product fits within U512 (uses U512 checked_mul)
    let a_512_small = (Uint::one() << 200) + Uint::from_u64(77);
    let b_512_small = (Uint::one() << 200) + Uint::from_u64(99);
    assert_eq!(
        mul_mod_u512(a_512_small, b_512_small, m_512),
        reference_mul_mod_u512(a_512_small, b_512_small, m_512)
    );

    // Comprehensive boundary moduli and unreduced operand matrix verified against BigUint
    let boundary_moduli = [
        Uint::one(),
        Uint::from_u64(2),
        Uint::from_u64(1_000_000_007),
        Uint::from_u64(u64::MAX),
        Uint::from_u128(u64::MAX as u128 + 1),
        Uint::from_u128(u128::MAX - 159), // largest 128-bit prime
        Uint::from_u128(u128::MAX),
        Uint::from_u128(u128::MAX) + Uint::one(),
        m_256,
        u256_max,
        u256_max_plus_one,
        m_512,
        Uint::MAX - Uint::one(),
        Uint::MAX,
    ];

    let sample_operands = [
        Uint::zero(),
        Uint::one(),
        Uint::from_u64(u64::MAX - 1),
        Uint::from_u64(u64::MAX),
        Uint::from_u128(u128::MAX - 1),
        Uint::from_u128(u128::MAX),
        Uint::from_u128(u128::MAX) + Uint::from_u64(12345),
        u256_max - Uint::one(),
        u256_max,
        u256_max_plus_one + Uint::from_u64(99999),
        Uint::one() << 300,
        Uint::MAX - Uint::one(),
        Uint::MAX,
    ];

    for &m in &boundary_moduli {
        for &a in &sample_operands {
            for &b in &sample_operands {
                let expected = reference_mul_mod_u512(a, b, m);
                assert_eq!(
                    mul_mod_u512(a, b, m),
                    expected,
                    "mul_mod_u512 mismatch for a={a}, b={b}, m={m}"
                );
                assert_eq!(
                    mul_mod_u256(a, b, m),
                    expected,
                    "mul_mod_u256 mismatch for a={a}, b={b}, m={m}"
                );
            }
        }
        // Exact multiples of m that exceed m (and may exceed u128::MAX or U256::MAX)
        if let Some(m_times_3) = m.checked_mul(Uint::from_u64(3)) {
            assert_eq!(mul_mod_u512(m_times_3, Uint::MAX, m), Uint::zero());
            assert_eq!(mul_mod_u512(Uint::MAX, m_times_3, m), Uint::zero());
        }
    }

    // Edge cases for mul_mod_u128 (reduced, unreduced, zero, m == 1, overflow to U256)
    assert_eq!(mul_mod_u128(0, u128::MAX, u128::MAX), 0);
    assert_eq!(mul_mod_u128(u128::MAX, 0, u128::MAX), 0);
    assert_eq!(mul_mod_u128(u128::MAX, u128::MAX, 1), 0);
    assert_eq!(mul_mod_u128(u128::MAX, u128::MAX, u128::MAX), 0);
    assert_eq!(mul_mod_u128(u128::MAX - 1, u128::MAX - 1, u128::MAX), 1);
    assert_eq!(
        mul_mod_u128(u128::MAX, u128::MAX - 2, u128::MAX - 1),
        u128::MAX - 2
    );
}

#[test]
#[should_panic(expected = "m must be greater than 0")]
fn test_mul_mod_u512_zero_modulus_panics() {
    let _ = mul_mod_u512(Uint::from_u64(5), Uint::from_u64(7), Uint::zero());
}

#[test]
#[should_panic(expected = "m must be greater than 0")]
fn test_mul_mod_u512_zero_modulus_zero_operand_panics() {
    let _ = mul_mod_u512(Uint::zero(), Uint::zero(), Uint::zero());
}

#[test]
#[should_panic(expected = "m must be greater than 0")]
fn test_mul_mod_u128_zero_modulus_panics() {
    let _ = mul_mod_u128(0, 0, 0);
}

#[test]
fn test_mul_mod_u512_and_modpow_u256_microbenchmark() {
    let iterations: u64 = 20_000;
    let m64 = Uint::from_u64(18_446_744_073_709_551_557); // largest 64-bit prime
    let m128 = Uint::from_u128(u128::MAX - 158); // largest 128-bit prime (2^128 - 159)

    let mut acc64 = Uint::from_u64(123_456_789_012_345_679);
    let step64 = Uint::from_u64(9_876_543_210_987_654_323);
    let t0 = std::time::Instant::now();
    for _ in 0..iterations {
        acc64 = std::hint::black_box(mul_mod_u512(std::hint::black_box(acc64), step64, m64));
    }
    let mul64_us = t0.elapsed().as_micros();
    let expected_acc64 = modpow_u256(step64, Uint::from_u64(iterations), m64);
    let expected_acc64 =
        reference_mul_mod_u512(Uint::from_u64(123_456_789_012_345_679), expected_acc64, m64);
    assert_eq!(acc64, expected_acc64);

    let mut acc128 = Uint::from_u128(0x1234_5678_9abc_def0_fedc_ba98_7654_3211);
    let step128 = Uint::from_u128(0x0fed_cba9_8765_4321_1357_9bdf_2468_ace1);
    let t1 = std::time::Instant::now();
    for _ in 0..iterations {
        acc128 = std::hint::black_box(mul_mod_u512(std::hint::black_box(acc128), step128, m128));
    }
    let mul128_us = t1.elapsed().as_micros();
    let expected_acc128 = reference_mul_mod_u512(
        Uint::from_u128(0x1234_5678_9abc_def0_fedc_ba98_7654_3211),
        modpow_u256(step128, Uint::from_u64(iterations), m128),
        m128,
    );
    assert_eq!(acc128, expected_acc128);

    let pow_iters: u64 = 500;
    let exp64 = m64 - Uint::one();
    let t2 = std::time::Instant::now();
    for i in 2..(2 + pow_iters) {
        let r = std::hint::black_box(modpow_u256(Uint::from_u64(i), exp64, m64));
        assert_eq!(r, Uint::one()); // Fermat's Little Theorem
    }
    let pow64_us = t2.elapsed().as_micros();

    let exp128 = m128 - Uint::one();
    let t3 = std::time::Instant::now();
    for i in 2..(2 + pow_iters) {
        let r = std::hint::black_box(modpow_u256(Uint::from_u64(i), exp128, m128));
        assert_eq!(r, Uint::one()); // Fermat's Little Theorem
    }
    let pow128_us = t3.elapsed().as_micros();

    let mut add_acc = Uint::from_u128(0x1234_5678_9abc_def0_fedc_ba98_7654_3211);
    let t4 = std::time::Instant::now();
    for _ in 0..iterations {
        add_acc = std::hint::black_box(add_mod_u256(std::hint::black_box(add_acc), step128, m128));
    }
    let add128_us = t4.elapsed().as_micros();
    let expected_add = add_mod_u256(
        Uint::from_u128(0x1234_5678_9abc_def0_fedc_ba98_7654_3211),
        mul_mod_u512(step128, Uint::from_u64(iterations), m128),
        m128,
    );
    assert_eq!(add_acc, expected_add);

    let gcd_iters: u64 = 10_000;
    let t5 = std::time::Instant::now();
    for i in 0..gcd_iters {
        let a = Uint::from_u64(18_446_744_073_709_551_557 - i);
        let b = Uint::from_u64(9_876_543_210_987_654_323 + i);
        let g = std::hint::black_box(gcd_u256(std::hint::black_box(a), std::hint::black_box(b)));
        assert!(g >= Uint::one());
    }
    let gcd64_us = t5.elapsed().as_micros();

    let t6 = std::time::Instant::now();
    for i in 0..gcd_iters {
        let a = m128 - Uint::from_u64(i);
        let b = step128 + Uint::from_u64(i);
        let g = std::hint::black_box(gcd_u256(std::hint::black_box(a), std::hint::black_box(b)));
        assert!(g >= Uint::one());
    }
    let gcd128_us = t6.elapsed().as_micros();

    let prime_iters: u64 = 500;
    let t7 = std::time::Instant::now();
    for i in 0..prime_iters {
        let cand = Uint::from_u64(18_446_744_073_709_551_557 - 2 * i);
        let _ = std::hint::black_box(verified_is_prime_low(std::hint::black_box(cand)));
    }
    let prime_low_us = t7.elapsed().as_micros();

    let rho_iters: u64 = 20;
    let rho_semiprime_68 = Uint::from_u128(1_000_003u128 * 1_000_000_000_039u128);
    let t8 = std::time::Instant::now();
    for _ in 0..rho_iters {
        let f = std::hint::black_box(pollard_rho_brent_u256(std::hint::black_box(
            rho_semiprime_68,
        )))
        .expect("pollard_rho_brent_u256 should factor 68-bit semiprime");
        assert!(f > Uint::one() && f < rho_semiprime_68);
        assert_eq!(rho_semiprime_68 % f, Uint::zero());
    }
    let rho_us = t8.elapsed().as_micros();

    let qf_iters: u64 = 50;
    let qf_prime_above_64 = Uint::from_u128(18_446_744_073_709_551_629u128); // 2^64 + 13
    let qf_smooth_above_64 = Uint::from_u128(2 * 3 * 5 * 7 * 9_973u128) * m64;
    let t9 = std::time::Instant::now();
    for _ in 0..qf_iters {
        let r1 = std::hint::black_box(quick_factor_u256(std::hint::black_box(qf_prime_above_64)));
        assert!(r1.is_complete());
        let r2 = std::hint::black_box(quick_factor_u256(std::hint::black_box(qf_smooth_above_64)));
        assert!(r2.is_complete());
    }
    let quick_factor_us = t9.elapsed().as_micros();

    eprintln!(
        "[microbench] mul_mod_u512(64b x{iterations})={mul64_us}us, mul_mod_u512(128b x{iterations})={mul128_us}us, modpow_u256(64b x{pow_iters})={pow64_us}us, modpow_u256(128b x{pow_iters})={pow128_us}us, add_mod_u256(128b x{iterations})={add128_us}us, gcd_u256(64b x{gcd_iters})={gcd64_us}us, gcd_u256(128b x{gcd_iters})={gcd128_us}us, verified_is_prime_low(64b x{prime_iters})={prime_low_us}us, pollard_rho_brent_u256(68b x{rho_iters})={rho_us}us, quick_factor_u256(>64b x{qf_iters})={quick_factor_us}us"
    );
}

#[test]
#[ignore]
fn bench_phase1_167_prime_baseline() {
    crate::lean_ffi::initialize_lean_runtime();
    let target_bound = Uint::from_u128(u128::MAX);
    let t0 = std::time::Instant::now();
    let res = crate::sieve::phase1_global_annihilation_sieve(
        1000,
        4,
        target_bound,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    let elapsed_ms = t0.elapsed().as_millis();
    assert!(!res.components.is_empty());
    eprintln!(
        "[phase1-167-prime-baseline] elapsed={}ms, components={}",
        elapsed_ms,
        res.components.len()
    );
}

#[test]
fn test_trial_sieve_spf_and_primitive_division() {
    let limit = 10_000_000u64;
    let trial_sieve = TrialSieve::new(limit);

    // Verify SPF array size and memory limit (< 40 MB)
    assert_eq!(trial_sieve.spf.len(), 10_000_001);
    let memory_bytes = trial_sieve.spf.len() * std::mem::size_of::<u32>();
    assert!(
        memory_bytes <= 40 * 1024 * 1024,
        "SPF array memory {} bytes exceeds 40 MB!",
        memory_bytes
    );

    // Verify small_primes is bounded to SIEVE_PRIME_GUARD_CUTOFF (10,000)
    assert_eq!(trial_sieve.small_primes.len(), 1_229);
    assert_eq!(trial_sieve.small_primes.last(), Some(&9_973));

    // Test O(1) factor retrieval for small inputs (backwards-compatible get_spf_factors)
    let facs_12 = trial_sieve.get_spf_factors(12).unwrap();
    assert_eq!(facs_12, vec![2, 2, 3]);

    let facs_1k = trial_sieve.get_spf_factors(1000).unwrap();
    assert_eq!(facs_1k, vec![2, 2, 2, 5, 5, 5]);

    let facs_million = trial_sieve.get_spf_factors(1_000_000).unwrap();
    assert_eq!(facs_million, vec![2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 5, 5]);

    let facs_prime = trial_sieve.get_spf_factors(9_999_991).unwrap();
    assert_eq!(facs_prime, vec![9_999_991]);

    // Test zero-allocation extend_spf_factors helper
    let mut sv = smallvec::SmallVec::<[Uint; 8]>::new();
    assert!(!trial_sieve.extend_spf_factors(0, &mut sv));
    assert!(!trial_sieve.extend_spf_factors(1, &mut sv));
    assert!(!trial_sieve.extend_spf_factors(10_000_019, &mut sv));
    assert!(sv.is_empty());

    sv.push(Uint::from_u64(7));
    assert!(trial_sieve.extend_spf_factors(12, &mut sv));
    assert_eq!(
        sv.as_slice(),
        &[
            Uint::from_u64(7),
            Uint::from_u64(2),
            Uint::from_u64(2),
            Uint::from_u64(3)
        ]
    );

    // Corrupt/zero SPF entry must roll back factors without partial mutation
    let corrupt_sieve = TrialSieve {
        small_primes: Vec::new(),
        spf: vec![0, 0, 0, 3, 2],
    };
    let mut rollback_sv = smallvec::smallvec![Uint::from_u64(11)];
    assert!(!corrupt_sieve.extend_spf_factors(4, &mut rollback_sv));
    assert_eq!(rollback_sv.as_slice(), &[Uint::from_u64(11)]);

    // Test TrialSieve::trial_factor_only with SPF fast path
    let (uint_facs_12, rem_12) = trial_sieve.trial_factor_only(Uint::from_u64(12));
    assert_eq!(rem_12, Uint::one());
    let u64_facs_12: Vec<u64> = uint_facs_12.iter().map(|f| f.as_u64()).collect();
    assert_eq!(u64_facs_12, vec![2, 2, 3]);

    // Test trial division for u64 inputs > 10^7
    let big_composite = Uint::from_u64(10_000_019 * 2);
    let (uint_facs_bc, rem_bc) = trial_sieve.trial_factor_only(big_composite);
    assert_eq!(rem_bc, Uint::one());
    let u64_facs_bc: Vec<u64> = uint_facs_bc.iter().map(|f| f.as_u64()).collect();
    assert_eq!(u64_facs_bc, vec![2, 10_000_019]);

    // Test 512-bit input that reduces to 64-bit during trial division
    let uint_512_val = (Uint::one() << 100) * Uint::from_u64(12); // divisible by 2^102 * 3
    let (facs_512, rem_512) = trial_sieve.trial_factor_only(uint_512_val);
    assert!(facs_512.len() >= 2);
    let prod: Uint = facs_512.iter().copied().fold(Uint::one(), |acc, x| acc * x) * rem_512;
    assert_eq!(prod, uint_512_val);
}

#[test]
fn test_quick_factor_u256_with_sieve_matches_baseline() {
    let trial = TrialSieve::new(200_000);

    let test_values: Vec<Uint> = vec![
        // Trivial & small SPF inputs
        Uint::zero(),
        Uint::one(),
        Uint::from_u64(2),
        Uint::from_u64(12),
        Uint::from_u64(199_999),
        Uint::from_u64(200_000),
        // Medium composites in (10^8, 10^14]
        Uint::from_u64(10_007 * 10_009),
        Uint::from_u64(100_003 * 100_019),
        Uint::from_u64(3 * 10_007 * 10_009),
        Uint::from_u64(10_007 * 1_000_000_007),
        // Large 64-bit primes
        Uint::from_u64(10_000_019),
        Uint::from_u64(1_000_000_007),
        Uint::from_u64(18_446_744_073_709_551_557),
        // [2^64, 2^128) prime
        Uint::from_u128(18_446_744_073_709_551_629),
        // [2^64, 2^128) composite that drops into u64 and hits SPF
        (Uint::one() << 64) * Uint::from_u64(199_999),
        // [2^64, 2^128) composite that drops into u64 during small-prime division
        Uint::from_u64(10_007 * 10_009) * (Uint::one() << 40),
        // [2^64, 2^128) composite that remains > u64::MAX after small-prime division
        Uint::from_u128(1_000_000_007) * Uint::from_u128(18_446_744_073_709_551_557),
        // > u128::MAX composite that drops U512 -> u128 -> u64 + SPF
        (Uint::one() << 130) * Uint::from_u64(190_133),
        // > u128::MAX composite that drops U512 -> u128 -> u64 (> SPF)
        (Uint::one() << 130) * Uint::from_u64(10_007 * 10_009),
        // > u128::MAX composite that remains > u128::MAX after small-prime division
        Uint::from_u128(1_000_000_007)
            * Uint::from_u128(18_446_744_073_709_551_557)
            * Uint::from_u64(10_007)
            * Uint::from_u64(10_009),
    ];

    for val in &test_values {
        assert_eq!(
            quick_factor_u256_with_sieve(*val, &trial),
            quick_factor_u256(*val),
            "quick_factor_u256_with_sieve mismatch for {}",
            val
        );
    }

    // Verify custom small trial_division_limit values (including 2, 10, 100, 10_000),
    // an empty TrialSieve, and a manually constructed sieve containing primes > 10_000.
    let mut small_sieves: Vec<(u64, TrialSieve)> = [2u64, 10, 100, 10_000]
        .into_iter()
        .map(|limit| (limit, TrialSieve::new(limit)))
        .collect();
    small_sieves.push((
        0,
        TrialSieve {
            small_primes: Vec::new(),
            spf: Vec::new(),
        },
    ));
    small_sieves.push((
        20_000,
        TrialSieve {
            small_primes: vec![2, 3, 5, 7, 10_007, 10_009],
            spf: Vec::new(),
        },
    ));
    for (small_limit, small_trial) in small_sieves {
        for val in [
            Uint::from_u64(12),
            Uint::from_u64(10_007 * 10_009),
            Uint::from_u64(1_000_000_007),
            Uint::from_u128(18_446_744_073_709_551_629),
            (Uint::one() << 130) * Uint::from_u64(12),
        ] {
            assert_eq!(
                quick_factor_u256_with_sieve(val, &small_trial),
                quick_factor_u256(val),
                "mismatch for val={} with limit={}",
                val,
                small_limit
            );
        }
    }
}

#[test]
fn test_factor_sigma_cyclotomic_with_sieve_matches_baseline() {
    let trial = TrialSieve::new(200_000);

    let cases = [
        (3u64, 2u32),
        (2, 4),
        (3, 4),
        (2, 5),
        (5, 0),
        (17, 2),
        (10_007, 2),
        (10_007, 4),
        (100_003, 2),
        (100_003, 4),
        // > u64::MAX cyclotomic evaluation: Phi_5(249_989) ~ 3.9e21 > u64::MAX
        (249_989, 4),
        // > u64::MAX cyclotomic evaluation: Phi_7(100_003) ~ 10^30 > u64::MAX
        (100_003, 6),
    ];

    for (p, two_e) in cases {
        assert_eq!(
            factor_sigma_cyclotomic_with_sieve(p, two_e, &trial),
            factor_sigma_cyclotomic(p, two_e),
            "factor_sigma_cyclotomic_with_sieve mismatch for p={}, two_e={}",
            p,
            two_e
        );
    }
}

#[test]
fn test_quick_factor_u256_with_sieve_avoids_rho_for_medium_composites() {
    let trial = TrialSieve::new(200_000);

    // SPF-covered inputs (both direct SPF hits and inputs reducing into SPF after small-prime
    // division) must resolve with zero rho calls and exact parity with quick_factor_u256.
    let spf_covered_cases = [
        Uint::from_u64(12),
        Uint::from_u64(190_133), // 19 * 10_007 <= 200_000 (direct SPF hit)
        Uint::from_u64(199_999), // direct SPF hit
        Uint::from_u64(200_000), // direct SPF hit
        Uint::from_u64(190_133 * 1_024), // reduces into SPF after dividing by 2^10
        (Uint::one() << 64) * Uint::from_u64(190_133), // u128 -> u64 -> SPF hit
    ];
    for val in spf_covered_cases {
        reset_rho_factor_call_count();
        let res = quick_factor_u256_with_sieve(val, &trial);
        assert_eq!(
            rho_factor_call_count(),
            0,
            "SPF-covered input {} should resolve without rho fallback",
            val
        );
        assert_eq!(res, quick_factor_u256(val));
    }

    // Large 64-bit primes also avoid rho via sqrt bound or verified_is_prime
    for prime_val in [Uint::from_u64(10_000_019), Uint::from_u64(1_000_000_007)] {
        reset_rho_factor_call_count();
        let res = quick_factor_u256_with_sieve(prime_val, &trial);
        assert_eq!(
            rho_factor_call_count(),
            0,
            "Prime {} should resolve without rho fallback",
            prime_val
        );
        assert_eq!(
            res,
            FactorizationResult::Complete(smallvec::smallvec![prime_val])
        );
    }

    // Composites above 10^8 with factors > SIEVE_PRIME_GUARD_CUTOFF (10,000) hand off directly
    // to Pollard's rho after 10,000 rather than linearly scanning large prime tables, while
    // preserving complete factorization parity.
    let c1 = Uint::from_u64(10_007 * 10_009);
    reset_rho_factor_call_count();
    let res1 = quick_factor_u256_with_sieve(c1, &trial);
    assert!(
        rho_factor_call_count() > 0,
        "Composite 10_007 * 10_009 should hand off directly to rho after SIEVE_PRIME_GUARD_CUTOFF"
    );
    assert_eq!(
        res1,
        FactorizationResult::Complete(smallvec::smallvec![
            Uint::from_u64(10_007),
            Uint::from_u64(10_009),
        ])
    );
    assert_eq!(res1, quick_factor_u256(c1));

    let c2 = Uint::from_u64(100_003 * 100_019);
    reset_rho_factor_call_count();
    let res2 = quick_factor_u256_with_sieve(c2, &trial);
    assert!(
        rho_factor_call_count() > 0,
        "Composite 100_003 * 100_019 should hand off directly to rho after SIEVE_PRIME_GUARD_CUTOFF"
    );
    assert_eq!(
        res2,
        FactorizationResult::Complete(smallvec::smallvec![
            Uint::from_u64(100_003),
            Uint::from_u64(100_019),
        ])
    );
    assert_eq!(res2, quick_factor_u256(c2));

    let narrow_trial = TrialSieve::new(100_010);
    let res3 = quick_factor_u256_with_sieve(c2, &narrow_trial);
    assert_eq!(res3, res2);
}

#[test]
fn test_quick_factor_u256_with_sieve_u128_fast_path_zero_u512_divisions() {
    let trial = TrialSieve::new(200_000);

    // Inputs strictly in [2^64, 2^128) must execute zero 512-bit trial divisions.
    let u128_inputs = [
        // 65-bit prime
        Uint::from_u128(18_446_744_073_709_551_629),
        // Composite downgrading u128 -> u64 + SPF hit
        (Uint::one() << 70) * Uint::from_u64(199_999),
        // Composite downgrading u128 -> u64 (> SPF)
        (Uint::one() << 40) * Uint::from_u64(10_007 * 10_009),
        // Composite remaining in u128 after small-prime division
        Uint::from_u128(1_000_000_007) * Uint::from_u128(18_446_744_073_709_551_557),
    ];

    for val in u128_inputs {
        assert!(val.try_as_u64().is_none() && val.try_as_u128().is_some());
        reset_u512_trial_div_call_count();
        let sieve_res = quick_factor_u256_with_sieve(val, &trial);
        assert_eq!(
            u512_trial_div_call_count(),
            0,
            "Input {} in [2^64, 2^128) must execute zero U512 trial divisions",
            val
        );
        assert_eq!(sieve_res, quick_factor_u256(val));
    }

    // 65-bit to 128-bit cyclotomic evaluations also execute zero U512 trial divisions.
    for (p, two_e) in [(249_989u64, 4u32), (100_003u64, 6u32)] {
        reset_u512_trial_div_call_count();
        let sieve_res = factor_sigma_cyclotomic_with_sieve(p, two_e, &trial);
        assert_eq!(
            u512_trial_div_call_count(),
            0,
            "Cyclotomic evaluation (p={}, two_e={}) in [2^64, 2^128) must use u128 fast path",
            p,
            two_e
        );
        assert_eq!(sieve_res, factor_sigma_cyclotomic(p, two_e));
    }

    // Input > u128::MAX uses U512 loop and downgrades mid-loop to u128 -> u64 + SPF.
    let over_u128: Uint = (Uint::one() << 130) * Uint::from_u64(199_999);
    assert!(over_u128.try_as_u128().is_none());
    reset_u512_trial_div_call_count();
    let over_res = quick_factor_u256_with_sieve(over_u128, &trial);
    assert!(
        u512_trial_div_call_count() > 0,
        "Input > u128::MAX should enter U512 trial division before downgrading"
    );
    assert_eq!(over_res, quick_factor_u256(over_u128));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn prop_mul_mod_u512_all_widths(
        a_limbs in any::<[u64; 8]>(),
        b_limbs in any::<[u64; 8]>(),
        m_limbs in any::<[u64; 8]>(),
        m_regime in 0u8..4u8,
        a_unreduced in any::<bool>(),
        b_unreduced in any::<bool>(),
    ) {
        let mut m_bytes = [0u8; 64];
        let active_limbs = match m_regime {
            0 => 1, // m < 2^64
            1 => 2, // m < 2^128
            2 => 4, // m < 2^256
            _ => 8, // m up to 2^512 - 1
        };
        for (i, &limb) in m_limbs.iter().take(active_limbs).enumerate() {
            m_bytes[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
        }
        let mut m = Uint::from_le_bytes(m_bytes);
        if m == Uint::zero() {
            m = Uint::one();
        }

        let mut a_bytes = [0u8; 64];
        let mut b_bytes = [0u8; 64];
        for (i, &limb) in a_limbs.iter().enumerate() {
            a_bytes[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
        }
        for (i, &limb) in b_limbs.iter().enumerate() {
            b_bytes[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
        }
        let a_raw = Uint::from_le_bytes(a_bytes);
        let b_raw = Uint::from_le_bytes(b_bytes);
        let a = if a_unreduced { a_raw } else { a_raw % m };
        let b = if b_unreduced { b_raw } else { b_raw % m };

        let res = mul_mod_u512(a, b, m);
        let expected = reference_mul_mod_u512(a, b, m);
        prop_assert_eq!(res, expected);
        prop_assert_eq!(res, mul_mod_u512(b, a, m));
    }

    #[test]
    fn prop_mul_mod_u128(
        a in any::<u128>(),
        b in any::<u128>(),
        m in 1u128..=u128::MAX,
    ) {
        let res = mul_mod_u128(a, b, m);
        let expected = if m == 1 {
            0
        } else {
            let a_big = num_bigint::BigUint::from(a);
            let b_big = num_bigint::BigUint::from(b);
            let m_big = num_bigint::BigUint::from(m);
            u128::try_from((a_big * b_big) % m_big).unwrap()
        };
        prop_assert_eq!(res, expected);
        prop_assert_eq!(mul_mod_u128(a, b, m), mul_mod_u128(b, a, m));
    }

    #[test]
    fn prop_modpow_u256(
        base_u in any::<u128>(),
        exp_u in 0u64..10000u64,
        m_u in 1u128..=u128::MAX,
    ) {
        let base = Uint::from_u128(base_u);
        let exp = Uint::from_u64(exp_u);
        let modulus = Uint::from_u128(m_u);
        let res = modpow_u256(base, exp, modulus);
        if modulus <= Uint::one() {
            prop_assert_eq!(res, Uint::zero());
        } else {
            let base_big = num_bigint::BigUint::from(base_u);
            let exp_big = num_bigint::BigUint::from(exp_u);
            let m_big = num_bigint::BigUint::from(m_u);
            let expected_big = base_big.modpow(&exp_big, &m_big);
            let expected_u128 = u128::try_from(expected_big).unwrap();
            prop_assert_eq!(res, Uint::from_u128(expected_u128));
        }
    }

    #[test]
    fn prop_mod_inverse_u512_identity(
        a_u in 1u128..=u128::MAX,
        m_u in 2u128..=u128::MAX,
    ) {
        let a = Uint::from_u128(a_u);
        let m = Uint::from_u128(m_u);
        let g = gcd_u256(a, m);
        let inv_opt = mod_inverse_u512(a, m);
        if g == Uint::one() {
            let inv = inv_opt.expect("Inverse must exist for coprime a and m");
            prop_assert!(inv < m, "a_inv must be less than m");
            let prod_mod = mul_mod_u512(a, inv, m);
            prop_assert_eq!(prod_mod, Uint::one(), "Modular inverse identity (a * a_inv) % m == 1 failed");
        } else {
            prop_assert_eq!(inv_opt, None, "Inverse should not exist when gcd(a, m) > 1");
        }
    }

    #[test]
    fn prop_tonelli_shanks_quadratic_residue(
        p_idx in 0usize..1000usize,
        x_raw in any::<u64>(),
    ) {
        let primes = [
            3u64, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
            79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
            10007, 10009, 1000003, 1000033, 1000000007, 206158430209
        ];
        let p_val = primes[p_idx % primes.len()];
        let p = Int::from_u64(p_val);
        let x = Int::from_u64(x_raw % p_val);
        let n = mul_mod_u256(x.as_uint(), x.as_uint(), p.as_uint()).as_int();

        if let Some(r) = tonelli_shanks(n, p) {
            let sq = mul_mod_u256(r.as_uint(), r.as_uint(), p.as_uint()).as_int();
            prop_assert_eq!(sq, n, "Tonelli-Shanks output r^2 % p must equal n % p");
        } else {
            prop_assert!(false, "Tonelli-Shanks failed for valid quadratic residue n = x^2 mod p");
        }
    }

    #[test]
    fn prop_sigma_cached_multiplicativity(
        p_idx1 in 0usize..500usize,
        p_idx2 in 0usize..500usize,
        pow1 in 1u32..=5u32,
        pow2 in 1u32..=5u32,
    ) {
        let primes = [
            2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
            73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151
        ];
        let p1_val = primes[p_idx1 % primes.len()];
        let p2_val = primes[p_idx2 % primes.len()];
        if p1_val != p2_val {
            let cache = HashMap::new();
            let sig1 = sigma_cached(&cache, Uint::from_u64(p1_val), pow1);
            let sig2 = sigma_cached(&cache, Uint::from_u64(p2_val), pow2);

            let combined_sigma = sig1 * sig2;

            let mut sum = Uint::zero();
            let mut p1_p = Uint::one();
            let p1_u = Uint::from_u64(p1_val);
            let p2_u = Uint::from_u64(p2_val);

            for _ in 0..=pow1 {
                let mut p2_p = Uint::one();
                for _ in 0..=pow2 {
                    sum += p1_p * p2_p;
                    p2_p *= p2_u;
                }
                p1_p *= p1_u;
            }

            prop_assert_eq!(combined_sigma, sum, "sigma_cached multiplicativity failed for coprime inputs");
        }
    }

    #[test]
    fn prop_composite_tonelli_shanks_matches_solve_crt(
        mask in 1u8..32u8,
        x_raw in any::<u64>(),
    ) {
        let pool = [3u64, 5, 7, 11, 13];
        let mut factors = Vec::new();
        let mut total_mod = Uint::one();
        for (i, &p) in pool.iter().enumerate() {
            if (mask & (1u8 << i)) != 0 {
                let p_u = Uint::from_u64(p);
                factors.push(p_u);
                total_mod *= p_u;
            }
        }
        let x = Uint::from_u64(x_raw) % total_mod;
        let n = mul_mod_u512(x, x, total_mod).as_int();

        let mut iter = composite_tonelli_shanks(n, &factors);
        let mut roots: Vec<Int> = iter.by_ref().collect();
        prop_assert!(!iter.math_interruption);
        roots.sort();
        prop_assert!(roots.contains(&x.as_int()));
        for &r in &roots {
            prop_assert!(r >= Int::zero() && r < total_mod.as_int());
            prop_assert_eq!(mul_mod_u512(r.as_uint(), r.as_uint(), total_mod), n.as_uint());
        }
    }
}

#[test]
fn test_composite_tonelli_shanks_zero_ffi_calls_during_iteration() {
    crate::lean_ffi::initialize_lean_runtime();
    let factors: Vec<Uint> = [3u64, 5, 7, 11, 13]
        .into_iter()
        .map(Uint::from_u64)
        .collect();

    let calls_before_build = crate::lean_ffi::TEST_MOD_INVERSE_CALL_COUNT.with(|c| c.get());
    let mut iter = composite_tonelli_shanks(Int::one(), &factors);
    let calls_after_build = crate::lean_ffi::TEST_MOD_INVERSE_CALL_COUNT.with(|c| c.get());

    // Construction precomputes CRT weights with exactly k = 5 mod_inverse FFI calls.
    assert_eq!(
        calls_after_build - calls_before_build,
        factors.len(),
        "Expected exactly k modular inverse calls during composite_tonelli_shanks construction"
    );

    let roots: Vec<Int> = iter.by_ref().collect();
    let calls_after_iter = crate::lean_ffi::TEST_MOD_INVERSE_CALL_COUNT.with(|c| c.get());

    assert_eq!(roots.len(), 32);
    assert!(!iter.math_interruption);
    assert_eq!(
        calls_after_iter, calls_after_build,
        "RootIterator::next must make zero modular inverse FFI calls after construction"
    );

    // Also verify next_big() uses cached weights with zero extra FFI calls.
    let mut iter_big = composite_tonelli_shanks(Int::one(), &factors);
    let calls_before_big_iter = crate::lean_ffi::TEST_MOD_INVERSE_CALL_COUNT.with(|c| c.get());
    let mut big_count = 0usize;
    while iter_big.next_big().is_some() {
        big_count += 1;
    }
    let calls_after_big_iter = crate::lean_ffi::TEST_MOD_INVERSE_CALL_COUNT.with(|c| c.get());
    assert_eq!(big_count, 32);
    assert!(!iter_big.math_interruption);
    assert_eq!(calls_after_big_iter, calls_before_big_iter);
}

#[test]
fn test_composite_tonelli_shanks_parity_with_solve_crt() {
    crate::lean_ffi::initialize_lean_runtime();

    // Multi-factor including prime powers and powers of 2: 2^4 * 3^2 * 5 * 7 = 5040
    let factors: Vec<Uint> = [2u64, 2, 2, 2, 3, 3, 5, 7]
        .into_iter()
        .map(Uint::from_u64)
        .collect();
    let total_mod = Uint::from_u64(16 * 9 * 5 * 7);
    let n = Int::one();

    let mut iter = composite_tonelli_shanks(n, &factors);
    let mut actual: Vec<Int> = iter.by_ref().collect();
    assert!(!iter.math_interruption);
    actual.sort();

    // Build expected roots directly via solve_crt
    let r2 = solve_mod_2_k(n, 4);
    let r3 = vec![Int::from_u32(1), Int::from_u32(8)];
    let r5 = vec![Int::from_u32(1), Int::from_u32(4)];
    let r7 = vec![Int::from_u32(1), Int::from_u32(6)];
    let moduli = [
        Int::from_u32(16),
        Int::from_u32(9),
        Int::from_u32(5),
        Int::from_u32(7),
    ];
    let mut expected = Vec::new();
    for &a in &r2 {
        for &b in &r3 {
            for &c in &r5 {
                for &d in &r7 {
                    expected.push(solve_crt(&[a, b, c, d], &moduli).unwrap());
                }
            }
        }
    }
    expected.sort();
    assert_eq!(actual, expected);
    for &r in &actual {
        assert_eq!(
            mul_mod_u512(r.as_uint(), r.as_uint(), total_mod),
            Uint::one()
        );
    }

    // Single prime factor
    let single: Vec<Int> =
        composite_tonelli_shanks(Int::from_u32(4), &[Uint::from_u64(17)]).collect();
    let mut single_sorted = single;
    single_sorted.sort();
    assert_eq!(single_sorted, vec![Int::from_u32(2), Int::from_u32(15)]);

    // Quadratic non-residue (2 is a non-residue mod 5)
    let mut nr_iter =
        composite_tonelli_shanks(Int::from_u32(2), &[Uint::from_u64(3), Uint::from_u64(5)]);
    assert_eq!(nr_iter.next(), None);
    assert!(!nr_iter.math_interruption);
}

#[test]
fn test_mod_inverse_big_and_u512_edge_cases() {
    crate::lean_ffi::initialize_lean_runtime();

    // Modulus <= 1 or non-positive
    assert_eq!(mod_inverse_u512(Uint::from_u64(3), Uint::zero()), None);
    assert_eq!(mod_inverse_u512(Uint::from_u64(3), Uint::one()), None);
    assert_eq!(mod_inverse_big(Int::from_u32(3), Int::zero()), None);
    assert_eq!(mod_inverse_big(Int::from_u32(3), -Int::from_u32(7)), None);

    // Non-coprime and zero inputs
    assert_eq!(mod_inverse_u512(Uint::zero(), Uint::from_u64(17)), None);
    assert_eq!(
        mod_inverse_u512(Uint::from_u64(6), Uint::from_u64(15)),
        None
    );
    assert_eq!(mod_inverse_big(-Int::from_u32(6), Int::from_u32(15)), None);

    // Negative and positive 450-bit coprime inputs
    let m_u = (Uint::one() << 450) + Uint::from_u64(21);
    let a_u = (Uint::one() << 320) + Uint::from_u64(11);
    assert_eq!(gcd_u256(a_u, m_u), Uint::one());

    let inv_u = mod_inverse_u512(a_u, m_u).expect("512-bit coprime inverse must exist");
    assert!(inv_u < m_u);
    assert_eq!(mul_mod_u512(a_u, inv_u, m_u), Uint::one());

    let inv_pos = mod_inverse_big(a_u.as_int(), m_u.as_int()).expect("positive Int inverse");
    assert_eq!(inv_pos, inv_u.as_int());

    let inv_neg = mod_inverse_big(-a_u.as_int(), m_u.as_int()).expect("negative Int inverse");
    assert_eq!(inv_neg, (m_u - inv_u).as_int());
    let a_neg_mod = m_u - (a_u % m_u);
    assert_eq!(mul_mod_u512(a_neg_mod, inv_neg.as_uint(), m_u), Uint::one());
}

#[test]
fn test_verified_is_prime_skips_pocklington_below_2_64_and_enforces_at_or_above() {
    // Primes below 2^64 must return true via deterministic 12-base Miller-Rabin
    // without invoking generate_and_verify_pocklington.
    let primes_below_2_64 = [
        Uint::from_u64(2),
        Uint::from_u64(3),
        Uint::from_u64(9_973),
        Uint::from_u64(10_007),
        Uint::from_u64(1_000_000_000_039),
        Uint::from_u64(18_446_744_073_709_551_557), // 2^64 - 59 (largest prime < 2^64)
    ];
    for p in primes_below_2_64 {
        reset_pocklington_call_count();
        assert!(verified_is_prime(p), "Expected {} to be prime", p);
        assert_eq!(
            pocklington_call_count(),
            0,
            "verified_is_prime must not invoke generate_and_verify_pocklington for {} < 2^64",
            p
        );
    }

    // Composites below 2^64 (including 7-base strong pseudoprime 341550071728321 = 10670053 * 32010157)
    let composites_below_2_64 = [
        Uint::from_u64(10_007 * 10_009),
        Uint::from_u64(341_550_071_728_321),
        Uint::from_u64(18_446_744_073_709_551_558),
        Uint::from_u64(u64::MAX), // 2^64 - 1
    ];
    for c in composites_below_2_64 {
        reset_pocklington_call_count();
        assert!(!verified_is_prime(c), "Expected {} to be composite", c);
        assert_eq!(
            pocklington_call_count(),
            0,
            "verified_is_prime must not invoke generate_and_verify_pocklington for composite {}",
            c
        );
    }

    // Boundary inputs at or above 2^64
    let two_pow_64 = Uint::from_u128(1_u128 << 64);
    assert!(!verified_is_prime(two_pow_64));
    assert!(!verified_is_prime(two_pow_64 + Uint::one())); // 2^64 + 1 = 274177 * 67280421310721

    let primes_above_2_64 = [
        Uint::from_u128(18_446_744_073_709_551_629), // 2^64 + 13 (smallest prime > 2^64)
        Uint::from_u128(18_446_744_073_709_551_653), // 2^64 + 37
    ];
    for p in primes_above_2_64 {
        reset_pocklington_call_count();
        assert!(verified_is_prime(p), "Expected {} >= 2^64 to be prime", p);
        assert!(
            pocklington_call_count() >= 1,
            "verified_is_prime must invoke generate_and_verify_pocklington for {} >= 2^64",
            p
        );
    }
}

#[test]
fn test_quick_factor_u256_single_witness_and_small_prime_short_circuit() {
    // 1. Semiprimes below 2^64 with factors > 10_000 should record exactly 1 witness
    //    for the composite (no duplicate verified_is_prime in Pollard's rho).
    for (p, q) in [(10_007u64, 10_009u64), (100_003u64, 100_019u64)] {
        let composite = p * q;
        let guard = ScopedCompositenessWitnessGuard::begin();
        let res = quick_factor_u256(Uint::from_u64(composite));
        let witnesses = guard.take();

        assert_eq!(
            res,
            FactorizationResult::Complete(smallvec::smallvec![
                Uint::from_u64(p),
                Uint::from_u64(q),
            ])
        );
        let matching: Vec<_> = witnesses
            .iter()
            .filter(|w| w.candidate == composite)
            .collect();
        assert_eq!(
            matching.len(),
            1,
            "Expected exactly 1 compositeness witness for {}, got {:?}",
            composite,
            matching
        );
    }

    // 2. Prime in (10_000, 100_000_000) short-circuits after trial division without rho or witnesses.
    let small_prime = 99_999_989u64;
    let guard = ScopedCompositenessWitnessGuard::begin();
    reset_rho_factor_call_count();
    let res = quick_factor_u256(Uint::from_u64(small_prime));
    let witnesses = guard.take();
    assert_eq!(
        res,
        FactorizationResult::Complete(smallvec::smallvec![Uint::from_u64(small_prime)])
    );
    assert_eq!(rho_factor_call_count(), 0);
    assert!(witnesses.is_empty());
}

#[test]
fn test_recording_gate_guard_and_sharded_parallel_witnesses() {
    use rayon::prelude::*;

    assert!(is_compositeness_witness_recording_enabled());

    // While disabled, witness recording skips shard mutex writes and restores on drop.
    {
        let _guard = CompositenessWitnessRecordingGuard::disable();
        assert!(!is_compositeness_witness_recording_enabled());

        add_compositeness_witness(CompositenessWitness {
            candidate: 100_761_443,
            witness_type: "disabled_gate_sentinel".to_string(),
            witness: 10_037,
        });
        assert!(!verified_is_prime(Uint::from_u64(10_037 * 10_039)));

        let recorded = get_compositeness_witnesses();
        assert!(
            !recorded
                .iter()
                .any(|w| w.witness_type == "disabled_gate_sentinel"),
            "Witness must not be recorded while CompositenessWitnessRecordingGuard is active"
        );
    }

    // Drop guard must restore recording to enabled.
    assert!(is_compositeness_witness_recording_enabled());

    // Parallel Rayon workers write to sharded buckets; get_compositeness_witnesses
    // aggregates witnesses from every shard.
    let sentinel_type = "sharded_parallel_sentinel";
    let count = 256u64;
    (0..count).into_par_iter().for_each(|i| {
        add_compositeness_witness(CompositenessWitness {
            candidate: 200_000_000 + i,
            witness_type: sentinel_type.to_string(),
            witness: 2,
        });
    });

    let all = get_compositeness_witnesses();
    let mut seen: Vec<u64> = all
        .into_iter()
        .filter(|w| w.witness_type == sentinel_type)
        .map(|w| w.candidate)
        .collect();
    seen.sort_unstable();
    let expected: Vec<u64> = (0..count).map(|i| 200_000_000 + i).collect();
    assert_eq!(
        seen, expected,
        "get_compositeness_witnesses must return all witnesses recorded across parallel shards"
    );

    clear_compositeness_witnesses();
    assert!(
        !get_compositeness_witnesses()
            .iter()
            .any(|w| w.witness_type == sentinel_type),
        "clear_compositeness_witnesses must clear all shards"
    );
}

fn limbs_to_uint(limbs: [u64; 8], active_limbs: usize) -> Uint {
    let mut bytes = [0u8; 64];
    for (i, &limb) in limbs.iter().take(active_limbs).enumerate() {
        bytes[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
    }
    Uint::from_le_bytes(bytes)
}

#[test]
fn test_add_mod_u256_boundaries_against_biguint() {
    let u256_max =
        <Uint as bnum::cast::CastFrom<bnum::types::U256>>::cast_from(bnum::types::U256::MAX);
    let moduli = [
        Uint::one(),
        Uint::from_u64(2),
        Uint::from_u64(u64::MAX),
        Uint::from_u128(1u128 << 64),
        Uint::from_u128(u128::MAX),
        Uint::from_u128(u128::MAX) + Uint::one(),
        u256_max,
        u256_max + Uint::one(),
        Uint::MAX - Uint::one(),
        Uint::MAX,
    ];
    let operands = [
        Uint::zero(),
        Uint::one(),
        Uint::from_u64(u64::MAX - 1),
        Uint::from_u64(u64::MAX),
        Uint::from_u128(u128::MAX - 1),
        Uint::from_u128(u128::MAX),
        u256_max - Uint::one(),
        u256_max,
        Uint::MAX - Uint::one(),
        Uint::MAX,
    ];

    for &m in &moduli {
        let m_big = crate::biguint_verify::uint_to_biguint(m);
        for &a in &operands {
            let a_big = crate::biguint_verify::uint_to_biguint(a);
            for &b in &operands {
                let b_big = crate::biguint_verify::uint_to_biguint(b);
                let expected =
                    crate::biguint_verify::biguint_to_uint(&((&a_big + &b_big) % &m_big)).unwrap();
                assert_eq!(
                    add_mod_u256(a, b, m),
                    expected,
                    "add_mod_u256 mismatch for a={a}, b={b}, m={m}"
                );
            }
        }
    }
}

#[test]
#[should_panic(expected = "m must be greater than 0")]
fn test_add_mod_u256_zero_modulus_panics() {
    let _ = add_mod_u256(Uint::from_u64(5), Uint::from_u64(7), Uint::zero());
}

#[test]
#[should_panic(expected = "m must be greater than 0")]
fn test_pow_mod_u128_zero_modulus_panics() {
    let _ = pow_mod_u128(5, 3, 0);
}

#[test]
fn test_modpow_u256_and_pow_mod_u128_boundaries() {
    // modulus <= 1 returns 0
    assert_eq!(
        modpow_u256(Uint::from_u64(5), Uint::from_u64(3), Uint::zero()),
        Uint::zero()
    );
    assert_eq!(
        modpow_u256(Uint::from_u64(5), Uint::from_u64(3), Uint::one()),
        Uint::zero()
    );
    assert_eq!(
        modpow_u256(Uint::zero(), Uint::zero(), Uint::one()),
        Uint::zero()
    );
    assert_eq!(pow_mod_u128(5, 3, 1), 0);
    assert_eq!(pow_mod_u128(0, 0, 1), 0);

    // exp == 0 with modulus > 1 returns 1
    assert_eq!(pow_mod_u128(0, 0, 7), 1);
    assert_eq!(pow_mod_u128(u128::MAX, 0, u128::MAX), 1);
    assert_eq!(
        modpow_u256(Uint::MAX, Uint::zero(), Uint::from_u64(7)),
        Uint::one()
    );
    assert_eq!(modpow_u256(Uint::MAX, Uint::zero(), Uint::MAX), Uint::one());

    let u256_max =
        <Uint as bnum::cast::CastFrom<bnum::types::U256>>::cast_from(bnum::types::U256::MAX);
    let bases = [
        Uint::zero(),
        Uint::one(),
        Uint::from_u64(u64::MAX),
        Uint::from_u128(u128::MAX),
        Uint::from_u128(u128::MAX) + Uint::from_u64(17),
        u256_max,
        Uint::MAX,
    ];
    let exps = [
        Uint::zero(),
        Uint::one(),
        Uint::from_u64(2),
        Uint::from_u64(65537),
        Uint::from_u128(u128::MAX),
        Uint::from_u128(u128::MAX) + Uint::one(),
        (Uint::one() << 200) + Uint::from_u64(13),
    ];
    let moduli = [
        Uint::from_u64(2),
        Uint::from_u64(18_446_744_073_709_551_557),
        Uint::from_u128(u128::MAX - 158),
        Uint::from_u128(u128::MAX),
        Uint::from_u128(u128::MAX) + Uint::from_u64(2),
        u256_max,
        (Uint::one() << 300) + Uint::from_u64(157),
        Uint::MAX,
    ];

    for &m in &moduli {
        let m_big = crate::biguint_verify::uint_to_biguint(m);
        for &b in &bases {
            let b_big = crate::biguint_verify::uint_to_biguint(b);
            for &e in &exps {
                let e_big = crate::biguint_verify::uint_to_biguint(e);
                let expected =
                    crate::biguint_verify::biguint_to_uint(&b_big.modpow(&e_big, &m_big)).unwrap();
                assert_eq!(
                    modpow_u256(b, e, m),
                    expected,
                    "modpow_u256 mismatch for base={b}, exp={e}, modulus={m}"
                );
            }
        }
    }
}

fn reference_gcd_biguint(
    mut a: num_bigint::BigUint,
    mut b: num_bigint::BigUint,
) -> num_bigint::BigUint {
    use num_traits::Zero;
    while !b.is_zero() {
        let r = a % &b;
        a = b;
        b = r;
    }
    a
}

#[test]
fn test_gcd_u256_boundaries_and_downcast() {
    let u256_max =
        <Uint as bnum::cast::CastFrom<bnum::types::U256>>::cast_from(bnum::types::U256::MAX);
    let values = [
        Uint::zero(),
        Uint::one(),
        Uint::from_u64(42),
        Uint::from_u64(u64::MAX),
        Uint::from_u128(1u128 << 64),
        Uint::from_u128(u128::MAX),
        Uint::from_u128(u128::MAX) + Uint::one(),
        u256_max,
        (Uint::one() << 300) * Uint::from_u64(1_000_000_007),
        (Uint::one() << 450) + Uint::from_u64(9973),
        Uint::MAX - Uint::one(),
        Uint::MAX,
    ];

    for &x in &values {
        assert_eq!(gcd_u256(Uint::zero(), x), x);
        assert_eq!(gcd_u256(x, Uint::zero()), x);
        assert_eq!(gcd_u256(x, x), x);
    }

    for &a in &values {
        let a_big = crate::biguint_verify::uint_to_biguint(a);
        for &b in &values {
            let b_big = crate::biguint_verify::uint_to_biguint(b);
            let expected = crate::biguint_verify::biguint_to_uint(&reference_gcd_biguint(
                a_big.clone(),
                b_big,
            ))
            .unwrap();
            assert_eq!(
                gcd_u256(a, b),
                expected,
                "gcd_u256 mismatch for a={a}, b={b}"
            );
        }
    }
}

#[test]
fn test_tonelli_shanks_multi_width_and_cached_crt_parity() {
    // Primes across 64-bit, 128-bit, and 256-bit widths
    let primes = [
        Uint::from_u64(2),
        Uint::from_u64(18_446_744_073_709_551_557), // 2^64 - 59
        Uint::from_u128(u128::MAX - 158),           // 2^128 - 159
        (Uint::one() << 255) - Uint::from_u64(19),  // 2^255 - 19
    ];

    assert_eq!(tonelli_shanks(Int::from_u32(5), Int::zero()), None);
    assert_eq!(tonelli_shanks(Int::from_u32(5), -Int::from_u32(7)), None);

    for &p_u in &primes {
        let p = p_u.as_int();
        assert_eq!(tonelli_shanks(Int::zero(), p), Some(Int::zero()));
        let x = Uint::from_u64(123_456_789) % p_u;
        let sq = mul_mod_u512(x, x, p_u).as_int();
        let r = tonelli_shanks(sq, p).expect("square must have a root");
        assert_eq!(mul_mod_u512(r.as_uint(), r.as_uint(), p_u), sq.as_uint());
        // Negative and unreduced residue inputs
        let r_neg = tonelli_shanks(sq - p, p).expect("negative congruent square must have a root");
        assert_eq!(
            mul_mod_u512(r_neg.as_uint(), r_neg.as_uint(), p_u),
            sq.as_uint()
        );
        let r_unred =
            tonelli_shanks(sq + p, p).expect("unreduced congruent square must have a root");
        assert_eq!(
            mul_mod_u512(r_unred.as_uint(), r_unred.as_uint(), p_u),
            sq.as_uint()
        );
    }

    // Verify cached CRT via composite_tonelli_shanks across >128-bit product of odd primes
    let p1 = Uint::from_u64(18_446_744_073_709_551_557);
    let p2 = Uint::from_u64(18_446_744_073_709_551_533);
    let p3 = Uint::from_u64(1_000_000_007);
    let factors = [p1, p2, p3];
    let n = Int::from_u64(49); // 7^2 is a quadratic residue mod every prime
    let mut iter = composite_tonelli_shanks(n, &factors);
    let roots: Vec<Int> = iter.by_ref().collect();
    assert!(!iter.math_interruption);
    assert_eq!(roots.len(), 8);
    let total_mod = p1 * p2 * p3;
    for r in roots {
        assert!(r >= Int::zero());
        assert!(r.as_uint() < total_mod);
        assert_eq!(
            mul_mod_u512(r.as_uint(), r.as_uint(), total_mod),
            Uint::from_u64(49)
        );
    }
}

#[test]
fn test_find_compositeness_witness_and_verified_is_prime_low_boundaries() {
    // Out-of-range inputs (<= 1 and >= 2^64)
    for x in [
        Uint::zero(),
        Uint::one(),
        Uint::from_u128(1u128 << 64),
        Uint::from_u128(1u128 << 64) + Uint::from_u64(13),
        Uint::MAX,
    ] {
        assert_eq!(find_compositeness_witness(x), None);
        assert!(!verified_is_prime_low(x));
    }

    // Divisor witnesses preserve exact 12-base order
    let w_even = find_compositeness_witness(Uint::from_u64(2 * 3 * 5)).unwrap();
    assert_eq!(w_even.witness_type, "divisor");
    assert_eq!(w_even.witness, 2);

    let w_37 = find_compositeness_witness(Uint::from_u64(37 * 41)).unwrap();
    assert_eq!(w_37.witness_type, "divisor");
    assert_eq!(w_37.witness, 37);

    // 341_550_071_728_321 = 10_670_053 * 32_010_157 is a strong pseudoprime to bases 2..=19,
    // so the first Miller-Rabin witness in bases_12 must be 23.
    let spsp = Uint::from_u64(341_550_071_728_321);
    assert!(!verified_is_prime_low(spsp));
    let w_mr = find_compositeness_witness(spsp).unwrap();
    assert_eq!(
        w_mr,
        CompositenessWitness {
            candidate: 341_550_071_728_321,
            witness_type: "miller_rabin".to_string(),
            witness: 23,
        }
    );

    // Largest 64-bit prime 2^64 - 59
    let largest_u64_prime = Uint::from_u64(18_446_744_073_709_551_557);
    assert!(verified_is_prime_low(largest_u64_prime));
    assert_eq!(find_compositeness_witness(largest_u64_prime), None);
}

#[test]
fn test_pollard_rho_brent_and_quick_factor_downcast_boundaries() {
    // Pollard's rho edge cases
    assert_eq!(pollard_rho_brent_u256(Uint::one()), None);
    assert_eq!(
        pollard_rho_brent_u256(Uint::from_u64(100)),
        Some(Uint::from_u64(2))
    );

    // 64-bit, 128-bit, and >128-bit semiprimes/composites
    let rho_cases = [
        Uint::from_u64(10_007 * 10_009),
        Uint::from_u128(1_000_003u128 * 1_000_000_000_039u128),
        Uint::from_u128(1_000_003u128) * Uint::from_u128(18_446_744_073_709_551_629u128),
        ((Uint::one() << 128) + Uint::from_u64(51)) * Uint::from_u64(10_007),
    ];
    for &n in &rho_cases {
        let d = pollard_rho_brent_u256(n).expect("pollard_rho_brent_u256 must find a factor");
        assert!(d > Uint::one() && d < n);
        assert_eq!(n % d, Uint::zero());
    }

    // quick_factor_u256 downcasting from >2^128 -> u128 -> u64, including repeated boundary primes
    let p_64 = Uint::from_u64(18_446_744_073_709_551_557); // 2^64 - 59
    let p_above_64 = Uint::from_u128(18_446_744_073_709_551_629); // 2^64 + 13
    let cases = [
        Uint::zero(),
        Uint::one(),
        Uint::from_u64(9_973 * 9_973),
        Uint::from_u128(2 * 3 * 5 * 9_973 * 9_973) * p_64,
        (Uint::one() << 130) * Uint::from_u64(9_973) * Uint::from_u64(10_007),
        Uint::from_u64(2 * 3 * 7 * 9_973) * p_above_64,
    ];

    for &n in &cases {
        match quick_factor_u256(n) {
            FactorizationResult::Complete(facs) => {
                if n <= Uint::one() {
                    assert!(facs.is_empty());
                } else {
                    let mut prod = Uint::one();
                    for window in facs.windows(2) {
                        assert!(window[0] <= window[1], "factors must be sorted");
                    }
                    for &f in &facs {
                        assert!(verified_is_prime(f), "factor {f} must be prime");
                        prod *= f;
                    }
                    assert_eq!(prod, n, "product of factors must equal {n}");
                }
            }
            other => panic!("Expected Complete factorization for {n}, got {other:?}"),
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn prop_add_mod_u256_all_widths(
        a_limbs in any::<[u64; 8]>(),
        b_limbs in any::<[u64; 8]>(),
        m_limbs in any::<[u64; 8]>(),
        m_regime in 0u8..4u8,
        a_unreduced in any::<bool>(),
        b_unreduced in any::<bool>(),
    ) {
        let active_limbs = match m_regime {
            0 => 1,
            1 => 2,
            2 => 4,
            _ => 8,
        };
        let mut m = limbs_to_uint(m_limbs, active_limbs);
        if m == Uint::zero() {
            m = Uint::one();
        }
        let a_raw = limbs_to_uint(a_limbs, 8);
        let b_raw = limbs_to_uint(b_limbs, 8);
        let a = if a_unreduced { a_raw } else { a_raw % m };
        let b = if b_unreduced { b_raw } else { b_raw % m };

        let a_big = crate::biguint_verify::uint_to_biguint(a);
        let b_big = crate::biguint_verify::uint_to_biguint(b);
        let m_big = crate::biguint_verify::uint_to_biguint(m);
        let expected =
            crate::biguint_verify::biguint_to_uint(&((a_big + b_big) % m_big)).unwrap();
        prop_assert_eq!(add_mod_u256(a, b, m), expected);
    }

    #[test]
    fn prop_modpow_u256_all_widths(
        base_limbs in any::<[u64; 8]>(),
        exp_u in 0u64..2000u64,
        m_limbs in any::<[u64; 8]>(),
        m_regime in 0u8..4u8,
        base_unreduced in any::<bool>(),
    ) {
        let active_limbs = match m_regime {
            0 => 1,
            1 => 2,
            2 => 4,
            _ => 8,
        };
        let mut m = limbs_to_uint(m_limbs, active_limbs);
        if m <= Uint::one() {
            m = Uint::from_u64(2);
        }
        let base_raw = limbs_to_uint(base_limbs, 8);
        let base = if base_unreduced { base_raw } else { base_raw % m };
        let exp = Uint::from_u64(exp_u);

        let b_big = crate::biguint_verify::uint_to_biguint(base);
        let e_big = crate::biguint_verify::uint_to_biguint(exp);
        let m_big = crate::biguint_verify::uint_to_biguint(m);
        let expected =
            crate::biguint_verify::biguint_to_uint(&b_big.modpow(&e_big, &m_big)).unwrap();
        prop_assert_eq!(modpow_u256(base, exp, m), expected);
    }

    #[test]
    fn prop_gcd_u256_all_widths(
        a_limbs in any::<[u64; 8]>(),
        b_limbs in any::<[u64; 8]>(),
        a_regime in 0u8..4u8,
        b_regime in 0u8..4u8,
    ) {
        let a_active = match a_regime { 0 => 1, 1 => 2, 2 => 4, _ => 8 };
        let b_active = match b_regime { 0 => 1, 1 => 2, 2 => 4, _ => 8 };
        let a = limbs_to_uint(a_limbs, a_active);
        let b = limbs_to_uint(b_limbs, b_active);

        let a_big = crate::biguint_verify::uint_to_biguint(a);
        let b_big = crate::biguint_verify::uint_to_biguint(b);
        let expected =
            crate::biguint_verify::biguint_to_uint(&reference_gcd_biguint(a_big, b_big)).unwrap();
        prop_assert_eq!(gcd_u256(a, b), expected);
    }

    #[test]
    fn prop_quick_factor_u256_multi_width_products(
        small_exp_2 in 0u32..140u32,
        small_idx_a in 0usize..10usize,
        small_idx_b in 0usize..10usize,
        med_idx in 0usize..4usize,
    ) {
        let small_primes = [3u64, 5, 7, 11, 13, 97, 997, 4999, 9967, 9973];
        let med_primes = [10_007u64, 10_009, 100_003, 1_000_003];
        let n = (Uint::one() << small_exp_2)
            * Uint::from_u64(small_primes[small_idx_a])
            * Uint::from_u64(small_primes[small_idx_b])
            * Uint::from_u64(med_primes[med_idx]);

        match quick_factor_u256(n) {
            FactorizationResult::Complete(facs) => {
                let mut prod = Uint::one();
                for window in facs.windows(2) {
                    prop_assert!(window[0] <= window[1]);
                }
                for &f in &facs {
                    prop_assert!(verified_is_prime(f));
                    prod *= f;
                }
                prop_assert_eq!(prod, n);
            }
            other => prop_assert!(false, "Expected Complete factorization, got {:?}", other),
        }
    }
}
