use super::*;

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
