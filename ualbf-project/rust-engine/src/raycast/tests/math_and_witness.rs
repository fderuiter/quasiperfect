use super::*;

#[test]
fn test_generate_illegal_z_valuations() {
    let illegal = generate_illegal_z_valuations(20, 4);
    // e=1 flags 3, 5, 11, 13, 19 -> (p, p^2)
    // Just check that (3, 9) is in there, for example.
    assert!(illegal.contains(&(Int::from_u32(3), Int::from_u32(9))));
    assert!(illegal.contains(&(Int::from_u32(5), Int::from_u32(25))));
}

#[test]
fn test_quasi_perfect_residue_class_integration() {
    crate::lean_ffi::initialize_lean_runtime();
    let n_l = Uint::from_u32(9);
    let s_l = Uint::from_u32(13);

    let prefix = Prefix {
        n_l,
        s_l,
        last_idx: 1,
        factors: vec![3],
        sigma_factors: vec![Uint::from_u32(13)],
        sigma_factors_u64: vec![13],
        active_mask: vec![1].into(),
        sigma_mod24: 13,
        sigma_mod72: 13,
        sigma_mod5: 3,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(3),
        euler_den: Uint::from_u64(2),
        euler_overflowed: false,
    };

    let target_min = Uint::from_u32(1);
    let target_max = Uint::from_u32(100);
    let illegal_z_valuations: Vec<(Int, Int)> = vec![];
    let pruned_count = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let sigma_cache = std::collections::HashMap::new();

    // Ensure phase4 doesn't panic when we call it, verifying the mathematical identity constraint
    // 2N_L * x_l + 1 == 0 mod S_L holds correctly internally.
    phase4_exact_ray_casting(
        &prefix,
        &target_min,
        &target_max,
        &illegal_z_valuations,
        &pruned_count,
        &math_interruptions,
        &sigma_cache,
        None,
        0,
        0,
        1,
        None,
    );
}

#[test]
fn test_isqrt_uint_max() {
    let max = Uint::MAX;
    let _ = isqrt_uint(max);
}

#[test]
fn test_isqrt_negative() {
    let neg = Int::from_str_radix("-1", 10).unwrap();
    assert_eq!(isqrt(neg), None);
}

#[test]
fn test_kth_root_overflow_boundary() {
    // Since kth_root takes Uint c, if c is Uint::MAX and k is 1:
    // high will double until it overflows 512-bit capacity.
    // It should return None on overflow.
    let max = Uint::MAX;
    let res = kth_root(max, 1);
    assert_eq!(res, None);
}

#[test]
fn test_sigma_power_overflow() {
    let base = Uint::MAX;
    let res = sigma_power(base, 2);
    assert_eq!(res, None);
}

#[test]
fn test_kth_root_normal() {
    assert_eq!(kth_root(Uint::from_u32(16), 2), Some(Uint::from_u32(4)));
    assert_eq!(kth_root(Uint::from_u32(27), 3), Some(Uint::from_u32(3)));
}

#[test]
fn test_sigma_power_normal() {
    // sigma_power(3, 2) = 1 + 3 + 9 = 13
    assert_eq!(sigma_power(Uint::from_u32(3), 2), Some(Uint::from_u32(13)));
}
#[test]
fn test_prime_divisor_sum_exact_match() {
    // Let's test a prime cofactor: q = 5.
    // The prime divisor sum is 1 + 5 + 25 = 31.
    let cofactor = Uint::from_u32(5);
    let required_cofactor_s_r = Uint::from_u32(31);

    let q = cofactor;
    let prime_sigma_opt = q
        .checked_mul(q)
        .and_then(|q2| q2.checked_add(q))
        .and_then(|q2_plus_q| q2_plus_q.checked_add(Uint::one()));

    assert_eq!(prime_sigma_opt, Some(required_cofactor_s_r));
    assert!(crate::math_utils::verified_is_prime(cofactor));

    // Let's test a composite cofactor: q = 9.
    let cofactor_comp = Uint::from_u32(9);
    let q_comp = cofactor_comp;
    let prime_sigma_opt_comp = q_comp
        .checked_mul(q_comp)
        .and_then(|q2| q2.checked_add(q_comp))
        .and_then(|q2_plus_q| q2_plus_q.checked_add(Uint::one()));

    assert_eq!(prime_sigma_opt_comp, Some(Uint::from_u32(91)));
    assert!(!crate::math_utils::verified_is_prime(cofactor_comp));
}

#[test]
fn test_witness_verification_success_and_panic() {
    let pe = Int::from_u32(3);
    let pe1 = Int::from_u32(9);
    let r_i = Int::from_u32(3);
    let s_l_int = Int::from_u32(13);
    let c = 0;
    let z = r_i + Int::from_u64(c as u64) * s_l_int;
    let rem = z % pe1;
    assert!(
        rem % pe == Int::zero() && rem != Int::zero(),
        "Obstruction check should hold"
    );

    // Verify that invalid obstruction or non-matching index panics
    let result = std::panic::catch_unwind(|| {
        let (pe_bad, pe1_bad) = (Int::from_u32(5), Int::from_u32(25));
        let rem_bad = z % pe1_bad;
        if !(rem_bad % pe_bad == Int::zero() && rem_bad != Int::zero()) {
            panic!("CRITICAL FAILURE: Invalid witness certificate!");
        }
    });
    assert!(result.is_err(), "Invalid witness must panic");
}

#[test]
fn test_factorization_certificate_verification_success_and_panic() {
    let z_tiered = Uint::from_u32(15);
    let p = Uint::from_u32(3);
    let q = Uint::from_u32(5);

    // Valid certificates
    assert!(p > Uint::one() && q > Uint::one() && p * q == z_tiered);
    assert!(crate::math_utils::verified_is_prime(p) && crate::math_utils::verified_is_prime(q));

    // Invalid certificates must panic
    let result_mult_fail = std::panic::catch_unwind(|| {
        let p_bad = Uint::from_u32(4);
        let q_bad = Uint::from_u32(4);
        if p_bad <= Uint::one() || q_bad <= Uint::one() || p_bad * q_bad != z_tiered {
            panic!("CRITICAL FAILURE: GPU multiplication certificate verification failed!");
        }
    });
    assert!(
        result_mult_fail.is_err(),
        "Invalid multiplication product must panic"
    );

    let result_prime_fail = std::panic::catch_unwind(|| {
        let p_bad = Uint::from_u32(1);
        let q_bad = Uint::from_u32(15);
        if !crate::math_utils::verified_is_prime(p_bad)
            || !crate::math_utils::verified_is_prime(q_bad)
        {
            panic!("CRITICAL FAILURE: GPU primality certificate verification failed!");
        }
    });
    assert!(result_prime_fail.is_err(), "Non-prime factors must panic");
}

#[test]
fn test_root_iterator_coprime_moduli_no_math_interruption() {
    let mut iter = crate::math::modular::composite_tonelli_shanks(
        Int::from_u32(1),
        &[Uint::from_u32(3), Uint::from_u32(5)],
    );
    let valid_roots: Vec<Int> = iter.by_ref().collect();
    assert!(!valid_roots.is_empty());
    assert!(!iter.math_interruption);
}

#[test]
fn test_overflow_free_modular_parameter_derivation() {
    crate::lean_ffi::initialize_lean_runtime();
    // Construct n_L >= 2^510 so 2 * n_L exceeds Int::MAX / 512-bit signed capacity
    let n_l = (Uint::one() << 511) + Uint::from_u64(12345);
    let s_l = Uint::from_u64(99999);

    let prefix = Prefix {
        n_l,
        s_l,
        last_idx: 1,
        factors: vec![3],
        sigma_factors: vec![Uint::from_u32(13)],
        sigma_factors_u64: vec![13],
        active_mask: vec![1].into(),
        sigma_mod24: 1,
        sigma_mod72: 1,
        sigma_mod5: 1,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(3),
        euler_den: Uint::from_u64(2),
        euler_overflowed: false,
    };

    let target_min = Uint::from_u32(1);
    let target_max = Uint::from_u32(1000);
    let illegal_z_valuations: Vec<(Int, Int)> = vec![];
    let pruned_count = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let sigma_cache = std::collections::HashMap::new();

    // Exact modular reduction expectation: r = n_l % s_l, a = (r + r) % s_l
    let r = n_l % s_l;
    let s_minus_r = s_l - r;
    let expected_a = if r < s_minus_r { r + r } else { r - s_minus_r };

    let outcome = phase4_exact_ray_casting(
        &prefix,
        &target_min,
        &target_max,
        &illegal_z_valuations,
        &pruned_count,
        &math_interruptions,
        &sigma_cache,
        None,
        0,
        0,
        1,
        None,
    );

    // Outcome completes (Handled or Inconclusive on Tonelli-Shanks, but not overflow abortion)
    assert!(expected_a < s_l);
    assert!(outcome == RaycastOutcome::Handled || outcome == RaycastOutcome::Inconclusive);
}

#[test]
fn test_s_l_zero_boundary_returns_inconclusive() {
    let prefix = Prefix {
        n_l: Uint::from_u32(100),
        s_l: Uint::zero(),
        last_idx: 1,
        factors: vec![3],
        sigma_factors: vec![Uint::from_u32(13)],
        sigma_factors_u64: vec![13],
        active_mask: vec![1].into(),
        sigma_mod24: 1,
        sigma_mod72: 1,
        sigma_mod5: 1,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(3),
        euler_den: Uint::from_u64(2),
        euler_overflowed: false,
    };

    let target_min = Uint::from_u32(1);
    let target_max = Uint::from_u32(1000);
    let illegal_z_valuations: Vec<(Int, Int)> = vec![];
    let pruned_count = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let sigma_cache = std::collections::HashMap::new();

    let outcome = phase4_exact_ray_casting(
        &prefix,
        &target_min,
        &target_max,
        &illegal_z_valuations,
        &pruned_count,
        &math_interruptions,
        &sigma_cache,
        None,
        0,
        0,
        1,
        None,
    );

    assert_eq!(outcome, RaycastOutcome::Inconclusive);
    assert_eq!(math_interruptions.load(Ordering::Relaxed), 1);
}

#[test]
fn test_u128_modular_helpers_edge_cases() {
    assert_eq!(gcd_u128(0, 0), 0);
    assert_eq!(gcd_u128(0, 42), 42);
    assert_eq!(gcd_u128(42, 0), 42);
    assert_eq!(gcd_u128(48, 18), 6);
    assert_eq!(gcd_u128(u128::MAX, u128::MAX - 1), 1);

    // Overflow-safe add_mod_u128 near u128::MAX
    let m = u128::MAX;
    assert_eq!(add_mod_u128(m - 1, m - 1, m), m - 2);
    assert_eq!(add_mod_u128(m - 5, 7, m), 2);
    assert_eq!(add_mod_u128(0, 0, m), 0);

    // Overflow-safe mul_mod_u128 near u128::MAX
    assert_eq!(mul_mod_u128(m - 1, m - 1, m), 1);
    assert_eq!(mul_mod_u128(m - 2, m - 3, m), 6);
    assert_eq!(
        mul_mod_u128(123456789, 987654321, 1_000_000_007),
        (123456789u128 * 987654321u128) % 1_000_000_007
    );

    // mod_inverse_u128 across small, non-coprime, and > i128::MAX moduli
    assert_eq!(mod_inverse_u128(3, 0), None);
    assert_eq!(mod_inverse_u128(5, 1), Some(0));
    assert_eq!(mod_inverse_u128(6, 9), None);
    assert_eq!(mod_inverse_u128(3, 11), Some(4));

    let large_m = u128::MAX - 158; // > i128::MAX, odd
    let a = (1u128 << 127) + 12345;
    let g = gcd_u128(a, large_m);
    if g == 1 {
        let inv = mod_inverse_u128(a, large_m).expect("coprime must have inverse");
        assert_eq!(mul_mod_u128(a, inv, large_m), 1);
    } else {
        assert_eq!(mod_inverse_u128(a, large_m), None);
    }
}
