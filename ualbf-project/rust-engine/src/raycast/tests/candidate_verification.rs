use super::*;

use proptest::prelude::*;

#[test]
fn test_verify_candidate_cpu_only_standard_semiprime() {
    crate::lean_ffi::initialize_lean_runtime();
    let sigma_cache = std::collections::HashMap::new();
    let res = verify_candidate_cpu_only(Uint::from_u32(5), Uint::from_u32(31), &sigma_cache);
    assert_eq!(res, CandidateCheckOutcome::Match);
}

#[test]
fn test_verify_candidate_cpu_only_three_prime_factors() {
    crate::lean_ffi::initialize_lean_runtime();
    let sigma_cache = std::collections::HashMap::new();
    // z_tiered = 3 * 5 * 7 = 105.
    // sigma(3^2) * sigma(5^2) * sigma(7^2) = 13 * 31 * 57 = 22971.
    let res = verify_candidate_cpu_only(Uint::from_u32(105), Uint::from_u32(22971), &sigma_cache);
    assert_eq!(res, CandidateCheckOutcome::Match);
}

#[test]
fn test_verify_candidate_cpu_only_repeated_prime_factors() {
    crate::lean_ffi::initialize_lean_runtime();
    let sigma_cache = std::collections::HashMap::new();
    // z_tiered = 3 * 3 * 5 = 45.
    // sigma(3^4) * sigma(5^2) = 121 * 31 = 3751.
    let res = verify_candidate_cpu_only(Uint::from_u32(45), Uint::from_u32(3751), &sigma_cache);
    assert_eq!(res, CandidateCheckOutcome::Match);
}

#[test]
fn test_verify_candidate_cpu_only_composite_remainder_above_10_8() {
    crate::lean_ffi::initialize_lean_runtime();
    let sigma_cache = std::collections::HashMap::new();
    // z_tiered = 10007 * 10009 = 100160063 (> 10^8).
    // Trial division in quick_factor_u256 stops at 10000, leaving remaining = 100160063.
    // Pollard's rho / ECM fallback factors 100160063 into [10007, 10009].
    // sigma(10007^2) = 1 + 10007 + 10007^2 = 100150057.
    // sigma(10009^2) = 1 + 10009 + 10009^2 = 100190091.
    // required_s_r = 100150057 * 100190091 = 10034045330366187.
    let z_tiered = Uint::from_u128(100160063);
    let required_s_r = Uint::from_u128(10034043324485187);
    let res = verify_candidate_cpu_only(z_tiered, required_s_r, &sigma_cache);
    assert_eq!(
        res,
        CandidateCheckOutcome::Match,
        "verify_candidate_cpu_only must succeed when composite remainder >= 10^8 is factored"
    );
}

#[test]
fn test_verify_candidate_cpu_only_mismatched_required_sigma_warning() {
    crate::lean_ffi::initialize_lean_runtime();
    let sigma_cache = std::collections::HashMap::new();
    // z_tiered = 100160063 (> 10^8).
    let z_tiered = Uint::from_u128(100160063);
    // Incorrect required_s_r
    let incorrect_s_r = Uint::from_u128(99999999);
    let res = verify_candidate_cpu_only(z_tiered, incorrect_s_r, &sigma_cache);
    assert_eq!(
        res,
        CandidateCheckOutcome::ProvenNonMatch,
        "verify_candidate_cpu_only must return ProvenNonMatch on mismatched sigma requirement"
    );
}

#[test]
fn test_factor_slice_presorted_assertion() {
    let sorted = [Uint::from_u32(3), Uint::from_u32(5), Uint::from_u32(7)];
    assert!(sorted.windows(2).all(|w| w[0] <= w[1]));

    let unsorted = [Uint::from_u32(7), Uint::from_u32(3), Uint::from_u32(5)];
    assert!(!unsorted.windows(2).all(|w| w[0] <= w[1]));
}

#[test]
fn test_thread_local_raycast_vector_pooling() {
    crate::lean_ffi::initialize_lean_runtime();
    let n_l = Uint::from_u32(6);
    let s_l = Uint::from_u32(13);

    let prefix = Prefix {
        n_l,
        s_l,
        last_idx: 1,
        factors: vec![2, 3],
        sigma_factors: vec![Uint::from_u32(13)],
        sigma_factors_u64: vec![13],
        active_mask: vec![1].into(),
        sigma_mod24: 13,
        sigma_mod72: 13,
        sigma_mod5: 3,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(6),
        euler_den: Uint::from_u64(2),
        euler_overflowed: false,
    };

    let target_min = Uint::from_u32(1);
    let target_max = Uint::from_u32(1000000);
    let illegal_z_valuations: Vec<(Int, Int)> = vec![];
    let pruned_count = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let sigma_cache = std::collections::HashMap::new();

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

    let cap1 = CANDIDATES_TO_FACTOR_POOL.with(|cell| cell.borrow().capacity());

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

    let cap2 = CANDIDATES_TO_FACTOR_POOL.with(|cell| cell.borrow().capacity());
    assert_eq!(
        cap1, cap2,
        "Thread-local candidate vector pool capacity must be retained across execution steps without reallocation"
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn prop_biguint_cold_path_matches_u512_hot_path(
        z_raw in 1u64..100_000u64,
        perturb in 0u64..3u64,
    ) {
        let sigma_cache = std::collections::HashMap::new();
        let z_u = Uint::from_u64(z_raw);
        let z_big = crate::biguint_verify::uint_to_biguint(z_u);

        // Compute exact sigma(z^2) via BigUint to test both Match and ProvenNonMatch paths
        let z_fact = crate::math_utils::quick_factor_u256(z_u);
        if let crate::math_utils::FactorizationResult::Complete(factors) = z_fact {
            let exact_sr_big =
                crate::biguint_verify::sigma_square_from_sorted_uint_factors_biguint(&factors);
            let test_sr_big = if perturb == 0 {
                exact_sr_big
            } else {
                exact_sr_big + num_bigint::BigUint::from(perturb)
            };
            if let Some(test_sr_u) = crate::biguint_verify::biguint_to_uint(&test_sr_big) {
                let hot_outcome = verify_candidate_cpu_only(z_u, test_sr_u, &sigma_cache);
                let cold_outcome =
                    crate::biguint_verify::verify_candidate_biguint(&z_big, &test_sr_big, None);
                prop_assert_eq!(hot_outcome, cold_outcome);
            }
        }
    }

    #[test]
    fn prop_isqrt_uint(
        n_u in any::<u128>(),
    ) {
        let n = Uint::from_u128(n_u);
        let r = isqrt_uint(n);
        let r_sq = r * r;
        let r_plus_1 = r + Uint::one();
        let next_sq = r_plus_1 * r_plus_1;

        prop_assert!(r_sq <= n, "r^2 <= n failed for n = {}", n);
        prop_assert!(n < next_sq, "n < (r+1)^2 failed for n = {}", n);
    }

    #[test]
    fn prop_isqrt_int(
        n_val in any::<i128>(),
    ) {
        let n = Int::from_str_radix(&n_val.to_string(), 10).unwrap();
        let r_opt = isqrt(n);
        if n_val < 0 {
            prop_assert_eq!(r_opt, None);
        } else {
            let r = r_opt.expect("isqrt should return Some for non-negative i128");
            let r_sq = r * r;
            let r_plus_1 = r + Int::one();
            let next_sq = r_plus_1 * r_plus_1;

            prop_assert!(r_sq <= n, "r^2 <= n failed for n = {}", n);
            prop_assert!(n < next_sq, "n < (r+1)^2 failed for n = {}", n);
        }
    }
}

#[test]
fn test_verify_candidate_cpu_only_over_256_bit_cofactor_is_unresolved() {
    crate::lean_ffi::initialize_lean_runtime();
    let sigma_cache = std::collections::HashMap::new();
    // M_127 = 2^127 - 1 is prime (> 10_000), so M_127^3 is a 381-bit composite with no
    // factors < 10_000; quick_factor_u256 immediately hits n > 2^256 and returns Partial.
    let m127 = (Uint::one() << 127) - Uint::one();
    let z_over_256 = m127 * m127 * m127;
    let outcome = verify_candidate_cpu_only(z_over_256, Uint::from_u32(12345), &sigma_cache);
    assert!(
        matches!(outcome, CandidateCheckOutcome::Unresolved { .. }),
        "cofactor > 256 bits must return Unresolved instead of silently dropping"
    );
}

#[test]
fn test_verify_candidate_cpu_only_512_bit_sigma_overflow_uses_biguint_fallback() {
    crate::lean_ffi::initialize_lean_runtime();
    let sigma_cache = std::collections::HashMap::new();
    // z = 3^200 has complete factorization [3; 200], and sigma(3^400) > 2^512!
    let mut z = Uint::one();
    for _ in 0..200 {
        z *= Uint::from_u32(3);
    }
    // Any 512-bit required_s_r cannot equal sigma(3^400) > 2^512, so cold BigUint path
    // must cleanly prove ProvenNonMatch without panicking or returning Unresolved.
    let outcome = verify_candidate_cpu_only(z, Uint::MAX, &sigma_cache);
    assert_eq!(outcome, CandidateCheckOutcome::ProvenNonMatch);
}

#[test]
fn test_uint_chunk_iteration_above_usize_max_no_clamping() {
    crate::lean_ffi::initialize_lean_runtime();
    // Construct a narrow target window where z_min and z_max are both > usize::MAX * s_l,
    // so c_min and c_hi exceed usize::MAX. With Uint chunk iteration this finishes in 1 chunk
    // with zero math_interruptions and no usize clamping/overflow.
    let s_l = Uint::from_u32(13);
    let n_l = Uint::from_u32(9);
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

    let base_c = Uint::from_u128(u64::MAX as u128) + Uint::from_u32(100);
    let z_lo = base_c * s_l;
    let z_hi = (base_c + Uint::from_u32(2)) * s_l;
    let target_min = n_l * z_lo * z_lo;
    let target_max = n_l * z_hi * z_hi;

    let pruned_count = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let sigma_cache = std::collections::HashMap::new();

    let outcome = phase4_exact_ray_casting(
        &prefix,
        &target_min,
        &target_max,
        &[],
        &pruned_count,
        &math_interruptions,
        &sigma_cache,
        None,
        0,
        0,
        1,
        None,
    );
    assert_eq!(outcome, RaycastOutcome::Handled);
    assert_eq!(math_interruptions.load(Ordering::Relaxed), 0);
}

#[test]
fn test_verify_candidate_cpu_only_allows_cofactors_5_and_7_mod_8() {
    crate::lean_ffi::initialize_lean_runtime();
    let sigma_cache = std::collections::HashMap::new();

    // Prime cofactors congruent to 5 and 7 (mod 8) must NOT be rejected by mod-8 obstruction,
    // because legendre_cattaneo_obstruction constrains prime divisors of sigma(N), not N.
    // z = 7 (7 mod 8): sigma(7^2) = 57
    assert_eq!(
        verify_candidate_cpu_only(Uint::from_u32(7), Uint::from_u32(57), &sigma_cache),
        CandidateCheckOutcome::Match
    );
    // z = 13 (5 mod 8): sigma(13^2) = 183
    assert_eq!(
        verify_candidate_cpu_only(Uint::from_u32(13), Uint::from_u32(183), &sigma_cache),
        CandidateCheckOutcome::Match
    );
    // Large prime cofactors > 10_000: 10007 (7 mod 8) and 10037 (5 mod 8)
    assert_eq!(10007 % 8, 7);
    assert_eq!(
        verify_candidate_cpu_only(
            Uint::from_u64(10007),
            Uint::from_u64(1 + 10007 + 10007 * 10007),
            &sigma_cache,
        ),
        CandidateCheckOutcome::Match
    );
    assert_eq!(10037 % 8, 5);
    assert_eq!(
        verify_candidate_cpu_only(
            Uint::from_u64(10037),
            Uint::from_u64(1 + 10037 + 10037 * 10037),
            &sigma_cache,
        ),
        CandidateCheckOutcome::Match
    );
    // Composite z with cofactor congruent to 7 mod 8 (3 * 10007) and 5 mod 8 (3 * 10037)
    assert_eq!(
        verify_candidate_cpu_only(
            Uint::from_u64(3 * 10007),
            Uint::from_u64(13 * (1 + 10007 + 10007 * 10007)),
            &sigma_cache,
        ),
        CandidateCheckOutcome::Match
    );
    assert_eq!(
        verify_candidate_cpu_only(
            Uint::from_u64(3 * 10037),
            Uint::from_u64(13 * (1 + 10037 + 10037 * 10037)),
            &sigma_cache,
        ),
        CandidateCheckOutcome::Match
    );
}
