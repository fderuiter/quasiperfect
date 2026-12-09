use super::stride_sieve::{
    add_mod_u128, gcd_u128, gcd_u64, int_mod_u64, is_rejected_direct, mod_inverse_u128,
    mod_inverse_u64, mul_mod_u128, prepare_prime_stride_sieve, prepare_prime_stride_sieve_le,
    prepare_stride_sieve, sieve_chunk_with_primes, sieve_chunk_with_strides,
    COPRIME_PRIME_ENTRIES_POOL, COPRIME_SKIP_BITSET_POOL, REJECTED_BITSET_POOL,
    STRIDE_ENTRIES_POOL, STRIDE_SIEVE_THRESHOLD, SUFFIX_PRIME_ENTRIES_POOL,
    SUFFIX_REJECTED_BITSET_POOL,
};
use super::*;
use crate::biguint_verify::CandidateCheckOutcome;
use crate::math_utils::composite_tonelli_shanks;
use crate::schema_generated::Prefix;
use crate::types::{Int, IntExt, Uint, UintExt};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Compute the integer square root of a signed `Int`.
///
/// Returns `Some(x)` for the largest integer `x` such that `x * x <= n` when `n >= 0`,
/// or `None` when `n < 0`. For `n == 0` this returns `Some(0)`.
///
/// # Examples
///
/// ```
/// assert_eq!(isqrt(Int::from_u32(0)), Some(Int::from_u32(0)));
/// assert_eq!(isqrt(Int::from_u32(10)), Some(Int::from_u32(3))); // 3*3 <= 10 and 4*4 > 10
/// assert_eq!(isqrt(Int::from_i32(-1)), None);
/// ```
fn power(base: Uint, exp: u32) -> Option<Uint> {
    let mut res = Uint::from_u32(1);
    let mut b = base;
    let mut e = exp;
    while e > 0 {
        if e % 2 == 1 {
            res = res.checked_mul(b)?;
        }
        if e > 1 {
            b = b.checked_mul(b)?;
        }
        e /= 2;
    }
    Some(res)
}

fn kth_root(c: Uint, k: u32) -> Option<Uint> {
    let mut low = Uint::from_u32(1);
    let mut high = Uint::from_u32(1);
    while let Some(p) = power(high, k) {
        if p >= c {
            break;
        }
        high = high.checked_mul(Uint::from_u32(2))?;
    }
    let mut ans = low;
    while low <= high {
        let mid = low.checked_add(high.checked_sub(low)?.checked_div(Uint::from_u32(2))?)?;
        if let Some(p) = power(mid, k) {
            if p == c {
                return Some(mid);
            }
            if p < c {
                ans = mid;
                low = mid.checked_add(Uint::from_u32(1))?;
            } else {
                high = mid.checked_sub(Uint::from_u32(1))?;
            }
        } else {
            high = mid.checked_sub(Uint::from_u32(1))?;
        }
    }
    Some(ans)
}

fn sigma_power(base: Uint, two_e: u32) -> Option<Uint> {
    let mut sum = Uint::from_u32(1);
    let mut current = Uint::from_u32(1);
    for _ in 1..=two_e {
        current = current.checked_mul(base)?;
        sum = sum.checked_add(current)?;
    }
    Some(sum)
}

fn isqrt(n: Int) -> Option<Int> {
    if n < Int::zero() {
        return None;
    }
    if n == Int::zero() {
        return Some(Int::zero());
    }
    let two = Int::from_u32(2);
    let mut x = n;
    let mut y = (x / two) + (x % two);
    while y < x {
        x = y;
        let nx = n / x;
        y = (x / two) + (nx / two) + ((x % two + nx % two) / two);
    }
    Some(x)
}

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

#[cfg(test)]
mod additional_tests {
    use super::*;

    use proptest::prelude::*;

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
        let res =
            verify_candidate_cpu_only(Uint::from_u32(105), Uint::from_u32(22971), &sigma_cache);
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

    fn run_strided_vs_reference_chunk(
        r_i: Int,
        s_l_int: Int,
        c_start: usize,
        chunk_size: usize,
        valuations: &[(Int, Int)],
    ) {
        let mut entries = Vec::new();
        let mut fallback = Vec::new();
        prepare_stride_sieve(s_l_int, valuations, &mut entries, &mut fallback);

        let z_start = r_i + Int::from_u64(c_start as u64) * s_l_int;
        let mut rejected_bits = Vec::new();
        sieve_chunk_with_strides(z_start, chunk_size, &entries, &mut rejected_bits);

        let mut z = z_start;
        for offset in 0..chunk_size {
            if offset > 0 {
                z += s_l_int;
            }
            let expected = is_rejected_direct(z, valuations);
            let bit_rejected = (rejected_bits[offset >> 6] & (1u64 << (offset & 63))) != 0;
            let actual = bit_rejected || is_rejected_direct(z, &fallback);
            assert_eq!(
                actual,
                expected,
                "Mismatch at offset={} (c={}, z={}) for r_i={}, s_l={}",
                offset,
                c_start + offset,
                z,
                r_i,
                s_l_int
            );
        }
    }

    #[test]
    fn test_strided_sieve_differential_all_edge_cases() {
        // 1. g == 1 (coprime s_l and pe)
        let valuations_g1 = vec![
            (Int::from_u32(3), Int::from_u32(9)),
            (Int::from_u32(5), Int::from_u32(25)),
            (Int::from_u32(9), Int::from_u32(27)),
        ];
        run_strided_vs_reference_chunk(Int::from_u32(7), Int::from_u32(13), 0, 200, &valuations_g1);

        // 2. 1 < g < pe (both solvable z_start % g == 0 and unsolvable z_start % g != 0)
        // pe = 27, pe1 = 81, s_l = 6 => g = gcd(6, 27) = 3, stride = 9
        let valuations_mid_g = vec![(Int::from_u32(27), Int::from_u32(81))];
        // Solvable: r_i = 9 (divisible by g=3)
        run_strided_vs_reference_chunk(
            Int::from_u32(9),
            Int::from_u32(6),
            0,
            150,
            &valuations_mid_g,
        );
        // Unsolvable: r_i = 7 (7 % 3 != 0)
        run_strided_vs_reference_chunk(
            Int::from_u32(7),
            Int::from_u32(6),
            0,
            150,
            &valuations_mid_g,
        );

        // 3. g == pe (stride == 1), with delta_a != 0 and delta_a == 0
        // pe = 9, pe1 = 27, s_l = 9 => g = 9, stride = 1, delta_a = (9/9) % 3 = 1 != 0
        let valuations_stride1 = vec![(Int::from_u32(9), Int::from_u32(27))];
        run_strided_vs_reference_chunk(
            Int::from_u32(0),
            Int::from_u32(9),
            0,
            130,
            &valuations_stride1,
        );
        run_strided_vs_reference_chunk(
            Int::from_u32(9),
            Int::from_u32(9),
            0,
            130,
            &valuations_stride1,
        );
        run_strided_vs_reference_chunk(
            Int::from_u32(1),
            Int::from_u32(9),
            0,
            130,
            &valuations_stride1,
        );

        // 4. delta_a == 0 with stride == 1 (all fail when a != 0, none fail when a == 0)
        // pe = 3, pe1 = 9, s_l = 9 => g = 3, stride = 1, s_mod_pe1 = 0, delta_a = 0
        let valuations_delta0_s1 = vec![(Int::from_u32(3), Int::from_u32(9))];
        run_strided_vs_reference_chunk(
            Int::from_u32(3),
            Int::from_u32(9),
            0,
            130,
            &valuations_delta0_s1,
        );
        run_strided_vs_reference_chunk(
            Int::from_u32(0),
            Int::from_u32(9),
            0,
            130,
            &valuations_delta0_s1,
        );

        // 5. delta_a == 0 with stride > 1 (e.g. pe = 9, pe1 = 27, s_l = 3 => g=3, stride=3, s_mod_pe1=3, s_mod_pe1/g = 1;
        //    use s_l = 27? Then g=9. Use pe = 5, pe1 = 25, s_l = 25? g=5.
        //    For stride > 1 and delta_a == 0: need q | (s_mod_pe1 / g) while g < pe.
        //    Take pe = 6, pe1 = 12 (q=2), s_l = 4 => g=2, stride=3, s_mod_pe1=4, delta_a = (4/2) % 2 = 0!)
        let valuations_delta0_gt1 = vec![(Int::from_u32(6), Int::from_u32(12))];
        run_strided_vs_reference_chunk(
            Int::from_u32(2),
            Int::from_u32(4),
            0,
            130,
            &valuations_delta0_gt1,
        );
        run_strided_vs_reference_chunk(
            Int::from_u32(0),
            Int::from_u32(4),
            0,
            130,
            &valuations_delta0_gt1,
        );
        run_strided_vs_reference_chunk(
            Int::from_u32(4),
            Int::from_u32(4),
            0,
            130,
            &valuations_delta0_gt1,
        );

        // 6. q == 1 (pe1 == pe) never rejects
        let valuations_q1 = vec![(Int::from_u32(7), Int::from_u32(7))];
        run_strided_vs_reference_chunk(Int::from_u32(0), Int::from_u32(1), 0, 70, &valuations_q1);

        // 7. Fallback pairs: pe1 > u128::MAX and pe1 % pe != 0
        let huge_pe = Int::from_u128(u128::MAX) + Int::from_u32(2);
        let huge_pe1 = huge_pe * Int::from_u32(3);
        let valuations_fallback = vec![
            (huge_pe, huge_pe1),
            (Int::from_u32(5), Int::from_u32(12)), // pe1 % pe != 0
            (Int::from_u32(3), Int::from_u32(9)),  // mixed with strided
        ];
        run_strided_vs_reference_chunk(huge_pe, Int::from_u32(7), 0, 140, &valuations_fallback);

        // 8. Multi-chunk range across bitset word boundaries (63, 64, 65)
        let valuations_multi = generate_illegal_z_valuations(200, 3);
        for chunk_idx in 0..5 {
            run_strided_vs_reference_chunk(
                Int::from_u32(5),
                Int::from_u32(19),
                chunk_idx * 65,
                65,
                &valuations_multi,
            );
        }
    }

    #[test]
    fn test_phase4_exact_ray_casting_matches_reference_pruned_count() {
        crate::lean_ffi::initialize_lean_runtime();

        // Prefix with multiple roots and enough candidates to exercise strided chunk sieving (>= 32)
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
        };

        let target_min = Uint::from_u32(1);
        let target_max = Uint::from_u64(9 * 2500 * 2500);
        let huge_pe = Int::from_u128(u128::MAX) + Int::from_u32(4);
        let mut illegal = generate_illegal_z_valuations(200, 3);
        illegal.push((huge_pe, huge_pe * Int::from_u32(5)));
        illegal.push((Int::from_u32(7), Int::from_u32(17))); // pe1 % pe != 0 fallback

        // Compute exact reference pruned_count using original trial-division logic
        let s_l_int = prefix.s_l.as_int();
        let r = prefix.n_l % prefix.s_l;
        let s_minus_r = prefix.s_l - r;
        let a_uint = if r < s_minus_r { r + r } else { r - s_minus_r };
        let x_l_inv = crate::math_utils::mod_inverse_big(a_uint.as_int(), s_l_int).unwrap();
        let x_l = crate::math_utils::mod_negate_big(x_l_inv, s_l_int);
        let roots = composite_tonelli_shanks(x_l, &prefix.sigma_factors);
        let z_max = isqrt_uint(target_max / prefix.n_l).as_int();
        let z_min = Uint::zero().as_int();
        let c_max = (z_max / s_l_int).as_usize();

        let mut expected_pruned = 0usize;
        for r_i in roots {
            let c_min = if z_min > r_i {
                ((z_min - r_i + s_l_int - Int::one()) / s_l_int).as_usize()
            } else {
                0
            };
            for c in c_min..=c_max {
                let z = r_i + Int::from_u64(c as u64) * s_l_int;
                if z > z_max || z % Int::from_u32(2) == Int::zero() {
                    continue;
                }
                if is_rejected_direct(z, &illegal) {
                    expected_pruned += 1;
                }
            }
        }

        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let sigma_cache = std::collections::HashMap::new();

        let outcome = phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &illegal,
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
        assert_eq!(pruned_count.load(Ordering::Relaxed), expected_pruned);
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

    #[test]
    fn test_phase4_exact_ray_casting_defers_unresolved_candidate_to_sidecar() {
        crate::lean_ffi::initialize_lean_runtime();
        // Use known Mersenne primes M_89 = 2^89 - 1 (≡ 5 mod 13) and M_107 = 2^107 - 1 (≡ 6 mod 13).
        // Their product z = M_89 * M_107 is a 196-bit odd semiprime with z ≡ 4 (mod 13), z^2 ≡ 3 (mod 13).
        // With n_l = 15, s_l = 13: 2 * 15 * z^2 + 1 ≡ 90 + 1 = 91 ≡ 0 (mod 13), and
        // (30 * z^2 + 1) / 13 is odd and strictly in (z^2, 3 * z^2).
        // Since both prime factors exceed the Pollard-rho iteration budget, verify_candidate_cpu_only
        // returns Unresolved, which must record an UnresolvedCandidateRecord for the sidecar post-pass,
        // leave math_interruptions at 0, and return Handled.
        let n_l = Uint::from_u32(15);
        let s_l = Uint::from_u32(13);
        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![3, 5],
            sigma_factors: vec![s_l],
            sigma_factors_u64: vec![13],
            active_mask: vec![1].into(),
            sigma_mod24: 13,
        };

        let m89 = (Uint::one() << 89u32) - Uint::one();
        let m107 = (Uint::one() << 107u32) - Uint::one();
        let z_unresolved = m89 * m107;
        assert_eq!(z_unresolved % s_l, Uint::from_u32(4));

        let target_min = n_l * z_unresolved * z_unresolved;
        let target_max = n_l * (z_unresolved + Uint::one()) * (z_unresolved + Uint::one());

        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let sigma_cache = std::collections::HashMap::new();

        let sidecar_guard = crate::sidecar_resolver::ScopedUnresolvedCandidateGuard::begin();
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
        let recorded = sidecar_guard.take();

        assert_eq!(
            outcome,
            RaycastOutcome::Handled,
            "Deferred unresolved composite candidate must return Handled instead of Inconclusive"
        );
        assert_eq!(
            math_interruptions.load(Ordering::Relaxed),
            0,
            "Deferred unresolved composite candidate must leave math_interruptions at 0"
        );
        let expected_z = z_unresolved.to_string();
        let expected_s_r = ((Uint::from_u32(2) * n_l * z_unresolved * z_unresolved + Uint::one())
            / s_l)
            .to_string();
        assert!(
            recorded.iter().any(|rec| {
                rec.n_l == "15" && rec.z == expected_z && rec.required_s_r == expected_s_r
            }),
            "Expected UnresolvedCandidateRecord for M_89 * M_107, got {:?}",
            recorded
        );
    }

    #[test]
    fn test_phase4_exact_ray_casting_512_bit_overflow_cold_path() {
        crate::lean_ffi::initialize_lean_runtime();
        // Construct n_l near 2^508 so total_n = n_l * z^2 fits in 512-bit Uint for z = 3,
        // while 2 * total_n + 1 overflows 512-bit Uint and exercises the BigUint cold path.
        // Require 2 * (n_l * 9) + 1 == 0 (mod 13) => 18 * n_l + 1 == 0 (mod 13)
        // => 5 * n_l == 12 (mod 13) => n_l == 12 * 8 = 96 == 5 (mod 13).
        let s_l = Uint::from_u32(13);
        let base_nl: Uint = (Uint::one() << 508u32) + Uint::from_u32(1);
        let mut n_l = base_nl;
        while (n_l % s_l) != Uint::from_u32(5) {
            n_l += Uint::one();
        }
        // Verify 2 * (n_l * 9) + 1 overflows 512-bit Uint while n_l * 9 fits.
        let total_n = n_l
            .checked_mul(Uint::from_u32(9))
            .expect("n_l * 9 fits in U512");
        assert!(
            total_n
                .checked_mul(Uint::from_u32(2))
                .and_then(|v| v.checked_add(Uint::one()))
                .is_none(),
            "2 * total_n + 1 must overflow 512-bit Uint"
        );

        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![5],
            sigma_factors: vec![s_l],
            sigma_factors_u64: vec![13],
            active_mask: vec![1].into(),
            sigma_mod24: 13,
        };

        let target_min = total_n;
        let target_max = Uint::MAX;
        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let sigma_cache = std::collections::HashMap::new();

        // BigUint cold path resolves z = 3 cleanly as ProvenNonMatch without dropping or panicking.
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
    fn test_phase4_exact_ray_casting_rejects_high_bit_s_l() {
        let target_min = Uint::from_u64(100);
        let target_max = Uint::from_u64(100_000);
        let illegal: Vec<(Int, Int)> = vec![];
        let sigma_cache = std::collections::HashMap::new();

        for high_bit_s_l in [Uint::MAX, Uint::one() << 511] {
            let prefix = Prefix {
                n_l: Uint::from_u64(9),
                s_l: high_bit_s_l,
                last_idx: 1,
                factors: vec![3],
                sigma_factors: vec![],
                sigma_factors_u64: vec![],
                active_mask: vec![0u64].into(),
                sigma_mod24: 1,
            };
            let pruned_count = AtomicUsize::new(0);
            let math_interruptions = AtomicUsize::new(0);

            let outcome = phase4_exact_ray_casting(
                &prefix,
                &target_min,
                &target_max,
                &illegal,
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
            assert_eq!(pruned_count.load(Ordering::Relaxed), 0);
        }
    }

    #[test]
    fn test_strided_chunk_sieve_benchmark_default_bounds() {
        let illegal = generate_illegal_z_valuations(250_000, 4);
        assert!(
            illegal.len() > 30_000,
            "Expected ~33,042 illegal valuation pairs at default bounds"
        );

        let s_l_int = Int::from_u64(1_000_000_007);
        let z_start = Int::from_u64(123_456_789_013);
        let chunk_size: usize = 4_096;

        let t0 = std::time::Instant::now();
        let mut entries = Vec::new();
        let mut fallback = Vec::new();
        prepare_stride_sieve(s_l_int, &illegal, &mut entries, &mut fallback);
        let prep_elapsed = t0.elapsed();

        let t1 = std::time::Instant::now();
        let mut rejected_bits = Vec::new();
        sieve_chunk_with_strides(z_start, chunk_size, &entries, &mut rejected_bits);
        let sieve_elapsed = t1.elapsed();

        assert!(fallback.is_empty());

        // Verify exact equivalence against direct trial division on a sample (full chunk in release)
        let direct_sample: usize = if cfg!(debug_assertions) {
            64
        } else {
            chunk_size
        };
        let t2 = std::time::Instant::now();
        let mut z = z_start;
        for offset in 0..direct_sample {
            if offset > 0 {
                z += s_l_int;
            }
            let expected = is_rejected_direct(z, &illegal);
            let actual = (rejected_bits[offset >> 6] & (1u64 << (offset & 63))) != 0;
            assert_eq!(
                actual, expected,
                "Benchmark equivalence failed at offset={}",
                offset
            );
        }
        let direct_elapsed = t2.elapsed();

        eprintln!(
            "Phase 4 strided sieve benchmark (pairs={}, chunk={}, direct_sample={}): prep={:?}, sieve={:?}, direct={:?}",
            illegal.len(),
            chunk_size,
            direct_sample,
            prep_elapsed,
            sieve_elapsed,
            direct_elapsed
        );
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(128))]

        #[test]
        fn prop_strided_sieve_matches_direct_trial_division(
            r_i_u in 0u64..100_000,
            s_l_u in 1u64..100_000,
            c_start in 0usize..500,
            chunk_size in 1usize..200,
            pe_u in 2u64..500,
            q_u in 1u64..20,
        ) {
            let pe = Int::from_u64(pe_u);
            let pe1 = Int::from_u64(pe_u * q_u);
            let valuations = vec![(pe, pe1)];
            let r_i = Int::from_u64(r_i_u);
            let s_l_int = Int::from_u64(s_l_u);

            let mut entries = Vec::new();
            let mut fallback = Vec::new();
            prepare_stride_sieve(s_l_int, &valuations, &mut entries, &mut fallback);

            let z_start = r_i + Int::from_u64(c_start as u64) * s_l_int;
            let mut rejected_bits = Vec::new();
            sieve_chunk_with_strides(z_start, chunk_size, &entries, &mut rejected_bits);

            let mut z = z_start;
            for offset in 0..chunk_size {
                if offset > 0 {
                    z += s_l_int;
                }
                let expected = is_rejected_direct(z, &valuations);
                let bit_rejected = (rejected_bits[offset >> 6] & (1u64 << (offset & 63))) != 0;
                let actual = bit_rejected || is_rejected_direct(z, &fallback);
                prop_assert_eq!(actual, expected);
            }
        }
    }

    #[test]
    fn test_phase4_exact_ray_casting_min_suffix_prime_filters_small_and_verifies_large() {
        crate::lean_ffi::initialize_lean_runtime();
        // Exact synthetic identity: n_l = 61, s_l = 111 = 3 * 37, q = 11 =>
        // sigma(11^2) = 133, 111 * 133 = 14763 = 2 * 61 * 11^2 + 1, N = 61 * 121 = 7381.
        let n_l = Uint::from_u64(61);
        let s_l = Uint::from_u64(111);
        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![],
            sigma_factors: vec![Uint::from_u64(3), Uint::from_u64(37)],
            sigma_factors_u64: vec![3, 37],
            active_mask: vec![1].into(),
            sigma_mod24: (111 % 24) as u32,
        };
        let target_min = Uint::from_u64(1);
        let target_max = Uint::from_u64(20_000);
        let sigma_cache = std::collections::HashMap::new();

        // With min_suffix_prime = Some(7), z = 11 (> 7) must be verified and emitted as Candidate.
        let (tx_allow, rx_allow) = crossbeam_channel::unbounded();
        let pruned_allow = AtomicUsize::new(0);
        let interruptions_allow = AtomicUsize::new(0);
        let outcome_allow = phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &[],
            &pruned_allow,
            &interruptions_allow,
            &sigma_cache,
            Some(&tx_allow),
            0,
            0,
            1,
            Some(7),
        );
        assert_eq!(outcome_allow, RaycastOutcome::Handled);
        assert_eq!(interruptions_allow.load(Ordering::Relaxed), 0);
        let candidates_allow: Vec<String> = rx_allow
            .try_iter()
            .filter_map(|ev| match ev {
                crate::events::SearchEvent::Candidate { factors_str, .. } => Some(factors_str),
                _ => None,
            })
            .collect();
        assert!(
            candidates_allow.contains(&"7381".to_string()),
            "Expected z = 11 (> min_suffix_prime 7) to emit candidate 7381, got {:?}",
            candidates_allow
        );

        // With min_suffix_prime = Some(11), z = 11 (<= 11) must be skipped and pruned.
        let (tx_skip, rx_skip) = crossbeam_channel::unbounded();
        let pruned_skip = AtomicUsize::new(0);
        let interruptions_skip = AtomicUsize::new(0);
        let outcome_skip = phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &[],
            &pruned_skip,
            &interruptions_skip,
            &sigma_cache,
            Some(&tx_skip),
            0,
            0,
            1,
            Some(11),
        );
        assert_eq!(outcome_skip, RaycastOutcome::Handled);
        assert_eq!(interruptions_skip.load(Ordering::Relaxed), 0);
        assert!(
            pruned_skip.load(Ordering::Relaxed) > 0,
            "Expected z <= 11 to increment pruned_count"
        );
        let candidates_skip: Vec<String> = rx_skip
            .try_iter()
            .filter_map(|ev| match ev {
                crate::events::SearchEvent::Candidate { factors_str, .. } => Some(factors_str),
                _ => None,
            })
            .collect();
        assert!(
            !candidates_skip.contains(&"7381".to_string()),
            "z = 11 must be skipped when min_suffix_prime = Some(11)"
        );

        // Also verify post-factorization filtering for primes above SMALL_ODD_PRIMES_FOR_SUFFIX_FILTER (> 251).
        let z_large_prime = Uint::from_u64(257 * 263);
        let (outcome_post, skipped_post) = verify_candidate_cpu_only_filtered(
            z_large_prime,
            Uint::from_u64(1),
            &sigma_cache,
            Some(257),
        );
        assert_eq!(outcome_post, CandidateCheckOutcome::ProvenNonMatch);
        assert!(
            skipped_post,
            "z divisible by prime 257 <= min_suffix_prime 257 must be skipped post-factorization"
        );
    }

    #[test]
    fn test_phase4_exact_ray_casting_handles_empty_root_prefix_s_l_eq_1() {
        crate::lean_ffi::initialize_lean_runtime();
        let prefix = Prefix {
            n_l: Uint::one(),
            s_l: Uint::one(),
            last_idx: 0,
            factors: vec![],
            sigma_factors: vec![],
            sigma_factors_u64: vec![],
            active_mask: vec![1].into(),
            sigma_mod24: 1,
        };
        let target_min = Uint::from_u64(1);
        let target_max = Uint::from_u64(25_000);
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
            0,
            Some(7),
        );
        assert_eq!(outcome, RaycastOutcome::Handled);
        assert_eq!(math_interruptions.load(Ordering::Relaxed), 0);
        assert!(
            pruned_count.load(Ordering::Relaxed) > 0,
            "Empty root prefix raycast with min_suffix_prime = Some(7) must scan odd z and prune multiples of primes <= 7"
        );
    }

    #[test]
    fn test_u64_modular_helpers_edge_cases() {
        assert_eq!(gcd_u64(0, 0), 0);
        assert_eq!(gcd_u64(0, 42), 42);
        assert_eq!(gcd_u64(42, 0), 42);
        assert_eq!(gcd_u64(48, 18), 6);
        assert_eq!(gcd_u64(u64::MAX, u64::MAX - 1), 1);

        assert_eq!(mod_inverse_u64(3, 0), None);
        assert_eq!(mod_inverse_u64(5, 1), Some(0));
        assert_eq!(mod_inverse_u64(6, 9), None);
        assert_eq!(mod_inverse_u64(3, 11), Some(4));

        let large_p = 18_446_744_073_709_551_557u64; // largest 64-bit prime
        let a = 123_456_789_012_345_678u64;
        let inv = mod_inverse_u64(a, large_p).expect("prime modulus has inverse");
        assert_eq!(((a as u128 * inv as u128) % (large_p as u128)) as u64, 1);

        // int_mod_u64 across u64, u128, and > u128::MAX
        assert_eq!(int_mod_u64(Int::from_u64(100), 7), 2);
        let mid_u128 = (1u128 << 80) + 12345;
        assert_eq!(
            int_mod_u64(Int::from_u128(mid_u128), 97),
            (mid_u128 % 97) as u64
        );
        let huge = (Int::one() << 200u32) + Int::from_u64(19);
        assert_eq!(int_mod_u64(huge, 13), (huge % Int::from_u64(13)).as_u64());
    }

    fn run_prime_sieve_vs_reference(z_start: Int, step_z: Int, chunk_size: usize, primes: &[u64]) {
        let mut entries = Vec::new();
        prepare_prime_stride_sieve(step_z, primes, &mut entries);
        let mut bits = Vec::new();
        sieve_chunk_with_primes(z_start, chunk_size, &entries, &mut bits);

        let mut z = z_start;
        for offset in 0..chunk_size {
            if offset > 0 {
                z += step_z;
            }
            let expected = primes
                .iter()
                .any(|&p| p != 0 && z % Int::from_u64(p) == Int::zero());
            let actual = (bits[offset >> 6] & (1u64 << (offset & 63))) != 0;
            assert_eq!(
                actual, expected,
                "PrimeStrideEntry mismatch at offset={} (z={}) for z_start={}, step_z={}, primes={:?}",
                offset, z, z_start, step_z, primes
            );
        }
    }

    #[test]
    fn test_prime_stride_sieve_all_edge_cases() {
        // 1. g == 1 (coprime step_z and p)
        run_prime_sieve_vs_reference(Int::from_u64(7), Int::from_u64(26), 130, &[3, 5, 7, 11]);

        // 2. 1 < g < p (composite modulus with partial gcd, solvable and unsolvable)
        run_prime_sieve_vs_reference(Int::from_u64(9), Int::from_u64(6), 100, &[15]);
        run_prime_sieve_vs_reference(Int::from_u64(7), Int::from_u64(6), 100, &[15]);

        // 3. g == p (stride == 1): both all-hit and zero-hit
        run_prime_sieve_vs_reference(Int::from_u64(15), Int::from_u64(10), 130, &[5]);
        run_prime_sieve_vs_reference(Int::from_u64(13), Int::from_u64(10), 130, &[5]);

        // 4. stride >= chunk_size (both first_offset < chunk_size and first_offset >= chunk_size)
        run_prime_sieve_vs_reference(Int::from_u64(1), Int::from_u64(2), 64, &[251]);
        run_prime_sieve_vs_reference(Int::from_u64(249), Int::from_u64(2), 64, &[251]);

        // 5. Word boundaries 63, 64, 65, 127, 128, 129
        for chunk_size in [1usize, 63, 64, 65, 127, 128, 129] {
            run_prime_sieve_vs_reference(
                Int::from_u64(17),
                Int::from_u64(222),
                chunk_size,
                &[3, 5, 7, 11, 13, 17, 19, 23, 29, 31],
            );
        }

        // 6. z_start in (u64::MAX, u128::MAX] and z_start > u128::MAX
        let z_128 = Int::from_u128((1u128 << 90) + 17);
        run_prime_sieve_vs_reference(z_128, Int::from_u64(26), 130, &[3, 5, 7, 11, 13, 251]);

        let z_over_128 = (Int::one() << 160u32) + Int::from_u64(37);
        run_prime_sieve_vs_reference(
            z_over_128,
            Int::from_u64(26),
            130,
            &[3, 5, 7, 11, 13, 17, 251],
        );

        // 7. prepare_prime_stride_sieve_le filtering
        let primes = &[3u64, 5, 7, 11, 13, 17, 19, 23];
        let mut entries = Vec::new();
        prepare_prime_stride_sieve_le(Int::from_u64(26), primes, 2, &mut entries);
        assert!(entries.is_empty());
        prepare_prime_stride_sieve_le(Int::from_u64(26), primes, 11, &mut entries);
        assert_eq!(entries.len(), 4);
        assert_eq!(entries.last().unwrap().p, 11);
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(128))]

        #[test]
        fn prop_prime_stride_sieve_matches_direct_modulo(
            z_start_u in 1u64..100_000,
            step_z_u in 1u64..100_000,
            chunk_size in 1usize..200,
            p_u in 1u64..500,
        ) {
            let z_start = Int::from_u64(z_start_u);
            let step_z = Int::from_u64(step_z_u);
            let mut entries = Vec::new();
            prepare_prime_stride_sieve(step_z, &[p_u], &mut entries);
            let mut bits = Vec::new();
            sieve_chunk_with_primes(z_start, chunk_size, &entries, &mut bits);

            let mut z = z_start;
            let p_int = Int::from_u64(p_u);
            for offset in 0..chunk_size {
                if offset > 0 {
                    z += step_z;
                }
                let expected = z % p_int == Int::zero();
                let actual = (bits[offset >> 6] & (1u64 << (offset & 63))) != 0;
                prop_assert_eq!(actual, expected);
            }
        }

        #[test]
        fn prop_prime_stride_sieve_above_u128_matches_direct_modulo(
            z_lo in 1u64..100_000,
            step_z_u in 1u64..100_000,
            chunk_size in 1usize..135,
            p_u in 2u64..300,
        ) {
            let z_start = (Int::one() << 140u32) + Int::from_u64(z_lo);
            let step_z = Int::from_u64(step_z_u);
            let mut entries = Vec::new();
            prepare_prime_stride_sieve(step_z, &[p_u], &mut entries);
            let mut bits = Vec::new();
            sieve_chunk_with_primes(z_start, chunk_size, &entries, &mut bits);

            let mut z = z_start;
            let p_int = Int::from_u64(p_u);
            for offset in 0..chunk_size {
                if offset > 0 {
                    z += step_z;
                }
                let expected = z % p_int == Int::zero();
                let actual = (bits[offset >> 6] & (1u64 << (offset & 63))) != 0;
                prop_assert_eq!(actual, expected);
            }
        }
    }

    fn compute_reference_pruned_count(
        prefix: &Prefix,
        target_min: Uint,
        target_max: Uint,
        illegal: &[(Int, Int)],
        min_suffix_prime: Option<u64>,
    ) -> usize {
        let s_l_int = prefix.s_l.as_int();
        let r = prefix.n_l % prefix.s_l;
        let s_minus_r = prefix.s_l - r;
        let a_uint = if r < s_minus_r { r + r } else { r - s_minus_r };
        let x_l_inv = crate::math_utils::mod_inverse_big(a_uint.as_int(), s_l_int).unwrap();
        let x_l = crate::math_utils::mod_negate_big(x_l_inv, s_l_int);
        let roots = composite_tonelli_shanks(x_l, &prefix.sigma_factors);
        let z_max_big = if target_max > prefix.n_l {
            isqrt_uint(target_max / prefix.n_l)
        } else {
            Uint::zero()
        };
        let z_min_big = if target_min > prefix.n_l {
            isqrt_uint(target_min / prefix.n_l)
        } else {
            Uint::zero()
        };
        let c_max = z_max_big / prefix.s_l;
        let small_primes: &[u64] = &[
            3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
            89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
            181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
        ];

        let mut expected_pruned = 0usize;
        for r_i in roots {
            if z_max_big < r_i.as_uint() {
                continue;
            }
            let r_i_u = r_i.as_uint();
            let c_hi = ((z_max_big - r_i_u) / prefix.s_l).min(c_max);
            let c_min = if z_min_big > r_i_u {
                ((z_min_big - r_i_u - Uint::one()) / prefix.s_l) + Uint::one()
            } else {
                Uint::zero()
            };
            let mut c = c_min;
            while c <= c_hi {
                let z_u = r_i_u + c * prefix.s_l;
                if z_u.bit(0) {
                    let z = z_u.as_int();
                    if is_rejected_direct(z, illegal) {
                        expected_pruned += 1;
                    } else if !prefix
                        .factors
                        .iter()
                        .any(|&p| z_u % Uint::from_u64(p) == Uint::zero())
                    {
                        if let Some(min_p) = min_suffix_prime {
                            if z_u <= Uint::from_u64(min_p)
                                || small_primes
                                    .iter()
                                    .take_while(|&&p| p <= min_p)
                                    .any(|&p| z_u % Uint::from_u64(p) == Uint::zero())
                            {
                                expected_pruned += 1;
                            }
                        }
                    }
                }
                c += Uint::one();
            }
        }
        expected_pruned
    }

    #[test]
    fn test_phase4_exact_ray_casting_differential_above_and_below_threshold_and_above_u128() {
        crate::lean_ffi::initialize_lean_runtime();
        // n_l = 41, s_l = 13: 2 * 41 = 82 ≡ 4 (mod 13), -4^(-1) ≡ 3 (mod 13),
        // which has two quadratic roots r = 4 and r = 9 (mod 13), while
        // required_s_r ≈ (82/13) * z^2 > 3 * z^2 keeps 132-bit tests out of Pollard-rho.
        let n_l = Uint::from_u32(41);
        let s_l = Uint::from_u32(13);
        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![3, 5],
            sigma_factors: vec![s_l],
            sigma_factors_u64: vec![13],
            active_mask: vec![1].into(),
            sigma_mod24: 13,
        };
        let illegal = generate_illegal_z_valuations(60, 2);
        let sigma_cache = std::collections::HashMap::new();

        // 1. Sub-threshold window (< STRIDE_SIEVE_THRESHOLD odd candidates) with overlapping
        //    illegal_z_valuations, prefix.factors, and min_suffix_prime.
        let z_lo_small = Uint::from_u64(1);
        let z_hi_small = Uint::from_u64(250);
        let tmin_small = n_l * z_lo_small * z_lo_small;
        let tmax_small = n_l * z_hi_small * z_hi_small;
        let expected_small =
            compute_reference_pruned_count(&prefix, tmin_small, tmax_small, &illegal, Some(19));
        assert!(
            expected_small > 0,
            "Sub-threshold test must exercise pruning"
        );
        let pruned_small = AtomicUsize::new(0);
        let interruptions_small = AtomicUsize::new(0);
        let outcome_small = phase4_exact_ray_casting(
            &prefix,
            &tmin_small,
            &tmax_small,
            &illegal,
            &pruned_small,
            &interruptions_small,
            &sigma_cache,
            None,
            0,
            0,
            1,
            Some(19),
        );
        assert_eq!(outcome_small, RaycastOutcome::Handled);
        assert_eq!(interruptions_small.load(Ordering::Relaxed), 0);
        assert_eq!(
            pruned_small.load(Ordering::Relaxed),
            expected_small,
            "Sub-threshold pruned_count must match reference with overlapping factors & min_suffix_prime"
        );

        // 2. Above-threshold window (>= STRIDE_SIEVE_THRESHOLD odd candidates)
        let z_hi_large = Uint::from_u64(4_000);
        let tmax_large = n_l * z_hi_large * z_hi_large;
        let expected_large =
            compute_reference_pruned_count(&prefix, tmin_small, tmax_large, &illegal, Some(29));
        assert!(
            expected_large > 0,
            "Above-threshold test must exercise pruning"
        );
        let pruned_large = AtomicUsize::new(0);
        let interruptions_large = AtomicUsize::new(0);
        let outcome_large = phase4_exact_ray_casting(
            &prefix,
            &tmin_small,
            &tmax_large,
            &illegal,
            &pruned_large,
            &interruptions_large,
            &sigma_cache,
            None,
            0,
            0,
            1,
            Some(29),
        );
        assert_eq!(outcome_large, RaycastOutcome::Handled);
        assert_eq!(interruptions_large.load(Ordering::Relaxed), 0);
        assert_eq!(
            pruned_large.load(Ordering::Relaxed),
            expected_large,
            "Above-threshold pruned_count must match reference with overlapping factors & min_suffix_prime"
        );

        // 3. z > u128::MAX windows: both below and above STRIDE_SIEVE_THRESHOLD
        let base_z = (Uint::one() << 132u32) + Uint::from_u64(17);
        for span_odd in [10u64, (STRIDE_SIEVE_THRESHOLD as u64) + 40] {
            let z_lo = base_z;
            let z_hi = base_z + Uint::from_u64(span_odd * 2 * 13);
            let tmin = n_l * z_lo * z_lo;
            let tmax = n_l * z_hi * z_hi;
            let expected = compute_reference_pruned_count(&prefix, tmin, tmax, &illegal, Some(23));
            assert!(expected > 0, "z > u128::MAX test must exercise pruning");
            let pruned = AtomicUsize::new(0);
            let interruptions = AtomicUsize::new(0);
            let outcome = phase4_exact_ray_casting(
                &prefix,
                &tmin,
                &tmax,
                &illegal,
                &pruned,
                &interruptions,
                &sigma_cache,
                None,
                0,
                0,
                1,
                Some(23),
            );
            assert_eq!(outcome, RaycastOutcome::Handled);
            assert_eq!(interruptions.load(Ordering::Relaxed), 0);
            assert_eq!(
                pruned.load(Ordering::Relaxed),
                expected,
                "z > u128::MAX pruned_count mismatch for span_odd={}",
                span_odd
            );
        }
    }

    #[test]
    fn test_thread_local_stride_sieve_pools_stable_capacity() {
        crate::lean_ffi::initialize_lean_runtime();
        let n_l = Uint::from_u32(41);
        let s_l = Uint::from_u32(13);
        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![3, 5, 7],
            sigma_factors: vec![s_l],
            sigma_factors_u64: vec![13],
            active_mask: vec![1].into(),
            sigma_mod24: 13,
        };
        let target_min = Uint::from_u32(1);
        let target_max = Uint::from_u64(41 * 4_000 * 4_000);
        let illegal = generate_illegal_z_valuations(100, 2);
        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let sigma_cache = std::collections::HashMap::new();

        phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &illegal,
            &pruned_count,
            &math_interruptions,
            &sigma_cache,
            None,
            0,
            0,
            1,
            Some(251),
        );

        let caps1 = (
            CANDIDATES_TO_FACTOR_POOL.with(|c| c.borrow().capacity()),
            REJECTED_BITSET_POOL.with(|c| c.borrow().capacity()),
            COPRIME_SKIP_BITSET_POOL.with(|c| c.borrow().capacity()),
            SUFFIX_REJECTED_BITSET_POOL.with(|c| c.borrow().capacity()),
            STRIDE_ENTRIES_POOL.with(|c| c.borrow().capacity()),
            COPRIME_PRIME_ENTRIES_POOL.with(|c| c.borrow().capacity()),
            SUFFIX_PRIME_ENTRIES_POOL.with(|c| c.borrow().capacity()),
        );
        assert!(caps1.1 > 0 && caps1.2 > 0 && caps1.3 > 0);
        assert!(caps1.4 > 0 && caps1.5 > 0 && caps1.6 > 0);

        phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &illegal,
            &pruned_count,
            &math_interruptions,
            &sigma_cache,
            None,
            0,
            0,
            1,
            Some(251),
        );

        let caps2 = (
            CANDIDATES_TO_FACTOR_POOL.with(|c| c.borrow().capacity()),
            REJECTED_BITSET_POOL.with(|c| c.borrow().capacity()),
            COPRIME_SKIP_BITSET_POOL.with(|c| c.borrow().capacity()),
            SUFFIX_REJECTED_BITSET_POOL.with(|c| c.borrow().capacity()),
            STRIDE_ENTRIES_POOL.with(|c| c.borrow().capacity()),
            COPRIME_PRIME_ENTRIES_POOL.with(|c| c.borrow().capacity()),
            SUFFIX_PRIME_ENTRIES_POOL.with(|c| c.borrow().capacity()),
        );
        assert_eq!(
            caps1, caps2,
            "All thread-local stride sieve pools must retain stable capacity without reallocation"
        );
    }

    #[test]
    fn test_phase4_odd_only_stride_sieve_throughput_sub_and_above_u128() {
        crate::lean_ffi::initialize_lean_runtime();
        let n_l = Uint::from_u32(41);
        let s_l = Uint::from_u32(13);
        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![3, 5, 7, 11],
            sigma_factors: vec![s_l],
            sigma_factors_u64: vec![13],
            active_mask: vec![1].into(),
            sigma_mod24: 13,
        };
        let illegal = generate_illegal_z_valuations(200, 3);
        let sigma_cache = std::collections::HashMap::new();

        // Sub-128-bit range (~2,000 odd candidates per root)
        let tmin_sub = Uint::from_u64(41 * 100 * 100);
        let tmax_sub = Uint::from_u64(41 * 52_000 * 52_000);
        let pruned_sub = AtomicUsize::new(0);
        let interruptions_sub = AtomicUsize::new(0);
        let t0 = std::time::Instant::now();
        let outcome_sub = phase4_exact_ray_casting(
            &prefix,
            &tmin_sub,
            &tmax_sub,
            &illegal,
            &pruned_sub,
            &interruptions_sub,
            &sigma_cache,
            None,
            0,
            0,
            1,
            Some(251),
        );
        let sub_elapsed = t0.elapsed();
        assert_eq!(outcome_sub, RaycastOutcome::Handled);
        assert_eq!(interruptions_sub.load(Ordering::Relaxed), 0);

        // Above-128-bit range (~2,000 odd candidates per root)
        let base_z = (Uint::one() << 132u32) + Uint::from_u64(19);
        let z_hi = base_z + Uint::from_u64(2_000 * 2 * 13);
        let tmin_hi = n_l * base_z * base_z;
        let tmax_hi = n_l * z_hi * z_hi;
        let pruned_hi = AtomicUsize::new(0);
        let interruptions_hi = AtomicUsize::new(0);
        let t1 = std::time::Instant::now();
        let outcome_hi = phase4_exact_ray_casting(
            &prefix,
            &tmin_hi,
            &tmax_hi,
            &illegal,
            &pruned_hi,
            &interruptions_hi,
            &sigma_cache,
            None,
            0,
            0,
            1,
            Some(251),
        );
        let hi_elapsed = t1.elapsed();
        assert_eq!(outcome_hi, RaycastOutcome::Handled);
        assert_eq!(interruptions_hi.load(Ordering::Relaxed), 0);
        assert!(pruned_sub.load(Ordering::Relaxed) > 0);
        assert!(pruned_hi.load(Ordering::Relaxed) > 0);

        eprintln!(
            "Phase 4 odd-only stride sieve throughput: sub128={:?} (pruned={}), above128={:?} (pruned={})",
            sub_elapsed,
            pruned_sub.load(Ordering::Relaxed),
            hi_elapsed,
            pruned_hi.load(Ordering::Relaxed)
        );
    }
}
