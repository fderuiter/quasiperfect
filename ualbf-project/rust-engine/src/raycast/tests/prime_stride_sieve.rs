use super::super::stride_sieve::{
    cursor_init_calls, gcd_u64, init_prime_stride_cursors, init_stride_sieve_cursors, int_mod_u64,
    is_rejected_direct, mod_inverse_u64, preallocate_candidates_pool_for_test,
    prepare_prime_stride_sieve, prepare_prime_stride_sieve_le, prepare_stride_sieve,
    reset_cursor_init_calls, reset_thread_local_candidates_pool, sieve_chunk_with_primes,
    sieve_chunk_with_strides, sieve_tile_with_prime_cursors, sieve_tile_with_stride_cursors,
    thread_local_candidates_pool_capacity, COPRIME_PRIME_CURSORS_POOL, COPRIME_PRIME_ENTRIES_POOL,
    COPRIME_SKIP_BITSET_POOL, RAYCAST_TILE_SIZE, REJECTED_BITSET_POOL, STRIDE_CURSORS_POOL,
    STRIDE_ENTRIES_POOL, STRIDE_SIEVE_THRESHOLD, SUFFIX_PRIME_CURSORS_POOL,
    SUFFIX_PRIME_ENTRIES_POOL, SUFFIX_REJECTED_BITSET_POOL,
};
use super::*;
use crate::math_utils::composite_tonelli_shanks;
use crate::schema_generated::Prefix;
use crate::types::{Int, IntExt, Uint, UintExt};
use proptest::prelude::*;
use std::sync::atomic::{AtomicUsize, Ordering};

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
        3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
        97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
        191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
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
        sigma_mod72: 13,
        sigma_mod5: 3,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(15),
        euler_den: Uint::from_u64(8),
        euler_overflowed: false,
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
        sigma_mod72: 13,
        sigma_mod5: 3,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(105),
        euler_den: Uint::from_u64(48),
        euler_overflowed: false,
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
        STRIDE_CURSORS_POOL.with(|c| c.borrow().capacity()),
        COPRIME_PRIME_CURSORS_POOL.with(|c| c.borrow().capacity()),
        SUFFIX_PRIME_CURSORS_POOL.with(|c| c.borrow().capacity()),
    );
    assert!(caps1.1 > 0 && caps1.2 > 0 && caps1.3 > 0);
    assert!(caps1.4 > 0 && caps1.5 > 0 && caps1.6 > 0);
    assert!(caps1.7 > 0 && caps1.8 > 0 && caps1.9 > 0);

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
        STRIDE_CURSORS_POOL.with(|c| c.borrow().capacity()),
        COPRIME_PRIME_CURSORS_POOL.with(|c| c.borrow().capacity()),
        SUFFIX_PRIME_CURSORS_POOL.with(|c| c.borrow().capacity()),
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
        sigma_mod72: 13,
        sigma_mod5: 3,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(1155),
        euler_den: Uint::from_u64(480),
        euler_overflowed: false,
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

#[test]
fn test_persistent_valuation_cursors_bit_for_bit_match_cold_per_tile_sieve() {
    let chunk_size = 2 * RAYCAST_TILE_SIZE + 137; // 3 tiles: 65536, 65536, 137
    let mut valuations = generate_illegal_z_valuations(120, 2);
    // Explicitly add p^e > 65,536 (including stride > RAYCAST_TILE_SIZE)
    valuations.push((Int::from_u64(66_049), Int::from_u64(66_049 * 257)));
    valuations.push((Int::from_u64(65_537), Int::from_u64(65_537 * 65_537)));
    valuations.push((Int::from_u64(131_101), Int::from_u64(131_101 * 3)));
    // Explicitly add g > 1 (solvable & unsolvable depending on z_start) and delta_a == 0
    valuations.push((Int::from_u64(27), Int::from_u64(81))); // gcd(step=6, 27) = 3 > 1
    valuations.push((Int::from_u64(6), Int::from_u64(12))); // step=4 => g=2, stride=3, delta_a=0

    type ValuationTestCase = (Int, Int, Vec<(Int, Int)>);
    let test_configs: Vec<ValuationTestCase> = vec![
        // General multi-tile case with p^e > 65,536 and g > 1
        (Int::from_u64(17), Int::from_u64(26), valuations.clone()),
        // g > 1 solvable & unsolvable with step_z = 6
        (
            Int::from_u64(9),
            Int::from_u64(6),
            vec![
                (Int::from_u64(27), Int::from_u64(81)),
                (Int::from_u64(66_049), Int::from_u64(66_049 * 257)),
            ],
        ),
        (
            Int::from_u64(7),
            Int::from_u64(6),
            vec![(Int::from_u64(27), Int::from_u64(81))],
        ),
        // delta_a == 0 with stride > 1 (both a != 0 and a == 0)
        (
            Int::from_u64(2),
            Int::from_u64(4),
            vec![(Int::from_u64(6), Int::from_u64(12))],
        ),
        (
            Int::from_u64(0),
            Int::from_u64(4),
            vec![(Int::from_u64(6), Int::from_u64(12))],
        ),
        // delta_a == 0 with stride == 1 (all-reject when a != 0, none-reject when a == 0)
        (
            Int::from_u64(3),
            Int::from_u64(9),
            vec![(Int::from_u64(3), Int::from_u64(9))],
        ),
        (
            Int::from_u64(0),
            Int::from_u64(9),
            vec![(Int::from_u64(3), Int::from_u64(9))],
        ),
        // delta_a != 0 with stride == 1
        (
            Int::from_u64(9),
            Int::from_u64(9),
            vec![(Int::from_u64(9), Int::from_u64(27))],
        ),
        // z_start in u128 range and above u128::MAX
        (
            Int::from_u128((1u128 << 92) + 31),
            Int::from_u64(26),
            valuations.clone(),
        ),
        (
            (Int::one() << 160u32) + Int::from_u64(53),
            Int::from_u64(26),
            valuations,
        ),
    ];

    for (case_idx, (z_start, step_z, vals)) in test_configs.iter().enumerate() {
        let mut entries = Vec::new();
        let mut fallback = Vec::new();
        prepare_stride_sieve(*step_z, vals, &mut entries, &mut fallback);

        let mut cursors = Vec::new();
        init_stride_sieve_cursors(*z_start, chunk_size, &entries, &mut cursors);

        let mut cursor_bits = Vec::new();
        let mut cold_bits = Vec::new();

        let mut tile_offset = 0usize;
        while tile_offset < chunk_size {
            let tile_len = (chunk_size - tile_offset).min(RAYCAST_TILE_SIZE);
            let z_tile_start = *z_start + Int::from_u64(tile_offset as u64) * *step_z;

            sieve_tile_with_stride_cursors(tile_len, &mut cursors, &mut cursor_bits);
            sieve_chunk_with_strides(z_tile_start, tile_len, &entries, &mut cold_bits);

            assert_eq!(
                cursor_bits, cold_bits,
                "Valuation cursor bitset diverged from cold per-tile sieve on case {case_idx} at tile_offset={tile_offset}"
            );

            tile_offset += tile_len;
        }
    }
}

#[test]
fn test_persistent_prime_cursors_bit_for_bit_match_cold_per_tile_sieve() {
    let chunk_size = 2 * RAYCAST_TILE_SIZE + 137; // 3 tiles: 65536, 65536, 137
    let primes_general: Vec<u64> = vec![3, 5, 7, 11, 13, 17, 251, 65_537, 100_003, 200_003];

    let test_configs: Vec<(Int, Int, Vec<u64>)> = vec![
        // General primes including p > RAYCAST_TILE_SIZE
        (Int::from_u64(19), Int::from_u64(26), primes_general.clone()),
        // g > 1 solvable & unsolvable
        (Int::from_u64(9), Int::from_u64(6), vec![15, 65_537]),
        (Int::from_u64(7), Int::from_u64(6), vec![15, 65_537]),
        // stride == 1 (all-hit and zero-hit)
        (Int::from_u64(15), Int::from_u64(10), vec![5, 7]),
        (Int::from_u64(13), Int::from_u64(10), vec![5, 7]),
        // z_start in u128 range and above u128::MAX
        (
            Int::from_u128((1u128 << 95) + 17),
            Int::from_u64(26),
            primes_general.clone(),
        ),
        (
            (Int::one() << 165u32) + Int::from_u64(41),
            Int::from_u64(26),
            primes_general,
        ),
    ];

    for (case_idx, (z_start, step_z, primes)) in test_configs.iter().enumerate() {
        let mut entries = Vec::new();
        prepare_prime_stride_sieve(*step_z, primes, &mut entries);

        let mut cursors = Vec::new();
        init_prime_stride_cursors(*z_start, chunk_size, &entries, &mut cursors);

        let mut cursor_bits = Vec::new();
        let mut cold_bits = Vec::new();

        let mut tile_offset = 0usize;
        while tile_offset < chunk_size {
            let tile_len = (chunk_size - tile_offset).min(RAYCAST_TILE_SIZE);
            let z_tile_start = *z_start + Int::from_u64(tile_offset as u64) * *step_z;

            sieve_tile_with_prime_cursors(tile_len, &mut cursors, &mut cursor_bits);
            sieve_chunk_with_primes(z_tile_start, tile_len, &entries, &mut cold_bits);

            assert_eq!(
                cursor_bits, cold_bits,
                "Prime cursor bitset diverged from cold per-tile sieve on case {case_idx} at tile_offset={tile_offset}"
            );

            tile_offset += tile_len;
        }
    }
}

#[test]
fn test_candidates_to_factor_pool_bounded_and_cursor_init_once_per_chunk() {
    crate::lean_ffi::initialize_lean_runtime();
    let sigma_cache = std::collections::HashMap::new();
    let illegal = generate_illegal_z_valuations(100, 2);

    // Prefix with n_l = 41, s_l = 13: 2 * 41 = 82 ≡ 4 (mod 13), -4^(-1) ≡ 3 (mod 13),
    // giving 2 quadratic roots (r = 4, 9 mod 13), each spanning ~150,000 odd offsets (3 tiles).
    let n_l = Uint::from_u64(41);
    let s_l = Uint::from_u64(13);
    let prefix = Prefix {
        n_l,
        s_l,
        last_idx: 1,
        factors: vec![3, 5],
        sigma_factors: vec![s_l],
        sigma_factors_u64: vec![13],
        active_mask: vec![1].into(),
        sigma_mod24: 13,
        sigma_mod72: 13,
        sigma_mod5: 3,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(15),
        euler_den: Uint::from_u64(8),
        euler_overflowed: false,
    };

    let z_max_target = 150_000u64 * 2 * 13;
    let target_min = Uint::from_u64(1);
    let target_max = Uint::from_u128(41u128 * (z_max_target as u128) * (z_max_target as u128));

    // 1. Pre-grow CANDIDATES_TO_FACTOR_POOL beyond RAYCAST_TILE_SIZE and verify it is capped back down.
    preallocate_candidates_pool_for_test(RAYCAST_TILE_SIZE * 2);
    assert!(thread_local_candidates_pool_capacity() > RAYCAST_TILE_SIZE);

    reset_cursor_init_calls();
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
        Some(13),
    );
    assert_eq!(outcome, RaycastOutcome::Handled);
    assert_eq!(math_interruptions.load(Ordering::Relaxed), 0);

    let cap_after_prealloc = thread_local_candidates_pool_capacity();
    assert!(
        cap_after_prealloc <= RAYCAST_TILE_SIZE,
        "CANDIDATES_TO_FACTOR_POOL capacity must be capped at <= RAYCAST_TILE_SIZE ({}), got {}",
        RAYCAST_TILE_SIZE,
        cap_after_prealloc
    );

    // 2 roots * 1 chunk per root (150,000 <= 10,000,000, spanning 3 tiles each) * 3 sieves
    // (valuation, coprime, suffix) == 6 cursor initializations (vs 18 per-tile cold sieves).
    let init_calls = cursor_init_calls();
    assert_eq!(
        init_calls, 6,
        "Persistent cursors must initialize once per chunk per sieve (2 roots * 3 sieves = 6), got {init_calls}"
    );

    // 2. Starting from an empty pool, capacity must stay <= RAYCAST_TILE_SIZE across multi-tile chunks.
    reset_thread_local_candidates_pool();
    let outcome2 = phase4_exact_ray_casting(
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
        Some(13),
    );
    assert_eq!(outcome2, RaycastOutcome::Handled);
    let cap_from_empty = thread_local_candidates_pool_capacity();
    assert!(
        cap_from_empty <= RAYCAST_TILE_SIZE,
        "CANDIDATES_TO_FACTOR_POOL capacity from empty must remain <= RAYCAST_TILE_SIZE ({}), got {}",
        RAYCAST_TILE_SIZE,
        cap_from_empty
    );
}

#[test]
fn test_is_rejected_direct_identical_across_u64_u128_and_512bit_int() {
    fn is_rejected_direct_i512_reference(z: Int, valuations: &[(Int, Int)]) -> bool {
        for &(pe, pe1) in valuations {
            let rem = z % pe1;
            if rem % pe == Int::zero() && rem != Int::zero() {
                return true;
            }
        }
        false
    }

    let huge_pe = Int::from_u128(u128::MAX) + Int::from_u64(4);
    let huge_pe1 = huge_pe * Int::from_u64(5);
    let mid_pe = Int::from_u128((1u128 << 70) + 3);
    let mid_pe1 = mid_pe * Int::from_u64(7);

    let valuation_sets: Vec<Vec<(Int, Int)>> = vec![
        // All fit in u64
        generate_illegal_z_valuations(60, 2),
        // Mixed u64, u128 (pe fits in u64, pe1 > u64::MAX), full u128, and > u128::MAX + non-divisible pair
        vec![
            (Int::from_u64(5), Int::from_u64(25)),
            (
                Int::from_u64(u64::MAX - 2),
                Int::from_u128((u64::MAX as u128 - 2) * 3),
            ),
            (mid_pe, mid_pe1),
            (huge_pe, huge_pe1),
            (Int::from_u64(5), Int::from_u64(12)), // pe1 % pe != 0
        ],
    ];

    let test_z_values: Vec<Int> = vec![
        // u64 range
        Int::zero(),
        Int::one(),
        Int::from_u64(5),
        Int::from_u64(15),
        Int::from_u64(25),
        Int::from_u64(u64::MAX - 2),
        Int::from_u64(u64::MAX),
        // u128 range (> u64::MAX)
        Int::from_u128(u64::MAX as u128 + 1),
        Int::from_u128((u64::MAX as u128 - 2) * 2),
        Int::from_u128((u64::MAX as u128 - 2) * 3),
        mid_pe,
        mid_pe * Int::from_u64(2),
        mid_pe1,
        Int::from_u128(u128::MAX - 1),
        Int::from_u128(u128::MAX),
        // > u128::MAX (512-bit Int)
        huge_pe,
        huge_pe * Int::from_u64(2),
        huge_pe1,
        (Int::one() << 200u32) + Int::from_u64(15),
        (Int::one() << 200u32) + Int::from_u64(25),
        // Negative values (must fall back to 512-bit Int)
        Int::zero() - Int::from_u64(5),
        Int::zero() - Int::from_u64(25),
    ];

    for (set_idx, vals) in valuation_sets.iter().enumerate() {
        for &z in &test_z_values {
            let expected = is_rejected_direct_i512_reference(z, vals);
            let actual = is_rejected_direct(z, vals);
            assert_eq!(
                actual, expected,
                "is_rejected_direct mismatch on valuation_set {set_idx} for z={z}"
            );
        }
    }
}
