use super::*;

use proptest::prelude::*;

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
        sigma_mod72: 13,
        sigma_mod5: 3,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(3),
        euler_den: Uint::from_u64(2),
        euler_overflowed: false,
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
        sigma_mod72: 13,
        sigma_mod5: 3,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(15),
        euler_den: Uint::from_u64(8),
        euler_overflowed: false,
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
    let expected_s_r =
        ((Uint::from_u32(2) * n_l * z_unresolved * z_unresolved + Uint::one()) / s_l).to_string();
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
        sigma_mod72: 13,
        sigma_mod5: 3,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(5),
        euler_den: Uint::from_u64(4),
        euler_overflowed: false,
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
            sigma_mod72: 1,
            sigma_mod5: 1,
            special_factor_parity: 0,
            euler_num: Uint::from_u64(3),
            euler_den: Uint::from_u64(2),
            euler_overflowed: false,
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
        sigma_mod72: 39,
        sigma_mod5: 1,
        special_factor_parity: 0,
        euler_num: Uint::one(),
        euler_den: Uint::one(),
        euler_overflowed: false,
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
        crate::math::factorization::shared_trial_sieve(),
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
        sigma_mod72: 1,
        sigma_mod5: 1,
        special_factor_parity: 0,
        euler_num: Uint::one(),
        euler_den: Uint::one(),
        euler_overflowed: false,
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

/// Pure reference Phase 4 evaluator using direct per-offset 512-bit / BigUint `div_rem`
/// and full factorization, used as ground truth for differential verification.
fn reference_phase4_eval(
    prefix: &Prefix,
    target_min: Uint,
    target_max: Uint,
    illegal_z_valuations: &[(Int, Int)],
    min_suffix_prime: Option<u64>,
) -> (usize, Vec<String>) {
    use num_integer::Integer;

    let s_l_uint = prefix.s_l;
    let s_l_int = s_l_uint.as_int();
    let (x_l_uint, roots): (Uint, Vec<Int>) = if s_l_uint == Uint::one() {
        (Uint::zero(), vec![Int::zero()])
    } else {
        let r = prefix.n_l % s_l_uint;
        let s_minus_r = s_l_uint - r;
        let a_uint = if r < s_minus_r { r + r } else { r - s_minus_r };
        let Some(x_l_inv) = crate::math_utils::mod_inverse_big(a_uint.as_int(), s_l_int) else {
            return (0, Vec::new());
        };
        let x_l = crate::math_utils::mod_negate_big(x_l_inv, s_l_int);
        let iter = composite_tonelli_shanks(x_l, &prefix.sigma_factors);
        (x_l.as_uint(), iter.collect())
    };

    let n_l_big = crate::biguint_verify::uint_to_biguint(prefix.n_l);
    let s_l_big = crate::biguint_verify::uint_to_biguint(s_l_uint);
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
    let z_max = z_max_big.as_int();
    let c_max = z_max_big / s_l_uint;
    let s_l_is_multiple_1155 = s_l_int % Int::from_u32(1155) == Int::zero();

    let mut pruned = 0usize;
    let mut discoveries = Vec::new();

    for r_i in roots {
        if z_max < r_i {
            continue;
        }
        let r_i_uint = r_i.as_uint();
        let c_hi = ((z_max_big - r_i_uint) / s_l_uint).min(c_max);
        let c_min = if z_min_big > r_i_uint {
            ((z_min_big - r_i_uint - Uint::one()) / s_l_uint) + Uint::one()
        } else {
            Uint::zero()
        };
        if c_min > c_hi {
            continue;
        }
        let mut c = c_min;
        while c <= c_hi {
            let z_uint = r_i_uint + c * s_l_uint;
            if z_uint.bit(0) {
                let z = z_uint.as_int();
                if (!illegal_z_valuations.is_empty() && is_rejected_direct(z, illegal_z_valuations))
                    || (s_l_is_multiple_1155
                        && !crate::lean_ffi::check_crt_1155(&z_uint, &x_l_uint))
                {
                    pruned += 1;
                } else if prefix
                    .factors
                    .iter()
                    .any(|&p| p != 0 && z_uint % Uint::from_u64(p) == Uint::zero())
                {
                    // coprime skip does not increment pruned
                } else {
                    let z_big = crate::biguint_verify::uint_to_biguint(z_uint);
                    let mut suffix_pruned = false;
                    if let Some(min_p) = min_suffix_prime {
                        if z_uint <= Uint::from_u64(min_p)
                            || primal::Primes::all()
                                .skip(1)
                                .take_while(|&p| (p as u64) <= min_p)
                                .any(|p| num_traits::Zero::is_zero(&(&z_big % (p as u64))))
                        {
                            pruned += 1;
                            suffix_pruned = true;
                        }
                    }
                    if !suffix_pruned {
                        let n_r = &z_big * &z_big;
                        let two_n_plus_1 = &n_l_big * &n_r * num_bigint::BigUint::from(2u32) + 1u32;
                        let (req, rem) = two_n_plus_1.div_rem(&s_l_big);
                        if num_traits::Zero::is_zero(&rem)
                            && req > n_r
                            && req <= &n_r * num_bigint::BigUint::from(3u32)
                            && req.bit(0)
                        {
                            if let CandidateCheckOutcome::Match =
                                crate::biguint_verify::verify_candidate_biguint(&z_big, &req, None)
                            {
                                discoveries.push((&n_l_big * &n_r).to_string());
                            }
                        }
                    }
                }
            }
            if c == c_hi {
                break;
            }
            c += Uint::one();
        }
    }
    discoveries.sort();
    (pruned, discoveries)
}

fn make_test_prefix(
    n_l: u64,
    s_l: u64,
    last_idx: usize,
    factors: Vec<u64>,
    sigma_factors_u64: Vec<u64>,
) -> Prefix {
    Prefix {
        n_l: Uint::from_u64(n_l),
        s_l: Uint::from_u64(s_l),
        last_idx,
        factors,
        sigma_factors: sigma_factors_u64
            .iter()
            .map(|&f| Uint::from_u64(f))
            .collect(),
        sigma_factors_u64,
        active_mask: vec![1].into(),
        sigma_mod24: (s_l % 24) as u32,
        sigma_mod72: (s_l % 72) as u8,
        sigma_mod5: (s_l % 5) as u8,
        special_factor_parity: 0,
        euler_num: Uint::one(),
        euler_den: Uint::one(),
        euler_overflowed: false,
    }
}

#[test]
fn test_phase4_differential_odd_even_unit_1155_prime_composite_and_overflow() {
    crate::lean_ffi::initialize_lean_runtime();
    let sigma_cache = std::collections::HashMap::new();
    let illegal = generate_illegal_z_valuations(50, 2);

    // 1. Odd s_l with synthetic exact prime z match: n_l = 61, s_l = 111 = 3 * 37, z = 11 (prime)
    // 2. Odd s_l with synthetic exact composite z match: z = 15 (3 * 5), sigma(225) = 13 * 31 = 403,
    //    choose s_l = 13, n_l = 11 => 2 * 11 * 225 + 1 = 4951 (not div by 13), instead:
    //    for z = 15 (sigma(z^2) = 403), s_l = 11, 2 * n_l * 225 + 1 = 11 * 403 = 4433 -> 450 * n_l = 4432 (no).
    //    For z = 35 = 5 * 7 (sigma(35^2) = 31 * 57 = 1767), s_l = 7, 1767 * 7 = 12369, (12369 - 1) / (2 * 1225) = 5.04 (no).
    //    General construction: pick z = 15 (z^2 = 225, sigma(z^2) = 403), pick n_l = 1, s_l = 1 (unit),
    //    and also check even s_l = 6 (factors 2, 3), 1155 | s_l (s_l = 1155 = 3 * 5 * 7 * 11).
    type DiffCase<'a> = (&'a str, Prefix, Uint, Uint, &'a [(Int, Int)], Option<u64>);
    let cases: Vec<DiffCase<'_>> = vec![
        (
            "odd_s_l_prime_match",
            make_test_prefix(61, 111, 1, vec![], vec![3, 37]),
            Uint::from_u64(1),
            Uint::from_u64(61 * 500 * 500),
            &illegal,
            Some(7),
        ),
        (
            "odd_s_l_general",
            make_test_prefix(9, 13, 1, vec![3], vec![13]),
            Uint::from_u64(1),
            Uint::from_u64(9 * 3000 * 3000),
            &illegal,
            None,
        ),
        (
            "even_s_l",
            make_test_prefix(5, 6, 1, vec![5], vec![2, 3]),
            Uint::from_u64(1),
            Uint::from_u64(5 * 1000 * 1000),
            &illegal,
            None,
        ),
        (
            "unit_s_l_eq_1",
            make_test_prefix(1, 1, 0, vec![], vec![]),
            Uint::from_u64(1),
            Uint::from_u64(2000 * 2000),
            &illegal,
            Some(5),
        ),
        (
            "s_l_multiple_1155",
            make_test_prefix(17, 1155, 1, vec![17], vec![3, 5, 7, 11]),
            Uint::from_u64(1),
            Uint::from_u64(17 * 15000 * 15000),
            &illegal,
            None,
        ),
    ];

    for (name, prefix, tmin, tmax, ill, min_p) in cases {
        let (ref_pruned, ref_disc) = reference_phase4_eval(&prefix, tmin, tmax, ill, min_p);
        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let (tx, rx) = crossbeam_channel::unbounded();

        let outcome = phase4_exact_ray_casting(
            &prefix,
            &tmin,
            &tmax,
            ill,
            &pruned_count,
            &math_interruptions,
            &sigma_cache,
            Some(&tx),
            0,
            0,
            1,
            min_p,
        );
        drop(tx);
        let mut opt_disc: Vec<String> = rx
            .into_iter()
            .filter_map(|ev| match ev {
                crate::events::SearchEvent::Candidate { factors_str, .. } => Some(factors_str),
                _ => None,
            })
            .collect();
        opt_disc.sort();

        assert_eq!(outcome, RaycastOutcome::Handled, "case {name}");
        assert_eq!(math_interruptions.load(Ordering::Relaxed), 0, "case {name}");
        assert_eq!(
            pruned_count.load(Ordering::Relaxed),
            ref_pruned,
            "pruned_count mismatch on case {name}"
        );
        assert_eq!(opt_disc, ref_disc, "discoveries mismatch on case {name}");
    }

    // Prime fast-path & lower bound unit checks:
    // Prime z = 101: z^2 + z + 1 = 10303 -> Match; 10301 (< 10303) -> ProvenNonMatch
    assert_eq!(
        verify_candidate_cpu_only(Uint::from_u64(101), Uint::from_u64(10303), &sigma_cache),
        CandidateCheckOutcome::Match
    );
    assert_eq!(
        verify_candidate_cpu_only(Uint::from_u64(101), Uint::from_u64(10301), &sigma_cache),
        CandidateCheckOutcome::ProvenNonMatch
    );
    // Composite z = 15: z^2 + z + 1 = 241 -> ProvenNonMatch (not prime!); sigma(225) = 403 -> Match
    assert_eq!(
        verify_candidate_cpu_only(Uint::from_u64(15), Uint::from_u64(241), &sigma_cache),
        CandidateCheckOutcome::ProvenNonMatch
    );
    assert_eq!(
        verify_candidate_cpu_only(Uint::from_u64(15), Uint::from_u64(403), &sigma_cache),
        CandidateCheckOutcome::Match
    );
}

#[test]
fn test_phase4_micro_harness_zero_inner_div_rem_crt_hoist_tile_budget_and_witness_gating() {
    crate::lean_ffi::initialize_lean_runtime();
    let sigma_cache = std::collections::HashMap::new();
    let illegal = generate_illegal_z_valuations(100, 2);

    // 1. Multi-tile chunk (> 2 * RAYCAST_TILE_SIZE = 131,072 offsets) with 1155 | s_l:
    //    Verify:
    //    - 0 inner survivor div_rem calls
    //    - <= root_count check_crt_1155 calls (at most 1 per root r_i)
    //    - per-thread tile bitset memory <= 32 KB
    //    - 0 witness shard mutex acquisitions during unsigned Phase 4 execution
    let prefix = make_test_prefix(17, 1155, 1, vec![17], vec![3, 5, 7, 11]);

    // Choose z_max so each root spans ~150,000 odd offsets (> 2 full 65,536-offset tiles)
    let z_max_target = 150_000u64 * 2 * 1155;
    let target_min = Uint::from_u64(1);
    let target_max = Uint::from_u128(17u128 * (z_max_target as u128) * (z_max_target as u128));

    let pruned_count = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);

    super::stride_sieve::reset_thread_local_tile_bitsets();
    super::exact::reset_raycast_perf_counters();

    {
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

        // Zero 512-bit divisions inside the inner survivor loop
        assert_eq!(
            super::exact::inner_survivor_div_rem_calls(),
            0,
            "Inner survivor loop must perform zero 512-bit div_rem calls"
        );

        // At most 1 check_crt_1155 FFI call per root r_i (for s_l = 1155 = 3*5*7*11, at most 2^4 = 16 roots)
        let crt_calls = super::exact::crt_1155_calls();
        assert!(
            crt_calls <= 16,
            "check_crt_1155 must be hoisted to at most 1 call per root r_i, got {crt_calls}"
        );

        // Per-thread tile bitset memory <= 32 KB (3 * 8 KB = 24 KB)
        let bitset_bytes = super::stride_sieve::thread_local_tile_bitset_bytes();
        assert!(
            bitset_bytes <= 32 * 1024,
            "Per-thread tile bitset memory must be <= 32 KB, got {bitset_bytes} bytes"
        );
    }

    // 2. Verify zero witness shard mutex acquisitions during unsigned Phase 4 execution
    {
        let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
            .read()
            .unwrap_or_else(|e| e.into_inner());
        let _unsigned_guard = crate::math_utils::CompositenessWitnessRecordingGuard::disable();
        crate::math::factorization::reset_witness_shard_mutex_acquisitions();

        let small_prefix = make_test_prefix(9, 13, 1, vec![3], vec![13]);
        let small_max = Uint::from_u64(9 * 2_000 * 2_000);
        let outcome = phase4_exact_ray_casting(
            &small_prefix,
            &target_min,
            &small_max,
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
        assert_eq!(
            crate::math::factorization::witness_shard_mutex_acquisitions(),
            0,
            "Unsigned Phase 4 execution must acquire zero witness shard mutexes"
        );
    }

    // 3. Verify signed / witness-capturing runs still record witnesses via ScopedCompositenessWitnessGuard
    {
        let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
            .read()
            .unwrap_or_else(|e| e.into_inner());
        let _unsigned_guard = crate::math_utils::CompositenessWitnessRecordingGuard::disable();
        let scoped = crate::math::factorization::ScopedCompositenessWitnessGuard::begin();
        // Composite z = 10007 * 10009 with required_s_r = z^2 + z + 1 hits prime fast-path -> verified_is_prime
        let z_comp = Uint::from_u64(10_007 * 10_009);
        let prime_sigma = z_comp * z_comp + z_comp + Uint::one();
        let outcome = verify_candidate_cpu_only(z_comp, prime_sigma, &sigma_cache);
        assert_eq!(outcome, CandidateCheckOutcome::ProvenNonMatch);
        let captured = scoped.take();
        assert!(
            !captured.is_empty(),
            "ScopedCompositenessWitnessGuard must still capture compositeness witnesses"
        );
    }
}
