use super::*;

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
            .filter(|w| w.candidate == composite.to_string())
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

    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .write()
        .unwrap_or_else(|e| e.into_inner());

    assert!(is_compositeness_witness_recording_enabled());

    // While disabled, witness recording skips shard mutex writes and restores on drop.
    {
        let _guard = CompositenessWitnessRecordingGuard::disable();
        assert!(!is_compositeness_witness_recording_enabled());

        add_compositeness_witness(CompositenessWitness {
            candidate: "100761443".to_string(),
            witness_type: "disabled_gate_sentinel".to_string(),
            witness: "10037".to_string(),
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
            candidate: (200_000_000 + i).to_string(),
            witness_type: sentinel_type.to_string(),
            witness: "2".to_string(),
        });
    });

    let all = get_compositeness_witnesses();
    let mut seen: Vec<u64> = all
        .into_iter()
        .filter(|w| w.witness_type == sentinel_type)
        .map(|w| w.candidate.parse::<u64>().unwrap())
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

#[test]
fn test_find_compositeness_witness_and_verified_is_prime_low_boundaries() {
    // Out-of-range inputs for verified_is_prime_low (<= 1 and >= 2^64)
    for x in [
        Uint::zero(),
        Uint::one(),
        Uint::from_u128(1u128 << 64),
        Uint::from_u128(1u128 << 64) + Uint::from_u64(13),
        Uint::MAX,
    ] {
        assert!(!verified_is_prime_low(x));
    }
    assert_eq!(find_compositeness_witness(Uint::zero()), None);
    assert_eq!(find_compositeness_witness(Uint::one()), None);

    // High-bit (>= 2^64) composite inputs now produce arbitrary-precision witnesses
    let w_pow64 = find_compositeness_witness(Uint::from_u128(1u128 << 64)).unwrap();
    assert_eq!(w_pow64.witness_type, "divisor");
    assert_eq!(w_pow64.witness, "2");
    assert_eq!(
        find_compositeness_witness(Uint::from_u128(1u128 << 64) + Uint::from_u64(13)),
        None
    );
    let w_max = find_compositeness_witness(Uint::MAX).unwrap();
    assert_eq!(w_max.witness_type, "divisor");
    assert_eq!(w_max.witness, "3");

    // Divisor witnesses preserve exact 12-base order
    let w_even = find_compositeness_witness(Uint::from_u64(2 * 3 * 5)).unwrap();
    assert_eq!(w_even.witness_type, "divisor");
    assert_eq!(w_even.witness, "2");

    let w_37 = find_compositeness_witness(Uint::from_u64(37 * 41)).unwrap();
    assert_eq!(w_37.witness_type, "divisor");
    assert_eq!(w_37.witness, "37");

    // 341_550_071_728_321 = 10_670_053 * 32_010_157 is a strong pseudoprime to bases 2..=19,
    // so the first Miller-Rabin witness in bases_12 must be 23.
    let spsp = Uint::from_u64(341_550_071_728_321);
    assert!(!verified_is_prime_low(spsp));
    let w_mr = find_compositeness_witness(spsp).unwrap();
    assert_eq!(
        w_mr,
        CompositenessWitness {
            candidate: "341550071728321".to_string(),
            witness_type: "miller_rabin".to_string(),
            witness: "23".to_string(),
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

#[test]
fn test_generate_pocklington_certificate_and_high_bit_compositeness_witness() {
    // 1. Pocklington certificate for prime > 2^64 (2^64 + 13 = 18446744073709551629)
    let p_above_64 = Uint::from_u128(18_446_744_073_709_551_629);
    let cert = generate_pocklington_certificate(p_above_64)
        .expect("must emit PrimalityCertificate for 2^64 + 13");
    let cert_json = serde_json::to_string(&cert).unwrap();
    assert!(cert_json.contains("18446744073709551629"));

    // 2. verified_is_prime records arbitrary-precision compositeness witnesses for composites >= 2^64
    let high_composite = p_above_64 * Uint::from_u64(10_007);
    let guard = ScopedCompositenessWitnessGuard::begin();
    assert!(!verified_is_prime(high_composite));
    let witnesses = guard.take();
    assert!(
        witnesses
            .iter()
            .any(|w| w.candidate == high_composite.to_string()),
        "verified_is_prime must record compositeness witness for >= 2^64 composite, got {:?}",
        witnesses
    );
}

#[test]
fn test_trial_divide_u512_batched_prime_products_reduces_u512_mods() {
    // 2^130 + 17 is > 2^128 and has no prime factor <= 10,000 (or few), forcing full trial division
    // through primes < 10,000. Batching into 64-bit prime products must cut 512-bit modulo calls
    // from 1,229 down to < 300 while preserving exact factorization.
    let trial = shared_trial_sieve();
    let large_composite = ((Uint::one() << 130) + Uint::from_u64(9)) * Uint::from_u64(9_973);
    reset_u512_trial_div_call_count();
    let res = quick_factor_u256_with_sieve(large_composite, trial);
    let calls = u512_trial_div_call_count();
    assert!(
        calls > 0 && calls < 300,
        "Batched 512-bit trial division should use < 300 u512 mod calls (vs 1,229 unbatched), got {calls}"
    );
    match res {
        FactorizationResult::Complete(facs) => {
            assert!(
                facs.contains(&Uint::from_u64(9_973)),
                "Must extract prime factor 9973"
            );
            let mut prod = Uint::one();
            for &f in &facs {
                prod *= f;
            }
            assert_eq!(prod, large_composite);
        }
        other => panic!("Expected Complete factorization, got {other:?}"),
    }
}

#[test]
fn test_trial_sieve_cache_reuses_arc_by_effective_limit() {
    use std::sync::Arc;

    // Distinct small limits not used by other tests verify miss -> hit -> Arc::ptr_eq.
    let limit_a = 1_237u64;
    let limit_b = 1_249u64;

    let (sieve_a1, built_a1) = TrialSieve::cached_with_status(limit_a);
    let (sieve_a2, built_a2) = TrialSieve::cached_with_status(limit_a);
    assert!(
        built_a1,
        "First lookup for fresh limit must be a cache miss"
    );
    assert!(
        !built_a2,
        "Second lookup for same limit must be a cache hit"
    );
    assert!(
        Arc::ptr_eq(&sieve_a1, &sieve_a2),
        "Cached TrialSieve must return the exact same Arc instance"
    );

    let (sieve_b, built_b) = TrialSieve::cached_with_status(limit_b);
    assert!(
        built_b,
        "Different effective limit must be a separate cache entry"
    );
    assert!(!Arc::ptr_eq(&sieve_a1, &sieve_b));

    // Verify small_primes matches primal::Sieve for both below and at SIEVE_PRIME_GUARD_CUTOFF.
    let fresh_a = TrialSieve::new(limit_a);
    assert_eq!(sieve_a1.small_primes, fresh_a.small_primes);
    assert_eq!(sieve_a1.spf, fresh_a.spf);

    let cutoff_sieve = TrialSieve::new(10_000);
    assert_eq!(cutoff_sieve.small_primes.len(), 1_229);
    assert_eq!(*cutoff_sieve.small_primes.first().unwrap(), 2);
    assert_eq!(*cutoff_sieve.small_primes.last().unwrap(), 9_973);

    // Limits above the 10_000_000 SPF cap share the same effective cache key.
    let cap_a = TrialSieve::cached(10_000_000);
    let cap_b = TrialSieve::cached(25_000_000);
    assert!(
        Arc::ptr_eq(&cap_a, &cap_b),
        "Limits above 10_000_000 must map to the same effective cached TrialSieve"
    );
}
