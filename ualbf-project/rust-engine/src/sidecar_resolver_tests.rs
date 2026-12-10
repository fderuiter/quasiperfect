use super::*;

#[test]
fn test_biguint_pocklington_proves_large_prime_above_64_bits() {
    // 2^89 - 1 is a Mersenne prime (89 bits > 64 bits).
    let p = (BigUint::one() << 89usize) - BigUint::one();
    assert!(biguint_pocklington_prove_prime(
        &p,
        SidecarResolutionBudget::default()
    ));

    // Composite > 64 bits: (2^61 - 1) * 3
    let comp = ((BigUint::one() << 61usize) - BigUint::one()) * BigUint::from(3u32);
    assert!(!biguint_pocklington_prove_prime(
        &comp,
        SidecarResolutionBudget::default()
    ));
}

#[test]
fn test_sidecar_resolves_over_256_bit_cofactor_cleanly() {
    // Construct a >256-bit composite z = 10007 * 10009 * (2^127 - 1)^2 * 10037
    // Actually even cleaner: 3 * (2^127 - 1) * (2^127 - 1) * 5 -> 258+ bits!
    let p1 = BigUint::from(100_003u64);
    let p2 = (BigUint::one() << 127usize) - BigUint::one(); // Mersenne prime M127 (127 bits)
    let p3 = (BigUint::one() << 127usize) - BigUint::one();
    let z = &p1 * &p2 * &p3;
    assert!(z.bits() > 256, "z must exceed 256 bits");

    let exact_s_r = sigma_square_from_sorted_factors_biguint(&[p1.clone(), p2.clone(), p3.clone()]);

    let rec_match = UnresolvedCandidateRecord {
        n_l: "9".to_string(),
        z: z.to_string(),
        required_s_r: exact_s_r.to_string(),
        reason: "partial_factorization".to_string(),
    };
    let (tx, rx) = crossbeam_channel::unbounded();
    let summary =
        resolve_unresolved_candidates(&[rec_match], SidecarResolutionBudget::default(), Some(&tx));
    assert_eq!(summary.total_candidates, 1);
    assert_eq!(summary.matches_found, 1);
    assert_eq!(summary.unresolved_count, 0);
    let emitted = rx.try_recv().expect("must emit SearchEvent::Candidate");
    assert!(matches!(emitted, SearchEvent::Candidate { .. }));

    // Now test ProvenNonMatch on the same >256-bit z
    let rec_non_match = UnresolvedCandidateRecord {
        n_l: "9".to_string(),
        z: z.to_string(),
        required_s_r: (&exact_s_r + BigUint::from(2u32)).to_string(),
        reason: "partial_factorization".to_string(),
    };
    let summary2 =
        resolve_unresolved_candidates(&[rec_non_match], SidecarResolutionBudget::default(), None);
    assert_eq!(summary2.resolved_non_matches, 1);
    assert_eq!(summary2.unresolved_count, 0);
}

#[test]
fn test_sidecar_budget_exhaustion_fails_closed() {
    // Product of two large primes (2^89 - 1) * (2^107 - 1) = 196-bit hard semiprime.
    // With a tiny rho budget (5 iterations), factoring cannot complete and must fail closed.
    let p1 = (BigUint::one() << 89usize) - BigUint::one();
    let p2 = (BigUint::one() << 107usize) - BigUint::one();
    let hard_z = &p1 * &p2;
    let rec = UnresolvedCandidateRecord {
        n_l: "9".to_string(),
        z: hard_z.to_string(),
        required_s_r: "123456789".to_string(),
        reason: "rho_exhausted".to_string(),
    };
    let tiny_budget = SidecarResolutionBudget {
        trial_division_limit: 100,
        pollard_rho_max_iterations: 5,
        pollard_rho_restarts: 1,
        pocklington_max_bases: 5,
    };
    let summary = resolve_unresolved_candidates(&[rec], tiny_budget, None);
    assert_eq!(summary.total_candidates, 1);
    assert_eq!(summary.unresolved_count, 1);
    assert_eq!(summary.matches_found, 0);
    assert_eq!(summary.resolved_non_matches, 0);
}

#[test]
fn test_run_sidecar_post_pass_reads_logged_file_and_emits_match() {
    let tmp_path = std::env::temp_dir().join("ualbf_test_sidecar_post_pass.log");
    let path_str = tmp_path.to_str().unwrap();

    let p1 = BigUint::from(100_003u64);
    let p2 = (BigUint::one() << 127usize) - BigUint::one();
    let z = &p1 * &p2 * &p2;
    let exact_s_r = sigma_square_from_sorted_factors_biguint(&[p1.clone(), p2.clone(), p2.clone()]);

    let event = SearchEvent::UnresolvedCandidate {
        n_l: "9".to_string(),
        z: z.to_string(),
        required_s_r: exact_s_r.to_string(),
        reason: "partial_factorization".to_string(),
    };
    std::fs::write(
        &tmp_path,
        format!("{}\n", serde_json::to_string(&event).unwrap()),
    )
    .unwrap();

    clear_pending_unresolved_candidates();
    let (tx, rx) = crossbeam_channel::unbounded();
    let summary = run_sidecar_post_pass(path_str, SidecarResolutionBudget::default(), Some(&tx))
        .expect("post-pass must succeed");
    assert_eq!(summary.total_candidates, 1);
    assert_eq!(summary.matches_found, 1);
    assert_eq!(summary.unresolved_count, 0);
    assert!(matches!(rx.try_recv(), Ok(SearchEvent::Candidate { .. })));

    let _ = std::fs::remove_file(&tmp_path);
}

#[test]
fn test_trial_division_parity_and_edge_cases() {
    let default_budget = SidecarResolutionBudget::default();

    // Trivial inputs: 0, 1, 2, 3, 4
    assert_eq!(
        biguint_factor_with_budget(&BigUint::zero(), default_budget),
        BigUintFactorization::Complete(vec![])
    );
    assert_eq!(
        biguint_factor_with_budget(&BigUint::one(), default_budget),
        BigUintFactorization::Complete(vec![])
    );
    assert_eq!(
        biguint_factor_with_budget(&BigUint::from(2u32), default_budget),
        BigUintFactorization::Complete(vec![BigUint::from(2u32)])
    );
    assert_eq!(
        biguint_factor_with_budget(&BigUint::from(3u32), default_budget),
        BigUintFactorization::Complete(vec![BigUint::from(3u32)])
    );
    assert_eq!(
        biguint_factor_with_budget(&BigUint::from(4u32), default_budget),
        BigUintFactorization::Complete(vec![BigUint::from(2u32), BigUint::from(2u32)])
    );

    // Edge trial_division_limit < 2 must not underflow or falsely treat composites as prime.
    for limit in [0u64, 1, 2, 3] {
        let edge_budget = SidecarResolutionBudget {
            trial_division_limit: limit,
            ..default_budget
        };
        let n = BigUint::from(2u64 * 2 * 3 * 5 * 7 * 11 * 13);
        match biguint_factor_with_budget(&n, edge_budget) {
            BigUintFactorization::Complete(factors) => {
                let prod: BigUint = factors.iter().product();
                assert_eq!(prod, n);
                assert!(factors.windows(2).all(|w| w[0] <= w[1]));
                assert!(factors.iter().all(biguint_miller_rabin_screen));
            }
            BigUintFactorization::Incomplete { .. } => {
                panic!("small composite should factor completely with limit={limit}");
            }
        }
    }

    // >128-bit composite with prime factors both below and above 100_000 using custom limit > 100_000.
    let m127 = (BigUint::one() << 127usize) - BigUint::one();
    let composite_gt128 = BigUint::from(2u64)
        * BigUint::from(2u64)
        * BigUint::from(99_991u64)
        * BigUint::from(100_003u64)
        * &m127;
    assert!(composite_gt128.bits() > 128);

    let extended_budget = SidecarResolutionBudget {
        trial_division_limit: 105_000,
        pollard_rho_max_iterations: 0, // Must resolve purely via trial division + Pocklington
        ..default_budget
    };
    let expected = vec![
        BigUint::from(2u32),
        BigUint::from(2u32),
        BigUint::from(99_991u64),
        BigUint::from(100_003u64),
        m127,
    ];
    assert_eq!(
        biguint_factor_with_budget(&composite_gt128, extended_budget),
        BigUintFactorization::Complete(expected)
    );
}

#[test]
fn test_pocklington_recursion_parity_with_min_trial_divisor() {
    let budget = SidecarResolutionBudget::default();

    // Prime > 64 bits whose n - 1 has a factor > 10_000 (forces recursion past td_limit = 10_000).
    // 2^89 - 1: (2^89 - 2) = 2 * 3 * 5 * 17 * 23 * 89 * 353 * 397 * 683 * 2113 * 2931542417
    let m89 = (BigUint::one() << 89usize) - BigUint::one();
    let m107 = (BigUint::one() << 107usize) - BigUint::one();
    let m127 = (BigUint::one() << 127usize) - BigUint::one();
    assert!(biguint_pocklington_prove_prime(&m89, budget));
    assert!(biguint_pocklington_prove_prime(&m107, budget));
    assert!(biguint_pocklington_prove_prime(&m127, budget));

    // Direct parity check: factoring a cofactor with no prime factors <= 10_000 produces
    // identical results whether min_trial_divisor is 2 or 10_001.
    let cofactor =
        BigUint::from(10_007u64) * BigUint::from(99_991u64) * BigUint::from(100_003u64) * &m89;
    let mut iters_from_2 = budget.pollard_rho_max_iterations;
    let mut iters_from_10001 = budget.pollard_rho_max_iterations;
    let fact_from_2 = biguint_factor_internal(&cofactor, budget, &mut iters_from_2, 1, 2);
    let fact_from_10001 =
        biguint_factor_internal(&cofactor, budget, &mut iters_from_10001, 1, 10_001);
    assert_eq!(fact_from_2, fact_from_10001);
    assert_eq!(
        fact_from_10001,
        BigUintFactorization::Complete(vec![
            BigUint::from(10_007u64),
            BigUint::from(99_991u64),
            BigUint::from(100_003u64),
            m89,
        ])
    );
}

#[test]
fn test_pollard_rho_budget_partitioning_edge_cases() {
    let n = BigUint::from(100_003u64) * BigUint::from(100_189u64);

    // restarts == 0 must return None cleanly without division by zero.
    let mut rem = 100u64;
    assert_eq!(biguint_pollard_rho_brent(&n, &mut rem, 0), None);
    assert_eq!(rem, 100);

    // remaining_iters == 0 must return None cleanly.
    let mut rem_zero = 0u64;
    assert_eq!(biguint_pollard_rho_brent(&n, &mut rem_zero, 16), None);
    assert_eq!(rem_zero, 0);

    // remaining_iters < restarts must not underflow and must respect the total budget.
    let mut rem_small = 3u64;
    let res = biguint_pollard_rho_brent(&n, &mut rem_small, 16);
    assert!(rem_small <= 3);
    if let Some(d) = res {
        assert!(d > BigUint::one() && d < n);
        assert!((&n % &d).is_zero());
    }
}

#[test]
fn test_pollard_rho_restart_1_does_not_starve_later_restarts() {
    // n = 100_003 * 100_189: with a total budget of 800 iterations, restart c=1 alone
    // exhausts all 800 iterations without finding a factor, whereas partitioning across
    // 8 restarts (100 iters/restart) allows restart c=6 to find 100_189 in 62 iterations.
    let n = BigUint::from(100_003u64) * BigUint::from(100_189u64);

    let mut rem_single = 800u64;
    assert_eq!(
        biguint_pollard_rho_brent(&n, &mut rem_single, 1),
        None,
        "restart 1 alone must fail within 800 iterations for this regression test"
    );
    assert_eq!(rem_single, 0);

    let mut rem_multi = 800u64;
    let divisor = biguint_pollard_rho_brent(&n, &mut rem_multi, 8)
        .expect("partitioned restarts must allow later restarts to factor n");
    assert!(divisor > BigUint::one() && divisor < n);
    assert!((&n % &divisor).is_zero());
    assert!(
        rem_multi > 0,
        "later restart should finish before exhausting total budget"
    );
}

#[test]
fn test_parallel_resolve_unresolved_candidates_deterministic_ordering() {
    let m127 = (BigUint::one() << 127usize) - BigUint::one();
    let m89 = (BigUint::one() << 89usize) - BigUint::one();
    let m107 = (BigUint::one() << 107usize) - BigUint::one();

    let primes = [
        100_003u64, 100_019, 100_043, 100_049, 100_057, 100_069, 100_103, 100_109,
    ];

    let mut candidates = Vec::new();
    let mut expected_match_records = Vec::new();

    // Add 8 matching candidates in reverse order + duplicates
    for (idx, &p) in primes.iter().enumerate().rev() {
        let p_big = BigUint::from(p);
        let z = &p_big * &m127 * &m127;
        let exact_s_r =
            sigma_square_from_sorted_factors_biguint(&[p_big.clone(), m127.clone(), m127.clone()]);
        let rec = UnresolvedCandidateRecord {
            n_l: format!("{:03}", 100 + idx),
            z: z.to_string(),
            required_s_r: exact_s_r.to_string(),
            reason: "parallel_match".to_string(),
        };
        expected_match_records.push(rec.clone());
        candidates.push(rec.clone());
        // Insert a duplicate to verify dedup before parallel dispatch
        if idx % 2 == 0 {
            candidates.push(rec);
        }
    }

    // Add 4 non-matching candidates
    for (idx, &p) in primes.iter().take(4).enumerate() {
        let z = BigUint::from(p) * &m127 * &m127;
        candidates.push(UnresolvedCandidateRecord {
            n_l: format!("{:03}", 200 + idx),
            z: z.to_string(),
            required_s_r: "1".to_string(),
            reason: "parallel_non_match".to_string(),
        });
    }

    // Add 2 unresolved candidates (invalid z + hard semiprime with tiny budget)
    candidates.push(UnresolvedCandidateRecord {
        n_l: "300".to_string(),
        z: "not_a_number".to_string(),
        required_s_r: "1".to_string(),
        reason: "invalid".to_string(),
    });
    candidates.push(UnresolvedCandidateRecord {
        n_l: "301".to_string(),
        z: (&m89 * &m107).to_string(),
        required_s_r: "1".to_string(),
        reason: "hard_semiprime".to_string(),
    });

    expected_match_records.sort();
    let expected_emitted: Vec<String> = expected_match_records
        .iter()
        .map(|rec| {
            let n_l = rec.n_l.parse::<BigUint>().unwrap();
            let z = rec.z.parse::<BigUint>().unwrap();
            (&n_l * &z * &z).to_string()
        })
        .collect();

    let budget = SidecarResolutionBudget {
        pollard_rho_max_iterations: 20_000,
        ..SidecarResolutionBudget::default()
    };

    // Run twice to verify deterministic ordering across repeated parallel runs
    for _ in 0..2 {
        let (tx, rx) = crossbeam_channel::unbounded();
        let summary = resolve_unresolved_candidates(&candidates, budget, Some(&tx));
        assert_eq!(summary.total_candidates, 14);
        assert_eq!(summary.matches_found, 8);
        assert_eq!(summary.resolved_non_matches, 4);
        assert_eq!(summary.unresolved_count, 2);

        let emitted: Vec<String> = rx
            .try_iter()
            .map(|ev| match ev {
                SearchEvent::Candidate { factors_str, .. } => factors_str,
                other => panic!("unexpected event: {:?}", other),
            })
            .collect();
        assert_eq!(emitted, expected_emitted);
    }
}

#[test]
#[ignore = "Release-mode performance benchmark for before/after wall-time measurement"]
fn bench_sidecar_resolution_batch_64() {
    let m89 = (BigUint::one() << 89usize) - BigUint::one();
    let m107 = (BigUint::one() << 107usize) - BigUint::one();
    let m127 = (BigUint::one() << 127usize) - BigUint::one();

    let primes_above_100k: Vec<u64> = primal::Primes::all()
        .skip_while(|&p| p <= 100_000)
        .take(16)
        .map(|p| p as u64)
        .collect();
    let primes_below_100k: Vec<u64> = primal::Primes::all()
        .skip_while(|&p| p < 90_000)
        .take(16)
        .map(|p| p as u64)
        .collect();

    let mut records = Vec::with_capacity(64);

    // 16 unresolved >256-bit composites with a prime factor just above 100_000
    // (exercises full trial division up to 100_000, Pollard's rho, and Pocklington).
    for (idx, &p) in primes_above_100k.iter().enumerate() {
        let z = BigUint::from(p) * &m127 * &m127;
        assert!(z.bits() > 256);
        records.push(UnresolvedCandidateRecord {
            n_l: format!("{}", 9 + 2 * idx),
            z: z.to_string(),
            required_s_r: "1".to_string(),
            reason: "bench_composite_gt256_above_100k".to_string(),
        });
    }

    // 16 unresolved >256-bit composites with prime factors below 100_000 and >64-bit primes.
    for (idx, &p) in primes_below_100k.iter().enumerate() {
        let z = BigUint::from(p) * BigUint::from(99_991u64) * &m127 * &m127;
        assert!(z.bits() > 256);
        records.push(UnresolvedCandidateRecord {
            n_l: format!("{}", 101 + 2 * idx),
            z: z.to_string(),
            required_s_r: "1".to_string(),
            reason: "bench_composite_gt256_mixed".to_string(),
        });
    }

    // 32 distinct >64-bit primes (exercises trial division + Pocklington primality proofs).
    let mut large_primes: Vec<BigUint> = vec![m89, m107, m127];
    let mut candidate = (BigUint::one() << 64usize) + BigUint::one();
    let step = BigUint::from(2u32);
    while large_primes.len() < 32 {
        if biguint_miller_rabin_screen(&candidate) {
            large_primes.push(candidate.clone());
        }
        candidate += &step;
    }
    for (idx, p) in large_primes.iter().enumerate() {
        assert!(p.bits() > 64);
        records.push(UnresolvedCandidateRecord {
            n_l: format!("{}", 201 + 2 * idx),
            z: p.to_string(),
            required_s_r: "1".to_string(),
            reason: "bench_prime_gt64".to_string(),
        });
    }

    assert_eq!(records.len(), 64);

    let budget = SidecarResolutionBudget::default();
    let start = std::time::Instant::now();
    let summary = resolve_unresolved_candidates(&records, budget, None);
    let elapsed = start.elapsed();

    println!(
        "bench_sidecar_resolution_batch_64: elapsed={:.3} ms (total={}, non_matches={}, matches={}, unresolved={})",
        elapsed.as_secs_f64() * 1000.0,
        summary.total_candidates,
        summary.resolved_non_matches,
        summary.matches_found,
        summary.unresolved_count,
    );
    assert_eq!(summary.total_candidates, 64);
    assert_eq!(summary.unresolved_count, 0);
}

#[test]
fn test_scoped_unresolved_candidate_guard_isolates_across_rayon_and_drops_cleanly() {
    clear_pending_unresolved_candidates();

    // 1. Dropping a guard without take() must discard captured records and not leak globally.
    {
        let _guard = ScopedUnresolvedCandidateGuard::begin();
        record_unresolved_candidate(UnresolvedCandidateRecord {
            n_l: "9".to_string(),
            z: "15".to_string(),
            required_s_r: "1".to_string(),
            reason: "dropped_attempt".to_string(),
        });
    }
    assert!(
        drain_pending_unresolved_candidates().is_empty(),
        "Dropped scoped guard must not leak records into global PENDING_UNRESOLVED"
    );

    // 2. Concurrent Rayon tasks must each capture exclusively their own records.
    let per_unit_results: Vec<(usize, Vec<UnresolvedCandidateRecord>)> = (0..16usize)
        .into_par_iter()
        .map(|unit_id| {
            let guard = ScopedUnresolvedCandidateGuard::begin();
            for j in 0..4usize {
                record_unresolved_candidate(UnresolvedCandidateRecord {
                    n_l: format!("{}", unit_id * 10 + j),
                    z: format!("{}", 1000 + unit_id * 100 + j),
                    required_s_r: "42".to_string(),
                    reason: format!("unit_{}", unit_id),
                });
            }
            (unit_id, guard.take())
        })
        .collect();

    for (unit_id, records) in per_unit_results {
        assert_eq!(records.len(), 4);
        let expected_reason = format!("unit_{}", unit_id);
        assert!(
            records.iter().all(|r| r.reason == expected_reason),
            "Unit {} captured cross-thread records: {:?}",
            unit_id,
            records
        );
    }

    assert!(
        drain_pending_unresolved_candidates().is_empty(),
        "Scoped Rayon tasks must not populate global PENDING_UNRESOLVED"
    );
}

#[test]
fn test_run_sidecar_post_pass_emits_resolution_bundle_with_overflow_and_unresolved() {
    clear_pending_unresolved_candidates();
    let dir = std::env::temp_dir().join(format!(
        "ualbf_resolution_bundle_test_{}_{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let _ = std::fs::create_dir_all(&dir);
    let sidecar_path = dir.join("sidecar_bundle.log");

    // 1 unresolved non-match (z = 10007 * (2^64 + 13), required_s_r = 999) + 1 valid 512-bit overflow
    let p_above_64 = BigUint::from(18_446_744_073_709_551_629u128);
    let z = &p_above_64 * BigUint::from(10_007u64);
    let content = format!(
        "{{\"event\":\"unresolved_candidate\",\"n_l\":\"9\",\"z\":\"{}\",\"required_s_r\":\"999\",\"reason\":\"test_high_bit\"}}\n{{\"event\":\"overflow\",\"p\":\"1000003\",\"pow\":30}}\n",
        z
    );
    std::fs::write(&sidecar_path, &content).unwrap();

    let summary = run_sidecar_post_pass(
        &sidecar_path.to_string_lossy(),
        SidecarResolutionBudget::default(),
        None,
    )
    .expect("run_sidecar_post_pass must succeed");

    assert_eq!(summary.total_candidates, 1);
    assert_eq!(summary.resolved_non_matches, 1);
    assert_eq!(summary.unresolved_count, 0);
    assert_eq!(summary.overflow_count, 1);

    let bundle_path = summary
        .resolution_bundle_path
        .expect("resolution_bundle_path must be emitted");
    let bundle_sha256 = summary
        .resolution_bundle_sha256
        .expect("resolution_bundle_sha256 must be emitted");
    assert_eq!(bundle_sha256.len(), 64);

    let bundle_bytes = std::fs::read(&bundle_path).unwrap();
    let actual_sha = hex::encode(Sha256::digest(&bundle_bytes));
    assert_eq!(actual_sha, bundle_sha256);

    let parsed: SidecarResolutionBundle = serde_json::from_slice(&bundle_bytes).unwrap();
    assert_eq!(parsed.entries.len(), 2);

    let _ = std::fs::remove_dir_all(&dir);
}
