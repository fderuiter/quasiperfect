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
