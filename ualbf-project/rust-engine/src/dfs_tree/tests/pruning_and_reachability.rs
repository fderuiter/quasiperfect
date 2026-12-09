use super::*;

#[test]
fn test_prefix_5_squared_not_starved_under_10_43() {
    crate::lean_ffi::initialize_lean_runtime();

    let odd_primes: Vec<u64> = vec![
        3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
    ];
    let mut comps: Vec<PrimePower> = Vec::new();
    for &p in &odd_primes {
        let p_u = Uint::from_u64(p);
        for e in 1..=4u32 {
            let two_e = 2 * e;
            let mut val = Uint::one();
            let mut sigma = Uint::one();
            for _ in 0..two_e {
                val *= p_u;
                sigma += val;
            }
            let shifted = sigma << 64;
            let div_res: Uint = shifted / val;
            let mut ab = div_res.as_u128();
            if shifted % val != Uint::zero() {
                ab += 1;
            }
            comps.push(PrimePower {
                p,
                two_e,
                val,
                sigma,
                sigma_factors: vec![],
                needs_rho: vec![],
                abundance_fp: ab,
            });
        }
    }

    // Phase 1 sorts by descending abundance_fp (p^8 before p^2 for each prime).
    comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));

    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);
    let idx_5_sq = comps
        .iter()
        .position(|c| c.p == 5 && c.two_e == 2)
        .expect("5^2 component must exist");
    let idx_after_5 = max_idx_5 + 1;

    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);

    let target_min = Uint::from_u32(10).pow(35);
    let target_bound = Uint::from_u32(10).pow(43);
    let stop_threshold = Uint::from_u64(100_000_000_000);

    assert_eq!(
        backbone.max_allowed_factors(idx_after_5, Uint::from_u64(25), target_bound),
        14
    );

    let suffix_abundance: Vec<u128> = (0..=20)
        .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
        .collect();

    let mut curr = Prefix {
        n_l: Uint::from_u64(25),
        s_l: Uint::from_u64(31),
        last_idx: idx_after_5,
        factors: vec![5],
        sigma_factors: vec![Uint::from_u64(31)],
        sigma_factors_u64: vec![31],
        active_mask: backbone.compatibility_matrix[idx_5_sq].clone().into(),
        sigma_mod24: 31 % 24,
        sigma_mod72: 31,
        sigma_mod5: 1,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(5),
        euler_den: Uint::from_u64(4),
        euler_overflowed: false,
    };

    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let (tx, rx) = crossbeam_channel::bounded(16);

    let should_explore = check_and_evaluate_node(
        &mut curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &count,
        &pruned_count,
        &abundance_pruned,
        &completed_weight_scaled,
        &math_interruptions,
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    assert!(
        should_explore,
        "Prefix N_L = 5^2 must not be pruned by unconditional or dynamic starvation under 10^43"
    );
    assert_eq!(
        abundance_pruned.load(Ordering::Relaxed),
        0,
        "No abundance/starvation prune should fire for N_L = 5^2 under 10^43"
    );
    assert!(
        rx.try_recv().is_err(),
        "No starvation trace event should be emitted for N_L = 5^2 under 10^43"
    );
}

#[test]
fn test_coprime_to_3_reachability_prune_and_bounds() {
    crate::lean_ffi::initialize_lean_runtime();
    let stop_threshold = Uint::from_u128(100_000_000_000);
    let target_min = Uint::from_u64(1);
    // Set target_bound = 9000 so 5^2 * 17^2 = 7225 fits, while the next omitted prime
    // q = 19 satisfies 5^2 * 19^2 = 9025 > 9000 (so no omitted prime above the table can fit).
    let tight_target_bound = Uint::from_u64(9000);
    // Set mid_target_bound = 10^11 so max_allowed_universe allows 4..6 total factors
    // (above baseline_proof_bound=3, below div_5_coprime_3_bound=7), proving factor_3_starved is active.
    let mid_target_bound = Uint::from_u64(100_000_000_000);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();

    // Component 0: p = 5, val = 25, sigma = 31 (31 % 3 == 1)
    // Component 1: p = 17, val = 289, sigma = 307 (307 % 3 == 1)
    // Neither has 3 | sigma, and no omitted prime >= 19 fits in tight_target_bound = 9000,
    // so in CoprimeTo3 mode with s_l = 31 (mod 3 != 0), Mod3Reachability MUST prune.
    let comps_no_div3 = vec![make_prime_power(5, 25, 31), make_prime_power(17, 289, 307)];
    let lazy_cache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(comps_no_div3.len())
            .collect::<Vec<_>>(),
    );
    let backbone = crate::backbone::SearchBackbone::new(&comps_no_div3, &lazy_cache);

    let mut curr = make_prefix(25, 31, 1);
    curr.factors = vec![5];
    curr.euler_num = Uint::from_u64(5);
    curr.euler_den = Uint::from_u64(4);
    curr.active_mask = vec![0b10u64].into();
    curr.sigma_mod24 = 31 % 24; // 7 (odd => Touchard reachable, 7 % 3 == 1 => Mod3Reachability fires)

    let (tx, rx) = crossbeam_channel::bounded(16);
    let should_explore = check_and_evaluate_node(
        &mut curr,
        &comps_no_div3,
        &stop_threshold,
        &target_min,
        &tight_target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        100,
        &active_primes,
        &sigma_cache,
        None,
        0,
        0,
        &backbone,
        Some(&tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::CoprimeTo3,
    );
    assert!(
        !should_explore,
        "CoprimeTo3 must prune when 3 ∤ s_l, no omitted prime fits, and no remaining active component has 3 | sigma"
    );
    let ev = rx.recv().expect("Expected Mod3Reachability trace event");
    assert_eq!(
        ev.partition,
        Some(crate::obstruction::Mod3Partition::CoprimeTo3)
    );
    assert_eq!(
        ev.verification_status,
        "lean: UALBF.Engine.Mod3Bridge.coprime_3_reachability_soundness"
    );
    assert!(matches!(
        ev.reason,
        crate::trace::PruneReason::Mod3Reachability { s_l_mod3: 1 }
    ));

    // Now include component p = 7, val = 49, sigma = 57 (3 | 57):
    // Mod3Reachability must NOT fire; instead div_5_coprime_3_bound (since 5 is in factors
    // and CoprimeTo3 sets factor_3_starved = true even when max_idx_3 == 0) fires!
    let comps_with_div3 = vec![make_prime_power(5, 25, 31), make_prime_power(7, 49, 57)];
    let lazy_cache2 = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(comps_with_div3.len())
            .collect::<Vec<_>>(),
    );
    let backbone2 = crate::backbone::SearchBackbone::new(&comps_with_div3, &lazy_cache2);
    let mut curr2 = make_prefix(25, 49, 0);
    curr2.factors = vec![5];
    curr2.euler_num = Uint::from_u64(5);
    curr2.euler_den = Uint::from_u64(4);
    curr2.active_mask = vec![0b11u64].into();
    curr2.sigma_mod24 = 49 % 24;

    let (tx2, rx2) = crossbeam_channel::bounded(16);
    let should_explore2 = check_and_evaluate_node(
        &mut curr2,
        &comps_with_div3,
        &stop_threshold,
        &target_min,
        &mid_target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        100,
        &active_primes,
        &sigma_cache,
        None,
        0,
        0,
        &backbone2,
        Some(&tx2),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::CoprimeTo3,
    );
    assert!(!should_explore2);
    let ev2 = rx2.recv().expect("Expected MinFactors trace event");
    assert_eq!(
        ev2.verification_status, "lean: UALBF.Engine.coprime_3_component_bound_qpn",
        "CoprimeTo3 must keep div_5_coprime_3 bound active even when last_idx == 0"
    );
}

#[test]
fn test_check_and_evaluate_node_emits_direct_qpn_leaf_candidate() {
    crate::lean_ffi::initialize_lean_runtime();
    let comps: Vec<PrimePower> = vec![];
    let lazy_cache = make_lazy_cache(0);
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);

    let target_min = Uint::from_u64(100);
    let target_bound = Uint::from_u64(1_000);
    let stop_threshold = Uint::from_u64(1_000);
    let suffix_abundance: Vec<u128> = vec![1u128 << 64; 8];

    // Synthetic leaf node satisfying sigma(N) == 2N + 1 within [target_min, target_bound]
    let n_l = Uint::from_u64(225);
    let s_l = Uint::from_u64(451); // 2 * 225 + 1
    let mut curr = Prefix {
        n_l,
        s_l,
        last_idx: 0,
        factors: vec![3, 5],
        sigma_factors: vec![Uint::from_u64(451)],
        sigma_factors_u64: vec![451],
        active_mask: vec![].into(),
        sigma_mod24: 451 % 24,
        sigma_mod72: 19,
        sigma_mod5: 1,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(15),
        euler_den: Uint::from_u64(8),
        euler_overflowed: false,
    };

    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let (event_tx, event_rx) = crossbeam_channel::bounded(16);

    let should_explore = check_and_evaluate_node(
        &mut curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &count,
        &pruned_count,
        &abundance_pruned,
        &completed_weight_scaled,
        &math_interruptions,
        1000,
        &active_primes,
        &sigma_cache,
        Some(&event_tx),
        0,
        0,
        &backbone,
        None,
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    assert!(!should_explore);

    let received = event_rx
        .try_recv()
        .expect("Direct QPN leaf must emit SearchEvent::Candidate");
    match received {
        crate::events::SearchEvent::Candidate {
            len,
            factors_str,
            rem_str,
        } => {
            assert_eq!(len, 2);
            assert_eq!(factors_str, "225");
            assert_eq!(rem_str, "");
        }
        other => panic!("Expected SearchEvent::Candidate, got {:?}", other),
    }
}

#[test]
fn test_check_and_evaluate_node_exact_qpn_prefix_emits_candidate_not_overflow_kill() {
    crate::lean_ffi::initialize_lean_runtime();

    let primes = [3u64, 5, 7, 11];
    let mut comps = Vec::new();
    for &p in &primes {
        let p_u = Uint::from_u64(p);
        let val = p_u * p_u;
        let sigma = val + p_u + Uint::one();
        let shifted = sigma << 64;
        let div_res: Uint = shifted / val;
        let mut ab = div_res.as_u128();
        if shifted % val != Uint::zero() {
            ab += 1;
        }
        comps.push(PrimePower {
            p,
            two_e: 2,
            val,
            sigma,
            sigma_factors: vec![],
            needs_rho: vec![],
            abundance_fp: ab,
        });
    }
    comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));

    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);

    let target_min = Uint::from_u32(10).pow(35);
    let target_bound = Uint::from_u32(10).pow(43);
    let stop_threshold = Uint::from_u64(100_000_000_000);
    let suffix_abundance: Vec<u128> = (0..=20)
        .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
        .collect();

    // Synthetic exact QPN prefix: s_l == 2 * n_l + 1 with n_l < target_min.
    // Choose n_l = 9 so s_l = 19 ≡ 19 (mod 24), passing the Touchard mod-24 filter.
    let n_l = Uint::from_u64(9);
    let s_l = Uint::from_u64(19);
    let mut curr = Prefix {
        n_l,
        s_l,
        last_idx: 0,
        factors: vec![3, 5],
        sigma_factors: vec![s_l],
        sigma_factors_u64: vec![19],
        active_mask: crate::state::BitSet::new(),
        sigma_mod24: 19,
        sigma_mod72: 19,
        sigma_mod5: 4,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(15),
        euler_den: Uint::from_u64(8),
        euler_overflowed: false,
    };

    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let (event_tx, event_rx) = crossbeam_channel::bounded(16);
    let (trace_tx, trace_rx) = crossbeam_channel::bounded(16);

    let should_explore = check_and_evaluate_node(
        &mut curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &count,
        &pruned_count,
        &abundance_pruned,
        &completed_weight_scaled,
        &math_interruptions,
        1000,
        &active_primes,
        &sigma_cache,
        Some(&event_tx),
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&trace_tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    assert!(
        !should_explore,
        "Exact QPN prefix must return false to skip proper extensions (N_R > 1)"
    );
    assert_eq!(
        abundance_pruned.load(Ordering::Relaxed),
        0,
        "Exact QPN prefix must not increment abundance_pruned"
    );
    assert!(
        trace_rx.try_recv().is_err(),
        "Exact QPN prefix must not emit PruneReason::OverflowKill"
    );

    match event_rx.try_recv() {
        Ok(crate::events::SearchEvent::Candidate {
            len,
            factors_str,
            rem_str,
        }) => {
            assert_eq!(len, 2);
            assert_eq!(factors_str, "9");
            assert_eq!(rem_str, "");
        }
        other => panic!("Expected SearchEvent::Candidate, got {:?}", other),
    }

    // Strict overflow (s_l == 2 * n_l + 2) must trigger PruneReason::OverflowKill.
    let mut overflow_curr = Prefix {
        n_l: Uint::from_u64(9),
        s_l: Uint::from_u64(20),
        last_idx: 0,
        factors: vec![3, 5],
        sigma_factors: vec![Uint::from_u64(20)],
        sigma_factors_u64: vec![20],
        active_mask: crate::state::BitSet::new(),
        sigma_mod24: 19,
        sigma_mod72: 19,
        sigma_mod5: 4,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(15),
        euler_den: Uint::from_u64(8),
        euler_overflowed: false,
    };
    let overflow_explore = check_and_evaluate_node(
        &mut overflow_curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &count,
        &pruned_count,
        &abundance_pruned,
        &completed_weight_scaled,
        &math_interruptions,
        1000,
        &active_primes,
        &sigma_cache,
        Some(&event_tx),
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&trace_tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    assert!(!overflow_explore);
    assert_eq!(abundance_pruned.load(Ordering::Relaxed), 1);
    assert!(
        event_rx.try_recv().is_err(),
        "Overflow prefix must not emit SearchEvent::Candidate"
    );
    match trace_rx.try_recv() {
        Ok(ev) => {
            assert!(matches!(
                ev.reason,
                crate::trace::PruneReason::OverflowKill { .. }
            ));
            assert_eq!(
                ev.verification_status,
                "lean: UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound"
            );
        }
        Err(e) => panic!("Expected OverflowKill trace event, got {:?}", e),
    }

    // 512-bit overflow edge case: when 2 * curr.n_l + 1 overflows Uint,
    // check_and_evaluate_node must skip OverflowKill conservatively without panicking.
    let mut u512_overflow_curr = Prefix {
        n_l: Uint::one() << 511,
        s_l: Uint::MAX,
        last_idx: 0,
        factors: vec![3, 5],
        sigma_factors: vec![Uint::from_u64(19)],
        sigma_factors_u64: vec![19],
        active_mask: crate::state::BitSet::new(),
        sigma_mod24: 19,
        sigma_mod72: 19,
        sigma_mod5: 4,
        special_factor_parity: 0,
        euler_num: Uint::from_u64(15),
        euler_den: Uint::from_u64(8),
        euler_overflowed: false,
    };
    let prev_abundance_pruned = abundance_pruned.load(Ordering::Relaxed);
    let _ = check_and_evaluate_node(
        &mut u512_overflow_curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &count,
        &pruned_count,
        &abundance_pruned,
        &completed_weight_scaled,
        &math_interruptions,
        1000,
        &active_primes,
        &sigma_cache,
        Some(&event_tx),
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&trace_tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    assert!(
        event_rx.try_recv().is_err(),
        "512-bit overflow prefix must not emit a false SearchEvent::Candidate"
    );
    while let Ok(ev) = trace_rx.try_recv() {
        assert!(
            !matches!(ev.reason, crate::trace::PruneReason::OverflowKill { .. }),
            "512-bit overflow of 2 * n_l + 1 must skip OverflowKill conservatively"
        );
    }
    assert_eq!(
        abundance_pruned.load(Ordering::Relaxed),
        prev_abundance_pruned,
        "512-bit overflow prefix must not increment abundance_pruned via OverflowKill"
    );
}

#[test]
fn test_stage_touchard_and_mod3_emits_mod72_mod5_and_parity_prunes() {
    crate::lean_ffi::initialize_lean_runtime();
    let comps: Vec<PrimePower> = vec![];
    let lazy_cache = make_lazy_cache(0);
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let suffix_abundance: Vec<u128> = vec![3u128 << 64; 16];
    let stop_threshold = Uint::from_u64(1_000_000_000);
    let target_min = Uint::from_u64(1);

    // 1. Mod72Reachability in DivisibleBy3 when 3 | N and 3 | sigma(N_L)
    let mut curr_mod72 = make_prefix(9, 15, 0);
    curr_mod72.factors = vec![3];
    curr_mod72.sigma_mod24 = 15;
    curr_mod72.sigma_mod72 = 15; // odd, divisible by 3 -> obstructed mod 72
    curr_mod72.sigma_mod5 = 1;
    curr_mod72.special_factor_parity = 1;
    let (tx1, rx1) = crossbeam_channel::bounded(8);
    let explore1 = check_and_evaluate_node(
        &mut curr_mod72,
        &comps,
        &stop_threshold,
        &target_min,
        &Uint::from_u64(1_000_000_000),
        &illegal_valuations,
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        100,
        &active_primes,
        &sigma_cache,
        None,
        0,
        0,
        &backbone,
        Some(&tx1),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    assert!(!explore1);
    let ev1 = rx1
        .try_recv()
        .expect("Expected Mod72Reachability trace event");
    assert_eq!(
        ev1.verification_status,
        "lean: UALBF.QPN.Obstruction.qpn_mod_9_eq_1"
    );
    assert!(matches!(
        ev1.reason,
        crate::trace::PruneReason::Mod72Reachability { .. }
    ));

    // 2. Mod5Reachability when 5 | sigma(N_L)
    let mut curr_mod5 = make_prefix(121, 135, 0);
    curr_mod5.factors = vec![11];
    curr_mod5.sigma_mod24 = 15;
    curr_mod5.sigma_mod72 = 19;
    curr_mod5.sigma_mod5 = 0; // 5 | sigma(N_L) -> obstructed mod 5
    curr_mod5.special_factor_parity = 1;
    let (tx2, rx2) = crossbeam_channel::bounded(8);
    let explore2 = check_and_evaluate_node(
        &mut curr_mod5,
        &comps,
        &stop_threshold,
        &target_min,
        &Uint::from_u64(1_000_000_000),
        &illegal_valuations,
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        100,
        &active_primes,
        &sigma_cache,
        None,
        0,
        0,
        &backbone,
        Some(&tx2),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    assert!(!explore2);
    let ev2 = rx2
        .try_recv()
        .expect("Expected Mod5Reachability trace event");
    assert_eq!(
        ev2.verification_status,
        "lean: UALBF.QPN.Obstruction.qpn_mod_5_neq"
    );
    assert!(matches!(
        ev2.reason,
        crate::trace::PruneReason::Mod5Reachability { .. }
    ));

    // 3. SpecialFactorParity when parity is even and no remaining p ≡ 1 (mod 4) fits below target_bound
    let mut curr_parity = make_prefix(500, 919, 0);
    curr_parity.factors = vec![3];
    curr_parity.sigma_mod24 = 19;
    curr_parity.sigma_mod72 = 19;
    curr_parity.sigma_mod5 = 4;
    curr_parity.special_factor_parity = 0;
    let (tx3, rx3) = crossbeam_channel::bounded(8);
    let explore3 = check_and_evaluate_node(
        &mut curr_parity,
        &comps,
        &stop_threshold,
        &target_min,
        &Uint::from_u64(500 * 24), // 5^2 = 25 does not fit
        &illegal_valuations,
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        100,
        &active_primes,
        &sigma_cache,
        None,
        0,
        0,
        &backbone,
        Some(&tx3),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    assert!(!explore3);
    let ev3 = rx3
        .try_recv()
        .expect("Expected SpecialFactorParity trace event");
    assert_eq!(
        ev3.verification_status,
        "lean: UALBF.QPN.PrasadSunitha.qpn_odd_special_factors"
    );
    assert!(matches!(
        ev3.reason,
        crate::trace::PruneReason::SpecialFactorParity
    ));
}
