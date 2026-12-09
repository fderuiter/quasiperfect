use super::*;

#[test]
fn test_euler_ceiling_prunes_across_all_partitions_with_lean_status() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    crate::lean_ffi::initialize_lean_runtime();
    let mut comps = vec![
        make_test_prime_power(3, 4),
        make_test_prime_power(5, 6),
        make_test_prime_power(7, 2),
        make_test_prime_power(11, 4),
        make_test_prime_power(13, 6),
        make_test_prime_power(17, 2),
        make_test_prime_power(19, 4),
        make_test_prime_power(23, 2),
        make_test_prime_power(29, 6),
        make_test_prime_power(31, 2),
        make_test_prime_power(37, 6),
        make_test_prime_power(41, 2),
        make_test_prime_power(43, 4),
    ];
    comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let stop_threshold = Uint::from_u64(1_000_000_000);
    let target_min = Uint::from_u64(10_000_000_000);
    let target_bound = Uint::from_u64(100_000_000_000);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let suffix_abundance: Vec<u128> = vec![4u128 << 64; 129];
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

    // Three partition cases where the Euler product strictly exceeds the partition ceiling:
    // 1. 3 | N: [3, 5, 7, 11] -> 3/2 * 5/4 * 7/6 * 11/10 = 2.40625 >= 2.0522
    // 2. 3 ∤ N ∧ 5 | N: [5, 7, 11, 13, 17, 19, 23, 29, 31, 37] -> ~2.0504 >= 2.0442
    // 3. gcd(N, 15) = 1: [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] -> > 2.0442
    let cases: Vec<(
        &str,
        crate::obstruction::Mod3Partition,
        usize,
        Vec<u64>,
        &str,
    )> = vec![
        (
            "div3",
            crate::obstruction::Mod3Partition::DivisibleBy3,
            4,
            vec![3, 5, 7, 11],
            "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3",
        ),
        (
            "div5_cop3",
            crate::obstruction::Mod3Partition::CoprimeTo3,
            10,
            vec![5, 7, 11, 13, 17, 19, 23, 29, 31, 37],
            "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_div_5_coprime_3",
        ),
        (
            "cop15",
            crate::obstruction::Mod3Partition::CoprimeTo3,
            max_idx_5 + 1,
            vec![
                7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
                97, 101, 103, 107, 109, 113, 127, 131,
            ],
            "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound",
        ),
    ];

    for (label, partition, last_idx, factors, expected_status) in cases {
        let tmp_dir = TempTestDir::new(&format!("euler_part_{}", label));
        let trace_path = tmp_dir.path().join("trace.jsonl");
        let tw = crate::trace::TraceWriter::new(trace_path.to_str().unwrap());
        let tx = tw.sender.clone();

        let count = AtomicUsize::new(0);
        let pruned = AtomicUsize::new(0);
        let ab_pruned = AtomicUsize::new(0);
        let steps = AtomicU64::new(0);
        let mut curr = Prefix {
            n_l: Uint::from_u64(1000),
            s_l: Uint::from_u64(1500),
            last_idx,
            factors,
            sigma_factors: vec![],
            sigma_factors_u64: vec![],
            active_mask: vec![u64::MAX; comps.len().div_ceil(64)].into(),
            sigma_mod24: 19,
            sigma_mod72: 19,
            sigma_mod5: 4,
            special_factor_parity: 0,
        };
        let keep_exploring = check_and_evaluate_node(
            &mut curr,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &count,
            &pruned,
            &ab_pruned,
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            1000,
            &active_primes,
            &sigma_cache,
            None,
            max_idx_3,
            max_idx_5,
            &backbone,
            Some(&tx),
            0,
            &steps,
            partition,
        );
        drop(tx);
        let _ = tw.finish();

        assert!(
            !keep_exploring,
            "Expected Euler ceiling to prune partition '{}'",
            label
        );
        assert_eq!(
            ab_pruned.load(Ordering::Relaxed),
            1,
            "partition '{}'",
            label
        );
        let content = std::fs::read_to_string(&trace_path).expect("read trace.jsonl");
        let lines: Vec<serde_json::Value> = content
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| serde_json::from_str(l).expect("valid JSON trace line"))
            .collect();
        assert_eq!(lines.len(), 1, "partition '{}'", label);
        assert_eq!(
            lines[0].get("reason").and_then(|v| v.as_str()),
            Some("euler_ceiling"),
            "partition '{}'",
            label
        );
        assert_eq!(
            lines[0].get("event_kind").and_then(|v| v.as_str()),
            Some("prune"),
            "partition '{}'",
            label
        );
        assert_eq!(
            lines[0].get("verification_status").and_then(|v| v.as_str()),
            Some(expected_status),
            "partition '{}'",
            label
        );
    }
}

#[test]
fn test_pure_tail_abundance_pruning_rejects_small_prefix_without_raycast() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    // Table max prime = 101 => tail_multiplier_fp = 1 + ceil(2^64 / 101) ≈ 1.0099.
    // Small prefix n_l = 9, s_l = 13 (abundancy 1.444...) with target_bound = 10^12 =>
    // k_tail = 2 (103^2 * 107^2 = 121,462,441 <= 10^12 / 9 < 103^2 * 107^2 * 109^2).
    // (13/9) * 1.0099^2 ≈ 1.473 < 2.0 => must prune via OmittedTailStarvation without raycast.
    let comps = vec![
        PrimePower {
            p: 3,
            two_e: 2,
            val: Uint::from_u64(9),
            sigma: Uint::from_u64(13),
            sigma_factors: vec![Uint::from_u64(13)],
            needs_rho: vec![],
            abundance_fp: ((13u128 << 64) / 9),
        },
        PrimePower {
            p: 101,
            two_e: 2,
            val: Uint::from_u64(101 * 101),
            sigma: Uint::from_u64(1 + 101 + 101 * 101),
            sigma_factors: vec![],
            needs_rho: vec![],
            abundance_fp: (((1 + 101 + 101 * 101) as u128) << 64) / (101 * 101),
        },
    ];
    let mut curr = Prefix {
        n_l: Uint::from_u64(9),
        s_l: Uint::from_u64(13),
        last_idx: 1,
        factors: vec![3],
        sigma_factors: vec![Uint::from_u64(13)],
        sigma_factors_u64: vec![13],
        active_mask: vec![0b10].into(),
        sigma_mod24: 13,
        sigma_mod72: 13,
        sigma_mod5: 3,
        special_factor_parity: 0,
    };
    let stop_threshold = Uint::from_u64(1000);
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u64(1_000_000_000_000);
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let boundary_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes: Arc<[AtomicU64]> = Arc::from(vec![AtomicU64::new(0)]);
    let sigma_cache = std::collections::HashMap::new();
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(comps.len())
            .collect(),
    );
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let (tx, rx) = crossbeam_channel::unbounded();

    let mut ctx = DfsContext {
        curr: &mut curr,
        components: &comps,
        stop_threshold: &stop_threshold,
        target_min: &target_min,
        target_bound: &target_bound,
        illegal_valuations: &[],
        suffix_abundance: &[1u128 << 64],
        count: &count,
        pruned_count: &pruned_count,
        abundance_pruned: &abundance_pruned,
        boundary_pruned: &boundary_pruned,
        completed_weight_scaled: &completed_weight_scaled,
        math_interruptions: &math_interruptions,
        total_weight_scaled: 1,
        active_primes: &active_primes,
        sigma_cache: &sigma_cache,
        reporter: None,
        max_idx_3: 0,
        max_idx_5: 0,
        lazy_cache: &lazy_cache,
        backbone: &backbone,
        saved_states: Vec::new(),
        dyn_min_factors: 0,
        should_explore_memo: false,
        trace_tx: Some(tx),
        trace_sink: None,
        start_bound: None,
        end_bound: None,
        work_unit_id: 0,
        step_counter: AtomicU64::new(0),
        shutdown_flag: None,
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
    };

    let ptr = &mut ctx as *mut DfsContext as u64;
    __rust_dfs_evaluate_omitted_tail(ptr);
    drop(ctx.trace_tx.take());

    assert_eq!(
        abundance_pruned.load(Ordering::Relaxed),
        1,
        "Pure-tail abundance pruning must reject prefix with (s_l/n_l) * tail_multiplier^k_tail < 2.0"
    );
    assert_eq!(
        count.load(Ordering::Relaxed),
        0,
        "phase4_exact_ray_casting must NOT be invoked when pure-tail abundance pruning rejects"
    );
    assert_eq!(math_interruptions.load(Ordering::Relaxed), 0);

    let events: Vec<_> = rx.try_iter().collect();
    assert_eq!(events.len(), 1);
    assert!(
        matches!(
            events[0].reason,
            crate::trace::PruneReason::OmittedTailStarvation { k_tail: 2, .. }
        ),
        "Expected OmittedTailStarvation trace event, got {:?}",
        events[0].reason
    );
    assert_eq!(
        events[0].verification_status,
        "lean: UALBF.QPN.AbundancyBound.abundancy_starvation_omitted_tail_unconditional"
    );
    let json = crate::trace::serialize_trace_event_to_json_line(&events[0]).unwrap();
    assert!(json.contains("\"reason\":\"omitted_tail_starvation\""));
    assert!(json.contains(
        "\"verification_status\":\"lean: UALBF.QPN.AbundancyBound.abundancy_starvation_omitted_tail_unconditional\""
    ));
    assert!(json.contains("\"k_tail\":2"));
    assert!(json.contains("\"lhs\":"));
    assert!(json.contains("\"rhs\":"));
}

#[test]
fn test_static_starvation_unconditional_lean_tag_and_pure_gates_dynamic_starvation() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    crate::lean_ffi::initialize_lean_runtime();

    struct ProofModeReset;
    impl Drop for ProofModeReset {
        fn drop(&mut self) {
            std::env::remove_var("UALBF_PROOF_MODE");
        }
    }
    let _reset = ProofModeReset;

    // Default (unset) proof mode must be `pure`.
    std::env::remove_var("UALBF_PROOF_MODE");
    assert_eq!(crate::policy::get_proof_mode(), "pure");
    assert!(!is_axiomatic_proof_mode());

    // Build a sorted descending table of odd prime squares for primes 3..=47.
    let mut comps = Vec::new();
    let mut cand = 3u64;
    while cand <= 47 {
        if primal::is_prime(cand) {
            comps.push(make_test_prime_power(cand, 2));
        }
        cand += 2;
    }
    comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));

    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let stop_threshold = Uint::from_u128(u128::MAX);
    let target_min = Uint::from_u32(10).pow(35);
    let target_bound = Uint::from_u64(10_000_000);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

    let make_prefix_case = || Prefix {
        n_l: Uint::from_u64(1000),
        s_l: Uint::from_u64(1050),
        last_idx: 4,
        // Euler product = (3/2)*(7/6)*(13/12)*(17/16) = 2.0136 < 2.0522 so EulerCeiling does not prune first.
        factors: vec![3, 7, 13, 17],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: vec![0u64; comps.len().div_ceil(64)].into(),
        sigma_mod24: 19,
        sigma_mod72: 19,
        sigma_mod5: 4,
        special_factor_parity: 0,
    };

    // 1. Default `pure` mode: static UnconditionalStarvation triggers with the proven Lean theorem tag.
    let mut suffix_abundance: Vec<u128> = Vec::with_capacity(129);
    for k in 0..=128u32 {
        suffix_abundance.push(crate::lean_ffi::get_static_suffix_bound(k));
    }
    let tmp_dir_static = TempTestDir::new("static_starvation_pure");
    let trace_static_path = tmp_dir_static.path().join("trace.jsonl");
    let tw_static = crate::trace::TraceWriter::new(trace_static_path.to_str().unwrap());
    let tx_static = tw_static.sender.clone();
    let mut curr_static = make_prefix_case();
    let explore_static = check_and_evaluate_node(
        &mut curr_static,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&tx_static),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    drop(tx_static);
    let _ = tw_static.finish();
    assert!(!explore_static, "Static starvation must prune in pure mode");
    let static_lines: Vec<serde_json::Value> = std::fs::read_to_string(&trace_static_path)
        .expect("read static trace.jsonl")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON"))
        .collect();
    assert_eq!(static_lines.len(), 1);
    assert_eq!(
        static_lines[0].get("reason").and_then(|v| v.as_str()),
        Some("unconditional_starvation")
    );
    assert_eq!(
        static_lines[0]
            .get("verification_status")
            .and_then(|v| v.as_str()),
        Some("lean: UALBF.QPN.AbundancyBound.abundancy_starvation_unconditional")
    );

    // 2. Default `pure` mode with huge static suffix bound: DynamicStarvation must be skipped.
    let huge_suffix: Vec<u128> = vec![4u128 << 64; 129];
    let tmp_dir_pure_dyn = TempTestDir::new("dynamic_starvation_skipped_pure");
    let trace_pure_dyn_path = tmp_dir_pure_dyn.path().join("trace.jsonl");
    let tw_pure_dyn = crate::trace::TraceWriter::new(trace_pure_dyn_path.to_str().unwrap());
    let tx_pure_dyn = tw_pure_dyn.sender.clone();
    let mut curr_pure_dyn = make_prefix_case();
    let _explore_pure_dyn = check_and_evaluate_node(
        &mut curr_pure_dyn,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &huge_suffix,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&tx_pure_dyn),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    drop(tx_pure_dyn);
    let _ = tw_pure_dyn.finish();
    let pure_dyn_lines: Vec<serde_json::Value> = std::fs::read_to_string(&trace_pure_dyn_path)
        .expect("read pure dyn trace.jsonl")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON"))
        .collect();
    assert!(
        !pure_dyn_lines
            .iter()
            .any(|l| l.get("reason").and_then(|v| v.as_str()) == Some("dynamic_starvation")),
        "Pure mode must skip DynamicStarvation, got: {:?}",
        pure_dyn_lines
    );

    // 3. `axiomatic` mode with huge static suffix bound: DynamicStarvation triggers with conditional tag.
    std::env::set_var("UALBF_PROOF_MODE", "axiomatic");
    assert!(is_axiomatic_proof_mode());
    let tmp_dir_ax_dyn = TempTestDir::new("dynamic_starvation_axiomatic");
    let trace_ax_dyn_path = tmp_dir_ax_dyn.path().join("trace.jsonl");
    let tw_ax_dyn = crate::trace::TraceWriter::new(trace_ax_dyn_path.to_str().unwrap());
    let tx_ax_dyn = tw_ax_dyn.sender.clone();
    let mut curr_ax_dyn = make_prefix_case();
    let explore_ax_dyn = check_and_evaluate_node(
        &mut curr_ax_dyn,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &huge_suffix,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&tx_ax_dyn),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    drop(tx_ax_dyn);
    let _ = tw_ax_dyn.finish();
    assert!(
        !explore_ax_dyn,
        "Axiomatic mode must prune via DynamicStarvation"
    );
    let ax_dyn_lines: Vec<serde_json::Value> = std::fs::read_to_string(&trace_ax_dyn_path)
        .expect("read ax dyn trace.jsonl")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON"))
        .collect();
    let dyn_event = ax_dyn_lines
        .iter()
        .find(|l| l.get("reason").and_then(|v| v.as_str()) == Some("dynamic_starvation"))
        .expect("Axiomatic mode must emit dynamic_starvation trace event");
    assert_eq!(
        dyn_event
            .get("verification_status")
            .and_then(|v| v.as_str()),
        Some("conditional: UALBF.QPN.AbundancyBound.abundancy_starvation (dynamic suffix bound assumed)")
    );
}
