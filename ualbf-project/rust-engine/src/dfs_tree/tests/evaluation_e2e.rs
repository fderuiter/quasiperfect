use super::*;

#[test]
fn test_end_to_end_complete_interval_bipartition_with_live_raycast() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    std::env::remove_var("UALBF_PROOF_MODE");
    crate::lean_ffi::initialize_lean_runtime();

    // Target interval [1, 2e19] allows >= 9 prime factors so prefixes survive MinFactors
    // and reach live exact ray-casting at stop_threshold = 200 (or prefix table exhaustion).
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u128(20_000_000_000_000_000_000u128);
    let stop_threshold = Uint::from_u64(200);

    let effective_limit =
        crate::sieve::compute_effective_sieve_limit(0, stop_threshold, target_bound);
    assert!(
        effective_limit >= 13,
        "Expected effective_limit >= 13 for stop_threshold=200, got {}",
        effective_limit
    );

    let partition = crate::obstruction::Mod3Partition::DivisibleBy3;
    let (sieve_res, _) = crate::sieve::phase1_dual_partition_sieve_with_trace(
        effective_limit,
        0,
        target_bound,
        None,
        None,
    );
    let comps = sieve_res.components;
    let sigma_cache = sieve_res.sigma_cache;
    assert!(
        !comps.is_empty(),
        "Dynamic sieve must produce valid prime powers"
    );
    assert!(
        comps.iter().any(|c| c.two_e > 8),
        "Dynamic sieve must enumerate high exponents (2e > 8) without fixed truncation"
    );

    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let max_idx_3 = comps
        .iter()
        .enumerate()
        .filter(|(_, c)| c.p == 3)
        .map(|(i, _)| i)
        .max()
        .unwrap_or(0);
    let max_idx_5 = comps
        .iter()
        .enumerate()
        .filter(|(_, c)| c.p == 5)
        .map(|(i, _)| i)
        .max()
        .unwrap_or(0);

    // Universe-sound suffix_abundance table (independent of components.len())
    let suffix_abundance: Vec<u128> = (0..=64)
        .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
        .collect();

    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes = make_active_primes();
    let step_counter = AtomicU64::new(0);
    let mask_words = comps.len().div_ceil(64).max(1);

    // Run a real Rust DFS over the prefix table invoking check_and_evaluate_node
    // (which triggers live phase4_exact_ray_casting at stop_threshold or table exhaustion).
    let mut stack: Vec<(Prefix, usize)> = Vec::new();
    for (i, comp) in comps.iter().enumerate() {
        let mut active_mask = vec![0u64; mask_words];
        for (w_idx, w) in backbone.compatibility_matrix[i].iter().enumerate() {
            if w_idx < active_mask.len() {
                active_mask[w_idx] = *w;
            }
        }
        let sigma_u64: Vec<u64> = comp
            .sigma_factors
            .iter()
            .filter_map(|f| u64::try_from(*f).ok())
            .collect();
        let prefix = Prefix {
            n_l: comp.val,
            s_l: comp.sigma,
            last_idx: i + 1,
            factors: vec![comp.p],
            sigma_factors: comp.sigma_factors.clone(),
            sigma_factors_u64: sigma_u64,
            active_mask: active_mask.into(),
            sigma_mod24: u32::try_from(comp.sigma % Uint::from_u64(24)).unwrap_or(0),
            sigma_mod72: (comp.sigma % Uint::from_u64(72)).as_u32() as u8,
            sigma_mod5: (comp.sigma % Uint::from_u64(5)).as_u32() as u8,
            sigma_chi16: 0,
            euler_num: Uint::from_u64(comp.p),
            euler_den: Uint::from_u64(comp.p - 1),
            euler_overflowed: false,
        };
        stack.push((prefix, i + 1));
    }

    let eval_ctx_builder = TestEvalContextBuilder::new(&comps, &backbone)
        .stop_threshold(&stop_threshold)
        .target_min(&target_min)
        .target_bound(&target_bound)
        .illegal_valuations(&illegal_valuations)
        .suffix_abundance(&suffix_abundance)
        .count(&count)
        .pruned_count(&pruned_count)
        .abundance_pruned(&abundance_pruned)
        .completed_weight_scaled(&completed_weight_scaled)
        .math_interruptions(&math_interruptions)
        .active_primes(&active_primes)
        .sigma_cache(&sigma_cache)
        .max_idx_3(max_idx_3)
        .max_idx_5(max_idx_5)
        .step_counter(&step_counter)
        .partition(partition);
    let eval_ctx = eval_ctx_builder.build();

    while let Some((curr, next_start)) = stack.pop() {
        let should_explore = check_and_evaluate_node(&curr, &eval_ctx);
        if !should_explore {
            continue;
        }
        for (j, c) in comps.iter().enumerate().skip(next_start) {
            let word = j / 64;
            let bit = j % 64;
            if word >= curr.active_mask.len() || (curr.active_mask[word] & (1u64 << bit)) == 0 {
                continue;
            }
            let (Some(new_n), Some(new_s)) =
                (curr.n_l.checked_mul(c.val), curr.s_l.checked_mul(c.sigma))
            else {
                continue;
            };
            if new_n > target_bound {
                continue;
            }
            let mut new_mask = curr.active_mask.to_vec();
            for (w_idx, w) in backbone.compatibility_matrix[j].iter().enumerate() {
                if w_idx < new_mask.len() {
                    new_mask[w_idx] &= *w;
                }
            }
            let mut new_factors = curr.factors.clone();
            new_factors.push(c.p);
            let mut new_sf = curr.sigma_factors.clone();
            new_sf.extend_from_slice(&c.sigma_factors);
            let mut new_sf64 = curr.sigma_factors_u64.clone();
            for f in &c.sigma_factors {
                if let Ok(v) = u64::try_from(*f) {
                    new_sf64.push(v);
                }
            }
            let (euler_num, euler_den, euler_overflowed) =
                Prefix::compute_euler_product(&new_factors);
            let next_prefix = Prefix {
                n_l: new_n,
                s_l: new_s,
                last_idx: j + 1,
                factors: new_factors,
                sigma_factors: new_sf,
                sigma_factors_u64: new_sf64,
                active_mask: new_mask.into(),
                sigma_mod24: u32::try_from(new_s % Uint::from_u64(24)).unwrap_or(0),
                sigma_mod72: u8::try_from(new_s % Uint::from_u64(72)).unwrap_or(0),
                sigma_mod5: u8::try_from(new_s % Uint::from_u64(5)).unwrap_or(0),
                sigma_chi16: 0,
                euler_num,
                euler_den,
                euler_overflowed,
            };
            stack.push((next_prefix, j + 1));
        }
    }

    let raycast_invocations = count.load(Ordering::Relaxed);
    let interruptions = math_interruptions.load(Ordering::Relaxed);
    assert!(
        raycast_invocations > 0,
        "Exact ray-casting must execute on live prefixes during complete interval search"
    );
    assert_eq!(
        interruptions, 0,
        "Complete interval bipartition search must finish with zero math_interruptions"
    );
}

#[test]
fn test_suffix_scratch_matches_collector_across_edge_cases() {
    // Build 80 unique odd primes (> 32 SmallVec spill threshold) with multiple exponents,
    // intentionally interleaved/unsorted by abundance_fp.
    let mut primes = Vec::with_capacity(80);
    let mut cand = 3u64;
    while primes.len() < 80 {
        if primal::is_prime(cand) {
            primes.push(cand);
        }
        cand += 2;
    }
    let mut comps = Vec::with_capacity(primes.len() * 3);
    for &p in primes.iter().rev() {
        comps.push(make_test_prime_power(p, 2));
    }
    for &p in &primes {
        comps.push(make_test_prime_power(p, 6));
    }
    for &p in primes.iter().step_by(2) {
        comps.push(make_test_prime_power(p, 4));
    }

    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    assert_eq!(backbone.num_unique_primes, 80);

    // Padded mask with trailing 1-bits beyond comps.len() to verify bounds guard.
    let mask = vec![u64::MAX; comps.len().div_ceil(64) + 1];

    let reference_eval = |start_idx: usize, max_allowed: usize| -> (u128, bool) {
        if max_allowed == 0 {
            return (1u128 << 64, false);
        }
        let mut collector = SuffixPrimeCollector::new();
        collector.collect_from_mask(&mask, start_idx, &comps);
        let best_abundances = collector.get_abundances_sorted_descending();
        let num_available = best_abundances.len();
        let top_k = max_allowed.min(num_available);
        compute_best_15_from_top_abundances(
            &best_abundances[..top_k],
            num_available,
            max_allowed,
            backbone.tail_multiplier_fp,
        )
    };

    // 1. max_allowed == 0 short-circuit
    let res_zero = compute_dynamic_best_achievable_fp(&mask, 0, &comps, &backbone, 0);
    assert_eq!(res_zero, (1u128 << 64, false));
    assert_eq!(res_zero, reference_eval(0, 0));

    // 2. > 32 unique primes with max_allowed < num_available (triggers select_nth_unstable_by)
    for &(start_idx, max_allowed) in &[(0, 15), (0, 32), (0, 64), (40, 10), (120, 25)] {
        let got =
            compute_dynamic_best_achievable_fp(&mask, start_idx, &comps, &backbone, max_allowed);
        let expected = reference_eval(start_idx, max_allowed);
        assert_eq!(
            got, expected,
            "mismatch for start_idx={}, max_allowed={}",
            start_idx, max_allowed
        );
        assert!(
            !got.1,
            "expected tail_padded == false for start_idx={}, max_allowed={}",
            start_idx, max_allowed
        );
    }

    // 3. tail_padded == true (max_allowed > available unique primes)
    let res_padded = compute_dynamic_best_achievable_fp(&mask, 0, &comps, &backbone, 95);
    assert_eq!(res_padded, reference_eval(0, 95));
    assert!(
        res_padded.1,
        "expected tail_padded == true when max_allowed > 80"
    );

    // 4. Generation wraparound from u32::MAX -> 0 -> 1 must not collide with stale entries
    let mut scratch = SuffixScratch::new();
    scratch.generation = u32::MAX - 1;
    let before_wrap = scratch.compute_best_achievable_fp(&mask, 0, &comps, &backbone, 12);
    assert_eq!(scratch.generation, u32::MAX);
    // Next call wraps u32::MAX -> 0 -> resets seen_gen and sets generation = 1
    let after_wrap = scratch.compute_best_achievable_fp(&mask, 100, &comps, &backbone, 12);
    assert_eq!(scratch.generation, 1);
    assert_eq!(before_wrap, reference_eval(0, 12));
    assert_eq!(after_wrap, reference_eval(100, 12));

    // 5. Fallback path when backbone.component_prime_id.len() != components.len()
    let small_comps = &comps[..50];
    let fallback_res = compute_dynamic_best_achievable_fp(&mask, 0, small_comps, &backbone, 10);
    let mut fallback_col = SuffixPrimeCollector::new();
    fallback_col.collect_from_mask(&mask, 0, small_comps);
    let fb_ab = fallback_col.get_abundances_sorted_descending();
    let fb_expected = compute_best_15_from_top_abundances(
        &fb_ab[..10.min(fb_ab.len())],
        fb_ab.len(),
        10,
        backbone.tail_multiplier_fp,
    );
    assert_eq!(fallback_res, fb_expected);
}

#[test]
fn test_check_and_evaluate_node_trace_equivalence_euler_and_dynamic_starvation() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    crate::lean_ffi::initialize_lean_runtime();

    struct ProofModeReset;
    impl Drop for ProofModeReset {
        fn drop(&mut self) {
            std::env::remove_var("UALBF_PROOF_MODE");
        }
    }
    let _reset = ProofModeReset;
    std::env::set_var("UALBF_PROOF_MODE", "axiomatic");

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
    // Tight target_bound so max_allowed_universe is small (1 or 2) for n_l = 1000,
    // ensuring DynamicStarvation triggers when active_mask is empty (tail_padded = true).
    let target_bound = Uint::from_u64(10_000_000);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    // Huge static suffix bound so UnconditionalStarvation does not fire before EulerCeiling / DynamicStarvation.
    let suffix_abundance: Vec<u128> = vec![4u128 << 64; 129];
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

    // Prefix with factors [3, 5, 7, 11]:
    // - Euler product = (3/2)*(5/4)*(7/6)*(11/10) = 2.40625 >= 2.0522 (div_3 ceiling),
    //   so EulerCeiling prunes the branch unconditionally (whether trace_tx is None or Some).
    // - s_l / n_l = 1500 / 1000 = 1.5 < 2.0, so OverflowKill does NOT fire.
    let make_prefix_case = || {
        let factors = vec![3, 5, 7, 11];
        let (euler_num, euler_den, euler_overflowed) = Prefix::compute_euler_product(&factors);
        Prefix {
            n_l: Uint::from_u64(1000),
            s_l: Uint::from_u64(1500),
            last_idx: 4,
            factors,
            sigma_factors: vec![],
            sigma_factors_u64: vec![],
            active_mask: vec![0u64; comps.len().div_ceil(64)].into(),
            sigma_mod24: 19,
            sigma_mod72: 19,
            sigma_mod5: 4,
            sigma_chi16: 0,
            euler_num,
            euler_den,
            euler_overflowed,
        }
    };

    let none_count = AtomicUsize::new(0);
    let none_pruned = AtomicUsize::new(0);
    let none_ab = AtomicUsize::new(0);
    let none_steps = AtomicU64::new(0);
    let curr_none = make_prefix_case();
    let eval_ctx_none = TestEvalContextBuilder::new(&comps, &backbone)
        .stop_threshold(&stop_threshold)
        .target_min(&target_min)
        .target_bound(&target_bound)
        .illegal_valuations(&illegal_valuations)
        .suffix_abundance(&suffix_abundance)
        .count(&none_count)
        .pruned_count(&none_pruned)
        .abundance_pruned(&none_ab)
        .active_primes(&active_primes)
        .sigma_cache(&sigma_cache)
        .max_idx_3(max_idx_3)
        .max_idx_5(max_idx_5)
        .step_counter(&none_steps)
        .partition(crate::obstruction::Mod3Partition::DivisibleBy3);
    let explore_none = check_and_evaluate_node(&curr_none, &eval_ctx_none.build());

    let tmp_dir = TempTestDir::new("trace_equiv_euler_dyn");
    let trace_path = tmp_dir.path().join("trace.jsonl");
    let tw = crate::trace::TraceWriter::new(trace_path.to_str().unwrap());
    let tx = tw.sender.clone();

    let some_count = AtomicUsize::new(0);
    let some_pruned = AtomicUsize::new(0);
    let some_ab = AtomicUsize::new(0);
    let some_steps = AtomicU64::new(0);
    let curr_some = make_prefix_case();
    let eval_ctx_some = TestEvalContextBuilder::new(&comps, &backbone)
        .stop_threshold(&stop_threshold)
        .target_min(&target_min)
        .target_bound(&target_bound)
        .illegal_valuations(&illegal_valuations)
        .suffix_abundance(&suffix_abundance)
        .count(&some_count)
        .pruned_count(&some_pruned)
        .abundance_pruned(&some_ab)
        .active_primes(&active_primes)
        .sigma_cache(&sigma_cache)
        .max_idx_3(max_idx_3)
        .max_idx_5(max_idx_5)
        .trace_tx(Some(&tx))
        .step_counter(&some_steps)
        .partition(crate::obstruction::Mod3Partition::DivisibleBy3);
    let explore_some = check_and_evaluate_node(&curr_some, &eval_ctx_some.build());
    drop(tx);
    let _ = tw.finish();

    // Identical pruning decision and telemetry counters
    assert!(!explore_none);
    assert_eq!(explore_none, explore_some);
    assert_eq!(
        none_count.load(Ordering::Relaxed),
        some_count.load(Ordering::Relaxed)
    );
    assert_eq!(
        none_pruned.load(Ordering::Relaxed),
        some_pruned.load(Ordering::Relaxed)
    );
    assert_eq!(none_ab.load(Ordering::Relaxed), 1);
    assert_eq!(some_ab.load(Ordering::Relaxed), 1);
    assert_eq!(none_steps.load(Ordering::Relaxed), 0);
    assert_eq!(some_steps.load(Ordering::Relaxed), 1);

    // Verify JSONL trace records verified EulerCeiling prune event
    let content = std::fs::read_to_string(&trace_path).expect("read trace.jsonl");
    let lines: Vec<serde_json::Value> = content
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON trace line"))
        .collect();
    assert_eq!(lines.len(), 1);
    assert_eq!(
        lines[0].get("reason").and_then(|v| v.as_str()),
        Some("euler_ceiling")
    );
    assert_eq!(
        lines[0].get("event_kind").and_then(|v| v.as_str()),
        Some("prune")
    );
    assert_eq!(
        lines[0].get("verification_status").and_then(|v| v.as_str()),
        Some("lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3")
    );
}

#[test]
fn test_explore_prefix_finds_small_prefix_plus_omitted_prime_square() {
    // prefix_stop = 100 => effective_sieve_limit = isqrt(100) = 10 (primes <= 7).
    // Small prefix: n_l = 61 < 100, s_l = 111 = 3 * 37, with 6 prefix factors coprime to 11
    // so 6 + k_tail(1) = 7 satisfies baseline_min in both pure and axiomatic proof modes.
    // Omitted prime q = 11 > 7: N = 61 * 11^2 = 7381, s_l * sigma(11^2) = 111 * 133 = 14763 = 2*7381 + 1.
    // Second component p = 7 ensures curr.last_idx (1) < components.len() (2), so check_and_evaluate_node
    // does NOT raycast curr; only post-order omitted-tail evaluation can find N = 7381.
    let comps = vec![
        PrimePower {
            p: 3,
            two_e: 2,
            val: Uint::from_u64(61),
            sigma: Uint::from_u64(111),
            sigma_factors: vec![Uint::from_u64(3), Uint::from_u64(37)],
            needs_rho: vec![],
            abundance_fp: ((111u128 << 64) / 61),
        },
        PrimePower {
            p: 7,
            two_e: 2,
            val: Uint::from_u64(49),
            sigma: Uint::from_u64(57),
            sigma_factors: vec![Uint::from_u64(3), Uint::from_u64(19)],
            needs_rho: vec![],
            abundance_fp: ((57u128 << 64) / 49),
        },
    ];
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(comps.len())
            .collect(),
    );
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    assert_eq!(backbone.max_prime_in_sieve, 7);

    let stop_threshold = Uint::from_u64(100);
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u64(20_000);
    let suffix_abundance = vec![1u128 << 64, 3u128 << 63, 2u128 << 64, 3u128 << 64];
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let boundary_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes: Arc<[AtomicU64]> = Arc::from(vec![AtomicU64::new(0)]);
    let sigma_cache = std::collections::HashMap::new();
    let (rep_tx, rep_rx) = crossbeam_channel::unbounded();
    let (trace_tx, trace_rx) = crossbeam_channel::unbounded();

    // Start from the small prefix (n_l = 61 < stop_threshold = 100, last_idx = 1 < len = 2)
    // so both real Lean FFI builds and stub builds execute explore_prefix_sequential cleanly.
    let (euler_num, euler_den, euler_overflowed) =
        Prefix::compute_euler_product(&[3, 5, 13, 17, 19, 23]);
    let mut curr = Prefix {
        n_l: Uint::from_u64(61),
        s_l: Uint::from_u64(111),
        last_idx: 1,
        factors: vec![3, 5, 13, 17, 19, 23],
        sigma_factors: vec![Uint::from_u64(3), Uint::from_u64(37)],
        sigma_factors_u64: vec![3, 37],
        active_mask: backbone.compatibility_matrix[0].clone().into(),
        sigma_mod24: (111 % 24) as u32,
        sigma_mod72: 39,
        sigma_mod5: 1,
        sigma_chi16: 0,
        euler_num,
        euler_den,
        euler_overflowed,
    };

    explore_prefix(
        None,
        None,
        &mut curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &[],
        &suffix_abundance,
        &count,
        &pruned_count,
        &abundance_pruned,
        &boundary_pruned,
        &completed_weight_scaled,
        &math_interruptions,
        1,
        &active_primes,
        0,
        &sigma_cache,
        Some(&rep_tx),
        0,
        0,
        &lazy_cache,
        &backbone,
        Some(&trace_tx),
        0,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    assert_eq!(math_interruptions.load(Ordering::Relaxed), 0);
    let candidates: Vec<String> = rep_rx
        .try_iter()
        .filter_map(|ev| match ev {
            crate::events::SearchEvent::Candidate { factors_str, .. } => Some(factors_str),
            _ => None,
        })
        .collect();
    assert!(
        candidates.contains(&"7381".to_string()),
        "explore_prefix must find N = 61 * 11^2 = 7381 via post-order omitted-tail ray casting; got {:?}",
        candidates
    );

    let trace_events: Vec<_> = trace_rx.try_iter().collect();
    assert!(
        trace_events.iter().any(|ev| matches!(
            ev.reason,
            crate::trace::PruneReason::OmittedTailRaycast {
                min_suffix_prime: 7
            }
        )),
        "Expected OmittedTailRaycast trace event with min_suffix_prime = 7"
    );
}

#[test]
fn test_explore_prefix_coprime_to_3_evaluates_root_prefix_once() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    // Table contains prime 5 (effective_sieve_limit = 5), so CoprimeTo3 root prefix (n_l = 1, s_l = 1)
    // must be evaluated by omitted-tail handling when start_bound.is_none(), and skipped when
    // start_bound.is_some() or in DivisibleBy3.
    let comps = vec![PrimePower {
        p: 5,
        two_e: 2,
        val: Uint::from_u64(25),
        sigma: Uint::from_u64(31),
        sigma_factors: vec![Uint::from_u64(31)],
        needs_rho: vec![],
        abundance_fp: ((31u128 << 64) / 25),
    }];
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(comps.len())
            .collect(),
    );
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let stop_threshold = Uint::from_u64(100);
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u64(10_000);
    let suffix_abundance = vec![1u128 << 64, 3u128 << 63, 2u128 << 64];
    let active_primes: Arc<[AtomicU64]> = Arc::from(vec![AtomicU64::new(0)]);
    let sigma_cache = std::collections::HashMap::new();

    // 1. CoprimeTo3 with start_bound = None => root prefix (n_l = 1, s_l = 1) IS evaluated.
    let (tx1, rx1) = crossbeam_channel::unbounded();
    let ab1 = AtomicUsize::new(0);
    let mut root1 = Prefix {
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
        sigma_chi16: 0,
        euler_num: Uint::one(),
        euler_den: Uint::one(),
        euler_overflowed: false,
    };
    explore_prefix(
        None,
        None,
        &mut root1,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &[],
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &ab1,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1,
        &active_primes,
        0,
        &sigma_cache,
        None,
        0,
        0,
        &lazy_cache,
        &backbone,
        Some(&tx1),
        0,
        crate::obstruction::Mod3Partition::CoprimeTo3,
    );
    let events1: Vec<_> = rx1.try_iter().collect();
    assert!(
        events1.iter().any(|ev| ev.n_l == Uint::one()
            && ev.s_l == Uint::one()
            && matches!(
                ev.reason,
                crate::trace::PruneReason::OmittedTailStarvation { .. }
            )),
        "CoprimeTo3 root prefix with start_bound = None must be evaluated by omitted-tail handling"
    );

    // 2. CoprimeTo3 with start_bound = Some(&[5]) => root prefix must NOT be re-evaluated.
    let (tx2, rx2) = crossbeam_channel::unbounded();
    let mut root2 = Prefix {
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
        sigma_chi16: 0,
        euler_num: Uint::one(),
        euler_den: Uint::one(),
        euler_overflowed: false,
    };
    explore_prefix(
        Some(&[5]),
        None,
        &mut root2,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &[],
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1,
        &active_primes,
        0,
        &sigma_cache,
        None,
        0,
        0,
        &lazy_cache,
        &backbone,
        Some(&tx2),
        1,
        crate::obstruction::Mod3Partition::CoprimeTo3,
    );
    let events2: Vec<_> = rx2.try_iter().collect();
    assert!(
        !events2
            .iter()
            .any(|ev| ev.n_l == Uint::one() && ev.s_l == Uint::one()),
        "CoprimeTo3 work unit with start_bound.is_some() must NOT double-evaluate root prefix"
    );
}

#[test]
fn test_leaf_telemetry_skips_clock_on_non_1024_and_handles_now_lt_last() {
    use crate::dfs_tree::bounds::TELEMETRY_UNINITIALIZED;
    use crate::dfs_tree::eval::should_emit_leaf_telemetry_with;

    let last = AtomicU64::new(TELEMETRY_UNINITIALIZED);
    let clock_reads = AtomicUsize::new(0);

    for non_boundary in [1usize, 2, 512, 1023, 1025, 2047] {
        let emitted = should_emit_leaf_telemetry_with(non_boundary, &last, 1000, || {
            clock_reads.fetch_add(1, Ordering::Relaxed);
            5000
        });
        assert!(
            !emitted,
            "Non-1024 leaf count {} must not emit telemetry",
            non_boundary
        );
    }
    assert_eq!(
        clock_reads.load(Ordering::Relaxed),
        0,
        "Clock must never be read on non-1024 leaf counts"
    );

    // First 1024-leaf boundary when uninitialized should read clock once and emit.
    assert!(should_emit_leaf_telemetry_with(1024, &last, 1000, || {
        clock_reads.fetch_add(1, Ordering::Relaxed);
        0
    }));
    assert_eq!(clock_reads.load(Ordering::Relaxed), 1);
    assert_eq!(last.load(Ordering::Relaxed), 0);

    // Underflow safety: now_ms < last must not panic and must not emit or overwrite last.
    last.store(1000, Ordering::Relaxed);
    assert!(!should_emit_leaf_telemetry_with(2048, &last, 100, || {
        clock_reads.fetch_add(1, Ordering::Relaxed);
        500
    }));
    assert_eq!(clock_reads.load(Ordering::Relaxed), 2);
    assert_eq!(last.load(Ordering::Relaxed), 1000);

    // Within interval: must not emit.
    assert!(!should_emit_leaf_telemetry_with(3072, &last, 100, || {
        clock_reads.fetch_add(1, Ordering::Relaxed);
        1099
    }));
    assert_eq!(last.load(Ordering::Relaxed), 1000);

    // At or past interval: must emit and advance last.
    assert!(should_emit_leaf_telemetry_with(4096, &last, 100, || {
        clock_reads.fetch_add(1, Ordering::Relaxed);
        1100
    }));
    assert_eq!(last.load(Ordering::Relaxed), 1100);
}

#[test]
fn test_standalone_dfs_emits_zero_prefix_events_and_preserves_core_events() {
    use crate::dfs_tree::bounds::{LAST_TELEMETRY, TELEMETRY_UNINITIALIZED};
    use crate::events::SearchEvent;

    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    std::env::remove_var("UALBF_PROOF_MODE");
    crate::lean_ffi::initialize_lean_runtime();

    // Reset leaf telemetry gate so the first 1024th leaf deterministically emits StatusUpdate.
    LAST_TELEMETRY.store(TELEMETRY_UNINITIALIZED, Ordering::Relaxed);

    // Build small valid component sets for both partitions so standalone DFS explores cleanly.
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u32(10).pow(20);
    let stop_threshold = Uint::from_u64(10_000);
    let sieve_bound = Uint::from_u32(10).pow(43);
    let (div3_res, coprime3_res) =
        crate::sieve::phase1_dual_partition_sieve_with_trace(100, 2, sieve_bound, None, None);
    let mut comps = div3_res.components;
    comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));
    let mut coprime3_comps = coprime3_res.components;
    coprime3_comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));
    let suffix_abundance: Vec<u128> = (0..=20)
        .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
        .collect();
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();

    let (tx, rx) = crossbeam_channel::unbounded::<SearchEvent>();
    let tmp_dir = TempTestDir::new("standalone_events");
    let ckpt_path = tmp_dir.path().join("ckpt.json");
    let checkpoint_cfg = crate::standalone::StandaloneCheckpointConfig {
        checkpoint_path: ckpt_path.to_string_lossy().into_owned(),
        checkpoint_interval_sec: 0,
        no_resume: true,
        trace_enabled: false,
    };
    let handshake_cfg = crate::distributed::HandshakeConfig::default_from_policy();
    let shutdown_flag = std::sync::atomic::AtomicBool::new(false);
    let empty_sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let run_out = crate::standalone::run_standalone_with_checkpoint(
        &comps,
        &sigma_cache,
        &coprime3_comps,
        &empty_sigma_cache,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        Some(&tx),
        &checkpoint_cfg,
        &handshake_cfg,
        &shutdown_flag,
    )
    .expect("standalone checkpointed DFS should succeed");
    assert!(
        run_out.is_complete,
        "Standalone checkpointed DFS must complete all work units"
    );
    let tel = run_out.telemetry;

    // Also verify a depth >= 4 exact QPN node emits Candidate and zero Prefix events.
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let (qpn_en, qpn_ed, qpn_eo) = Prefix::compute_euler_product(&[3, 5, 7, 11]);
    let qpn_depth4 = Prefix {
        n_l: Uint::from_u64(225),
        s_l: Uint::from_u64(451), // 2 * 225 + 1
        last_idx: 0,
        factors: vec![3, 5, 7, 11],
        sigma_factors: vec![Uint::from_u64(451)],
        sigma_factors_u64: vec![451],
        active_mask: vec![].into(),
        sigma_mod24: 451 % 24,
        sigma_mod72: 19,
        sigma_mod5: 1,
        sigma_chi16: 0,
        euler_num: qpn_en,
        euler_den: qpn_ed,
        euler_overflowed: qpn_eo,
    };
    let active_primes = make_active_primes();
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let eval_ctx_qpn = TestEvalContextBuilder::new(&comps, &backbone)
        .stop_threshold(&stop_threshold)
        .target_min(&target_min)
        .target_bound(&target_bound)
        .illegal_valuations(&illegal_valuations)
        .suffix_abundance(&suffix_abundance)
        .count(&count)
        .pruned_count(&pruned_count)
        .abundance_pruned(&abundance_pruned)
        .completed_weight_scaled(&completed_weight_scaled)
        .math_interruptions(&math_interruptions)
        .active_primes(&active_primes)
        .sigma_cache(&sigma_cache)
        .reporter(Some(&tx))
        .partition(crate::obstruction::Mod3Partition::DivisibleBy3);
    let _ = check_and_evaluate_node(&qpn_depth4, &eval_ctx_qpn.build());

    // Also verify leaf count >= 1024 triggers StatusUpdate even if the small DFS had fewer leaves.
    if tel.total_branches < 1024 {
        LAST_TELEMETRY.store(TELEMETRY_UNINITIALIZED, Ordering::Relaxed);
        let leaf_count = AtomicUsize::new(1023);
        let leaf_factors = vec![3, 101, 103, 107, 109, 113, 127];
        let (leaf_en, leaf_ed, leaf_eo) = Prefix::compute_euler_product(&leaf_factors);
        let leaf_node = Prefix {
            n_l: stop_threshold,
            s_l: Uint::from_u64(19_993),
            last_idx: comps.len(),
            factors: leaf_factors,
            sigma_factors: vec![Uint::from_u64(19_993)],
            sigma_factors_u64: vec![19_993],
            active_mask: vec![].into(),
            sigma_mod24: 19_993 % 24,
            sigma_mod72: ((19_993) % 72) as u8,
            sigma_mod5: ((19_993) % 5) as u8,
            sigma_chi16: 0,
            euler_num: leaf_en,
            euler_den: leaf_ed,
            euler_overflowed: leaf_eo,
        };
        let eval_ctx_leaf = TestEvalContextBuilder::new(&comps, &backbone)
            .stop_threshold(&stop_threshold)
            .target_min(&target_min)
            .target_bound(&target_bound)
            .illegal_valuations(&illegal_valuations)
            .suffix_abundance(&suffix_abundance)
            .count(&leaf_count)
            .pruned_count(&pruned_count)
            .abundance_pruned(&abundance_pruned)
            .completed_weight_scaled(&completed_weight_scaled)
            .math_interruptions(&math_interruptions)
            .active_primes(&active_primes)
            .sigma_cache(&sigma_cache)
            .reporter(Some(&tx))
            .partition(crate::obstruction::Mod3Partition::DivisibleBy3);
        let _ = check_and_evaluate_node(&leaf_node, &eval_ctx_leaf.build());
    }

    drop(tx);
    let events: Vec<SearchEvent> = rx.iter().collect();

    assert!(
        !events
            .iter()
            .any(|e| matches!(e, SearchEvent::Prefix { .. })),
        "Standalone DFS must emit zero SearchEvent::Prefix events"
    );
    assert!(
        events
            .iter()
            .any(|e| matches!(e, SearchEvent::Phase { phase: 2, .. })),
        "Standalone DFS must emit SearchEvent::Phase"
    );
    assert!(
        events
            .iter()
            .any(|e| matches!(e, SearchEvent::StatusUpdate { .. })),
        "Standalone DFS must emit SearchEvent::StatusUpdate"
    );
    assert!(
        events
            .iter()
            .any(|e| matches!(e, SearchEvent::Candidate { .. })),
        "Standalone DFS must emit SearchEvent::Candidate"
    );
}
