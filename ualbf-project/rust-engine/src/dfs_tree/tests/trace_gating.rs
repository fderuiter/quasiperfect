use super::*;

#[test]
fn test_should_enable_trace_gating() {
    #[cfg(feature = "signing")]
    {
        assert!(should_enable_trace(false));
        assert!(should_enable_trace(true));
    }
    #[cfg(not(feature = "signing"))]
    {
        assert!(!should_enable_trace(false));
        assert!(should_enable_trace(true));
    }
}

#[test]
fn test_phase2_and_4_fused_trace_gating_regression() {
    crate::lean_ffi::initialize_lean_runtime();

    let comps = build_small_standalone_components();
    let stop_threshold = Uint::from_u64(10_000);
    let target_min = Uint::from_u32(10).pow(6);
    let target_bound = Uint::from_u32(10).pow(9);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let suffix_abundance: Vec<u128> = (0..=20)
        .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
        .collect();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();

    let tmp_dir = TempTestDir::new("trace_gating");
    let disabled_ckpt = tmp_dir.path().join("disabled_ckpt.json");
    let enabled_ckpt = tmp_dir.path().join("enabled_ckpt.json");
    let handshake_cfg = crate::distributed::HandshakeConfig::default_from_policy();
    let shutdown_flag = std::sync::atomic::AtomicBool::new(false);
    let empty_sigma_cache: crate::math_utils::SigmaCache = HashMap::new();

    let disabled_cfg = crate::standalone::StandaloneCheckpointConfig {
        checkpoint_path: disabled_ckpt.to_string_lossy().into_owned(),
        checkpoint_interval_sec: 60,
        no_resume: true,
        trace_enabled: false,
    };
    let out_disabled = crate::standalone::run_standalone_with_checkpoint(
        &comps,
        &sigma_cache,
        &[],
        &empty_sigma_cache,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        None,
        &disabled_cfg,
        &handshake_cfg,
        &shutdown_flag,
    )
    .expect("trace-disabled standalone DFS should succeed");
    let tel_disabled = out_disabled.telemetry;
    assert!(
        out_disabled.committed_trace_paths.is_empty(),
        "Trace-disabled DFS run must not commit trace files"
    );

    let enabled_cfg = crate::standalone::StandaloneCheckpointConfig {
        checkpoint_path: enabled_ckpt.to_string_lossy().into_owned(),
        checkpoint_interval_sec: 60,
        no_resume: true,
        trace_enabled: true,
    };
    let out_enabled = crate::standalone::run_standalone_with_checkpoint(
        &comps,
        &sigma_cache,
        &[],
        &empty_sigma_cache,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        None,
        &enabled_cfg,
        &handshake_cfg,
        &shutdown_flag,
    )
    .expect("trace-enabled standalone DFS should succeed");
    let tel_enabled = out_enabled.telemetry;
    assert!(
        !out_enabled.committed_trace_paths.is_empty(),
        "Trace-enabled DFS run must commit trace files"
    );
    let mut non_empty_lines: Vec<String> = Vec::new();
    for (_, path) in &out_enabled.committed_trace_paths {
        let trace_content = std::fs::read_to_string(path).expect("read committed trace file");
        for line in trace_content.lines().filter(|l| !l.trim().is_empty()) {
            non_empty_lines.push(line.to_string());
        }
    }
    #[cfg(not(unverified_build))]
    assert!(
        !non_empty_lines.is_empty(),
        "Trace-enabled DFS run must emit pruning trace events"
    );
    for line in &non_empty_lines {
        let parsed: serde_json::Value =
            serde_json::from_str(line).expect("each trace line must be valid JSON");
        assert!(parsed.get("reason").is_some());
    }

    // Exact functional equivalence between trace-disabled and trace-enabled runs
    assert_eq!(tel_disabled.total_branches, tel_enabled.total_branches);
    assert_eq!(tel_disabled.abundance_pruned, tel_enabled.abundance_pruned);
    assert_eq!(tel_disabled.raycast_pruned, tel_enabled.raycast_pruned);
    assert_eq!(tel_disabled.boundary_pruned, tel_enabled.boundary_pruned);
    assert_eq!(
        tel_disabled.math_interruptions,
        tel_enabled.math_interruptions
    );

    // Also directly exercise check_and_evaluate_node with None vs Some(&trace_tx)
    // so pruning event emission and equivalence are verified even under stub fallback.
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let active_primes = make_active_primes();

    let make_overflow_prefix = || Prefix {
        n_l: Uint::from_u64(9),
        s_l: Uint::from_u64(43),
        last_idx: 1,
        factors: vec![3],
        sigma_factors: vec![Uint::from_u64(43)],
        sigma_factors_u64: vec![43],
        active_mask: backbone.compatibility_matrix[0].clone().into(),
        sigma_mod24: 19,
        sigma_mod72: 19,
        sigma_mod5: 4,
        sigma_chi16: 0,
        euler_num: Uint::from_u64(3),
        euler_den: Uint::from_u64(2),
        euler_overflowed: false,
    };

    let none_ab = AtomicUsize::new(0);
    let curr_none = make_overflow_prefix();
    let eval_ctx_none = TestEvalContextBuilder::new(&comps, &backbone)
        .stop_threshold(&stop_threshold)
        .target_min(&target_min)
        .target_bound(&target_bound)
        .illegal_valuations(&illegal_valuations)
        .suffix_abundance(&suffix_abundance)
        .abundance_pruned(&none_ab)
        .active_primes(&active_primes)
        .sigma_cache(&sigma_cache)
        .max_idx_3(max_idx_3)
        .max_idx_5(max_idx_5)
        .partition(crate::obstruction::Mod3Partition::DivisibleBy3);
    let explore_none = check_and_evaluate_node(&curr_none, &eval_ctx_none.build());

    let direct_trace_path = tmp_dir.path().join("direct_trace.jsonl");
    let tw = crate::trace::TraceWriter::new(direct_trace_path.to_str().unwrap());
    let tx = tw.sender.clone();
    let some_ab = AtomicUsize::new(0);
    let curr_some = make_overflow_prefix();
    let eval_ctx_some = TestEvalContextBuilder::new(&comps, &backbone)
        .stop_threshold(&stop_threshold)
        .target_min(&target_min)
        .target_bound(&target_bound)
        .illegal_valuations(&illegal_valuations)
        .suffix_abundance(&suffix_abundance)
        .abundance_pruned(&some_ab)
        .active_primes(&active_primes)
        .sigma_cache(&sigma_cache)
        .max_idx_3(max_idx_3)
        .max_idx_5(max_idx_5)
        .trace_tx(Some(&tx))
        .partition(crate::obstruction::Mod3Partition::DivisibleBy3);
    let explore_some = check_and_evaluate_node(&curr_some, &eval_ctx_some.build());
    drop(tx);
    let _ = tw.finish();

    assert_eq!(explore_none, explore_some);
    assert_eq!(none_ab.load(Ordering::Relaxed), 1);
    assert_eq!(some_ab.load(Ordering::Relaxed), 1);
    let direct_content =
        std::fs::read_to_string(&direct_trace_path).expect("read direct_trace.jsonl");
    let direct_lines: Vec<&str> = direct_content
        .lines()
        .filter(|l| !l.trim().is_empty())
        .collect();
    assert_eq!(direct_lines.len(), 1);
    let parsed: serde_json::Value =
        serde_json::from_str(direct_lines[0]).expect("valid JSON trace line");
    assert_eq!(
        parsed.get("reason").and_then(|v| v.as_str()),
        Some("overflow_kill")
    );
}

#[test]
fn test_phase2_and_4_fused_default_unsigned_skips_trace_file() {
    crate::lean_ffi::initialize_lean_runtime();

    let tmp_dir = TempTestDir::new("default_unsigned_trace");
    let ckpt_path = tmp_dir.path().join("default_ckpt.json");
    let expected_trace = should_enable_trace(crate::policy::get_safe_config().enable_trace);

    let comps = build_small_standalone_components();
    let stop_threshold = Uint::from_u64(10_000);
    let target_min = Uint::from_u32(10).pow(6);
    let target_bound = Uint::from_u32(10).pow(9);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let suffix_abundance: Vec<u128> = (0..=20)
        .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
        .collect();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let empty_sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let ckpt_cfg = crate::standalone::StandaloneCheckpointConfig {
        checkpoint_path: ckpt_path.to_string_lossy().into_owned(),
        checkpoint_interval_sec: 60,
        no_resume: true,
        trace_enabled: expected_trace,
    };
    let handshake_cfg = crate::distributed::HandshakeConfig::default_from_policy();
    let shutdown_flag = std::sync::atomic::AtomicBool::new(false);

    let out = crate::standalone::run_standalone_with_checkpoint(
        &comps,
        &sigma_cache,
        &[],
        &empty_sigma_cache,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        None,
        &ckpt_cfg,
        &handshake_cfg,
        &shutdown_flag,
    )
    .expect("standalone DFS should succeed");
    assert_eq!(
        !out.committed_trace_paths.is_empty(),
        expected_trace,
        "committed trace files presence must match trace activation state"
    );
}

#[test]
fn test_dfs_shutdown_flag_stops_recursion_boundaries() {
    let comps = build_small_standalone_components();
    let mut curr = Prefix {
        n_l: Uint::from_u64(1),
        s_l: Uint::from_u64(1),
        last_idx: 0,
        factors: vec![],
        sigma_factors_u64: vec![],
        sigma_factors: vec![],
        active_mask: vec![u64::MAX; 4].into(),
        sigma_mod24: 1,
        sigma_mod72: 1,
        sigma_mod5: 1,
        sigma_chi16: 0,
        euler_num: Uint::one(),
        euler_den: Uint::one(),
        euler_overflowed: false,
    };
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let boundary_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let stop_threshold = Uint::from_u64(1_000_000);
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u32(10).pow(43);
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let shutdown_flag = std::sync::atomic::AtomicBool::new(false);

    let undo_stride = curr.active_mask.len();
    let mut ctx = DfsContext {
        start_bound: None,
        end_bound: None,
        curr: &mut curr,
        components: &comps,
        stop_threshold: &stop_threshold,
        target_min: &target_min,
        target_bound: &target_bound,
        illegal_valuations: &illegal_valuations,
        suffix_abundance: &suffix_abundance,
        count: &count,
        pruned_count: &pruned_count,
        abundance_pruned: &abundance_pruned,
        boundary_pruned: &boundary_pruned,
        completed_weight_scaled: &completed_weight_scaled,
        math_interruptions: &math_interruptions,
        total_weight_scaled: 1000,
        active_primes: &active_primes,
        sigma_cache: &sigma_cache,
        reporter: None,
        max_idx_3: 0,
        max_idx_5: 0,
        lazy_cache: &lazy_cache,
        backbone: &backbone,
        saved_states: vec![],
        undo_slab: vec![0u64; 64 * undo_stride],
        undo_stride,
        dyn_min_factors: 7,
        should_explore_memo: false,
        trace_tx: None,
        trace_sink: None,
        work_unit_id: 0,
        step_counter: std::sync::atomic::AtomicU64::new(0),
        shutdown_flag: Some(&shutdown_flag),
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
    };

    let ptr = &mut ctx as *mut DfsContext as u64;
    assert_eq!(__rust_dfs_get_components_len(ptr), comps.len() as u32);

    shutdown_flag.store(true, Ordering::SeqCst);
    assert_eq!(__rust_dfs_get_components_len(ptr), 0);
    assert!(!__rust_dfs_try_push(ptr, 0));
    assert!(!__rust_dfs_check_evaluate(ptr, 7));
}

#[test]
fn bench_check_and_evaluate_node_throughput() {
    crate::lean_ffi::initialize_lean_runtime();

    // Build a fixed 240-component table with 80 unique odd primes (> 64 unique primes),
    // 3 exponents (2, 4, 6) per prime. Because two_e=2 precedes two_e=4 for each prime,
    // abundance_fp is not globally descending, avoiding cfg(test) differential-check overhead
    // so the release measurement reflects production hot-path throughput.
    let mut primes = Vec::with_capacity(80);
    let mut cand = 3u64;
    while primes.len() < 80 {
        if primal::is_prime(cand) {
            primes.push(cand);
        }
        cand += 2;
    }
    let mut comps = Vec::with_capacity(primes.len() * 3);
    for &p in &primes {
        for two_e in [2u32, 4u32, 6u32] {
            comps.push(make_test_prime_power(p, two_e));
        }
    }
    assert_eq!(comps.len(), 240);

    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let stop_threshold = Uint::from_u128(u128::MAX);
    let target_min = Uint::from_u32(10).pow(35);
    let target_bound = Uint::from_u32(10).pow(43);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

    let full_mask = {
        let mut m = vec![0u64; comps.len().div_ceil(64)];
        for i in 0..comps.len() {
            m[i / 64] |= 1u64 << (i % 64);
        }
        m
    };

    // Prefix with 3^2 * 5^2 = 225, sigma = 13 * 31 = 403 (survives overflow kill and hits
    // dynamic suffix collection + Euler ceiling + MinFactors check on every call).
    let base_prefix = Prefix {
        n_l: Uint::from_u64(225),
        s_l: Uint::from_u64(403),
        last_idx: 6,
        factors: vec![3, 5],
        sigma_factors: vec![Uint::from_u64(13), Uint::from_u64(31)],
        sigma_factors_u64: vec![13, 31],
        active_mask: full_mask.into(),
        sigma_mod24: 403 % 24,
        sigma_mod72: 43,
        sigma_mod5: 3,
        sigma_chi16: 0,
        euler_num: Uint::from_u64(15),
        euler_den: Uint::from_u64(8),
        euler_overflowed: false,
    };

    let iterations: usize = if cfg!(debug_assertions) { 200 } else { 20_000 };
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let step_counter = AtomicU64::new(0);

    let curr = base_prefix.clone();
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
        .partition(crate::obstruction::Mod3Partition::DivisibleBy3);
    let eval_ctx = eval_ctx_builder.build();
    // Warm up once
    let _ = check_and_evaluate_node(&curr, &eval_ctx);

    let start = std::time::Instant::now();
    let mut explored = 0usize;
    for _ in 0..iterations {
        if check_and_evaluate_node(&curr, &eval_ctx) {
            explored += 1;
        }
    }
    let elapsed = start.elapsed();
    let nodes_per_sec = (iterations as f64) / elapsed.as_secs_f64().max(1e-9);
    println!(
        "BENCH|check_and_evaluate_node|components={}|unique_primes={}|iterations={}|explored={}|elapsed_ms={:.3}|nodes_per_sec={:.1}",
        comps.len(),
        primes.len(),
        iterations,
        explored,
        elapsed.as_secs_f64() * 1000.0,
        nodes_per_sec,
    );
    assert_eq!(explored, iterations);
}
