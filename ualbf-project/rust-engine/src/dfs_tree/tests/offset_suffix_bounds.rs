use super::*;

#[test]
fn test_pure_mode_prunes_coprime_to_3_prefix_with_max_allowed_ge_3() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    crate::lean_ffi::initialize_lean_runtime();
    struct ProofModeReset;
    impl Drop for ProofModeReset {
        fn drop(&mut self) {
            std::env::remove_var("UALBF_PROOF_MODE");
        }
    }
    let _reset = ProofModeReset;
    std::env::remove_var("UALBF_PROOF_MODE");
    assert_eq!(crate::policy::get_proof_mode(), "pure");

    // Components include 3^2 at index 0 to prove CoprimeTo3 partition rule alone raises min_suffix_p >= 5.
    let mut comps = Vec::new();
    for &p in &[3u64, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] {
        comps.push(make_test_prime_power(p, 2));
    }
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let stop_threshold = Uint::from_u128(u128::MAX);
    let target_min = Uint::from_u32(10).pow(35);
    // Allows 3 distinct odd prime squares from comps[0..] (3^2*5^2*7^2 = 11025 <= 200000,
    // 3^2*5^2*7^2*11^2 = 1334025 > 200000).
    let target_bound = Uint::from_u64(200_000);
    let suffix_abundance: Vec<u128> = (0..=128u32)
        .map(crate::lean_ffi::get_static_suffix_bound)
        .collect();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

    let mut curr = Prefix {
        n_l: Uint::from_u64(1),
        s_l: Uint::from_u64(1),
        last_idx: 0,
        factors: vec![],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: vec![u64::MAX; comps.len().div_ceil(64)].into(),
        sigma_mod24: 1,
        euler_num: Uint::one(),
        euler_den: Uint::one(),
        euler_overflowed: false,
    };

    let max_allowed = backbone.max_allowed_factors(curr.last_idx, curr.n_l, target_bound);
    assert!(
        max_allowed >= 3,
        "Expected max_allowed_universe >= 3, got {}",
        max_allowed
    );
    // Offset-0 static bound at k >= 3 exceeds 2.0, so old pure mode could NOT prune.
    assert!(
        suffix_abundance[max_allowed] > (2u128 << 64),
        "Expected offset-0 STATIC_SUFFIX_BOUNDS[{}] > 2.0",
        max_allowed
    );

    let tmp_dir = TempTestDir::new("pure_coprime3_offset_prune");
    let trace_path = tmp_dir.path().join("trace.jsonl");
    let tw = crate::trace::TraceWriter::new(trace_path.to_str().unwrap());
    let tx = tw.sender.clone();
    let explore = check_and_evaluate_node(
        &mut curr,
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
        crate::obstruction::Mod3Partition::CoprimeTo3,
    );
    drop(tx);
    let _ = tw.finish();

    assert!(
        !explore,
        "Pure mode must prune CoprimeTo3 prefix with max_allowed >= 3 via offset bound"
    );
    let lines: Vec<serde_json::Value> = std::fs::read_to_string(&trace_path)
        .expect("read trace.jsonl")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON"))
        .collect();
    assert_eq!(lines.len(), 1);
    assert_eq!(
        lines[0].get("reason").and_then(|v| v.as_str()),
        Some("unconditional_starvation")
    );
    assert_eq!(
        lines[0].get("verification_status").and_then(|v| v.as_str()),
        Some("lean: UALBF.QPN.AbundancyBound.abundancy_starvation_offset_fixed64_unconditional")
    );
}

#[test]
fn test_pure_mode_prunes_deep_prefix_min_prime_ge_11_and_max_allowed_ge_3() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    crate::lean_ffi::initialize_lean_runtime();
    struct ProofModeReset;
    impl Drop for ProofModeReset {
        fn drop(&mut self) {
            std::env::remove_var("UALBF_PROOF_MODE");
        }
    }
    let _reset = ProofModeReset;
    std::env::remove_var("UALBF_PROOF_MODE");

    let mut comps = Vec::new();
    for &p in &[3u64, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] {
        comps.push(make_test_prime_power(p, 2));
    }
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    // Index 3 starts at p = 11, so min_prime_in_suffix[3] == 11.
    assert_eq!(backbone.min_prime_in_suffix[3], 11);

    let stop_threshold = Uint::from_u128(u128::MAX);
    let target_min = Uint::from_u32(10).pow(35);
    // n_l = 1000, 11^2 * 13^2 * 17^2 = 5_909_761 -> 1000 * 5_909_761 <= 10^10,
    // while 4 factors * 1000 > 10^10, so max_allowed_universe == 3.
    let target_bound = Uint::from_u64(10_000_000_000);
    let suffix_abundance: Vec<u128> = (0..=128u32)
        .map(crate::lean_ffi::get_static_suffix_bound)
        .collect();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

    let mut curr = Prefix {
        n_l: Uint::from_u64(1000),
        s_l: Uint::from_u64(1500), // abundancy 1.5; 1.5 * offset(p>=11, k=3 ≈ 1.266) ≈ 1.899 < 2.0
        last_idx: 3,
        factors: vec![3],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: vec![u64::MAX; comps.len().div_ceil(64)].into(),
        sigma_mod24: 13,
        euler_num: Uint::from_u64(3),
        euler_den: Uint::from_u64(2),
        euler_overflowed: false,
    };

    let max_allowed = backbone.max_allowed_factors(curr.last_idx, curr.n_l, target_bound);
    assert!(
        max_allowed >= 3,
        "Expected max_allowed_universe >= 3, got {}",
        max_allowed
    );

    let tmp_dir = TempTestDir::new("pure_deep_prefix_ge_11");
    let trace_path = tmp_dir.path().join("trace.jsonl");
    let tw = crate::trace::TraceWriter::new(trace_path.to_str().unwrap());
    let tx = tw.sender.clone();
    let explore = check_and_evaluate_node(
        &mut curr,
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
    drop(tx);
    let _ = tw.finish();

    assert!(
        !explore,
        "Pure mode must prune deep prefix with min_prime_in_suffix >= 11 and max_allowed >= 3"
    );
    let lines: Vec<serde_json::Value> = std::fs::read_to_string(&trace_path)
        .expect("read trace.jsonl")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON"))
        .collect();
    assert_eq!(lines.len(), 1);
    assert_eq!(
        lines[0].get("reason").and_then(|v| v.as_str()),
        Some("unconditional_starvation")
    );
    assert_eq!(
        lines[0].get("verification_status").and_then(|v| v.as_str()),
        Some("lean: UALBF.QPN.AbundancyBound.abundancy_starvation_offset_fixed64_unconditional")
    );
}

#[test]
fn test_pure_mode_prunes_deep_prefix_min_prime_ge_61_via_omitted_tail_fallback() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    crate::lean_ffi::initialize_lean_runtime();
    struct ProofModeReset;
    impl Drop for ProofModeReset {
        fn drop(&mut self) {
            std::env::remove_var("UALBF_PROOF_MODE");
        }
    }
    let _reset = ProofModeReset;
    std::env::remove_var("UALBF_PROOF_MODE");

    let mut comps = Vec::new();
    for &p in &[3u64, 61, 67, 71, 73, 79] {
        comps.push(make_test_prime_power(p, 2));
    }
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    assert_eq!(backbone.min_prime_in_suffix[1], 61);

    let stop_threshold = Uint::from_u128(u128::MAX);
    let target_min = Uint::from_u32(10).pow(35);
    // 61^2 * 67^2 * 71^2 = 84_280_177_561 -> allows >= 3 factors with n_l = 100.
    let target_bound = Uint::from_u128(100_000_000_000_000);
    let suffix_abundance: Vec<u128> = (0..=128u32)
        .map(crate::lean_ffi::get_static_suffix_bound)
        .collect();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();

    let mut curr = Prefix {
        n_l: Uint::from_u64(100),
        s_l: Uint::from_u64(150),
        last_idx: 1,
        factors: vec![3],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: vec![u64::MAX; comps.len().div_ceil(64)].into(),
        sigma_mod24: 13,
        euler_num: Uint::from_u64(3),
        euler_den: Uint::from_u64(2),
        euler_overflowed: false,
    };

    let max_allowed = backbone.max_allowed_factors(curr.last_idx, curr.n_l, target_bound);
    assert!(max_allowed >= 3);

    let tmp_dir = TempTestDir::new("pure_deep_prefix_ge_61");
    let trace_path = tmp_dir.path().join("trace.jsonl");
    let tw = crate::trace::TraceWriter::new(trace_path.to_str().unwrap());
    let tx = tw.sender.clone();
    let explore = check_and_evaluate_node(
        &mut curr,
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
        1000,
        &active_primes,
        &sigma_cache,
        None,
        0,
        0,
        &backbone,
        Some(&tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    drop(tx);
    let _ = tw.finish();

    assert!(
        !explore,
        "Pure mode must prune deep prefix with min_prime_in_suffix >= 61 via omitted-tail bound"
    );
    let lines: Vec<serde_json::Value> = std::fs::read_to_string(&trace_path)
        .expect("read trace.jsonl")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON"))
        .collect();
    assert_eq!(lines.len(), 1);
    assert_eq!(
        lines[0].get("reason").and_then(|v| v.as_str()),
        Some("unconditional_starvation")
    );
    assert_eq!(
        lines[0].get("verification_status").and_then(|v| v.as_str()),
        Some("lean: UALBF.QPN.AbundancyBound.abundancy_starvation_omitted_tail_unconditional")
    );
}

#[test]
fn test_compute_best_15_from_top_abundances_saturates_without_panicking() {
    // 1. Saturation via top_abundances product exceeding u128::MAX.
    let huge_ab = u128::MAX;
    let (sat_top, tail_padded_top) = super::bounds::compute_best_15_from_top_abundances(
        &[huge_ab, huge_ab, huge_ab],
        3,
        3,
        Uint::one() << 64,
    );
    assert_eq!(sat_top, u128::MAX);
    assert!(!tail_padded_top);

    // 2. Saturation via tail_multiplier_fp padding exceeding u128::MAX.
    let huge_tail_mult = Uint::from_u128(u128::MAX);
    let (sat_tail, tail_padded_tail) =
        super::bounds::compute_best_15_from_top_abundances(&[1u128 << 64], 1, 10, huge_tail_mult);
    assert_eq!(sat_tail, u128::MAX);
    assert!(tail_padded_tail);
}
