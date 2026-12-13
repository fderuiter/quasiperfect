use super::*;

#[test]
fn test_policy_clamping_max() {
    let _guard = TEST_MUTEX.lock().unwrap();
    env::set_var("UALBF_TARGET_MAX_LOG10", "100");
    let result = parse_config();
    env::remove_var("UALBF_TARGET_MAX_LOG10");
    assert!(
        matches!(result, Err(ConfigError::BoundOutOfRange { .. })),
        "Expected BoundOutOfRange error when TARGET_MAX_LOG10 exceeds limits, got {:?}",
        result
    );
}

#[test]
fn test_policy_clamping_min() {
    let _guard = TEST_MUTEX.lock().unwrap();
    env::set_var("UALBF_TARGET_MIN_LOG10", "1");
    let result = parse_config();
    env::remove_var("UALBF_TARGET_MIN_LOG10");
    assert!(
        matches!(result, Err(ConfigError::BoundOutOfRange { .. })),
        "Expected BoundOutOfRange error when TARGET_MIN_LOG10 expands below limits, got {:?}",
        result
    );

    env::set_var("UALBF_TARGET_MIN_LOG10", "38");
    env::set_var("UALBF_TARGET_MAX_LOG10", "40");
    let result = parse_config();
    env::remove_var("UALBF_TARGET_MIN_LOG10");
    env::remove_var("UALBF_TARGET_MAX_LOG10");
    assert!(
        result.is_ok(),
        "Expected success when safely narrowing search space, got {:?}",
        result
    );
}

#[test]
fn test_policy_trial_division_limit_propagation() {
    let _guard = TEST_MUTEX.lock().unwrap();
    env::set_var("UALBF_TRIAL_DIVISION_LIMIT", "50000000");
    let config = parse_config().expect("valid trial division limit should succeed");
    env::remove_var("UALBF_TRIAL_DIVISION_LIMIT");
    assert_eq!(config.trial_division_limit, 50_000_000);
}

#[test]
fn test_policy_trial_division_limit_safe_bounds() {
    let _guard = TEST_MUTEX.lock().unwrap();
    env::set_var("UALBF_TRIAL_DIVISION_LIMIT", "100000001");
    let result = parse_config();
    env::remove_var("UALBF_TRIAL_DIVISION_LIMIT");
    assert!(
        matches!(result, Err(ConfigError::BoundOutOfRange { .. })),
        "Expected BoundOutOfRange error when TRIAL_DIVISION_LIMIT exceeds limits, got {:?}",
        result
    );
}

#[test]
fn test_get_proof_mode() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_PROOF_MODE".to_string(), "pure".to_string())],
    )
    .expect("pure proof mode should parse");
    assert_eq!(cfg.proof_mode, "pure");

    let cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_PROOF_MODE".to_string(), "axiomatic".to_string())],
    )
    .expect("axiomatic proof mode should parse");
    assert_eq!(cfg.proof_mode, "axiomatic");

    let cfg = parse_config_from(vec!["engine".to_string()], Vec::<(String, String)>::new())
        .expect("default proof mode should parse");
    assert_eq!(cfg.proof_mode, "pure");

    assert_eq!(
        get_proof_mode_from(
            vec!["engine".to_string(), "--proof-mode=pure".to_string()],
            vec![]
        ),
        Ok("pure".to_string())
    );
    assert_eq!(
        get_proof_mode_from(
            vec![
                "engine".to_string(),
                "--proof-mode".to_string(),
                "axiomatic".to_string()
            ],
            vec![]
        ),
        Ok("axiomatic".to_string())
    );
    assert!(matches!(
        get_proof_mode_from(
            vec!["engine".to_string(), "--proof-mode=bogus".to_string()],
            vec![]
        ),
        Err(ConfigError::InvalidProofMode { .. })
    ));
    assert!(matches!(
        get_proof_mode_from(
            vec!["engine".to_string(), "--proof-mode".to_string()],
            vec![]
        ),
        Err(ConfigError::InvalidProofMode { .. })
    ));
}

#[test]
fn test_cli_overrides_env_precedence() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let args = vec![
        "engine".to_string(),
        "--target-min-log10=38".to_string(),
        "--proof-mode=pure".to_string(),
    ];
    let vars = vec![
        ("UALBF_TARGET_MIN_LOG10".to_string(), "35".to_string()),
        ("UALBF_PROOF_MODE".to_string(), "axiomatic".to_string()),
    ];
    let cfg = parse_config_from(args, vars).expect("CLI overrides should parse");
    assert_eq!(cfg.target_min_log10, 38);
    assert_eq!(cfg.proof_mode, "pure");
}

#[test]
fn test_invalid_proof_mode_returns_error() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let args = vec!["engine".to_string(), "--proof-mode=puer".to_string()];
    let vars = vec![];
    let res = parse_config_from(args, vars);
    assert_eq!(
        res.unwrap_err(),
        ConfigError::InvalidProofMode {
            value: "puer".to_string()
        }
    );
}

#[test]
fn test_invalid_engine_mode_returns_error() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let args = vec!["engine".to_string(), "--mode=invalid_mode".to_string()];
    let vars = vec![];
    let res = parse_config_from(args, vars);
    assert_eq!(
        res.unwrap_err(),
        ConfigError::InvalidMode {
            value: "invalid_mode".to_string()
        }
    );
}

#[test]
fn test_pure_proofs_flag() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let args = vec!["engine".to_string(), "--pure-proofs".to_string()];
    let vars = vec![("UALBF_PROOF_MODE".to_string(), "axiomatic".to_string())];
    let cfg = parse_config_from(args, vars).expect("--pure-proofs should parse");
    assert_eq!(cfg.proof_mode, "pure");
}

#[test]
fn test_harness_flags_ignored() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let args = vec![
        "engine".to_string(),
        "--skip".to_string(),
        "some_test".to_string(),
        "-Zunstable-options".to_string(),
        "--report-time".to_string(),
        "-j".to_string(),
        "4".to_string(),
        "--verbose".to_string(),
    ];
    let vars = vec![];
    let cfg = parse_config_from(args, vars).expect("harness flags should be ignored");
    assert_eq!(cfg.proof_mode, "pure");
}

#[test]
fn test_removed_gpu_cli_flag_and_deprecated_env() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();

    let flag_err = parse_config_from(
        vec!["engine".to_string(), "--allow-unverified-gpu".to_string()],
        vec![],
    )
    .expect_err("Removed --allow-unverified-gpu CLI flag must fail closed as unknown");
    assert!(matches!(flag_err, ConfigError::UnrecognizedFlag { .. }));

    let env_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_ALLOW_UNVERIFIED_GPU".to_string(), "1".to_string())],
    )
    .expect("Legacy UALBF_ALLOW_UNVERIFIED_GPU env var should warn without failing");
    assert_eq!(env_cfg.proof_mode, default_cfg.proof_mode);
}

#[test]
fn test_init_safe_config_succeeds() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let cfg = init_safe_config().expect("init_safe_config should succeed with default env");
    assert!(!cfg.mode.is_empty());
}

#[test]
fn test_policy_allows_dynamic_and_large_sieve_caps() {
    let _guard = TEST_MUTEX.lock().unwrap();
    // Dynamic defaults (0 = derive from target_bound / prefix_stop) must succeed
    let dynamic_cfg = parse_config_from(
        vec![
            "engine".to_string(),
            "--sieve-limit=0".to_string(),
            "--max-exponent=0".to_string(),
        ],
        vec![],
    )
    .unwrap();
    assert_eq!(dynamic_cfg.sieve_limit, 0);
    assert_eq!(dynamic_cfg.max_exponent, 0);

    // Values above the old fixed prototype caps (250_000 and 4) must no longer fail
    let large_cfg = parse_config_from(
        vec![
            "engine".to_string(),
            "--sieve-limit=500000".to_string(),
            "--max-exponent=12".to_string(),
        ],
        vec![],
    )
    .unwrap();
    assert_eq!(large_cfg.sieve_limit, 500_000);
    assert_eq!(large_cfg.max_exponent, 12);
}

#[test]
fn test_sub_manifest_benchmark_range_under_stub_fallback() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--target-max-log10".to_string(),
            "10".to_string(),
        ],
        vec![],
    );
    if cfg!(feature = "allow-unverified-stub-fallback") {
        let cfg = res.expect(
            "Sub-manifest benchmark range --target-max-log10 10 should succeed under allow-unverified-stub-fallback",
        );
        assert_eq!(cfg.target_min_log10, 0);
        assert_eq!(cfg.target_max_log10, 10);
    } else {
        assert!(
            matches!(res, Err(ConfigError::EmptySearchRange { max: 10, .. })),
            "Sub-manifest benchmark range must be rejected in verified builds, got {:?}",
            res
        );
    }
}
