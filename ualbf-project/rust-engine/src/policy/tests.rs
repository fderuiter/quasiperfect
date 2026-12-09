use super::*;
use std::collections::HashMap;
use std::env;
use std::sync::Mutex;

static TEST_MUTEX: Mutex<()> = Mutex::new(());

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
fn test_unrecognized_cli_flag_returns_error() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let args = vec!["engine".to_string(), "--prof-mode=pure".to_string()];
    let vars = vec![];
    let res = parse_config_from(args, vars);
    assert_eq!(
        res.unwrap_err(),
        ConfigError::UnrecognizedFlag {
            flag: "--prof-mode=pure".to_string()
        }
    );
}

#[test]
fn test_invalid_numeric_values_and_empty_range_return_errors() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let bad_min = parse_config_from(
        vec![
            "engine".to_string(),
            "--target-min-log10=notanumber".to_string(),
        ],
        vec![],
    );
    assert!(matches!(bad_min, Err(ConfigError::InvalidValue { .. })));
    assert!(bad_min.unwrap_err().to_string().contains("notanumber"));

    let empty_range = parse_config_from(
        vec![
            "engine".to_string(),
            "--target-min-log10=40".to_string(),
            "--target-max-log10=38".to_string(),
        ],
        vec![],
    );
    assert_eq!(
        empty_range.unwrap_err(),
        ConfigError::EmptySearchRange { min: 40, max: 38 }
    );
}

#[test]
fn test_config_error_display_messages() {
    let errors = vec![
        ConfigError::UnrecognizedFlag {
            flag: "--bogus".to_string(),
        },
        ConfigError::InvalidValue {
            flag: "--sieve-limit".to_string(),
            env_var: "UALBF_SIEVE_LIMIT".to_string(),
            value: "abc".to_string(),
            expected: "usize".to_string(),
        },
        ConfigError::InvalidMode {
            value: "bad".to_string(),
        },
        ConfigError::InvalidProofMode {
            value: "bad".to_string(),
        },
        ConfigError::EmptySearchRange { min: 40, max: 38 },
        ConfigError::BoundOutOfRange {
            parameter: "UALBF_MAX_EXPONENT / --max-exponent".to_string(),
            value: "99".to_string(),
            constraint: "exceeds proven manifest maximum".to_string(),
            limit: "4".to_string(),
            hint: "Use a value <= 4.".to_string(),
        },
    ];
    for err in errors {
        let rendered = err.to_string();
        assert!(
            rendered.contains("ERROR:"),
            "Missing ERROR prefix: {}",
            rendered
        );
        assert!(
            rendered.contains("Hint:"),
            "Missing Hint guidance: {}",
            rendered
        );
    }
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
fn test_allow_unverified_gpu_flag() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();

    let flag_cfg = parse_config_from(
        vec!["engine".to_string(), "--allow-unverified-gpu".to_string()],
        vec![],
    )
    .expect("Legacy --allow-unverified-gpu flag should warn without failing");
    assert_eq!(flag_cfg.proof_mode, default_cfg.proof_mode);

    let env_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_ALLOW_UNVERIFIED_GPU".to_string(), "1".to_string())],
    )
    .expect("Legacy UALBF_ALLOW_UNVERIFIED_GPU env var should warn without failing");
    assert_eq!(env_cfg.proof_mode, default_cfg.proof_mode);
}

#[test]
fn test_controller_addr_defaults_to_loopback_and_cluster_token() {
    let _guard = TEST_MUTEX.lock().unwrap();

    let ctrl_default = parse_config_from(
        vec!["engine".to_string(), "--mode=controller".to_string()],
        vec![],
    )
    .unwrap();
    assert_eq!(ctrl_default.controller_addr, "127.0.0.1:8080");
    assert_eq!(ctrl_default.cluster_token, "");

    let ctrl_explicit_flag = parse_config_from(
        vec![
            "engine".to_string(),
            "--mode=controller".to_string(),
            "--controller-addr=0.0.0.0:9090".to_string(),
            "--cluster-token=secret-token-123".to_string(),
        ],
        vec![],
    )
    .unwrap();
    assert_eq!(ctrl_explicit_flag.controller_addr, "0.0.0.0:9090");
    assert_eq!(ctrl_explicit_flag.cluster_token, "secret-token-123");

    let ctrl_explicit_env = parse_config_from(
        vec!["engine".to_string(), "--mode=controller".to_string()],
        vec![
            (
                "UALBF_CONTROLLER_ADDR".to_string(),
                "0.0.0.0:9091".to_string(),
            ),
            ("UALBF_CLUSTER_TOKEN".to_string(), "env-secret".to_string()),
        ],
    )
    .unwrap();
    assert_eq!(ctrl_explicit_env.controller_addr, "0.0.0.0:9091");
    assert_eq!(ctrl_explicit_env.cluster_token, "env-secret");
}

#[test]
fn test_signing_key_path_and_ephemeral_flag_parsing() {
    let _guard = TEST_MUTEX.lock().unwrap();

    let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();
    assert_eq!(default_cfg.signing_key_path, None);
    assert!(!default_cfg.allow_ephemeral_signing_key);

    let env_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![(
            "UALBF_SIGNING_KEY_PATH".to_string(),
            "/tmp/env_key.hex".to_string(),
        )],
    )
    .unwrap();
    assert_eq!(
        env_cfg.signing_key_path.as_deref(),
        Some("/tmp/env_key.hex")
    );
    assert!(!env_cfg.allow_ephemeral_signing_key);

    let cli_overrides_env = parse_config_from(
        vec![
            "engine".to_string(),
            "--signing-key-path".to_string(),
            "/tmp/cli_key.bin".to_string(),
        ],
        vec![(
            "UALBF_SIGNING_KEY_PATH".to_string(),
            "/tmp/env_key.hex".to_string(),
        )],
    )
    .unwrap();
    assert_eq!(
        cli_overrides_env.signing_key_path.as_deref(),
        Some("/tmp/cli_key.bin")
    );
    assert!(!cli_overrides_env.allow_ephemeral_signing_key);

    let ephemeral_only = parse_config_from(
        vec![
            "engine".to_string(),
            "--allow-ephemeral-signing-key".to_string(),
        ],
        vec![],
    )
    .unwrap();
    assert_eq!(ephemeral_only.signing_key_path, None);
    assert!(ephemeral_only.allow_ephemeral_signing_key);

    let empty_env_ignored = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_SIGNING_KEY_PATH".to_string(), "   ".to_string())],
    )
    .unwrap();
    assert_eq!(empty_env_ignored.signing_key_path, None);
}

#[test]
fn test_skip_cert_flag_and_env_parsing() {
    let _guard = TEST_MUTEX.lock().unwrap();

    let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();
    assert!(!default_cfg.skip_cert);
    assert!(!default_cfg.enable_trace);

    let cli_cfg = parse_config_from(
        vec!["engine".to_string(), "--skip-cert".to_string()],
        vec![],
    )
    .unwrap();
    assert!(cli_cfg.skip_cert);

    let env_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_SKIP_CERT".to_string(), "1".to_string())],
    )
    .unwrap();
    assert!(env_cfg.skip_cert);

    let env_true_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_SKIP_CERT".to_string(), "true".to_string())],
    )
    .unwrap();
    assert!(env_true_cfg.skip_cert);

    let cli_override_false = parse_config_from(
        vec!["engine".to_string(), "--skip-cert=false".to_string()],
        vec![("UALBF_SKIP_CERT".to_string(), "1".to_string())],
    )
    .unwrap();
    assert!(!cli_override_false.skip_cert);

    let trace_cfg = parse_config_from(
        vec!["engine".to_string(), "--enable-trace".to_string()],
        vec![],
    )
    .unwrap();
    assert!(trace_cfg.enable_trace);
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
fn test_omitted_value_flag_rejected() {
    let _guard = TEST_MUTEX.lock().unwrap();

    let missing_numeric = parse_config_from(
        vec!["engine".to_string(), "--sieve-limit".to_string()],
        vec![],
    );
    assert!(
        matches!(missing_numeric, Err(ConfigError::MissingValue { ref flag }) if flag == "--sieve-limit"),
        "Expected --sieve-limit without value to return ConfigError::MissingValue, got {:?}",
        missing_numeric
    );

    let missing_string = parse_config_from(
        vec!["engine".to_string(), "--sidecar-path".to_string()],
        vec![],
    );
    assert!(
        matches!(missing_string, Err(ConfigError::MissingValue { ref flag }) if flag == "--sidecar-path"),
        "Expected --sidecar-path without value to return ConfigError::MissingValue, got {:?}",
        missing_string
    );

    let followed_by_flag = parse_config_from(
        vec![
            "engine".to_string(),
            "--sieve-limit".to_string(),
            "--mode".to_string(),
            "standalone".to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(followed_by_flag, Err(ConfigError::MissingValue { ref flag }) if flag == "--sieve-limit"),
        "Expected --sieve-limit followed by another flag to return ConfigError::MissingValue, got {:?}",
        followed_by_flag
    );
}

#[test]
fn test_build_config_from_maps_precedence() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let mut cli_map = HashMap::new();
    cli_map.insert("--proof-mode".to_string(), "pure".to_string());
    cli_map.insert(
        "--sidecar-path".to_string(),
        "/tmp/cli_sidecar.log".to_string(),
    );

    let mut vars_map = HashMap::new();
    vars_map.insert("UALBF_PROOF_MODE".to_string(), "axiomatic".to_string());
    vars_map.insert(
        "UALBF_SIDECAR_PATH".to_string(),
        "/tmp/env_sidecar.log".to_string(),
    );
    vars_map.insert("UALBF_MODE".to_string(), "worker".to_string());

    let cfg = build_config_from_maps(&cli_map, &vars_map).unwrap();
    assert_eq!(cfg.proof_mode, "pure");
    assert_eq!(cfg.sidecar_path, "/tmp/cli_sidecar.log");
    assert_eq!(cfg.mode, "worker");
}

#[test]
fn test_removed_noop_flags_and_env_vars_are_rejected() {
    let _guard = TEST_MUTEX.lock().unwrap();

    for flag in [
        "--enable-diagnostics",
        "--enable-diagnostics=true",
        "--fp-rate",
        "--fp-rate=0.05",
    ] {
        let res = parse_config_from(vec!["engine".to_string(), flag.to_string()], vec![]);
        assert!(
            matches!(res, Err(ConfigError::RemovedFlag { .. })),
            "Expected removed CLI flag '{}' to return ConfigError::RemovedFlag, got {:?}",
            flag,
            res
        );
    }

    for env_var in ["UALBF_ENABLE_DIAGNOSTICS", "UALBF_FP_RATE"] {
        let res = parse_config_from(
            vec!["engine".to_string()],
            vec![(env_var.to_string(), "1".to_string())],
        );
        assert!(
            matches!(res, Err(ConfigError::RemovedEnvVar { .. })),
            "Expected removed env var '{}' to return ConfigError::RemovedEnvVar, got {:?}",
            env_var,
            res
        );
    }
}

#[test]
fn test_sidecar_path_cli_overrides_env() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let cfg = parse_config_from(
        vec![
            "engine".to_string(),
            "--sidecar-path=/tmp/custom_sidecar.log".to_string(),
        ],
        vec![(
            "UALBF_SIDECAR_PATH".to_string(),
            "/tmp/env_sidecar.log".to_string(),
        )],
    )
    .unwrap();
    assert_eq!(cfg.sidecar_path, "/tmp/custom_sidecar.log");
}

#[test]
fn test_enable_trace_flag_and_env_parsing() {
    let _guard = TEST_MUTEX.lock().unwrap();

    let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();
    assert!(!default_cfg.enable_trace);

    let cli_flag_cfg = parse_config_from(
        vec!["engine".to_string(), "--enable-trace".to_string()],
        vec![],
    )
    .unwrap();
    assert!(cli_flag_cfg.enable_trace);

    let cli_eq_true_cfg = parse_config_from(
        vec!["engine".to_string(), "--enable-trace=true".to_string()],
        vec![],
    )
    .unwrap();
    assert!(cli_eq_true_cfg.enable_trace);

    let cli_eq_one_cfg = parse_config_from(
        vec!["engine".to_string(), "--enable-trace=1".to_string()],
        vec![],
    )
    .unwrap();
    assert!(cli_eq_one_cfg.enable_trace);

    let env_one_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_ENABLE_TRACE".to_string(), "1".to_string())],
    )
    .unwrap();
    assert!(env_one_cfg.enable_trace);

    let env_true_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_ENABLE_TRACE".to_string(), "true".to_string())],
    )
    .unwrap();
    assert!(env_true_cfg.enable_trace);

    let env_zero_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_ENABLE_TRACE".to_string(), "0".to_string())],
    )
    .unwrap();
    assert!(!env_zero_cfg.enable_trace);

    let cli_overrides_env_false = parse_config_from(
        vec!["engine".to_string(), "--enable-trace=false".to_string()],
        vec![("UALBF_ENABLE_TRACE".to_string(), "1".to_string())],
    )
    .unwrap();
    assert!(!cli_overrides_env_false.enable_trace);

    let cli_overrides_env_true = parse_config_from(
        vec!["engine".to_string(), "--enable-trace".to_string()],
        vec![("UALBF_ENABLE_TRACE".to_string(), "0".to_string())],
    )
    .unwrap();
    assert!(cli_overrides_env_true.enable_trace);
}

#[test]
fn test_standalone_checkpoint_flags_and_env_parsing() {
    let _guard = TEST_MUTEX.lock().unwrap();

    let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();
    assert_eq!(default_cfg.checkpoint_path, "checkpoint.json");
    assert_eq!(default_cfg.checkpoint_interval_sec, 30);
    assert!(!default_cfg.no_resume);

    let env_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![
            (
                "UALBF_CHECKPOINT_PATH".to_string(),
                "/tmp/env_ckpt.json".to_string(),
            ),
            (
                "UALBF_CHECKPOINT_INTERVAL_SEC".to_string(),
                "12".to_string(),
            ),
            ("UALBF_NO_RESUME".to_string(), "1".to_string()),
        ],
    )
    .unwrap();
    assert_eq!(env_cfg.checkpoint_path, "/tmp/env_ckpt.json");
    assert_eq!(env_cfg.checkpoint_interval_sec, 12);
    assert!(env_cfg.no_resume);

    let cli_override_cfg = parse_config_from(
        vec![
            "engine".to_string(),
            "--checkpoint-path".to_string(),
            "/tmp/cli_ckpt.json".to_string(),
            "--checkpoint-interval-sec=5".to_string(),
            "--no-resume=false".to_string(),
        ],
        vec![
            (
                "UALBF_CHECKPOINT_PATH".to_string(),
                "/tmp/env_ckpt.json".to_string(),
            ),
            (
                "UALBF_CHECKPOINT_INTERVAL_SEC".to_string(),
                "99".to_string(),
            ),
            ("UALBF_NO_RESUME".to_string(), "true".to_string()),
        ],
    )
    .unwrap();
    assert_eq!(cli_override_cfg.checkpoint_path, "/tmp/cli_ckpt.json");
    assert_eq!(cli_override_cfg.checkpoint_interval_sec, 5);
    assert!(!cli_override_cfg.no_resume);

    let cli_flag_no_resume = parse_config_from(
        vec!["engine".to_string(), "--no-resume".to_string()],
        vec![],
    )
    .unwrap();
    assert!(cli_flag_no_resume.no_resume);

    let invalid_interval = parse_config_from(
        vec![
            "engine".to_string(),
            "--checkpoint-interval-sec".to_string(),
            "not_a_number".to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(invalid_interval, Err(ConfigError::InvalidValue { .. })),
        "Expected invalid --checkpoint-interval-sec to return InvalidValue, got {:?}",
        invalid_interval
    );
}

#[test]
fn test_threads_flag_and_env_parsing() {
    let _guard = TEST_MUTEX.lock().unwrap();

    let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();
    assert_eq!(default_cfg.threads, None);

    let cli_space_cfg = parse_config_from(
        vec![
            "engine".to_string(),
            "--threads".to_string(),
            "4".to_string(),
        ],
        vec![],
    )
    .unwrap();
    assert_eq!(cli_space_cfg.threads, Some(4));

    let cli_eq_cfg = parse_config_from(
        vec!["engine".to_string(), "--threads=2".to_string()],
        vec![],
    )
    .unwrap();
    assert_eq!(cli_eq_cfg.threads, Some(2));

    let env_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_THREADS".to_string(), "6".to_string())],
    )
    .unwrap();
    assert_eq!(env_cfg.threads, Some(6));

    let cli_overrides_env = parse_config_from(
        vec!["engine".to_string(), "--threads=3".to_string()],
        vec![("UALBF_THREADS".to_string(), "8".to_string())],
    )
    .unwrap();
    assert_eq!(cli_overrides_env.threads, Some(3));
}

#[test]
fn test_threads_rejects_zero_and_invalid_values() {
    let _guard = TEST_MUTEX.lock().unwrap();

    let cli_zero = parse_config_from(
        vec!["engine".to_string(), "--threads=0".to_string()],
        vec![],
    );
    assert!(
        matches!(cli_zero, Err(ConfigError::BoundOutOfRange { .. })),
        "Expected --threads=0 to return BoundOutOfRange, got {:?}",
        cli_zero
    );

    let env_zero = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_THREADS".to_string(), "0".to_string())],
    );
    assert!(
        matches!(env_zero, Err(ConfigError::BoundOutOfRange { .. })),
        "Expected UALBF_THREADS=0 to return BoundOutOfRange, got {:?}",
        env_zero
    );

    let cli_non_int = parse_config_from(
        vec!["engine".to_string(), "--threads=abc".to_string()],
        vec![],
    );
    assert!(
        matches!(cli_non_int, Err(ConfigError::InvalidValue { .. })),
        "Expected --threads=abc to return InvalidValue, got {:?}",
        cli_non_int
    );

    let env_non_int = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_THREADS".to_string(), "not-a-number".to_string())],
    );
    assert!(
        matches!(env_non_int, Err(ConfigError::InvalidValue { .. })),
        "Expected non-integer UALBF_THREADS to return InvalidValue, got {:?}",
        env_non_int
    );

    let cli_negative = parse_config_from(
        vec!["engine".to_string(), "--threads=-2".to_string()],
        vec![],
    );
    assert!(
        matches!(cli_negative, Err(ConfigError::InvalidValue { .. })),
        "Expected --threads=-2 to return InvalidValue, got {:?}",
        cli_negative
    );

    let cli_missing =
        parse_config_from(vec!["engine".to_string(), "--threads".to_string()], vec![]);
    assert!(
        matches!(cli_missing, Err(ConfigError::MissingValue { ref flag }) if flag == "--threads"),
        "Expected --threads without value to return MissingValue, got {:?}",
        cli_missing
    );
}

#[test]
fn test_sampling_rate_bounds_validation() {
    let _guard = TEST_MUTEX.lock().unwrap();

    for valid in ["0.0", "0.25", "1.0"] {
        let cfg = parse_config_from(
            vec![
                "engine".to_string(),
                "--sampling-rate".to_string(),
                valid.to_string(),
            ],
            vec![],
        )
        .unwrap_or_else(|e| panic!("Expected sampling-rate {} to succeed, got {:?}", valid, e));
        assert_eq!(cfg.sampling_rate, Some(valid.parse::<f64>().unwrap()));
    }

    for invalid in ["-0.1", "1.5", "NaN", "inf", "-inf"] {
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--sampling-rate".to_string(),
                invalid.to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(res, Err(ConfigError::BoundOutOfRange { .. })),
            "Expected --sampling-rate {} to return BoundOutOfRange, got {:?}",
            invalid,
            res
        );
    }
}

#[test]
fn test_heartbeat_bounds_and_relational_validation() {
    let _guard = TEST_MUTEX.lock().unwrap();

    let valid = parse_config_from(
        vec![
            "engine".to_string(),
            "--mode=worker".to_string(),
            "--heartbeat-interval-sec".to_string(),
            "5".to_string(),
            "--heartbeat-timeout-sec".to_string(),
            "15".to_string(),
        ],
        vec![],
    )
    .expect("valid heartbeat settings in worker mode should succeed");
    assert_eq!(valid.heartbeat_interval_sec, 5);
    assert_eq!(valid.heartbeat_timeout_sec, 15);

    let zero_interval = parse_config_from(
        vec![
            "engine".to_string(),
            "--heartbeat-interval-sec".to_string(),
            "0".to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(zero_interval, Err(ConfigError::BoundOutOfRange { .. })),
        "Expected --heartbeat-interval-sec 0 to return BoundOutOfRange, got {:?}",
        zero_interval
    );

    let zero_timeout = parse_config_from(
        vec![
            "engine".to_string(),
            "--heartbeat-timeout-sec".to_string(),
            "0".to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(zero_timeout, Err(ConfigError::BoundOutOfRange { .. })),
        "Expected --heartbeat-timeout-sec 0 to return BoundOutOfRange, got {:?}",
        zero_timeout
    );

    let equal_timeout_interval = parse_config_from(
        vec![
            "engine".to_string(),
            "--heartbeat-timeout-sec".to_string(),
            "5".to_string(),
            "--heartbeat-interval-sec".to_string(),
            "5".to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(
            equal_timeout_interval,
            Err(ConfigError::BoundOutOfRange { .. })
        ),
        "Expected timeout == interval to return BoundOutOfRange, got {:?}",
        equal_timeout_interval
    );

    let timeout_lt_interval = parse_config_from(
        vec![
            "engine".to_string(),
            "--mode=controller".to_string(),
            "--heartbeat-timeout-sec".to_string(),
            "4".to_string(),
            "--heartbeat-interval-sec".to_string(),
            "6".to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(
            timeout_lt_interval,
            Err(ConfigError::BoundOutOfRange { .. })
        ),
        "Expected timeout < interval to return BoundOutOfRange, got {:?}",
        timeout_lt_interval
    );
}

#[test]
fn test_strict_boolean_parsing_rejects_typos() {
    let _guard = TEST_MUTEX.lock().unwrap();

    for (env_var, bad_val) in [
        ("UALBF_SKIP_CERT", "yes"),
        ("UALBF_ENABLE_TRACE", "ture"),
        ("UALBF_NO_RESUME", "on"),
        ("UALBF_SKIP_CERT", "2"),
        ("UALBF_ENABLE_TRACE", ""),
        ("UALBF_NO_RESUME", "off"),
    ] {
        let res = parse_config_from(
            vec!["engine".to_string()],
            vec![(env_var.to_string(), bad_val.to_string())],
        );
        assert!(
            matches!(res, Err(ConfigError::InvalidValue { .. })),
            "Expected {}={} to return InvalidValue, got {:?}",
            env_var,
            bad_val,
            res
        );
        let msg = res.unwrap_err().to_string();
        assert!(msg.contains("'0', '1', 'true', or 'false'"), "msg: {}", msg);
    }

    // Case-insensitive valid booleans still succeed
    let cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![
            ("UALBF_SKIP_CERT".to_string(), "TRUE".to_string()),
            ("UALBF_ENABLE_TRACE".to_string(), "False".to_string()),
            ("UALBF_NO_RESUME".to_string(), "0".to_string()),
        ],
    )
    .expect("case-insensitive 0/1/true/false should succeed");
    assert!(cfg.skip_cert);
    assert!(!cfg.enable_trace);
    assert!(!cfg.no_resume);
}

#[test]
fn test_cross_source_conflicts_rejected() {
    let _guard = TEST_MUTEX.lock().unwrap();

    // --proof-mode + --pure-proofs on CLI
    let proof_conflict = parse_config_from(
        vec![
            "engine".to_string(),
            "--proof-mode".to_string(),
            "axiomatic".to_string(),
            "--pure-proofs".to_string(),
        ],
        vec![],
    );
    assert!(matches!(
        proof_conflict,
        Err(ConfigError::ConflictingOptions { .. })
    ));

    // --signing-key-path + --skip-cert on CLI
    let key_skip_cli = parse_config_from(
        vec![
            "engine".to_string(),
            "--signing-key-path".to_string(),
            "key.pem".to_string(),
            "--skip-cert".to_string(),
        ],
        vec![],
    );
    assert!(matches!(
        key_skip_cli,
        Err(ConfigError::ConflictingOptions { .. })
    ));

    // UALBF_SIGNING_KEY_PATH + --allow-ephemeral-signing-key (cross-source)
    let key_env_ephemeral_cli = parse_config_from(
        vec![
            "engine".to_string(),
            "--allow-ephemeral-signing-key".to_string(),
        ],
        vec![("UALBF_SIGNING_KEY_PATH".to_string(), "key.pem".to_string())],
    );
    assert!(matches!(
        key_env_ephemeral_cli,
        Err(ConfigError::ConflictingOptions { .. })
    ));

    // --signing-key-path + UALBF_SKIP_CERT=1 (cross-source)
    let key_cli_skip_env = parse_config_from(
        vec![
            "engine".to_string(),
            "--signing-key-path".to_string(),
            "key.pem".to_string(),
        ],
        vec![("UALBF_SKIP_CERT".to_string(), "1".to_string())],
    );
    assert!(matches!(
        key_cli_skip_env,
        Err(ConfigError::ConflictingOptions { .. })
    ));

    // --allow-ephemeral-signing-key + UALBF_SKIP_CERT=true (cross-source)
    let ephemeral_cli_skip_env = parse_config_from(
        vec![
            "engine".to_string(),
            "--allow-ephemeral-signing-key".to_string(),
        ],
        vec![("UALBF_SKIP_CERT".to_string(), "true".to_string())],
    );
    assert!(matches!(
        ephemeral_cli_skip_env,
        Err(ConfigError::ConflictingOptions { .. })
    ));

    // --verify-sidecar + --threads
    let verify_conflict = parse_config_from(
        vec![
            "engine".to_string(),
            "--verify-sidecar".to_string(),
            "sidecar.jsonl".to_string(),
            "--threads".to_string(),
            "4".to_string(),
        ],
        vec![],
    );
    assert!(matches!(
        verify_conflict,
        Err(ConfigError::ConflictingOptions { .. })
    ));
}

#[test]
fn test_mode_compatibility_validation() {
    let _guard = TEST_MUTEX.lock().unwrap();

    // Worker-incompatible flags
    for args in [
        vec![
            "engine".to_string(),
            "--mode=worker".to_string(),
            "--checkpoint-path=ckpt.json".to_string(),
        ],
        vec![
            "engine".to_string(),
            "--mode=worker".to_string(),
            "--checkpoint-interval-sec=10".to_string(),
        ],
        vec![
            "engine".to_string(),
            "--mode=worker".to_string(),
            "--no-resume".to_string(),
        ],
        vec![
            "engine".to_string(),
            "--mode=worker".to_string(),
            "--signing-key-path=key.pem".to_string(),
        ],
        vec![
            "engine".to_string(),
            "--mode=worker".to_string(),
            "--skip-cert".to_string(),
        ],
        vec![
            "engine".to_string(),
            "--mode=worker".to_string(),
            "--sampling-rate=0.5".to_string(),
        ],
    ] {
        let res = parse_config_from(args.clone(), vec![]);
        assert!(
            matches!(res, Err(ConfigError::IncompatibleModeOption { ref mode, .. }) if mode == "worker"),
            "Expected {:?} to fail with IncompatibleModeOption(worker), got {:?}",
            args,
            res
        );
    }

    // Standalone-incompatible distributed flags
    for args in [
        vec![
            "engine".to_string(),
            "--mode=standalone".to_string(),
            "--heartbeat-interval-sec=5".to_string(),
        ],
        vec![
            "engine".to_string(),
            "--mode=standalone".to_string(),
            "--heartbeat-timeout-sec=15".to_string(),
        ],
        vec![
            "engine".to_string(),
            "--mode=standalone".to_string(),
            "--controller-addr=127.0.0.1:8080".to_string(),
        ],
        vec![
            "engine".to_string(),
            "--mode=standalone".to_string(),
            "--cluster-token=secret".to_string(),
        ],
    ] {
        let res = parse_config_from(args.clone(), vec![]);
        assert!(
            matches!(res, Err(ConfigError::IncompatibleModeOption { ref mode, .. }) if mode == "standalone"),
            "Expected {:?} to fail with IncompatibleModeOption(standalone), got {:?}",
            args,
            res
        );
    }

    // Controller-incompatible standalone-only checkpoint flags
    for args in [
        vec![
            "engine".to_string(),
            "--mode=controller".to_string(),
            "--no-resume".to_string(),
        ],
        vec![
            "engine".to_string(),
            "--mode=controller".to_string(),
            "--checkpoint-interval-sec=10".to_string(),
        ],
    ] {
        let res = parse_config_from(args.clone(), vec![]);
        assert!(
            matches!(res, Err(ConfigError::IncompatibleModeOption { ref mode, .. }) if mode == "controller"),
            "Expected {:?} to fail with IncompatibleModeOption(controller), got {:?}",
            args,
            res
        );
    }

    // New error display variants include ERROR: and Hint:
    for err in [
        ConfigError::ConflictingOptions {
            option_a: "--a".to_string(),
            option_b: "--b".to_string(),
            hint: "Pick one.".to_string(),
        },
        ConfigError::IncompatibleModeOption {
            mode: "worker".to_string(),
            option: "--checkpoint-path".to_string(),
            hint: "Remove it.".to_string(),
        },
        ConfigError::ConfigFileRead {
            path: "missing.json".to_string(),
            reason: "not found".to_string(),
        },
        ConfigError::ConfigFileParse {
            path: "bad.json".to_string(),
            reason: "unknown field".to_string(),
        },
    ] {
        let rendered = err.to_string();
        assert!(rendered.contains("ERROR:"));
        assert!(rendered.contains("Hint:"));
    }
}

#[test]
fn test_drain_timeout_sec_config_parsing_and_mode_validation() {
    let _guard = TEST_MUTEX.lock().unwrap();

    let default_cfg = parse_config_from(
        vec!["engine".to_string(), "--mode=controller".to_string()],
        vec![],
    )
    .expect("default controller config should parse");
    assert_eq!(default_cfg.drain_timeout_sec, 30);

    let env_cfg = parse_config_from(
        vec!["engine".to_string(), "--mode=controller".to_string()],
        vec![("UALBF_DRAIN_TIMEOUT_SEC".to_string(), "12".to_string())],
    )
    .expect("env drain timeout should parse");
    assert_eq!(env_cfg.drain_timeout_sec, 12);

    let cli_cfg = parse_config_from(
        vec![
            "engine".to_string(),
            "--mode=controller".to_string(),
            "--drain-timeout-sec".to_string(),
            "5".to_string(),
        ],
        vec![("UALBF_DRAIN_TIMEOUT_SEC".to_string(), "12".to_string())],
    )
    .expect("cli drain timeout should override env");
    assert_eq!(cli_cfg.drain_timeout_sec, 5);

    let invalid = parse_config_from(
        vec![
            "engine".to_string(),
            "--mode=controller".to_string(),
            "--drain-timeout-sec=abc".to_string(),
        ],
        vec![],
    );
    assert!(matches!(invalid, Err(ConfigError::InvalidValue { .. })));

    for mode in ["standalone", "worker"] {
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                format!("--mode={}", mode),
                "--drain-timeout-sec=10".to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(res, Err(ConfigError::IncompatibleModeOption { mode: ref m, .. }) if m == mode),
            "Expected --drain-timeout-sec to be rejected in {} mode, got {:?}",
            mode,
            res
        );
    }
}

#[test]
fn test_json_config_loads_all_fields_and_profile() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let dir =
        std::env::temp_dir().join(format!("ualbf_test_json_config_all_{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let cfg_path = dir.join("run.json");
    fs::write(
        &cfg_path,
        r#"{
            "target_min_log10": 38,
            "target_max_log10": 40,
            "sieve_limit": 250,
            "max_exponent": 4,
            "prefix_stop": 1000000,
            "proof_manifest": "/tmp/custom_manifest.json",
            "mode": "controller",
            "controller_addr": "0.0.0.0:9090",
            "status_addr": "127.0.0.1:8081",
            "status_interval_sec": 15,
            "cluster_token": "super-secret-token",
            "profile": {
                "pollard_rho_batch_size": 256,
                "active_prime_slots": 96,
                "engine_telemetry_interval_ms": 500,
                "dashboard_telemetry_interval_ms": 125
            },
            "sampling_rate": 0.5,
            "deterministic_seed": 12345,
            "trial_division_limit": 5000,
            "proof_mode": "pure",
            "sidecar_path": "/tmp/sidecar.log",
            "heartbeat_timeout_sec": 30,
            "heartbeat_interval_sec": 10,
            "drain_timeout_sec": 45,
            "signing_key_path": "/tmp/key.hex",
            "enable_trace": true,
            "checkpoint_path": "/tmp/ckpt.json",
            "threads": 4
        }"#,
    )
    .unwrap();

    let cfg = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            cfg_path.to_str().unwrap().to_string(),
            "--dry-run".to_string(),
        ],
        vec![],
    )
    .expect("valid JSON config should parse");

    assert_eq!(cfg.target_min_log10, 38);
    assert_eq!(cfg.target_max_log10, 40);
    assert_eq!(cfg.sieve_limit, 250);
    assert_eq!(cfg.max_exponent, 4);
    assert_eq!(cfg.prefix_stop, 1_000_000);
    assert_eq!(cfg.proof_manifest, "/tmp/custom_manifest.json");
    assert_eq!(cfg.mode, "controller");
    assert_eq!(cfg.controller_addr, "0.0.0.0:9090");
    assert_eq!(cfg.status_addr.as_deref(), Some("127.0.0.1:8081"));
    assert_eq!(cfg.status_interval_sec, 15);
    assert_eq!(cfg.cluster_token, "super-secret-token");
    assert_eq!(cfg.perf_profile.pollard_rho_batch_size, 256);
    assert_eq!(cfg.perf_profile.active_prime_slots, 96);
    assert_eq!(cfg.perf_profile.engine_telemetry_interval_ms, 500);
    assert_eq!(cfg.perf_profile.dashboard_telemetry_interval_ms, 125);
    assert_eq!(cfg.sampling_rate, Some(0.5));
    assert_eq!(cfg.deterministic_seed, Some(12345));
    assert_eq!(cfg.trial_division_limit, 5000);
    assert_eq!(cfg.proof_mode, "pure");
    assert_eq!(cfg.sidecar_path, "/tmp/sidecar.log");
    assert_eq!(cfg.heartbeat_timeout_sec, 30);
    assert_eq!(cfg.heartbeat_interval_sec, 10);
    assert_eq!(cfg.drain_timeout_sec, 45);
    assert_eq!(cfg.signing_key_path.as_deref(), Some("/tmp/key.hex"));
    assert!(cfg.enable_trace);
    assert_eq!(cfg.checkpoint_path, "/tmp/ckpt.json");
    assert_eq!(cfg.threads, Some(4));
    assert!(cfg.dry_run);

    let redacted_str = cfg
        .to_redacted_json_pretty()
        .expect("redacted JSON serialization should succeed");
    let redacted_val: serde_json::Value = serde_json::from_str(&redacted_str).unwrap();
    assert_eq!(redacted_val["cluster_token"], "<REDACTED>");
    assert!(!redacted_str.contains("super-secret-token"));
    assert_eq!(redacted_val["status_addr"], "127.0.0.1:8081");
    assert_eq!(redacted_val["status_interval_sec"], 15);
    assert_eq!(redacted_val["drain_timeout_sec"], 45);
    assert_eq!(redacted_val["profile"]["pollard_rho_batch_size"], 256);
    assert_eq!(redacted_val["dry_run"], true);

    let mut empty_tok_cfg = cfg.clone();
    empty_tok_cfg.cluster_token = String::new();
    let empty_val: serde_json::Value =
        serde_json::from_str(&empty_tok_cfg.to_redacted_json_pretty().unwrap()).unwrap();
    assert_eq!(empty_val["cluster_token"], "");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_json_config_precedence_cli_over_env_over_file_over_defaults() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let dir = std::env::temp_dir().join(format!(
        "ualbf_test_json_config_prec_{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).unwrap();
    let cfg_path = dir.join("shared.json");
    fs::write(
        &cfg_path,
        r#"{
            "target_min_log10": 38,
            "target_max_log10": 41,
            "sieve_limit": 100,
            "mode": "worker",
            "controller_addr": "10.0.0.1:8080",
            "cluster_token": "file-token",
            "threads": 2
        }"#,
    )
    .unwrap();

    let cfg = parse_config_from(
        vec![
            "engine".to_string(),
            "--threads=8".to_string(),
            "--sieve-limit=300".to_string(),
        ],
        vec![
            (
                "UALBF_CONFIG".to_string(),
                cfg_path.to_str().unwrap().to_string(),
            ),
            (
                "UALBF_CONTROLLER_ADDR".to_string(),
                "10.0.0.2:9000".to_string(),
            ),
            ("UALBF_THREADS".to_string(), "4".to_string()),
        ],
    )
    .expect("precedence resolution should succeed");

    // CLI > env > file > defaults
    assert_eq!(cfg.threads, Some(8)); // CLI overrides env (4) and file (2)
    assert_eq!(cfg.sieve_limit, 300); // CLI overrides file (100)
    assert_eq!(cfg.controller_addr, "10.0.0.2:9000"); // env overrides file
    assert_eq!(cfg.cluster_token, "file-token"); // file overrides default
    assert_eq!(cfg.target_min_log10, 38); // file overrides Lean default
    assert_eq!(cfg.target_max_log10, 41); // file overrides Lean default
    assert_eq!(cfg.mode, "worker"); // file overrides default
    assert_eq!(cfg.proof_mode, "pure"); // Lean/built-in default

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_json_config_errors_unknown_field_malformed_and_missing() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let dir = std::env::temp_dir().join(format!(
        "ualbf_test_json_config_errs_{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).unwrap();

    // 1. Missing file -> ConfigFileRead
    let missing = dir.join("does_not_exist.json");
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            missing.to_str().unwrap().to_string(),
        ],
        vec![],
    );
    assert!(matches!(res, Err(ConfigError::ConfigFileRead { .. })));

    // 2. Malformed JSON -> ConfigFileParse
    let malformed = dir.join("malformed.json");
    fs::write(&malformed, "{ not valid json").unwrap();
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            malformed.to_str().unwrap().to_string(),
        ],
        vec![],
    );
    assert!(matches!(res, Err(ConfigError::ConfigFileParse { .. })));

    // 3. Unknown top-level field -> ConfigFileParse
    let unknown = dir.join("unknown.json");
    fs::write(&unknown, r#"{"sieve_limt": 100}"#).unwrap();
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            unknown.to_str().unwrap().to_string(),
        ],
        vec![],
    );
    assert!(matches!(res, Err(ConfigError::ConfigFileParse { .. })));

    // 4. Unknown nested profile field -> ConfigFileParse
    let unknown_profile = dir.join("unknown_profile.json");
    fs::write(
        &unknown_profile,
        r#"{"profile": {"nonexistent_tuning_knob": 42}}"#,
    )
    .unwrap();
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            unknown_profile.to_str().unwrap().to_string(),
        ],
        vec![],
    );
    assert!(matches!(res, Err(ConfigError::ConfigFileParse { .. })));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_json_config_mode_compatibility_and_conflicts() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let dir = std::env::temp_dir().join(format!(
        "ualbf_test_json_config_compat_{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).unwrap();

    // 1. no_resume in JSON with controller mode -> IncompatibleModeOption naming config.no_resume
    let ctrl_bad = dir.join("ctrl_bad.json");
    fs::write(&ctrl_bad, r#"{"mode": "controller", "no_resume": true}"#).unwrap();
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            ctrl_bad.to_str().unwrap().to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(
            res,
            Err(ConfigError::IncompatibleModeOption { ref mode, ref option, .. })
            if mode == "controller" && option == "config.no_resume"
        ),
        "Expected IncompatibleModeOption for config.no_resume, got {:?}",
        res
    );

    // 2. controller_addr in JSON with standalone mode -> IncompatibleModeOption
    let standalone_bad = dir.join("standalone_bad.json");
    fs::write(
        &standalone_bad,
        r#"{"mode": "standalone", "controller_addr": "10.0.0.1:8080"}"#,
    )
    .unwrap();
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            standalone_bad.to_str().unwrap().to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(
            res,
            Err(ConfigError::IncompatibleModeOption { ref mode, ref option, .. })
            if mode == "standalone" && option == "config.controller_addr"
        ),
        "Expected IncompatibleModeOption for config.controller_addr, got {:?}",
        res
    );

    // 3. signing_key_path in JSON + --skip-cert on CLI -> ConflictingOptions
    let conflict_cfg = dir.join("conflict.json");
    fs::write(&conflict_cfg, r#"{"signing_key_path": "/tmp/key.hex"}"#).unwrap();
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            conflict_cfg.to_str().unwrap().to_string(),
            "--skip-cert".to_string(),
        ],
        vec![],
    );
    assert!(matches!(res, Err(ConfigError::ConflictingOptions { .. })));

    // 4. threads: 0 in JSON -> BoundOutOfRange
    let zero_threads = dir.join("zero_threads.json");
    fs::write(&zero_threads, r#"{"threads": 0}"#).unwrap();
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            zero_threads.to_str().unwrap().to_string(),
        ],
        vec![],
    );
    assert!(matches!(res, Err(ConfigError::BoundOutOfRange { .. })));

    // 5. verify_sidecar in JSON + --dry-run -> ConflictingOptions
    let verify_dry = dir.join("verify_dry.json");
    fs::write(&verify_dry, r#"{"verify_sidecar": "sidecar.log"}"#).unwrap();
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            verify_dry.to_str().unwrap().to_string(),
            "--dry-run".to_string(),
        ],
        vec![],
    );
    assert!(matches!(res, Err(ConfigError::ConflictingOptions { .. })));

    // 6. status_addr in JSON with standalone mode -> IncompatibleModeOption naming config.status_addr
    let standalone_status = dir.join("standalone_status.json");
    fs::write(
        &standalone_status,
        r#"{"mode": "standalone", "status_addr": "127.0.0.1:8081"}"#,
    )
    .unwrap();
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            standalone_status.to_str().unwrap().to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(
            res,
            Err(ConfigError::IncompatibleModeOption { ref mode, ref option, .. })
            if mode == "standalone" && option == "config.status_addr"
        ),
        "Expected IncompatibleModeOption for config.status_addr, got {:?}",
        res
    );

    // 7. status_interval_sec in JSON with worker mode -> IncompatibleModeOption naming config.status_interval_sec
    let worker_status = dir.join("worker_status.json");
    fs::write(
        &worker_status,
        r#"{"mode": "worker", "status_interval_sec": 15}"#,
    )
    .unwrap();
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            worker_status.to_str().unwrap().to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(
            res,
            Err(ConfigError::IncompatibleModeOption { ref mode, ref option, .. })
            if mode == "worker" && option == "config.status_interval_sec"
        ),
        "Expected IncompatibleModeOption for config.status_interval_sec, got {:?}",
        res
    );

    // 8. status_interval_sec: 0 in JSON -> BoundOutOfRange
    let zero_status_interval = dir.join("zero_status_interval.json");
    fs::write(
        &zero_status_interval,
        r#"{"mode": "controller", "status_interval_sec": 0}"#,
    )
    .unwrap();
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            zero_status_interval.to_str().unwrap().to_string(),
        ],
        vec![],
    );
    assert!(matches!(res, Err(ConfigError::BoundOutOfRange { .. })));

    // 9. drain_timeout_sec in JSON with standalone and worker modes -> IncompatibleModeOption naming config.drain_timeout_sec
    for mode in ["standalone", "worker"] {
        let drain_bad = dir.join(format!("{}_drain.json", mode));
        fs::write(
            &drain_bad,
            format!(r#"{{"mode": "{}", "drain_timeout_sec": 20}}"#, mode),
        )
        .unwrap();
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                drain_bad.to_str().unwrap().to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(
                res,
                Err(ConfigError::IncompatibleModeOption { mode: ref m, ref option, .. })
                if m == mode && option == "config.drain_timeout_sec"
            ),
            "Expected IncompatibleModeOption for config.drain_timeout_sec in {} mode, got {:?}",
            mode,
            res
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_status_and_inspect_checkpoint_policy_validation() {
    let _guard = TEST_MUTEX.lock().unwrap();

    // Defaults in controller mode
    let default_ctrl = parse_config_from(
        vec!["engine".to_string(), "--mode=controller".to_string()],
        vec![],
    )
    .expect("default controller config should parse");
    assert_eq!(default_ctrl.status_addr, None);
    assert_eq!(default_ctrl.status_interval_sec, 30);
    assert_eq!(default_ctrl.inspect_checkpoint, None);

    // Controller accepts --status-addr and --status-interval-sec via CLI and env
    let env_ctrl = parse_config_from(
        vec!["engine".to_string()],
        vec![
            ("UALBF_MODE".to_string(), "controller".to_string()),
            (
                "UALBF_STATUS_ADDR".to_string(),
                "127.0.0.1:8081".to_string(),
            ),
            ("UALBF_STATUS_INTERVAL_SEC".to_string(), "15".to_string()),
        ],
    )
    .expect("controller env status options should parse");
    assert_eq!(env_ctrl.status_addr.as_deref(), Some("127.0.0.1:8081"));
    assert_eq!(env_ctrl.status_interval_sec, 15);

    let cli_ctrl = parse_config_from(
        vec![
            "engine".to_string(),
            "--mode=controller".to_string(),
            "--status-addr=127.0.0.1:9090".to_string(),
            "--status-interval-sec=5".to_string(),
        ],
        vec![
            (
                "UALBF_STATUS_ADDR".to_string(),
                "127.0.0.1:8081".to_string(),
            ),
            ("UALBF_STATUS_INTERVAL_SEC".to_string(), "15".to_string()),
        ],
    )
    .expect("controller CLI status options should override env");
    assert_eq!(cli_ctrl.status_addr.as_deref(), Some("127.0.0.1:9090"));
    assert_eq!(cli_ctrl.status_interval_sec, 5);

    // Zero status interval rejected with BoundOutOfRange
    let zero_cli = parse_config_from(
        vec![
            "engine".to_string(),
            "--mode=controller".to_string(),
            "--status-interval-sec=0".to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(zero_cli, Err(ConfigError::BoundOutOfRange { .. })),
        "Expected --status-interval-sec=0 to fail with BoundOutOfRange, got {:?}",
        zero_cli
    );

    let zero_env = parse_config_from(
        vec!["engine".to_string(), "--mode=controller".to_string()],
        vec![("UALBF_STATUS_INTERVAL_SEC".to_string(), "0".to_string())],
    );
    assert!(
        matches!(zero_env, Err(ConfigError::BoundOutOfRange { .. })),
        "Expected UALBF_STATUS_INTERVAL_SEC=0 to fail with BoundOutOfRange, got {:?}",
        zero_env
    );

    // Reject --status-addr and --status-interval-sec in standalone mode
    for (args, vars) in [
        (
            vec![
                "engine".to_string(),
                "--status-addr=127.0.0.1:8081".to_string(),
            ],
            vec![],
        ),
        (
            vec!["engine".to_string(), "--status-interval-sec=10".to_string()],
            vec![],
        ),
        (
            vec!["engine".to_string()],
            vec![(
                "UALBF_STATUS_ADDR".to_string(),
                "127.0.0.1:8081".to_string(),
            )],
        ),
        (
            vec!["engine".to_string()],
            vec![("UALBF_STATUS_INTERVAL_SEC".to_string(), "10".to_string())],
        ),
    ] {
        let res = parse_config_from(args.clone(), vars.clone());
        assert!(
            matches!(res, Err(ConfigError::IncompatibleModeOption { ref mode, .. }) if mode == "standalone"),
            "Expected ({:?}, {:?}) to fail with IncompatibleModeOption(standalone), got {:?}",
            args,
            vars,
            res
        );
    }

    // Reject --status-addr and --status-interval-sec in worker mode
    for (args, vars) in [
        (
            vec![
                "engine".to_string(),
                "--mode=worker".to_string(),
                "--status-addr=127.0.0.1:8081".to_string(),
            ],
            vec![],
        ),
        (
            vec![
                "engine".to_string(),
                "--mode=worker".to_string(),
                "--status-interval-sec=10".to_string(),
            ],
            vec![],
        ),
        (
            vec!["engine".to_string(), "--mode=worker".to_string()],
            vec![(
                "UALBF_STATUS_ADDR".to_string(),
                "127.0.0.1:8081".to_string(),
            )],
        ),
        (
            vec!["engine".to_string(), "--mode=worker".to_string()],
            vec![("UALBF_STATUS_INTERVAL_SEC".to_string(), "10".to_string())],
        ),
    ] {
        let res = parse_config_from(args.clone(), vars.clone());
        assert!(
            matches!(res, Err(ConfigError::IncompatibleModeOption { ref mode, .. }) if mode == "worker"),
            "Expected ({:?}, {:?}) to fail with IncompatibleModeOption(worker), got {:?}",
            args,
            vars,
            res
        );
    }

    // --inspect-checkpoint succeeds alone and rejects other flags
    let inspect_ok = parse_config_from(
        vec![
            "engine".to_string(),
            "--inspect-checkpoint".to_string(),
            "checkpoint.json".to_string(),
        ],
        vec![],
    )
    .expect("--inspect-checkpoint alone should parse");
    assert_eq!(
        inspect_ok.inspect_checkpoint.as_deref(),
        Some("checkpoint.json")
    );

    let inspect_conflict = parse_config_from(
        vec![
            "engine".to_string(),
            "--inspect-checkpoint=checkpoint.json".to_string(),
            "--threads=2".to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(
            inspect_conflict,
            Err(ConfigError::ConflictingOptions { .. })
        ),
        "Expected --inspect-checkpoint + --threads to fail with ConflictingOptions, got {:?}",
        inspect_conflict
    );
}

#[test]
fn test_target_work_units_flag_env_and_validation() {
    let _guard = TEST_MUTEX.lock().unwrap();

    let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();
    assert_eq!(
        default_cfg.target_work_units,
        crate::distributed::DEFAULT_TARGET_WORK_UNITS_PER_PARTITION
    );

    let env_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_TARGET_WORK_UNITS".to_string(), "256".to_string())],
    )
    .unwrap();
    assert_eq!(env_cfg.target_work_units, 256);

    let cli_override_cfg = parse_config_from(
        vec![
            "engine".to_string(),
            "--target-work-units".to_string(),
            "512".to_string(),
        ],
        vec![("UALBF_TARGET_WORK_UNITS".to_string(), "256".to_string())],
    )
    .unwrap();
    assert_eq!(cli_override_cfg.target_work_units, 512);

    let zero_err = parse_config_from(
        vec!["engine".to_string(), "--target-work-units=0".to_string()],
        vec![],
    );
    assert!(
        matches!(zero_err, Err(ConfigError::BoundOutOfRange { .. })),
        "Expected --target-work-units=0 to fail with BoundOutOfRange, got {:?}",
        zero_err
    );
}
