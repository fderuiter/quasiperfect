use super::*;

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
fn test_export_components_flag_and_env_parsing() {
    let _guard = TEST_MUTEX.lock().unwrap();

    let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();
    assert!(!default_cfg.export_components);

    let cli_flag_cfg = parse_config_from(
        vec!["engine".to_string(), "--export-components".to_string()],
        vec![],
    )
    .unwrap();
    assert!(cli_flag_cfg.export_components);

    let cli_eq_true_cfg = parse_config_from(
        vec!["engine".to_string(), "--export-components=true".to_string()],
        vec![],
    )
    .unwrap();
    assert!(cli_eq_true_cfg.export_components);

    let cli_eq_one_cfg = parse_config_from(
        vec!["engine".to_string(), "--export-components=1".to_string()],
        vec![],
    )
    .unwrap();
    assert!(cli_eq_one_cfg.export_components);

    let env_one_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_EXPORT_COMPONENTS".to_string(), "1".to_string())],
    )
    .unwrap();
    assert!(env_one_cfg.export_components);

    let env_true_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_EXPORT_COMPONENTS".to_string(), "true".to_string())],
    )
    .unwrap();
    assert!(env_true_cfg.export_components);

    let env_zero_cfg = parse_config_from(
        vec!["engine".to_string()],
        vec![("UALBF_EXPORT_COMPONENTS".to_string(), "0".to_string())],
    )
    .unwrap();
    assert!(!env_zero_cfg.export_components);

    let cli_overrides_env_false = parse_config_from(
        vec![
            "engine".to_string(),
            "--export-components=false".to_string(),
        ],
        vec![("UALBF_EXPORT_COMPONENTS".to_string(), "1".to_string())],
    )
    .unwrap();
    assert!(!cli_overrides_env_false.export_components);

    let cli_overrides_env_true = parse_config_from(
        vec!["engine".to_string(), "--export-components".to_string()],
        vec![("UALBF_EXPORT_COMPONENTS".to_string(), "0".to_string())],
    )
    .unwrap();
    assert!(cli_overrides_env_true.export_components);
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
