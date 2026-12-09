use super::*;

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

    // Controller mode accepts checkpoint options (including CLI --no-resume=false override)
    let ctrl_ckpt = parse_config_from(
        vec![
            "engine".to_string(),
            "--mode=controller".to_string(),
            "--no-resume".to_string(),
            "--checkpoint-interval-sec=10".to_string(),
        ],
        vec![],
    )
    .expect("controller mode should accept --no-resume and --checkpoint-interval-sec");
    assert_eq!(ctrl_ckpt.mode, "controller");
    assert!(ctrl_ckpt.no_resume);
    assert_eq!(ctrl_ckpt.checkpoint_interval_sec, 10);

    let ctrl_override = parse_config_from(
        vec![
            "engine".to_string(),
            "--mode=controller".to_string(),
            "--no-resume=false".to_string(),
        ],
        vec![("UALBF_NO_RESUME".to_string(), "1".to_string())],
    )
    .expect("controller mode should allow --no-resume=false to override UALBF_NO_RESUME=1");
    assert_eq!(ctrl_override.mode, "controller");
    assert!(!ctrl_override.no_resume);

    // Worker mode still rejects explicit --no-resume=false
    let worker_no_resume_false = parse_config_from(
        vec![
            "engine".to_string(),
            "--mode=worker".to_string(),
            "--no-resume=false".to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(worker_no_resume_false, Err(ConfigError::IncompatibleModeOption { ref mode, .. }) if mode == "worker"),
        "Expected worker mode to reject --no-resume=false, got {:?}",
        worker_no_resume_false
    );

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
