use super::*;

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
    assert!(redacted_val.get("dry_run").is_none());
    assert!(redacted_val.get("inspect_checkpoint").is_none());

    let reloaded_path = dir.join("reloaded_redacted.json");
    fs::write(&reloaded_path, &redacted_str).unwrap();
    let reloaded = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            reloaded_path.to_str().unwrap().to_string(),
        ],
        vec![],
    )
    .expect("redacted dry-run JSON should reload cleanly via --config");
    assert_eq!(reloaded.mode, "controller");
    assert_eq!(reloaded.cluster_token, "<REDACTED>");
    assert_eq!(reloaded.status_addr.as_deref(), Some("127.0.0.1:8081"));
    assert_eq!(reloaded.status_interval_sec, 15);
    assert_eq!(reloaded.drain_timeout_sec, 45);
    assert_eq!(reloaded.perf_profile.pollard_rho_batch_size, 256);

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

    // 1. no_resume and checkpoint_interval_sec in JSON with controller mode -> accepted,
    //    and --no-resume=false on CLI overrides config.no_resume; worker mode still rejects config.no_resume
    let ctrl_ckpt = dir.join("ctrl_ckpt.json");
    fs::write(
        &ctrl_ckpt,
        r#"{"mode": "controller", "no_resume": true, "checkpoint_interval_sec": 15}"#,
    )
    .unwrap();
    let cfg = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            ctrl_ckpt.to_str().unwrap().to_string(),
        ],
        vec![],
    )
    .expect("controller JSON config should accept no_resume and checkpoint_interval_sec");
    assert_eq!(cfg.mode, "controller");
    assert!(cfg.no_resume);
    assert_eq!(cfg.checkpoint_interval_sec, 15);

    let cfg_override = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            ctrl_ckpt.to_str().unwrap().to_string(),
            "--no-resume=false".to_string(),
        ],
        vec![],
    )
    .expect("CLI --no-resume=false should override controller JSON config no_resume");
    assert!(!cfg_override.no_resume);
    assert_eq!(cfg_override.checkpoint_interval_sec, 15);

    let worker_bad = dir.join("worker_bad.json");
    fs::write(&worker_bad, r#"{"mode": "worker", "no_resume": true}"#).unwrap();
    let res = parse_config_from(
        vec![
            "engine".to_string(),
            "--config".to_string(),
            worker_bad.to_str().unwrap().to_string(),
        ],
        vec![],
    );
    assert!(
        matches!(
            res,
            Err(ConfigError::IncompatibleModeOption { ref mode, ref option, .. })
            if mode == "worker" && option == "config.no_resume"
        ),
        "Expected IncompatibleModeOption for worker config.no_resume, got {:?}",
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
fn test_starter_config_roundtrip_all_modes() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let dir = std::env::temp_dir().join(format!(
        "ualbf_test_starter_roundtrip_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();

    for mode in ["standalone", "controller", "worker"] {
        let starter = ConfigFile::starter_for_mode(mode);
        let json = starter
            .to_json_pretty()
            .expect("starter config should serialize to pretty JSON");
        let val: serde_json::Value = serde_json::from_str(&json).unwrap();
        assert_eq!(val["mode"], mode);
        assert!(val.get("dry_run").is_none());
        assert!(val.get("inspect_checkpoint").is_none());

        match mode {
            "standalone" => {
                assert!(val.get("controller_addr").is_none());
                assert!(val.get("cluster_token").is_none());
                assert!(val.get("status_addr").is_none());
                assert!(val.get("status_interval_sec").is_none());
                assert!(val.get("drain_timeout_sec").is_none());
                assert!(val.get("heartbeat_timeout_sec").is_none());
                assert!(val.get("heartbeat_interval_sec").is_none());
                assert_eq!(val["checkpoint_interval_sec"], 30);
                assert_eq!(val["no_resume"], false);
            }
            "controller" => {
                assert_eq!(val["controller_addr"], "127.0.0.1:8080");
                assert_eq!(val["cluster_token"], "");
                assert_eq!(val["status_interval_sec"], 30);
                assert_eq!(val["drain_timeout_sec"], 30);
                assert_eq!(val["checkpoint_interval_sec"], 30);
                assert_eq!(val["no_resume"], false);
            }
            "worker" => {
                assert_eq!(val["controller_addr"], "127.0.0.1:8080");
                assert_eq!(val["cluster_token"], "");
                assert!(val.get("status_addr").is_none());
                assert!(val.get("status_interval_sec").is_none());
                assert!(val.get("drain_timeout_sec").is_none());
                assert!(val.get("checkpoint_path").is_none());
                assert!(val.get("checkpoint_interval_sec").is_none());
                assert!(val.get("no_resume").is_none());
                assert!(val.get("signing_key_path").is_none());
                assert!(val.get("allow_ephemeral_signing_key").is_none());
                assert!(val.get("skip_cert").is_none());
                assert!(val.get("sampling_rate").is_none());
                assert!(val.get("deterministic_seed").is_none());
            }
            _ => unreachable!(),
        }

        let path = dir.join(format!("starter_{}.json", mode));
        fs::write(&path, &json).unwrap();

        let reloaded = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                path.to_str().unwrap().to_string(),
            ],
            vec![],
        )
        .unwrap_or_else(|e| panic!("starter config for mode '{}' should reload: {}", mode, e));

        assert_eq!(reloaded.mode, mode);
        assert_eq!(
            reloaded.target_min_log10,
            crate::manifest_constants::TARGET_MIN_LOG10
        );
        assert_eq!(
            reloaded.target_max_log10,
            crate::manifest_constants::TARGET_MAX_LOG10
        );
        assert_eq!(reloaded.sieve_limit, crate::manifest_constants::SIEVE_LIMIT);
        assert_eq!(
            reloaded.max_exponent,
            crate::manifest_constants::MAX_EXPONENT
        );
        assert_eq!(
            reloaded.prefix_stop,
            crate::manifest_constants::PREFIX_STOP_THRESHOLD
        );
        assert_eq!(
            reloaded.trial_division_limit,
            crate::manifest_constants::TRIAL_DIVISION_LIMIT
        );
        let default_profile = crate::profile::PerformanceProfile::default();
        assert_eq!(
            reloaded.perf_profile.pollard_rho_batch_size,
            default_profile.pollard_rho_batch_size
        );
        assert_eq!(
            reloaded.perf_profile.active_prime_slots,
            default_profile.active_prime_slots
        );
        assert_eq!(
            reloaded.perf_profile.engine_telemetry_interval_ms,
            default_profile.engine_telemetry_interval_ms
        );
        assert_eq!(
            reloaded.perf_profile.dashboard_telemetry_interval_ms,
            default_profile.dashboard_telemetry_interval_ms
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_dry_run_redacted_json_roundtrip_all_modes() {
    let _guard = TEST_MUTEX.lock().unwrap();
    let dir = std::env::temp_dir().join(format!(
        "ualbf_test_dry_run_roundtrip_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();

    for (mode, extra_args) in [
        (
            "standalone",
            vec![
                "--dry-run",
                "--checkpoint-interval-sec",
                "45",
                "--no-resume",
            ],
        ),
        (
            "controller",
            vec![
                "--mode",
                "controller",
                "--dry-run",
                "--controller-addr",
                "127.0.0.1:9001",
                "--status-addr",
                "127.0.0.1:9002",
                "--cluster-token",
                "secret-ctrl-token",
                "--checkpoint-interval-sec",
                "45",
                "--no-resume",
            ],
        ),
        (
            "worker",
            vec![
                "--mode",
                "worker",
                "--dry-run",
                "--controller-addr",
                "127.0.0.1:9001",
                "--cluster-token",
                "secret-worker-token",
            ],
        ),
    ] {
        let mut args = vec!["engine".to_string()];
        args.extend(extra_args.into_iter().map(String::from));

        let cfg = parse_config_from(args, vec![])
            .unwrap_or_else(|e| panic!("dry-run config for mode '{}' should parse: {}", mode, e));
        assert!(cfg.dry_run);

        let redacted = cfg
            .to_redacted_json_pretty()
            .expect("to_redacted_json_pretty should succeed");
        let val: serde_json::Value = serde_json::from_str(&redacted).unwrap();
        assert!(val.get("dry_run").is_none());
        assert!(val.get("inspect_checkpoint").is_none());

        let path = dir.join(format!("dry_run_{}.json", mode));
        fs::write(&path, &redacted).unwrap();

        let reloaded = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                path.to_str().unwrap().to_string(),
            ],
            vec![],
        )
        .unwrap_or_else(|e| panic!("dry-run JSON for mode '{}' should reload: {}", mode, e));

        assert_eq!(reloaded.mode, mode);
        assert!(!reloaded.dry_run);
        if mode == "standalone" {
            assert_eq!(reloaded.checkpoint_interval_sec, 45);
            assert!(reloaded.no_resume);
        } else if mode == "controller" {
            assert_eq!(reloaded.controller_addr, "127.0.0.1:9001");
            assert_eq!(reloaded.cluster_token, "<REDACTED>");
            assert_eq!(reloaded.checkpoint_interval_sec, 45);
            assert!(reloaded.no_resume);
        } else {
            assert_eq!(reloaded.controller_addr, "127.0.0.1:9001");
            assert_eq!(reloaded.cluster_token, "<REDACTED>");
            assert!(val.get("checkpoint_interval_sec").is_none());
            assert!(val.get("no_resume").is_none());
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
