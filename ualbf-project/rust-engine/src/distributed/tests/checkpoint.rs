use super::*;

#[test]
fn test_save_and_load_checkpoint_unified() {
    let tmp = TempTestDir::new("unified");
    let temp_path = tmp.path_str("test_checkpoint_unified.json");

    let p1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1, 2],
        end_bound: vec![3, 4],
    };
    let p2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5, 6],
        end_bound: vec![7, 8],
    };
    let a1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![9, 10],
        end_bound: vec![11, 12],
    };

    // Create a dummy active_workers mapping and test parsing
    let schema = CheckpointSchema {
        active: vec![a1.clone()],
        pending: vec![p1.clone(), p2.clone()],
        completed: vec![],
        retries: vec![],
        committed_units: vec![],
        next_attempt_id: 1,
        handshake_config: None,
    };

    let json = serde_json::to_string(&schema).unwrap();
    fs::write(&temp_path, json).unwrap();

    // Load it back
    let default_units = vec![];
    let (loaded, completed, _retries, ok) = load_checkpoint_or_fallback(&temp_path, default_units);
    assert!(ok);
    assert!(completed.is_empty());
    // It should have: pending + active.
    // Since active is put at the end of the queue (pop priority): [p1, p2, a1]
    assert_eq!(loaded.len(), 3);
    assert_eq!(loaded[0].start_bound, vec![1, 2]);
    assert_eq!(loaded[1].start_bound, vec![5, 6]);
    assert_eq!(loaded[2].start_bound, vec![9, 10]); // Recovered active task priority!
}

#[test]
fn test_load_checkpoint_legacy_fallback() {
    let tmp = TempTestDir::new("legacy");
    let temp_path = tmp.path_str("test_checkpoint_legacy.json");

    let p1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1, 2],
        end_bound: vec![3, 4],
    };
    let p2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5, 6],
        end_bound: vec![7, 8],
    };

    let legacy_data = vec![p1, p2];
    let json = serde_json::to_string(&legacy_data).unwrap();
    fs::write(&temp_path, json).unwrap();

    // Load it back
    let default_units = vec![];
    let (loaded, completed, _retries, ok) = load_checkpoint_or_fallback(&temp_path, default_units);
    assert!(ok);
    assert!(completed.is_empty());
    assert_eq!(loaded.len(), 2);
    assert_eq!(loaded[0].start_bound, vec![1, 2]);
    assert_eq!(loaded[1].start_bound, vec![5, 6]);
}

#[test]
fn test_load_checkpoint_corrupt_fallback() {
    let tmp = TempTestDir::new("corrupt");
    let temp_path = tmp.path_str("test_checkpoint_corrupt.json");

    fs::write(&temp_path, "{invalid_json: true").unwrap();

    let p_default = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![99],
        end_bound: vec![100],
    };
    let default_units = vec![p_default.clone()];

    let (loaded, completed, _retries, ok) = load_checkpoint_or_fallback(&temp_path, default_units);
    assert!(!ok); // Rejected corrupt JSON
    assert!(completed.is_empty());
    assert_eq!(loaded.len(), 1);
    assert_eq!(loaded[0].start_bound, vec![99]);
}

#[test]
fn test_save_checkpoint_atomic() {
    let tmp = TempTestDir::new("atomic");
    let temp_path = tmp.path_str("test_checkpoint_atomic.json");

    let p1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1, 2],
        end_bound: vec![3, 4],
    };
    let a1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5, 6],
        end_bound: vec![7, 8],
    };
    let c1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![9, 10],
        end_bound: vec![11, 12],
    };

    let queue = vec![p1];
    let mut active_workers = HashMap::new();
    active_workers.insert(
        42,
        ActiveWorkerState {
            work_unit_id: 1,
            attempt_id: 1,
            active_task: a1,
            last_heartbeat: Instant::now(),
        },
    );

    let mut completed_set = HashSet::new();
    completed_set.insert(c1.clone());

    let mut retries = HashMap::new();
    retries.insert(c1, 1);

    save_checkpoint(
        &temp_path,
        &queue,
        &active_workers,
        &completed_set,
        &retries,
        &HashMap::new(),
        1,
    );

    // Verify test_checkpoint_atomic.json exists and contains correct content
    assert!(std::path::Path::new(&temp_path).exists());
    let content = fs::read_to_string(&temp_path).unwrap();
    let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
    assert_eq!(schema.pending.len(), 1);
    assert_eq!(schema.active.len(), 1);
    assert_eq!(schema.completed.len(), 1);
    assert_eq!(schema.pending[0].start_bound, vec![1, 2]);
    assert_eq!(schema.active[0].start_bound, vec![5, 6]);
    assert_eq!(schema.completed[0].start_bound, vec![9, 10]);
}

#[test]
fn test_checkpoint_restart_preserves_committed_telemetry_and_artifacts() {
    let tmp = TempTestDir::new("restart_accounting");
    let checkpoint = tmp.path_str("checkpoint_test_restart_accounting.json");
    let merged_trace = tmp.path_str("test_restart_merged_trace.jsonl");

    let staging_dir = staging_dir_for_checkpoint(&checkpoint);
    fs::create_dir_all(&staging_dir).unwrap();

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![],
        end_bound: vec![5],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5],
        end_bound: vec![],
    };

    // Pre-populate a checkpoint where u0 was already committed prior to controller restart
    let u0_trace_path = committed_trace_path(&staging_dir, 0);
    fs::write(
            &u0_trace_path,
            r#"{"work_unit_id":0,"step_index":0,"factors":[3],"n_l":"9","s_l":"13","reason":"target_bound","verification_status":"lean: pre_restart"}"#.to_string()
                + "\n",
        )
        .unwrap();
    let u0_witness_path = committed_witnesses_path(&staging_dir, 0);
    let u0_witnesses = StagedAttemptWitnesses {
        lattice_witnesses: vec![serde_json::json!({"dimension": 3, "t": "pre_restart"})],
        compositeness_witnesses: vec![CompositenessWitness {
            candidate: "21".to_string(),
            witness_type: "factor".to_string(),
            witness: "3".to_string(),
        }],
    };
    fs::write(&u0_witness_path, serde_json::to_vec(&u0_witnesses).unwrap()).unwrap();

    let schema = CheckpointSchema {
        active: vec![],
        pending: vec![u1.clone()],
        completed: vec![u0.clone()],
        retries: vec![],
        committed_units: vec![CommittedUnitArtifact {
            work_unit_id: 0,
            range: u0.clone(),
            telemetry: CommittedUnitTelemetry {
                total_branches: 120,
                abundance_pruned: 12,
                raycast_pruned: 6,
                boundary_pruned: 3,
            },
            trace_path: Some(u0_trace_path.to_string_lossy().to_string()),
            witnesses_path: Some(u0_witness_path.to_string_lossy().to_string()),
            sidecar_path: None,
        }],
        next_attempt_id: 5,
        handshake_config: None,
    };
    fs::write(&checkpoint, serde_json::to_string(&schema).unwrap()).unwrap();

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "restart-token";
    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &addr_clone,
            vec![u0, u1],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &shutdown,
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Worker finishes remaining u1 after restart
    let (mut r, m) = connect_and_handshake(&addr, token, &cfg);
    send_message(&m, &Message::RequestWork).unwrap();
    let a = match recv_message(&mut r).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    assert_eq!(a.work_unit_id, 1);
    assert!(a.attempt_id >= 5);
    send_message(
            &m,
            &Message::TraceChunk {
                work_unit_id: a.work_unit_id,
                attempt_id: a.attempt_id,
                seq: 0,
                lines: vec![
                    r#"{"work_unit_id":1,"step_index":0,"factors":[5],"n_l":"25","s_l":"31","reason":"target_bound","verification_status":"lean: post_restart"}"#.to_string(),
                ],
            },
        )
        .unwrap();
    send_message(
        &m,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 80,
            ap: 8,
            rp: 4,
            bp: 2,
            math_interruptions: 0,
            range: a.range,
        }),
    )
    .unwrap();

    let out = controller_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.telemetry.total_branches, 200);
    assert_eq!(out.telemetry.abundance_pruned, 20);
    assert_eq!(out.telemetry.raycast_pruned, 10);
    assert_eq!(out.telemetry.boundary_pruned, 5);
    assert_eq!(out.telemetry.math_interruptions, 0);
    assert_eq!(out.lattice_witnesses.len(), 1);
    assert_eq!(out.compositeness_witnesses.len(), 1);

    merge_committed_traces(&out.committed_trace_paths, &merged_trace).unwrap();
    let merged = fs::read_to_string(&merged_trace).unwrap();
    assert!(merged.contains("pre_restart"));
    assert!(merged.contains("post_restart"));

    cleanup_staging_dir(&out.staging_dir);
}

#[test]
fn test_controller_repeat_run_removes_checkpoint_and_completes_cleanly() {
    let checkpoint =
        std::env::temp_dir().join(format!("ualbf_ctrl_repeat_{}.json", std::process::id()));
    let checkpoint_str = checkpoint.to_string_lossy().to_string();
    let staging = staging_dir_for_checkpoint(&checkpoint_str);
    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };
    let cfg = test_handshake_config();
    let token = crate::policy::get_safe_config().cluster_token.clone();

    for run_idx in 0..2 {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let addr_clone = addr.clone();
        let ckpt_clone = checkpoint_str.clone();
        let unit_clone = unit.clone();
        let ctrl_handle = thread::spawn(move || {
            run_controller_with_checkpoint(&addr_clone, vec![unit_clone], &ckpt_clone)
        });
        thread::sleep(Duration::from_millis(50));

        let (mut reader, mutex) = connect_and_handshake(&addr, &token, &cfg);
        send_message(&mutex, &Message::RequestWork).unwrap();
        let a = match recv_message(&mut reader).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Run {}: expected WorkUnit, got {:?}", run_idx, other),
        };
        send_message(
            &mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 10 + run_idx,
                ap: 1,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: a.range,
            }),
        )
        .unwrap();

        let (tel, ranges, is_complete) = ctrl_handle.join().unwrap().unwrap();
        assert!(is_complete, "Run {} must complete", run_idx);
        assert_eq!(ranges.len(), 1);
        assert_eq!(tel.total_branches, 10 + run_idx);
        assert!(
            !checkpoint.exists(),
            "Run {}: completed controller run must remove checkpoint file",
            run_idx
        );
        assert!(
            !staging.exists(),
            "Run {}: completed controller run must remove staging dir",
            run_idx
        );
    }
}

#[test]
fn test_controller_preexisting_completed_checkpoint_short_circuits_immediately() {
    let checkpoint = std::env::temp_dir().join(format!(
        "ualbf_ctrl_precompleted_{}.json",
        std::process::id()
    ));
    let checkpoint_str = checkpoint.to_string_lossy().to_string();
    let staging = staging_dir_for_checkpoint(&checkpoint_str);
    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![],
        end_bound: vec![5],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5],
        end_bound: vec![],
    };
    let cfg = test_handshake_config();
    let schema = CheckpointSchema {
        active: vec![],
        pending: vec![],
        completed: vec![u0.clone(), u1.clone()],
        retries: vec![],
        committed_units: vec![
            CommittedUnitArtifact {
                work_unit_id: 0,
                range: u0.clone(),
                telemetry: CommittedUnitTelemetry {
                    total_branches: 30,
                    abundance_pruned: 3,
                    raycast_pruned: 2,
                    boundary_pruned: 1,
                },
                trace_path: None,
                witnesses_path: None,
                sidecar_path: None,
            },
            CommittedUnitArtifact {
                work_unit_id: 1,
                range: u1.clone(),
                telemetry: CommittedUnitTelemetry {
                    total_branches: 40,
                    abundance_pruned: 4,
                    raycast_pruned: 1,
                    boundary_pruned: 2,
                },
                trace_path: None,
                witnesses_path: None,
                sidecar_path: None,
            },
        ],
        next_attempt_id: 3,
        handshake_config: Some(cfg.clone()),
    };
    write_checkpoint_atomic(&checkpoint_str, &schema).unwrap();

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let ckpt_cfg = ControllerCheckpointConfig {
        checkpoint_path: checkpoint_str.clone(),
        no_resume: false,
    };
    let shutdown = AtomicBool::new(false);
    let start = Instant::now();
    let out =
        run_controller_with_config(&addr, vec![u0, u1], &ckpt_cfg, &cfg, "tok", &shutdown).unwrap();
    assert!(
        start.elapsed() < Duration::from_secs(2),
        "completed checkpoint must short-circuit without waiting for workers"
    );
    assert!(out.is_complete);
    assert!(!out.interrupted_by_signal);
    assert_eq!(out.total_work_units, 2);
    assert_eq!(out.completed_work_units, 2);
    assert_eq!(out.completed_ranges.len(), 2);
    assert_eq!(out.telemetry.total_branches, 70);

    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);
}

#[test]
fn test_controller_no_resume_discards_corrupt_checkpoint_and_runs_fresh() {
    let checkpoint =
        std::env::temp_dir().join(format!("ualbf_ctrl_no_resume_{}.json", std::process::id()));
    let checkpoint_str = checkpoint.to_string_lossy().to_string();
    let staging = staging_dir_for_checkpoint(&checkpoint_str);
    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

    fs::create_dir_all(&staging).unwrap();
    fs::write(staging.join("staged_unit_0_attempt_1.jsonl"), "stale\n").unwrap();
    fs::write(&checkpoint, "{corrupt json").unwrap();

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "no-resume-token";
    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };

    let addr_clone = addr.clone();
    let ckpt_clone = checkpoint_str.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt_clone,
            no_resume: true,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &addr_clone,
            vec![unit],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &shutdown,
        )
    });
    thread::sleep(Duration::from_millis(50));

    let (mut reader, mutex) = connect_and_handshake(&addr, token, &cfg);
    send_message(&mutex, &Message::RequestWork).unwrap();
    let a = match recv_message(&mut reader).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
        &mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 15,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a.range,
        }),
    )
    .unwrap();

    let out = ctrl_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.telemetry.total_branches, 15);
    assert!(
        !staging.join("staged_unit_0_attempt_1.jsonl").exists(),
        "stale staged trace must have been cleared by --no-resume"
    );
    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);
}

#[test]
fn test_controller_rejects_corrupt_checkpoint_and_mismatched_handshake_config() {
    let checkpoint =
        std::env::temp_dir().join(format!("ualbf_ctrl_reject_{}.json", std::process::id()));
    let checkpoint_str = checkpoint.to_string_lossy().to_string();
    let staging = staging_dir_for_checkpoint(&checkpoint_str);
    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };
    let cfg = test_handshake_config();
    let ckpt_cfg = ControllerCheckpointConfig {
        checkpoint_path: checkpoint_str.clone(),
        no_resume: false,
    };
    let shutdown = AtomicBool::new(false);

    // Case 1: Corrupt checkpoint
    let corrupt_payload = "{invalid checkpoint json";
    fs::write(&checkpoint, corrupt_payload).unwrap();
    let err = match run_controller_with_config(
        "127.0.0.1:0",
        vec![unit.clone()],
        &ckpt_cfg,
        &cfg,
        "tok",
        &shutdown,
    ) {
        Ok(_) => panic!("corrupt checkpoint must return CheckpointValidationError"),
        Err(e) => e,
    };
    match &err {
        ControllerError::CheckpointValidationError(msg) => {
            assert!(msg.contains("corrupt") && msg.contains("--no-resume"));
        }
        other => panic!("Expected CheckpointValidationError, got {:?}", other),
    }
    assert_eq!(
        fs::read_to_string(&checkpoint).unwrap(),
        corrupt_payload,
        "corrupt checkpoint must not be overwritten"
    );

    // Case 2: Mismatched HandshakeConfig
    let mut other_cfg = cfg.clone();
    other_cfg.sieve_limit = cfg.sieve_limit + 100;
    let schema = CheckpointSchema {
        active: vec![],
        pending: vec![unit.clone()],
        completed: vec![],
        retries: vec![],
        committed_units: vec![],
        next_attempt_id: 1,
        handshake_config: Some(cfg.clone()),
    };
    write_checkpoint_atomic(&checkpoint_str, &schema).unwrap();
    let before = fs::read_to_string(&checkpoint).unwrap();

    let err2 = match run_controller_with_config(
        "127.0.0.1:0",
        vec![unit],
        &ckpt_cfg,
        &other_cfg,
        "tok",
        &shutdown,
    ) {
        Ok(_) => panic!("mismatched HandshakeConfig must return CheckpointValidationError"),
        Err(e) => e,
    };
    match &err2 {
        ControllerError::CheckpointValidationError(msg) => {
            assert!(msg.contains("Refusing to resume") && msg.contains("sieve_limit"));
        }
        other => panic!("Expected CheckpointValidationError, got {:?}", other),
    }
    assert_eq!(
        fs::read_to_string(&checkpoint).unwrap(),
        before,
        "mismatched checkpoint must not be overwritten"
    );

    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);
}

#[test]
fn test_aggregate_committed_unit_artifacts_orders_sums_and_respects_witness_policy() {
    let tmp = TempTestDir::new("aggregate_shared_helper");
    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![5],
        end_bound: vec![7],
    };

    let valid_wp = tmp.path().join("u0_witnesses.json");
    let staged_w = StagedAttemptWitnesses {
        lattice_witnesses: vec![serde_json::json!({"n": "123"})],
        compositeness_witnesses: vec![],
    };
    fs::write(&valid_wp, serde_json::to_vec(&staged_w).unwrap()).unwrap();
    let missing_wp = tmp.path().join("u1_missing_witnesses.json");

    let mut committed = HashMap::new();
    committed.insert(
        u1.clone(),
        CommittedUnitArtifact {
            work_unit_id: 1,
            range: u1.clone(),
            telemetry: CommittedUnitTelemetry {
                total_branches: 20,
                abundance_pruned: 5,
                raycast_pruned: 3,
                boundary_pruned: 2,
            },
            trace_path: Some("trace_1.jsonl".to_string()),
            witnesses_path: Some(missing_wp.to_string_lossy().to_string()),
            sidecar_path: Some("sidecar_1.jsonl".to_string()),
        },
    );
    committed.insert(
        u0.clone(),
        CommittedUnitArtifact {
            work_unit_id: 0,
            range: u0.clone(),
            telemetry: CommittedUnitTelemetry {
                total_branches: 10,
                abundance_pruned: 2,
                raycast_pruned: 1,
                boundary_pruned: 4,
            },
            trace_path: Some("trace_0.jsonl".to_string()),
            witnesses_path: Some(valid_wp.to_string_lossy().to_string()),
            sidecar_path: None,
        },
    );

    // FailClosed rejects the missing witness file on unit 1.
    let err = aggregate_committed_unit_artifacts(&committed, 2, WitnessLoadPolicy::FailClosed)
        .err()
        .expect("FailClosed must error on missing witness file");
    assert!(err.contains("work unit 1"));

    // BestEffort succeeds, orders by work_unit_id, sums telemetry, and loads valid witnesses.
    let agg = aggregate_committed_unit_artifacts(&committed, 2, WitnessLoadPolicy::BestEffort)
        .expect("BestEffort must skip missing witness files");
    assert_eq!(agg.telemetry.total_branches, 30);
    assert_eq!(agg.telemetry.abundance_pruned, 7);
    assert_eq!(agg.telemetry.raycast_pruned, 4);
    assert_eq!(agg.telemetry.boundary_pruned, 6);
    assert_eq!(agg.telemetry.math_interruptions, 2);
    assert_eq!(agg.completed_ranges, vec![u0, u1]);
    assert_eq!(
        agg.committed_trace_paths,
        vec![
            (0, "trace_0.jsonl".to_string()),
            (1, "trace_1.jsonl".to_string())
        ]
    );
    assert_eq!(
        agg.committed_sidecar_paths,
        vec![(1, "sidecar_1.jsonl".to_string())]
    );
    assert_eq!(agg.lattice_witnesses.len(), 1);
}
