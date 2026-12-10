use super::*;

#[test]
fn test_controller_trace_chunk_sequence_gap_taints_attempt_and_requeues() {
    let tmp = TempTestDir::new("trace_seq_gap");
    let ckpt = tmp.path().join("ckpt.json").to_string_lossy().to_string();
    let staging_dir = staging_dir_for_checkpoint(&ckpt);
    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let cfg = HandshakeConfig::default_from_policy();
    let token = "seq-gap-token";

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let addr_c = addr.clone();
    let ckpt_c = ckpt.clone();
    let cfg_c = cfg.clone();
    let unit_c = unit.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt_c,
            no_resume: true,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(&addr_c, vec![unit_c], &ckpt_cfg, &cfg_c, token, &shutdown)
    });
    thread::sleep(Duration::from_millis(50));

    // Attempt 1: send seq 0, then skip seq 1 and send seq 2, then send DFSComplete.
    // Controller must taint the attempt, discard staged trace, reject DFSComplete, and re-queue.
    let (mut r1, w1) = connect_and_handshake(&addr, token, &cfg);
    send_message(&w1, &Message::RequestWork).unwrap();
    let a1 = match recv_message::<_, Message>(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
        &w1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 0,
            lines: vec!["{\"step\":0}".to_string()],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 2,
            lines: vec!["{\"step\":2}".to_string()],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 10,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a1.range.clone(),
        }),
    )
    .unwrap();

    // Attempt 2: request work again; controller must have re-queued the unit!
    send_message(&w1, &Message::RequestWork).unwrap();
    let a2 = match recv_message::<_, Message>(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!(
            "Expected re-queued WorkUnit after sequence gap, got {:?}",
            other
        ),
    };
    assert_eq!(a2.range, unit);
    assert_ne!(a2.attempt_id, a1.attempt_id);
    assert!(
        !staged_trace_path(&staging_dir, a1.work_unit_id, a1.attempt_id).exists(),
        "Tainted staged trace file must be discarded"
    );

    // Complete attempt 2 cleanly with contiguous seq 0.
    send_message(
        &w1,
        &Message::TraceChunk {
            work_unit_id: a2.work_unit_id,
            attempt_id: a2.attempt_id,
            seq: 0,
            lines: vec!["{\"step\":\"clean\"}".to_string()],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 42,
            ap: 2,
            rp: 1,
            bp: 0,
            math_interruptions: 0,
            range: a2.range.clone(),
        }),
    )
    .unwrap();

    let out = ctrl_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.telemetry.total_branches, 42);
    assert_eq!(out.committed_trace_paths.len(), 1);
    let trace_content = fs::read_to_string(&out.committed_trace_paths[0].1).unwrap();
    assert_eq!(trace_content.trim(), "{\"step\":\"clean\"}");
}

#[test]
fn test_controller_trace_staging_open_failure_taints_attempt_and_requeues() {
    let tmp = TempTestDir::new("trace_open_fail");
    let ckpt = tmp.path().join("ckpt.json").to_string_lossy().to_string();
    let staging_dir = staging_dir_for_checkpoint(&ckpt);
    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![7],
    };
    let cfg = HandshakeConfig::default_from_policy();
    let token = "open-fail-token";

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let addr_c = addr.clone();
    let ckpt_c = ckpt.clone();
    let cfg_c = cfg.clone();
    let unit_c = unit.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt_c,
            no_resume: true,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(&addr_c, vec![unit_c], &ckpt_cfg, &cfg_c, token, &shutdown)
    });
    thread::sleep(Duration::from_millis(50));

    let (mut r1, w1) = connect_and_handshake(&addr, token, &cfg);
    send_message(&w1, &Message::RequestWork).unwrap();
    let a1 = match recv_message::<_, Message>(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };

    // Inject open failure by creating a directory at the exact staged trace path for attempt 1.
    let blocking_dir = staged_trace_path(&staging_dir, a1.work_unit_id, a1.attempt_id);
    fs::create_dir_all(&blocking_dir).unwrap();

    send_message(
        &w1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 0,
            lines: vec!["{\"step\":\"blocked\"}".to_string()],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 5,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a1.range.clone(),
        }),
    )
    .unwrap();

    // Controller must reject DFSComplete and re-queue the unit.
    send_message(&w1, &Message::RequestWork).unwrap();
    let a2 = match recv_message::<_, Message>(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!(
            "Expected re-queued WorkUnit after staging open failure, got {:?}",
            other
        ),
    };
    assert_eq!(a2.range, unit);
    assert_ne!(a2.attempt_id, a1.attempt_id);

    // Clean up blocking directory and complete attempt 2 cleanly.
    let _ = fs::remove_dir_all(&blocking_dir);
    send_message(
        &w1,
        &Message::TraceChunk {
            work_unit_id: a2.work_unit_id,
            attempt_id: a2.attempt_id,
            seq: 0,
            lines: vec!["{\"step\":\"recovered\"}".to_string()],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 19,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a2.range.clone(),
        }),
    )
    .unwrap();

    let out = ctrl_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.telemetry.total_branches, 19);
    assert_eq!(out.committed_trace_paths.len(), 1);
    let trace_content = fs::read_to_string(&out.committed_trace_paths[0].1).unwrap();
    assert_eq!(trace_content.trim(), "{\"step\":\"recovered\"}");
}

#[test]
fn test_controller_promotion_failure_cleans_partial_artifacts_and_requeues() {
    let tmp = TempTestDir::new("promotion_fail");
    let staging_dir = tmp.path().join("staging");
    fs::create_dir_all(&staging_dir).unwrap();

    // Case 1: Trace rename failure (non-empty directory at committed_trace_path)
    let staged_traces: Mutex<StagedTraceMap> = Mutex::new(HashMap::new());
    let staged_witnesses: Mutex<HashMap<(usize, u64), StagedAttemptWitnesses>> =
        Mutex::new(HashMap::new());
    let staged_sidecars: Mutex<StagedSidecarMap> = Mutex::new(HashMap::new());

    let staged_trace = staged_trace_path(&staging_dir, 0, 1);
    fs::write(&staged_trace, "{\"node\":1}\n").unwrap();
    let blocked_trace_dst = committed_trace_path(&staging_dir, 0);
    fs::create_dir_all(&blocked_trace_dst).unwrap();
    fs::write(blocked_trace_dst.join("blocker"), "x").unwrap();

    let res = promote_unit_artifacts(
        &staging_dir,
        0,
        1,
        &staged_traces,
        &staged_witnesses,
        &staged_sidecars,
    );
    assert!(
        res.is_err(),
        "Trace rename failure must return Err instead of silently committing None"
    );
    fs::remove_dir_all(&blocked_trace_dst).unwrap();

    // Case 2: Witness write failure after trace was promoted must roll back promoted trace and remove temp file
    staged_witnesses.lock().unwrap().insert(
        (0, 2),
        StagedAttemptWitnesses {
            lattice_witnesses: vec![serde_json::json!({"ok": true})],
            compositeness_witnesses: vec![],
        },
    );
    let staged_trace_2 = staged_trace_path(&staging_dir, 0, 2);
    fs::write(&staged_trace_2, "{\"node\":2}\n").unwrap();
    let blocked_witness_dst = committed_witnesses_path(&staging_dir, 0);
    fs::create_dir_all(&blocked_witness_dst).unwrap();
    fs::write(blocked_witness_dst.join("blocker"), "x").unwrap();

    let res2 = promote_unit_artifacts(
        &staging_dir,
        0,
        2,
        &staged_traces,
        &staged_witnesses,
        &staged_sidecars,
    );
    assert!(
        res2.is_err(),
        "Witness promotion failure must return Err instead of silently committing None"
    );
    assert!(
        !committed_trace_path(&staging_dir, 0).exists(),
        "Already-promoted trace file must be cleaned up when witness promotion fails"
    );
    let witness_tmp = PathBuf::from(format!(
        "{}.attempt_2.tmp",
        blocked_witness_dst.to_string_lossy()
    ));
    assert!(
        !witness_tmp.exists(),
        "Attempt-scoped witness .tmp file must be cleaned up on promotion failure"
    );
    fs::remove_dir_all(&blocked_witness_dst).unwrap();
}

#[test]
fn test_concurrent_dfs_complete_attempt_scoped_tmp_commits_once_cleanly() {
    let tmp = TempTestDir::new("concurrent_commit");
    let ckpt = tmp.path().join("ckpt.json").to_string_lossy().to_string();
    let staging_dir = staging_dir_for_checkpoint(&ckpt);
    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![11],
    };
    let cfg = HandshakeConfig::default_from_policy();
    let token = "concurrent-commit-token";

    // 1) Concurrent write_witnesses_atomic & write_sidecar_records_atomic across 8 threads with distinct attempt_ids
    let barrier = Arc::new(std::sync::Barrier::new(8));
    let mut handles = Vec::new();
    fs::create_dir_all(&staging_dir).unwrap();
    for attempt in 1..=8u64 {
        let b = Arc::clone(&barrier);
        let dir = staging_dir.clone();
        handles.push(thread::spawn(move || {
            let w_dst = committed_witnesses_path(&dir, 99);
            let s_dst = committed_sidecar_path(&dir, 99);
            let witnesses = StagedAttemptWitnesses {
                lattice_witnesses: vec![serde_json::json!({"attempt": attempt})],
                compositeness_witnesses: vec![],
            };
            let rec = crate::sidecar_resolver::UnresolvedCandidateRecord {
                n_l: format!("{}", attempt),
                z: "49".to_string(),
                required_s_r: "7".to_string(),
                reason: format!("attempt_{}", attempt),
            };
            b.wait();
            write_witnesses_atomic(&w_dst, attempt, &witnesses).unwrap();
            write_sidecar_records_atomic(&s_dst, attempt, &[rec]).unwrap();
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    let w_bytes = fs::read(committed_witnesses_path(&staging_dir, 99)).unwrap();
    let parsed_w: StagedAttemptWitnesses = serde_json::from_slice(&w_bytes).unwrap();
    assert_eq!(parsed_w.lattice_witnesses.len(), 1);
    let s_content = fs::read_to_string(committed_sidecar_path(&staging_dir, 99)).unwrap();
    assert_eq!(s_content.lines().count(), 1);
    let leftover_tmps: Vec<_> = fs::read_dir(&staging_dir)
        .unwrap()
        .flatten()
        .filter(|e| e.file_name().to_string_lossy().ends_with(".tmp"))
        .collect();
    assert!(leftover_tmps.is_empty(), "No .tmp files should remain");

    // 2) End-to-end controller commit with trace + witnesses
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let addr_c = addr.clone();
    let ckpt_c = ckpt.clone();
    let cfg_c = cfg.clone();
    let unit_c = unit.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt_c,
            no_resume: true,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(&addr_c, vec![unit_c], &ckpt_cfg, &cfg_c, token, &shutdown)
    });
    thread::sleep(Duration::from_millis(50));

    let (mut r1, w1) = connect_and_handshake(&addr, token, &cfg);
    send_message(&w1, &Message::RequestWork).unwrap();
    let a1 = match recv_message::<_, Message>(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
        &w1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 0,
            lines: vec!["{\"ok\":true}".to_string()],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::WitnessBatch {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            lattice_witnesses: vec![serde_json::json!({"w": 1})],
            compositeness_witnesses: vec![],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 7,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a1.range,
        }),
    )
    .unwrap();

    let out = ctrl_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.lattice_witnesses.len(), 1);
}

#[test]
fn test_merge_committed_traces_fails_closed_with_not_found() {
    let tmp = TempTestDir::new("merge_missing_trace");
    let present = tmp.path().join("committed_unit_0.jsonl");
    let missing = tmp.path().join("committed_unit_1.jsonl");
    let output = tmp.path().join("merged.jsonl");
    fs::write(&present, "{\"a\":1}\n").unwrap();

    let err = merge_committed_traces(
        &[
            (0, present.to_string_lossy().to_string()),
            (1, missing.to_string_lossy().to_string()),
        ],
        output.to_str().unwrap(),
    )
    .expect_err("merge_committed_traces must fail closed when a committed trace is missing");
    assert_eq!(err.kind(), std::io::ErrorKind::NotFound);
    assert!(
        !output.exists(),
        "No merged trace output should be written on missing input"
    );
}

#[test]
fn test_aggregate_controller_output_fails_closed_on_missing_or_corrupt_witnesses() {
    let tmp = TempTestDir::new("aggregate_bad_witness");
    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let mut completed_set = HashSet::new();
    completed_set.insert(unit.clone());

    // Case 1: missing witness file
    let missing_wp = tmp.path().join("missing_witnesses.json");
    let mut committed_missing = HashMap::new();
    committed_missing.insert(
        unit.clone(),
        CommittedUnitArtifact {
            work_unit_id: 0,
            range: unit.clone(),
            telemetry: CommittedUnitTelemetry::default(),
            trace_path: None,
            witnesses_path: Some(missing_wp.to_string_lossy().to_string()),
            sidecar_path: None,
        },
    );
    let err_missing = aggregate_controller_output(
        &committed_missing,
        &completed_set,
        true,
        false,
        0,
        vec![],
        tmp.path().to_path_buf(),
        1,
    );
    assert!(
        matches!(
            err_missing,
            Err(ControllerError::ArtifactAggregationError(_))
        ),
        "Missing witness file must fail closed with ArtifactAggregationError"
    );

    // Case 2: corrupt JSON witness file
    let corrupt_wp = tmp.path().join("corrupt_witnesses.json");
    fs::write(&corrupt_wp, "{truncated json").unwrap();
    let mut committed_corrupt = HashMap::new();
    committed_corrupt.insert(
        unit.clone(),
        CommittedUnitArtifact {
            work_unit_id: 0,
            range: unit,
            telemetry: CommittedUnitTelemetry::default(),
            trace_path: None,
            witnesses_path: Some(corrupt_wp.to_string_lossy().to_string()),
            sidecar_path: None,
        },
    );
    let err_corrupt = aggregate_controller_output(
        &committed_corrupt,
        &completed_set,
        true,
        false,
        0,
        vec![],
        tmp.path().to_path_buf(),
        1,
    );
    assert!(
        matches!(
            err_corrupt,
            Err(ControllerError::ArtifactAggregationError(_))
        ),
        "Corrupt JSON witness file must fail closed with ArtifactAggregationError"
    );
}

#[test]
fn test_artifacts_staging_discard_promotion_rollback_and_legacy_aggregation() {
    let tmp = TempTestDir::new("artifacts_unit");
    let ckpt_path = tmp.path().join("run.json").to_string_lossy().to_string();
    let staging_dir = staging_dir_for_checkpoint(&ckpt_path);
    assert!(staging_dir.to_string_lossy().ends_with("run.json.staging"));
    fs::create_dir_all(&staging_dir).unwrap();

    // 1. discard_staged_attempt cleans up in-memory maps and on-disk trace + .tmp files
    let staged_traces: Mutex<StagedTraceMap> = Mutex::new(HashMap::new());
    let staged_witnesses: Mutex<HashMap<(usize, u64), StagedAttemptWitnesses>> =
        Mutex::new(HashMap::new());
    let staged_sidecars: Mutex<StagedSidecarMap> = Mutex::new(HashMap::new());

    let trace_file = staged_trace_path(&staging_dir, 4, 1);
    let f = fs::File::create(&trace_file).unwrap();
    staged_traces.lock().unwrap().insert(
        (4, 1),
        Arc::new(Mutex::new(StagedTraceState {
            writer: Some(std::io::BufWriter::new(f)),
            expected_seq: 1,
            has_written: true,
            failure: None,
        })),
    );
    let witness_tmp = PathBuf::from(format!(
        "{}.attempt_1.tmp",
        committed_witnesses_path(&staging_dir, 4).to_string_lossy()
    ));
    let sidecar_tmp = PathBuf::from(format!(
        "{}.attempt_1.tmp",
        committed_sidecar_path(&staging_dir, 4).to_string_lossy()
    ));
    fs::write(&witness_tmp, b"{}").unwrap();
    fs::write(&sidecar_tmp, b"{}").unwrap();
    staged_witnesses.lock().unwrap().insert(
        (4, 1),
        StagedAttemptWitnesses {
            lattice_witnesses: vec![serde_json::json!({"x": 1})],
            compositeness_witnesses: vec![],
        },
    );
    staged_sidecars.lock().unwrap().insert(
        (4, 1),
        vec![crate::sidecar_resolver::UnresolvedCandidateRecord {
            n_l: "9".to_string(),
            z: "49".to_string(),
            required_s_r: "7".to_string(),
            reason: "test".to_string(),
        }],
    );

    discard_staged_attempt(
        &staging_dir,
        &staged_traces,
        &staged_witnesses,
        &staged_sidecars,
        4,
        1,
    );
    assert!(!trace_file.exists());
    assert!(!witness_tmp.exists());
    assert!(!sidecar_tmp.exists());
    assert!(staged_traces.lock().unwrap().is_empty());
    assert!(staged_witnesses.lock().unwrap().is_empty());
    assert!(staged_sidecars.lock().unwrap().is_empty());

    // 2. promote_unit_artifacts with active BufWriter + witnesses + sidecar succeeds
    let trace_file_ok = staged_trace_path(&staging_dir, 5, 2);
    let mut bw = std::io::BufWriter::new(fs::File::create(&trace_file_ok).unwrap());
    bw.write_all(b"{\"line\":1}\n").unwrap();
    staged_traces.lock().unwrap().insert(
        (5, 2),
        Arc::new(Mutex::new(StagedTraceState {
            writer: Some(bw),
            expected_seq: 1,
            has_written: true,
            failure: None,
        })),
    );
    staged_witnesses.lock().unwrap().insert(
        (5, 2),
        StagedAttemptWitnesses {
            lattice_witnesses: vec![serde_json::json!({"ok": 5})],
            compositeness_witnesses: vec![],
        },
    );
    staged_sidecars.lock().unwrap().insert(
        (5, 2),
        vec![crate::sidecar_resolver::UnresolvedCandidateRecord {
            n_l: "25".to_string(),
            z: "49".to_string(),
            required_s_r: "7".to_string(),
            reason: "ok".to_string(),
        }],
    );
    let (tp, wp, sp) = promote_unit_artifacts(
        &staging_dir,
        5,
        2,
        &staged_traces,
        &staged_witnesses,
        &staged_sidecars,
    )
    .unwrap();
    assert!(tp.as_deref().is_some_and(|p| Path::new(p).exists()));
    assert!(wp.as_deref().is_some_and(|p| Path::new(p).exists()));
    assert!(sp.as_deref().is_some_and(|p| Path::new(p).exists()));

    // 3. promote_unit_artifacts with empty witnesses/sidecars returns (None, None, None)
    staged_witnesses
        .lock()
        .unwrap()
        .insert((6, 1), StagedAttemptWitnesses::default());
    staged_sidecars.lock().unwrap().insert((6, 1), vec![]);
    let empty_promoted = promote_unit_artifacts(
        &staging_dir,
        6,
        1,
        &staged_traces,
        &staged_witnesses,
        &staged_sidecars,
    )
    .unwrap();
    assert_eq!(empty_promoted, (None, None, None));

    // 4. Sidecar failure rolls back both promoted trace and promoted witnesses
    let trace_file_rb = staged_trace_path(&staging_dir, 7, 1);
    fs::write(&trace_file_rb, "{\"rb\":1}\n").unwrap();
    staged_witnesses.lock().unwrap().insert(
        (7, 1),
        StagedAttemptWitnesses {
            lattice_witnesses: vec![serde_json::json!({"rb": true})],
            compositeness_witnesses: vec![],
        },
    );
    staged_sidecars.lock().unwrap().insert(
        (7, 1),
        vec![crate::sidecar_resolver::UnresolvedCandidateRecord {
            n_l: "9".to_string(),
            z: "49".to_string(),
            required_s_r: "7".to_string(),
            reason: "rb".to_string(),
        }],
    );
    let blocked_sidecar = committed_sidecar_path(&staging_dir, 7);
    fs::create_dir_all(&blocked_sidecar).unwrap();
    fs::write(blocked_sidecar.join("blocker"), "x").unwrap();
    assert!(promote_unit_artifacts(
        &staging_dir,
        7,
        1,
        &staged_traces,
        &staged_witnesses,
        &staged_sidecars,
    )
    .is_err());
    assert!(!committed_trace_path(&staging_dir, 7).exists());
    assert!(!committed_witnesses_path(&staging_dir, 7).exists());

    // 5. aggregate_controller_output backfills legacy completed_set entries absent from committed_units
    let u_legacy = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![5],
        end_bound: vec![7],
    };
    let mut completed_set = HashSet::new();
    completed_set.insert(u_legacy.clone());
    let agg_out = aggregate_controller_output(
        &HashMap::new(),
        &completed_set,
        true,
        false,
        0,
        vec![],
        staging_dir.clone(),
        1,
    )
    .unwrap();
    assert_eq!(agg_out.completed_ranges, vec![u_legacy]);
    assert_eq!(agg_out.completed_work_units, 1);

    // 6. cleanup_staging_dir removes existing directory and is a no-op when absent
    let default_trace_state = StagedTraceState::default();
    assert!(default_trace_state.writer.is_none());
    cleanup_staging_dir(&staging_dir);
    assert!(!staging_dir.exists());
    cleanup_staging_dir(&staging_dir);
}
