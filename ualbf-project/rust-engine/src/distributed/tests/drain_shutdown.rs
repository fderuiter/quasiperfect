use super::*;

#[test]
fn test_controller_drain_allows_active_worker_to_finish_and_idle_worker_exits_cleanly() {
    let tmp = TempTestDir::new("ctrl_drain_complete");
    let checkpoint = tmp.path_str("test_ctrl_drain_complete.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };

    let cfg = test_handshake_config();
    let token = "drain-complete-token";
    let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let ctrl_shutdown = Arc::clone(&shutdown_flag);
    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = vec![u0.clone(), u1.clone()];
    let checkpoint_clone = checkpoint.clone();

    let ctrl_handle = thread::spawn(move || {
        run_controller_with_shutdown(
            &addr_clone,
            ctrl_units,
            &checkpoint_clone,
            &ctrl_cfg,
            token,
            ctrl_shutdown,
            Duration::from_secs(5),
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Worker 1 takes one unit and stays active; Worker 2 connects and stays idle.
    let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
    let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);

    send_message(&m1, &Message::RequestWork).unwrap();
    let a1 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit for worker 1, got {:?}", other),
    };
    send_message(
        &m1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 0,
            lines: vec![r#"{"step":1}"#.to_string()],
        },
    )
    .unwrap();

    // Trigger first stop signal -> controller enters Draining mode.
    shutdown_flag.store(true, Ordering::SeqCst);
    let wait_start = Instant::now();
    while shutdown_flag.load(Ordering::SeqCst) {
        assert!(
            wait_start.elapsed() < Duration::from_secs(2),
            "Controller did not consume stop signal in time"
        );
        thread::sleep(Duration::from_millis(5));
    }

    // Idle Worker 2 requests work while draining -> must receive WorkUnit(None) cleanly.
    send_message(&m2, &Message::RequestWork).unwrap();
    match recv_message(&mut r2).unwrap() {
        Message::WorkUnit(None) => {}
        other => panic!("Expected WorkUnit(None) while draining, got {:?}", other),
    }

    // Active Worker 1 finishes its unit within drain timeout.
    send_message(
        &m1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 42,
            ap: 3,
            rp: 1,
            bp: 0,
            math_interruptions: 0,
            range: a1.range.clone(),
        }),
    )
    .unwrap();

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.interrupted_by_signal);
    assert!(!ctrl_out.is_complete);
    assert_eq!(ctrl_out.completed_ranges, vec![a1.range.clone()]);
    assert_eq!(ctrl_out.telemetry.total_branches, 42);

    // Verify atomic checkpoint flushed cleanly with 1 completed, 1 pending, 0 active.
    let content = fs::read_to_string(&checkpoint).unwrap();
    let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
    assert!(schema.active.is_empty());
    assert_eq!(schema.completed, vec![a1.range.clone()]);
    assert_eq!(schema.pending.len(), 1);
    assert_ne!(schema.pending[0], a1.range);
    assert_eq!(schema.committed_units.len(), 1);
    assert!(
        Path::new(schema.committed_units[0].trace_path.as_ref().unwrap()).exists(),
        "Committed trace file must be preserved for resume"
    );

    cleanup_staging_dir(&ctrl_out.staging_dir);
}

#[test]
fn test_controller_drain_timeout_requeues_active_unit_discards_staged_and_resumes() {
    let tmp = TempTestDir::new("ctrl_drain_timeout");
    let checkpoint = tmp.path_str("test_ctrl_drain_timeout.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };

    let cfg = test_handshake_config();
    let token = "drain-timeout-token";
    let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let ctrl_shutdown = Arc::clone(&shutdown_flag);
    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = vec![u0.clone(), u1.clone()];
    let checkpoint_clone = checkpoint.clone();

    let ctrl_handle = thread::spawn(move || {
        run_controller_with_shutdown(
            &addr_clone,
            ctrl_units,
            &checkpoint_clone,
            &ctrl_cfg,
            token,
            ctrl_shutdown,
            Duration::from_millis(150),
        )
    });
    thread::sleep(Duration::from_millis(50));

    let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
    // Complete first unit cleanly with a trace chunk.
    send_message(&m1, &Message::RequestWork).unwrap();
    let a1 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected first WorkUnit, got {:?}", other),
    };
    send_message(
        &m1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 0,
            lines: vec![r#"{"committed":true}"#.to_string()],
        },
    )
    .unwrap();
    send_message(
        &m1,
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

    // Take second unit, write a staged trace chunk, then stall past drain timeout.
    send_message(&m1, &Message::RequestWork).unwrap();
    let a2 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected second WorkUnit, got {:?}", other),
    };
    send_message(
        &m1,
        &Message::TraceChunk {
            work_unit_id: a2.work_unit_id,
            attempt_id: a2.attempt_id,
            seq: 0,
            lines: vec![r#"{"uncommitted":true}"#.to_string()],
        },
    )
    .unwrap();

    let staged_u2 = staged_trace_path(
        &staging_dir_for_checkpoint(&checkpoint),
        a2.work_unit_id,
        a2.attempt_id,
    );
    let wait_trace = Instant::now();
    while !staged_u2.exists() {
        assert!(
            wait_trace.elapsed() < Duration::from_secs(2),
            "Staged trace file for active attempt should be created"
        );
        thread::sleep(Duration::from_millis(5));
    }

    // Trigger stop signal; worker stalls so drain timeout expires.
    shutdown_flag.store(true, Ordering::SeqCst);
    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    drop(r1);
    drop(m1);

    assert!(ctrl_out.interrupted_by_signal);
    assert!(!ctrl_out.is_complete);
    assert_eq!(ctrl_out.completed_ranges, vec![a1.range.clone()]);
    assert!(
        !staged_u2.exists(),
        "Unfinished staged trace file must be removed on drain timeout"
    );

    // Verify checkpoint has unfinished unit re-queued into pending and active empty.
    let schema: CheckpointSchema =
        serde_json::from_str(&fs::read_to_string(&checkpoint).unwrap()).unwrap();
    assert!(schema.active.is_empty());
    assert_eq!(schema.pending, vec![a2.range.clone()]);
    assert_eq!(schema.completed, vec![a1.range.clone()]);

    // Resume controller from checkpoint and verify only the unfinished unit is assigned.
    let listener2 = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr2 = listener2.local_addr().unwrap().to_string();
    drop(listener2);
    let addr2_clone = addr2.clone();
    let cfg2 = cfg.clone();
    let checkpoint_clone2 = checkpoint.clone();
    let ctrl_handle2 = thread::spawn(move || {
        run_controller_with_shutdown(
            &addr2_clone,
            vec![u0, u1],
            &checkpoint_clone2,
            &cfg2,
            token,
            Arc::new(std::sync::atomic::AtomicBool::new(false)),
            Duration::from_secs(5),
        )
    });
    thread::sleep(Duration::from_millis(50));

    let (mut r2, m2) = connect_and_handshake(&addr2, token, &cfg);
    send_message(&m2, &Message::RequestWork).unwrap();
    let resumed = match recv_message(&mut r2).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected resumed WorkUnit, got {:?}", other),
    };
    assert_eq!(resumed.range, a2.range);
    send_message(
        &m2,
        &Message::TraceChunk {
            work_unit_id: resumed.work_unit_id,
            attempt_id: resumed.attempt_id,
            seq: 0,
            lines: vec![r#"{"resumed":true}"#.to_string()],
        },
    )
    .unwrap();
    send_message(
        &m2,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 20,
            ap: 2,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: resumed.range,
        }),
    )
    .unwrap();

    let ctrl_out2 = ctrl_handle2.join().unwrap().unwrap();
    assert!(ctrl_out2.is_complete);
    assert!(!ctrl_out2.interrupted_by_signal);
    assert_eq!(ctrl_out2.completed_ranges.len(), 2);
    assert_eq!(ctrl_out2.telemetry.total_branches, 30);
    assert_eq!(ctrl_out2.committed_trace_paths.len(), 2);

    cleanup_staging_dir(&ctrl_out2.staging_dir);
}

#[test]
fn test_controller_second_signal_aborts_drain_immediately() {
    let tmp = TempTestDir::new("ctrl_second_signal");
    let checkpoint = tmp.path_str("test_ctrl_second_signal.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let cfg = test_handshake_config();
    let token = "second-signal-token";
    let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let ctrl_shutdown = Arc::clone(&shutdown_flag);
    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let u0_clone = u0.clone();
    let checkpoint_clone = checkpoint.clone();

    // Long drain timeout (30s) proves the second signal aborted drain immediately.
    let ctrl_handle = thread::spawn(move || {
        run_controller_with_shutdown(
            &addr_clone,
            vec![u0_clone],
            &checkpoint_clone,
            &ctrl_cfg,
            token,
            ctrl_shutdown,
            Duration::from_secs(30),
        )
    });
    thread::sleep(Duration::from_millis(50));

    let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
    send_message(&m1, &Message::RequestWork).unwrap();
    let a1 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
        &m1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 0,
            lines: vec![r#"{"partial":true}"#.to_string()],
        },
    )
    .unwrap();

    let staged = staged_trace_path(
        &staging_dir_for_checkpoint(&checkpoint),
        a1.work_unit_id,
        a1.attempt_id,
    );
    let wait_trace = Instant::now();
    while !staged.exists() {
        assert!(wait_trace.elapsed() < Duration::from_secs(2));
        thread::sleep(Duration::from_millis(5));
    }

    // First signal enters drain mode.
    shutdown_flag.store(true, Ordering::SeqCst);
    let wait_drain = Instant::now();
    while shutdown_flag.load(Ordering::SeqCst) {
        assert!(wait_drain.elapsed() < Duration::from_secs(2));
        thread::sleep(Duration::from_millis(5));
    }

    // Second signal aborts drain wait immediately.
    let abort_start = Instant::now();
    shutdown_flag.store(true, Ordering::SeqCst);
    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    let abort_elapsed = abort_start.elapsed();
    drop(r1);
    drop(m1);

    assert!(
        abort_elapsed < Duration::from_secs(2),
        "Second signal must abort drain immediately (elapsed {:?})",
        abort_elapsed
    );
    assert!(ctrl_out.interrupted_by_signal);
    assert!(!ctrl_out.is_complete);
    assert!(!staged.exists());

    let schema: CheckpointSchema =
        serde_json::from_str(&fs::read_to_string(&checkpoint).unwrap()).unwrap();
    assert!(schema.active.is_empty());
    assert_eq!(schema.pending, vec![u0]);
    assert!(schema.completed.is_empty());

    cleanup_staging_dir(&ctrl_out.staging_dir);
}

#[test]
fn test_controller_draining_rejects_new_connection_and_reconnecting_worker_exits_cleanly() {
    let tmp = TempTestDir::new("ctrl_drain_reject_new");
    let checkpoint = tmp.path_str("test_ctrl_drain_reject_new.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let cfg = test_handshake_config();
    let token = "drain-reject-token";
    let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let ctrl_shutdown = Arc::clone(&shutdown_flag);
    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let checkpoint_clone = checkpoint.clone();

    let ctrl_handle = thread::spawn(move || {
        run_controller_with_shutdown(
            &addr_clone,
            vec![u0],
            &checkpoint_clone,
            &ctrl_cfg,
            token,
            ctrl_shutdown,
            Duration::from_secs(5),
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Active worker holds u0 so controller stays in Draining state.
    let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
    send_message(&m1, &Message::RequestWork).unwrap();
    let a1 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };

    shutdown_flag.store(true, Ordering::SeqCst);
    let wait_drain = Instant::now();
    while shutdown_flag.load(Ordering::SeqCst) {
        assert!(wait_drain.elapsed() < Duration::from_secs(2));
        thread::sleep(Duration::from_millis(5));
    }

    // 1. Raw unauthenticated connection gets HelloAck with drain reason.
    {
        let client = TcpStream::connect(&addr).unwrap();
        let mut reader = client.try_clone().unwrap();
        let stream_mutex = Arc::new(Mutex::new(client));
        let err = perform_worker_handshake(&mut reader, &stream_mutex, "any-token", &cfg)
            .expect_err("Draining controller must reject new handshake");
        assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
        assert!(
            err.to_string().to_lowercase().contains("draining"),
            "Expected drain reason in HelloAck, got: {}",
            err
        );
    }

    // 2. Reconnecting worker exits cleanly (Ok, interrupted_by_signal=false) without ReconnectPolicy retries.
    {
        let fixture = minimal_worker_fixture();
        let ctx = fixture.partition_ctx();
        let policy = ReconnectPolicy {
            initial_backoff: Duration::from_secs(5),
            max_backoff: Duration::from_secs(30),
            max_consecutive_failures: 10,
        };
        let worker_shutdown = std::sync::atomic::AtomicBool::new(false);
        let start = Instant::now();
        let res = run_in_rayon_pool(1, || {
            run_worker_with_policy(
                &addr,
                &ctx,
                &ctx,
                &fixture.threshold,
                &fixture.target_min,
                &fixture.target_bound,
                &fixture.illegal_valuations,
                &cfg,
                token,
                policy,
                &worker_shutdown,
            )
        });
        let elapsed = start.elapsed();
        let out = res.expect("Worker connecting to draining controller should exit cleanly");
        assert!(!out.interrupted_by_signal);
        assert!(
            elapsed < Duration::from_secs(2),
            "Worker must not sleep in ReconnectPolicy retries on drain, elapsed {:?}",
            elapsed
        );
    }

    // Finish active unit so controller exits cleanly.
    send_message(
        &m1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 5,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a1.range,
        }),
    )
    .unwrap();

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.interrupted_by_signal);

    cleanup_staging_dir(&ctrl_out.staging_dir);
}
