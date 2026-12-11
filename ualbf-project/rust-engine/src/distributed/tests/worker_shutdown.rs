use super::*;

#[test]
fn test_worker_signal_sends_release_work_without_retry_penalty() {
    // Part A: Controller handles Message::ReleaseWork by re-queueing immediately without retry_counts increment.
    let tmp = TempTestDir::new("ctrl_release_work");
    let checkpoint = tmp.path_str("test_ctrl_release_work.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let cfg = test_handshake_config();
    let token = "release-token";
    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let u0_clone = u0.clone();
    let checkpoint_clone = checkpoint.clone();

    let ctrl_handle = thread::spawn(move || {
        run_controller_with_shutdown(
            &addr_clone,
            vec![u0_clone],
            &checkpoint_clone,
            &ctrl_cfg,
            token,
            Arc::new(std::sync::atomic::AtomicBool::new(false)),
            Duration::from_secs(5),
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Worker 1 takes u0, stages a trace chunk, then cleanly releases it.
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
            lines: vec![r#"{"aborted":true}"#.to_string()],
        },
    )
    .unwrap();
    let staged_attempt1 = staged_trace_path(
        &staging_dir_for_checkpoint(&checkpoint),
        a1.work_unit_id,
        a1.attempt_id,
    );
    let wait_trace = Instant::now();
    while !staged_attempt1.exists() {
        assert!(wait_trace.elapsed() < Duration::from_secs(2));
        thread::sleep(Duration::from_millis(5));
    }

    send_message(
        &m1,
        &Message::ReleaseWork {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
        },
    )
    .unwrap();
    drop(r1);
    drop(m1);

    // Worker 2 immediately receives the released unit without waiting for heartbeat timeout.
    let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);
    let mut a2 = None;
    let wait_requeue = Instant::now();
    while wait_requeue.elapsed() < Duration::from_secs(2) {
        send_message(&m2, &Message::RequestWork).unwrap();
        match recv_message(&mut r2).unwrap() {
            Message::WorkUnit(Some(a)) => {
                a2 = Some(a);
                break;
            }
            Message::WorkUnit(None) | Message::WaitForWork { .. } => {
                thread::sleep(Duration::from_millis(10));
            }
            other => panic!("Unexpected reply: {:?}", other),
        }
    }
    let a2 = a2.expect("Released unit must be immediately re-queued");
    assert_eq!(a2.range, u0);
    assert!(
        !staged_attempt1.exists(),
        "Staged trace from released attempt must be discarded"
    );

    send_message(
        &m2,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 12,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a2.range,
        }),
    )
    .unwrap();

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.is_complete);
    assert!(
        ctrl_out.interruption_diagnostics.is_empty(),
        "Clean ReleaseWork must not record unexpected disconnect diagnostics"
    );
    let schema: CheckpointSchema =
        serde_json::from_str(&fs::read_to_string(&checkpoint).unwrap()).unwrap();
    assert!(
        schema.retries.is_empty(),
        "Clean ReleaseWork must not increment retry_counts"
    );

    cleanup_staging_dir(&ctrl_out.staging_dir);

    // Part B: run_worker_with_policy sends Message::ReleaseWork when signaled during unit execution.
    let mock_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let mock_addr = mock_listener.local_addr().unwrap().to_string();
    let worker_shutdown = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let trigger_shutdown = Arc::clone(&worker_shutdown);
    let mock_cfg = cfg.clone();

    let server_handle = thread::spawn(move || {
        let (mut stream, _) = mock_listener.accept().unwrap();
        mock_controller_handshake(&mut stream, token, &mock_cfg).unwrap();
        let req: Message = recv_message(&mut stream).unwrap();
        assert!(matches!(req, Message::RequestWork));
        // Arm shutdown right before sending the assignment so the worker aborts and releases it.
        trigger_shutdown.store(true, Ordering::SeqCst);
        write_framed_msg(
            &mut stream,
            &Message::WorkUnit(Some(WorkAssignment {
                work_unit_id: 7,
                attempt_id: 99,
                range: u0,
            })),
        )
        .unwrap();

        let msg: Message = recv_message(&mut stream).unwrap();
        match msg {
            Message::ReleaseWork {
                work_unit_id,
                attempt_id,
            } => {
                assert_eq!(work_unit_id, 7);
                assert_eq!(attempt_id, 99);
            }
            other => panic!("Expected Message::ReleaseWork, got {:?}", other),
        }
    });

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let res = run_in_rayon_pool(1, || {
        run_worker_with_policy(
            &mock_addr,
            &ctx,
            &ctx,
            &fixture.threshold,
            &fixture.target_min,
            &fixture.target_bound,
            &fixture.illegal_valuations,
            &cfg,
            token,
            ReconnectPolicy::default(),
            &worker_shutdown,
        )
    });
    server_handle.join().unwrap();

    let out = res.expect("Signaled worker should return Ok with interrupted_by_signal=true");
    assert!(out.interrupted_by_signal);
    assert!(out.explored_ranges.is_empty());
}

#[test]
fn test_worker_signal_aborts_reconnect_backoff_sleep() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let cfg = test_handshake_config();
    let policy = ReconnectPolicy {
        initial_backoff: Duration::from_secs(10),
        max_backoff: Duration::from_secs(30),
        max_consecutive_failures: 5,
    };
    let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let trigger = Arc::clone(&shutdown_flag);
    let trigger_handle = thread::spawn(move || {
        thread::sleep(Duration::from_millis(60));
        trigger.store(true, Ordering::SeqCst);
    });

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
            "token",
            policy,
            &shutdown_flag,
        )
    });
    let elapsed = start.elapsed();
    trigger_handle.join().unwrap();

    let out = res.expect("Signaled worker during backoff should exit cleanly as interrupted");
    assert!(out.interrupted_by_signal);
    assert!(
        elapsed < Duration::from_secs(2),
        "Signal must abort reconnect backoff sleep promptly, elapsed {:?}",
        elapsed
    );
}

#[test]
fn test_controller_signal_shutdown_flushes_checkpoint_and_preserves_staging() {
    let checkpoint =
        std::env::temp_dir().join(format!("ualbf_ctrl_sigint_{}.json", std::process::id()));
    let checkpoint_str = checkpoint.to_string_lossy().to_string();
    let staging = staging_dir_for_checkpoint(&checkpoint_str);
    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "sig-ctrl-token";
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

    let shutdown = Arc::new(AtomicBool::new(false));
    let ctrl_shutdown = Arc::clone(&shutdown);
    let addr_clone = addr.clone();
    let ckpt_clone = checkpoint_str.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt_clone,
            no_resume: false,
        };
        run_controller_with_config(
            &addr_clone,
            vec![u0, u1],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &ctrl_shutdown,
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Worker completes 1 of 2 units, then controller receives shutdown signal
    let (mut reader, mutex) = connect_and_handshake(&addr, token, &cfg);
    send_message(&mutex, &Message::RequestWork).unwrap();
    let a = match recv_message(&mut reader).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
        &mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 22,
            ap: 2,
            rp: 1,
            bp: 0,
            math_interruptions: 0,
            range: a.range,
        }),
    )
    .unwrap();
    thread::sleep(Duration::from_millis(50));

    shutdown.store(true, Ordering::Release);

    let out = ctrl_handle.join().unwrap().unwrap();
    assert!(out.interrupted_by_signal);
    assert!(!out.is_complete);
    assert_eq!(out.completed_work_units, 1);
    assert_eq!(out.total_work_units, 2);
    assert!(
        checkpoint.exists(),
        "checkpoint file must be flushed and preserved on signal"
    );
    assert!(
        staging.exists(),
        "staging directory must be preserved on signal"
    );

    let saved: CheckpointSchema =
        serde_json::from_str(&fs::read_to_string(&checkpoint).unwrap()).unwrap();
    assert_eq!(saved.completed.len(), 1);
    assert_eq!(saved.pending.len(), 1);

    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);
}

#[test]
fn test_worker_signal_shutdown_during_backoff_and_mid_unit() {
    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let cfg = test_handshake_config();

    // Case 1: Signaled during reconnect backoff against unreachable controller
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let shutdown = Arc::new(AtomicBool::new(false));
        let trigger = Arc::clone(&shutdown);
        let setter = thread::spawn(move || {
            thread::sleep(Duration::from_millis(60));
            trigger.store(true, Ordering::Release);
        });

        let policy = ReconnectPolicy {
            initial_backoff: Duration::from_secs(5),
            max_backoff: Duration::from_secs(30),
            max_consecutive_failures: 10,
        };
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
                "tok",
                policy,
                &shutdown,
            )
        });
        setter.join().unwrap();

        let out = res.expect("signal during backoff should exit cleanly with interrupted flag");
        assert!(out.interrupted_by_signal);
        assert!(
            start.elapsed() < Duration::from_secs(2),
            "worker must wake promptly from backoff sleep on signal"
        );
    }

    // Case 2: Signaled while holding a work unit — must skip DFSComplete and close socket cleanly
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let token = "worker-sig-token";
        let range_0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![0],
            end_bound: vec![1],
        };
        let shutdown = Arc::new(AtomicBool::new(false));
        let server_shutdown = Arc::clone(&shutdown);
        let server_cfg = cfg.clone();
        let server_handle = thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));

            // Set shutdown flag right as the unit is dispatched so explore_prefix_with_shutdown
            // halts immediately and worker skips DFSComplete.
            server_shutdown.store(true, Ordering::Release);
            write_framed_msg(
                &mut stream,
                &Message::WorkUnit(Some(WorkAssignment {
                    work_unit_id: 0,
                    attempt_id: 1,
                    range: range_0,
                })),
            )
            .unwrap();

            // Verify worker disconnects cleanly without sending DFSComplete.
            loop {
                match recv_message::<_, Message>(&mut stream) {
                    Ok(Message::Event(crate::events::SearchEvent::DFSComplete { .. })) => {
                        panic!("interrupted worker must NOT send DFSComplete");
                    }
                    Ok(_) => continue,
                    Err(_) => break,
                }
            }
        });

        let policy = ReconnectPolicy {
            initial_backoff: Duration::from_millis(15),
            max_backoff: Duration::from_millis(60),
            max_consecutive_failures: 3,
        };
        let out = run_in_rayon_pool(1, || {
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
                &shutdown,
            )
        })
        .expect("signaled worker should return Ok with interrupted_by_signal=true");
        server_handle.join().unwrap();

        assert!(out.interrupted_by_signal);
        assert!(
            out.explored_ranges.is_empty(),
            "interrupted work unit must not be recorded as explored"
        );
    }
}
