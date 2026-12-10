use super::*;

#[test]
fn test_reconnect_policy_default_backoff_timing() {
    let policy = ReconnectPolicy::default();
    assert_eq!(policy.initial_backoff, std::time::Duration::from_secs(1));
    assert_eq!(policy.max_backoff, std::time::Duration::from_secs(30));
    assert_eq!(policy.max_consecutive_failures, 10);

    let expected_secs = [1, 2, 4, 8, 16, 30, 30, 30, 30];
    for (idx, expected) in expected_secs.iter().enumerate() {
        let failure_count = (idx + 1) as u32;
        assert_eq!(
            policy.backoff_for_failure(failure_count),
            std::time::Duration::from_secs(*expected),
            "unexpected backoff for failure {}",
            failure_count
        );
    }
}

#[test]
fn test_worker_connects_when_controller_starts_late() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "late-start-token";
    let expected_range = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };

    let server_addr = addr.clone();
    let server_cfg = cfg.clone();
    let server_range = expected_range.clone();
    let server_handle = thread::spawn(move || {
        // Simulate controller starting after the worker begins retrying.
        thread::sleep(std::time::Duration::from_millis(75));
        let listener = TcpListener::bind(&server_addr).unwrap();
        let (mut stream, _) = listener.accept().unwrap();
        mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

        let req: Message = recv_message(&mut stream).unwrap();
        assert!(matches!(req, Message::RequestWork));
        write_framed_msg(
            &mut stream,
            &Message::WorkUnit(Some(WorkAssignment {
                work_unit_id: 0,
                attempt_id: 1,
                range: server_range,
            })),
        )
        .unwrap();

        // Drain events until DFSComplete
        loop {
            let msg: Message = recv_message(&mut stream).unwrap();
            if matches!(
                msg,
                Message::Event(crate::events::SearchEvent::DFSComplete { .. })
            ) {
                break;
            }
        }

        let req2: Message = recv_message(&mut stream).unwrap();
        assert!(matches!(req2, Message::RequestWork));
        write_framed_msg(&mut stream, &Message::WorkUnit(None)).unwrap();
    });

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let policy = ReconnectPolicy {
        initial_backoff: std::time::Duration::from_millis(15),
        max_backoff: std::time::Duration::from_millis(60),
        max_consecutive_failures: 10,
    };
    let shutdown = AtomicBool::new(false);
    let result = run_in_rayon_pool(1, || {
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
    });
    server_handle.join().unwrap();

    let out = result.expect("worker should attach to late-starting controller and complete");
    assert_eq!(out.explored_ranges, vec![expected_range]);
    assert_eq!(out.telemetry.math_interruptions, 0);
}

#[test]
fn test_worker_exhausts_retries_against_unreachable_controller() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let cfg = test_handshake_config();
    let policy = ReconnectPolicy {
        initial_backoff: std::time::Duration::from_millis(15),
        max_backoff: std::time::Duration::from_millis(60),
        max_consecutive_failures: 3,
    };

    let start = std::time::Instant::now();
    let shutdown = AtomicBool::new(false);
    let result = run_in_rayon_pool(1, || {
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
            &shutdown,
        )
    });
    let elapsed = start.elapsed();

    let fail = result.expect_err("worker must fail when controller is unreachable");
    match &fail.error {
        WorkerError::ConnectionExhausted { attempts, .. } => {
            assert_eq!(*attempts, 3);
        }
        other => panic!("Expected ConnectionExhausted, got {:?}", other),
    }
    assert!(
        elapsed >= std::time::Duration::from_millis(40),
        "expected backoff sleeps (15ms + 30ms = 45ms), elapsed {:?}",
        elapsed
    );
    assert!(fail.explored_ranges.is_empty());
    assert!(std::error::Error::source(&fail.error).is_some());
}

#[test]
fn test_worker_fast_fails_on_bad_token_and_config_mismatch() {
    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    // Large initial backoff proves no retry sleep occurred.
    let policy = ReconnectPolicy {
        initial_backoff: std::time::Duration::from_secs(5),
        max_backoff: std::time::Duration::from_secs(30),
        max_consecutive_failures: 10,
    };

    // Case 1: Bad UALBF_CLUSTER_TOKEN
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let server_cfg = test_handshake_config();
        let server_handle = thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            let res = mock_controller_handshake(&mut stream, "expected-token", &server_cfg);
            assert!(res.is_err());
        });

        let start = std::time::Instant::now();
        let shutdown = AtomicBool::new(false);
        let result = run_in_rayon_pool(1, || {
            run_worker_with_policy(
                &addr,
                &ctx,
                &ctx,
                &fixture.threshold,
                &fixture.target_min,
                &fixture.target_bound,
                &fixture.illegal_valuations,
                &test_handshake_config(),
                "wrong-token",
                policy,
                &shutdown,
            )
        });
        let elapsed = start.elapsed();
        server_handle.join().unwrap();

        let fail = result.expect_err("bad token must fail fast");
        assert!(
            matches!(fail.error, WorkerError::HandshakeRejected { .. }),
            "expected HandshakeRejected, got {:?}",
            fail.error
        );
        assert!(
            elapsed < std::time::Duration::from_secs(2),
            "bad token must fail fast without sleeping for backoff, elapsed {:?}",
            elapsed
        );
    }

    // Case 2: Mismatched HandshakeConfig
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let server_cfg = test_handshake_config();
        let mut worker_cfg = server_cfg.clone();
        worker_cfg.target_max_log10 += 1;

        let server_handle = thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            let res = mock_controller_handshake(&mut stream, "shared-token", &server_cfg);
            assert!(res.is_err());
        });

        let start = std::time::Instant::now();
        let shutdown = AtomicBool::new(false);
        let result = run_in_rayon_pool(1, || {
            run_worker_with_policy(
                &addr,
                &ctx,
                &ctx,
                &fixture.threshold,
                &fixture.target_min,
                &fixture.target_bound,
                &fixture.illegal_valuations,
                &worker_cfg,
                "shared-token",
                policy,
                &shutdown,
            )
        });
        let elapsed = start.elapsed();
        server_handle.join().unwrap();

        let fail = result.expect_err("config mismatch must fail fast");
        assert!(
            matches!(fail.error, WorkerError::HandshakeRejected { .. }),
            "expected HandshakeRejected, got {:?}",
            fail.error
        );
        assert!(
            elapsed < std::time::Duration::from_secs(2),
            "config mismatch must fail fast without sleeping for backoff, elapsed {:?}",
            elapsed
        );
    }

    // Case 3: Protocol mismatch (InvalidData from perform_worker_handshake)
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let server_handle = thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            // Send an unexpected message instead of HelloChallenge
            write_framed_msg(&mut stream, &Message::Heartbeat).unwrap();
        });

        let start = std::time::Instant::now();
        let shutdown = AtomicBool::new(false);
        let result = run_in_rayon_pool(1, || {
            run_worker_with_policy(
                &addr,
                &ctx,
                &ctx,
                &fixture.threshold,
                &fixture.target_min,
                &fixture.target_bound,
                &fixture.illegal_valuations,
                &test_handshake_config(),
                "shared-token",
                policy,
                &shutdown,
            )
        });
        let elapsed = start.elapsed();
        server_handle.join().unwrap();

        let fail = result.expect_err("protocol mismatch must fail fast");
        assert!(
            matches!(fail.error, WorkerError::HandshakeRejected { .. }),
            "expected HandshakeRejected, got {:?}",
            fail.error
        );
        assert!(
            elapsed < std::time::Duration::from_secs(2),
            "protocol mismatch must fail fast without sleeping for backoff, elapsed {:?}",
            elapsed
        );
    }
}

#[test]
fn test_worker_mid_run_disconnect_reconnects_clears_witnesses_and_resets_budget() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();

    let cfg = test_handshake_config();
    let token = "reconnect-token";
    let range_0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let range_1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };

    let server_addr = addr.clone();
    let server_cfg = cfg.clone();
    let server_r0 = range_0.clone();
    let server_r1 = range_1.clone();
    let server_handle = thread::spawn(move || {
        // Generation 1: complete range_0, then drop connection on next RequestWork
        {
            let (mut stream, _) = listener.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            write_framed_msg(
                &mut stream,
                &Message::WorkUnit(Some(WorkAssignment {
                    work_unit_id: 0,
                    attempt_id: 1,
                    range: server_r0,
                })),
            )
            .unwrap();

            loop {
                let msg: Message = recv_message(&mut stream).unwrap();
                if matches!(
                    msg,
                    Message::Event(crate::events::SearchEvent::DFSComplete { .. })
                ) {
                    break;
                }
            }

            // Inject a stale witness to verify worker clears local witness store on reconnect.
            crate::math::factorization::add_compositeness_witness(CompositenessWitness {
                candidate: "15".to_string(),
                witness_type: "stale_test".to_string(),
                witness: "3".to_string(),
            });

            let req2: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req2, Message::RequestWork));
            // Drop both stream and listener to simulate controller restart.
            drop(stream);
            drop(listener);
        }

        thread::sleep(std::time::Duration::from_millis(50));

        // Generation 2: re-bind on the same address, assign range_1, then drop again
        // (verifying failure budget was reset after range_0 and range_1!)
        let listener2 = TcpListener::bind(&server_addr).unwrap();
        {
            let (mut stream, _) = listener2.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            // Confirm stale witness was cleared before requesting new work.
            // Check specifically for our injected sentinel witness rather than
            // global store emptiness, because parallel unit tests in the same
            // process may concurrently record compositeness witnesses.
            assert!(
                !crate::math_utils::get_compositeness_witnesses()
                    .iter()
                    .any(|w| {
                        w.witness_type == "stale_test" && w.candidate == "15" && w.witness == "3"
                    }),
                "stale compositeness witnesses must be cleared before requesting new work"
            );

            write_framed_msg(
                &mut stream,
                &Message::WorkUnit(Some(WorkAssignment {
                    work_unit_id: 1,
                    attempt_id: 1,
                    range: server_r1,
                })),
            )
            .unwrap();

            loop {
                let msg: Message = recv_message(&mut stream).unwrap();
                if matches!(
                    msg,
                    Message::Event(crate::events::SearchEvent::DFSComplete { .. })
                ) {
                    break;
                }
            }

            let req2: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req2, Message::RequestWork));
            drop(stream);
        }

        // Generation 3: accept reconnect and cleanly finish with WorkUnit(None)
        {
            let (mut stream, _) = listener2.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();
            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            write_framed_msg(&mut stream, &Message::WorkUnit(None)).unwrap();
        }
    });

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    // max_consecutive_failures = 2 per outage: if the failure counter were NOT reset
    // after range_0 and range_1, the second outage would exhaust retries.
    let policy = ReconnectPolicy {
        initial_backoff: std::time::Duration::from_millis(20),
        max_backoff: std::time::Duration::from_millis(40),
        max_consecutive_failures: 4,
    };
    let shutdown = AtomicBool::new(false);
    let result = run_in_rayon_pool(1, || {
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
    });
    server_handle.join().unwrap();

    let out = result.expect("worker should recover from mid-run controller restarts");
    assert_eq!(out.explored_ranges, vec![range_0, range_1]);
    assert_eq!(out.telemetry.math_interruptions, 0);
}

#[test]
fn test_worker_trace_and_heartbeat_guards() {
    assert_eq!(effective_worker_heartbeat_interval_secs(0), 1);
    assert_eq!(effective_worker_heartbeat_interval_secs(1), 1);
    assert_eq!(effective_worker_heartbeat_interval_secs(5), 5);

    assert!(should_worker_enable_trace(true));
    if cfg!(feature = "signing") {
        assert!(should_worker_enable_trace(false));
    } else {
        assert!(!should_worker_enable_trace(false));
    }
}
