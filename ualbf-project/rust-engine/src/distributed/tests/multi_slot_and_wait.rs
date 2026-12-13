use super::*;
use crate::sidecar_resolver::UnresolvedCandidateRecord;
use std::sync::{Barrier, RwLock};

#[test]
fn test_multi_slot_worker_executes_n_units_concurrently() {
    const SLOTS: usize = 4;
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let cfg = test_handshake_config();
    let token = "multi-slot-token";

    let barrier = Arc::new(Barrier::new(SLOTS));
    let active_in_flight = Arc::new(AtomicUsize::new(0));
    let peak_in_flight = Arc::new(AtomicUsize::new(0));

    let expected_ranges: Vec<RangeWorkUnit> = (0..SLOTS)
        .map(|i| RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![i as u64],
            end_bound: vec![(i + 1) as u64],
        })
        .collect();

    let server_ranges = expected_ranges.clone();
    let server_cfg = cfg.clone();
    let server_barrier = Arc::clone(&barrier);
    let server_active = Arc::clone(&active_in_flight);
    let server_peak = Arc::clone(&peak_in_flight);
    let server_handle = thread::spawn(move || {
        let mut conn_handles = Vec::with_capacity(SLOTS);
        for (slot_idx, range) in server_ranges.into_iter().enumerate() {
            let (mut stream, _) = listener.accept().unwrap();
            let cfg_c = server_cfg.clone();
            let barrier_c = Arc::clone(&server_barrier);
            let active_c = Arc::clone(&server_active);
            let peak_c = Arc::clone(&server_peak);
            conn_handles.push(thread::spawn(move || {
                mock_controller_handshake(&mut stream, token, &cfg_c).unwrap();
                let req: Message = recv_message(&mut stream).unwrap();
                assert!(matches!(req, Message::RequestWork));

                // Synchronize all N slots so this test can only pass if N slots connect
                // and request work concurrently.
                let cur = active_c.fetch_add(1, Ordering::SeqCst) + 1;
                peak_c.fetch_max(cur, Ordering::SeqCst);
                barrier_c.wait();

                write_framed_msg(
                    &mut stream,
                    &Message::WorkUnit(Some(WorkAssignment {
                        work_unit_id: slot_idx,
                        attempt_id: (slot_idx + 1) as u64,
                        range,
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
                active_c.fetch_sub(1, Ordering::SeqCst);

                // Slot may request work again or exit immediately once sibling receives None.
                if let Ok(Message::RequestWork) = recv_message::<_, Message>(&mut stream) {
                    let _ = write_framed_msg(&mut stream, &Message::WorkUnit(None));
                }
            }));
        }
        for h in conn_handles {
            h.join().unwrap();
        }
    });

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let policy = ReconnectPolicy {
        initial_backoff: Duration::from_millis(15),
        max_backoff: Duration::from_millis(50),
        max_consecutive_failures: 5,
    };
    let shutdown = AtomicBool::new(false);

    let out = run_in_rayon_pool(SLOTS, || {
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
    .expect("multi-slot worker should complete all N concurrent units");

    server_handle.join().unwrap();

    assert_eq!(
        peak_in_flight.load(Ordering::SeqCst),
        SLOTS,
        "all {} Rayon slots must be concurrently active",
        SLOTS
    );
    assert!(!out.interrupted_by_signal);
    let mut got_ranges = out.explored_ranges;
    got_ranges.sort_by(|a, b| a.start_bound.cmp(&b.start_bound));
    assert_eq!(got_ranges, expected_ranges);
}

#[test]
fn test_scoped_witness_and_sidecar_isolation_across_concurrent_rayon_slots() {
    const SLOTS: usize = 4;
    let barrier = Arc::new(Barrier::new(SLOTS));

    run_in_rayon_pool(SLOTS, || {
        rayon::scope(|s| {
            for slot_id in 0..SLOTS {
                let b = Arc::clone(&barrier);
                s.spawn(move |_| {
                    let comp_guard =
                        crate::math::factorization::ScopedCompositenessWitnessGuard::begin();
                    let sidecar_guard =
                        crate::sidecar_resolver::ScopedUnresolvedCandidateGuard::begin();

                    // All slots hold active scoped guards concurrently before emitting records.
                    b.wait();

                    crate::math::factorization::add_compositeness_witness(CompositenessWitness {
                        candidate: (1000 + slot_id as u64).to_string(),
                        witness_type: format!("slot_{}", slot_id),
                        witness: "3".to_string(),
                    });
                    crate::sidecar_resolver::record_unresolved_candidate(
                        UnresolvedCandidateRecord {
                            n_l: format!("{}", 10 + slot_id),
                            z: format!("{}", 100 + slot_id),
                            required_s_r: format!("{}", 200 + slot_id),
                            reason: format!("slot_reason_{}", slot_id),
                        },
                    );

                    // Synchronize again before draining so sibling slots are still emitting.
                    b.wait();

                    let comp = comp_guard.take();
                    let sidecars = sidecar_guard.take();

                    assert_eq!(comp.len(), 1);
                    assert_eq!(comp[0].candidate, (1000 + slot_id as u64).to_string());
                    assert_eq!(comp[0].witness_type, format!("slot_{}", slot_id));

                    assert_eq!(sidecars.len(), 1);
                    assert_eq!(sidecars[0].n_l, format!("{}", 10 + slot_id));
                    assert_eq!(sidecars[0].reason, format!("slot_reason_{}", slot_id));
                });
            }
        });
    });
}

fn complete_assigned_unit(
    stream_mutex: &Arc<Mutex<TcpStream>>,
    assignment: &WorkAssignment,
    with_trace: bool,
) {
    if with_trace {
        send_message(
            stream_mutex,
            &Message::TraceChunk {
                work_unit_id: assignment.work_unit_id,
                attempt_id: assignment.attempt_id,
                seq: 0,
                lines: vec![format!(
                    r#"{{"work_unit_id":{},"step_index":0,"factors":[3],"n_l":"9","s_l":"13","reason":"target_bound","verification_status":"lean: ok"}}"#,
                    assignment.work_unit_id
                )],
            },
        )
        .unwrap();
    }
    send_message(
        stream_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 10,
            ap: 1,
            rp: 1,
            bp: 1,
            math_interruptions: 0,
            range: assignment.range.clone(),
        }),
    )
    .unwrap();
}

#[test]
fn test_straggler_wait_for_work_recovers_on_disconnect_math_interruption_promotion_failure_and_timeout(
) {
    let cfg = test_handshake_config();
    let token = "straggler-token";

    // Subcase A: Disconnect requeue while idle worker receives WaitForWork.
    {
        let tmp = TempTestDir::new("straggler_disconnect");
        let ckpt = tmp.path_str("ckpt.json");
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

        let ctrl_addr = addr.clone();
        let ctrl_cfg = cfg.clone();
        let ctrl_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: ckpt,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config(
                &ctrl_addr,
                vec![u0, u1],
                &ckpt_cfg,
                &ctrl_cfg,
                token,
                &shutdown,
            )
        });
        thread::sleep(Duration::from_millis(40));

        // Straggler claims first unit and holds it.
        let (mut r_straggler, m_straggler) = connect_and_handshake(&addr, token, &cfg);
        send_message(&m_straggler, &Message::RequestWork).unwrap();
        let a_straggler = match recv_message::<_, Message>(&mut r_straggler).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("expected WorkUnit for straggler, got {:?}", other),
        };

        // Healthy worker claims second unit and completes it.
        let (mut r_healthy, m_healthy) = connect_and_handshake(&addr, token, &cfg);
        send_message(&m_healthy, &Message::RequestWork).unwrap();
        let a_healthy = match recv_message::<_, Message>(&mut r_healthy).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("expected WorkUnit for healthy worker, got {:?}", other),
        };
        complete_assigned_unit(&m_healthy, &a_healthy, false);

        // Healthy worker asks for more work while straggler is still active -> MUST get WaitForWork.
        send_message(&m_healthy, &Message::RequestWork).unwrap();
        match recv_message::<_, Message>(&mut r_healthy).unwrap() {
            Message::WaitForWork { retry_after_ms } => assert!(retry_after_ms > 0),
            other => panic!(
                "expected WaitForWork while straggler active, got {:?}",
                other
            ),
        }

        // Straggler disconnects -> controller requeues its unit.
        drop(r_straggler);
        drop(m_straggler);

        // Healthy worker polls until it claims the requeued straggler unit.
        let deadline = Instant::now() + Duration::from_secs(3);
        let reclaimed = loop {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for requeued unit"
            );
            send_message(&m_healthy, &Message::RequestWork).unwrap();
            match recv_message::<_, Message>(&mut r_healthy).unwrap() {
                Message::WorkUnit(Some(a)) => break a,
                Message::WaitForWork { .. } => thread::sleep(Duration::from_millis(20)),
                other => panic!("unexpected message while waiting for requeue: {:?}", other),
            }
        };
        assert_eq!(reclaimed.work_unit_id, a_straggler.work_unit_id);
        complete_assigned_unit(&m_healthy, &reclaimed, false);

        send_message(&m_healthy, &Message::RequestWork).unwrap();
        assert!(matches!(
            recv_message::<_, Message>(&mut r_healthy).unwrap(),
            Message::WorkUnit(None)
        ));

        let out = ctrl_handle.join().unwrap().unwrap();
        assert!(out.is_complete);
    }

    // Subcase B: Math interruption requeues unit for waiting worker.
    {
        let tmp = TempTestDir::new("straggler_math_interrupt");
        let ckpt = tmp.path_str("ckpt.json");
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![0],
            end_bound: vec![1],
        };

        let ctrl_addr = addr.clone();
        let ctrl_cfg = cfg.clone();
        let ctrl_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: ckpt,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config(&ctrl_addr, vec![u0], &ckpt_cfg, &ctrl_cfg, token, &shutdown)
        });
        thread::sleep(Duration::from_millis(40));

        let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
        send_message(&m1, &Message::RequestWork).unwrap();
        let a1 = match recv_message::<_, Message>(&mut r1).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("expected WorkUnit, got {:?}", other),
        };

        let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);
        send_message(&m2, &Message::RequestWork).unwrap();
        assert!(matches!(
            recv_message::<_, Message>(&mut r2).unwrap(),
            Message::WaitForWork { .. }
        ));

        send_message(
            &m1,
            &Message::Event(crate::events::SearchEvent::DFSInterrupted {
                total_branches: 5,
                ap: 0,
                rp: 0,
                bp: 0,
                math_interruptions: 1,
                error_metadata: "simulated math error".to_string(),
                range: a1.range.clone(),
            }),
        )
        .unwrap();

        let deadline = Instant::now() + Duration::from_secs(3);
        let reclaimed = loop {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for math-interrupted unit"
            );
            send_message(&m2, &Message::RequestWork).unwrap();
            match recv_message::<_, Message>(&mut r2).unwrap() {
                Message::WorkUnit(Some(a)) => break a,
                Message::WaitForWork { .. } => thread::sleep(Duration::from_millis(20)),
                other => panic!("unexpected message: {:?}", other),
            }
        };
        assert_eq!(reclaimed.work_unit_id, a1.work_unit_id);
        complete_assigned_unit(&m2, &reclaimed, false);
        send_message(&m2, &Message::RequestWork).unwrap();
        assert!(matches!(
            recv_message::<_, Message>(&mut r2).unwrap(),
            Message::WorkUnit(None)
        ));

        let out = ctrl_handle.join().unwrap().unwrap();
        assert!(out.is_complete);
    }

    // Subcase C: Promotion failure requeues unit for waiting worker.
    {
        let tmp = TempTestDir::new("straggler_promo_fail");
        let ckpt = tmp.path_str("ckpt.json");
        let staging_dir = staging_dir_for_checkpoint(&ckpt);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![0],
            end_bound: vec![1],
        };

        let ctrl_addr = addr.clone();
        let ctrl_cfg = cfg.clone();
        let ctrl_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: ckpt,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config(&ctrl_addr, vec![u0], &ckpt_cfg, &ctrl_cfg, token, &shutdown)
        });
        thread::sleep(Duration::from_millis(40));

        let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
        send_message(&m1, &Message::RequestWork).unwrap();
        let a1 = match recv_message::<_, Message>(&mut r1).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("expected WorkUnit, got {:?}", other),
        };

        let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);
        send_message(&m2, &Message::RequestWork).unwrap();
        assert!(matches!(
            recv_message::<_, Message>(&mut r2).unwrap(),
            Message::WaitForWork { .. }
        ));

        // Obstruct the committed trace destination with a non-empty directory so rename fails.
        let committed_dst = committed_trace_path(&staging_dir, a1.work_unit_id);
        fs::create_dir_all(&committed_dst).unwrap();
        fs::write(committed_dst.join("blocker"), "block").unwrap();

        complete_assigned_unit(&m1, &a1, true);
        thread::sleep(Duration::from_millis(80));
        // Remove blocker so worker 2 can commit cleanly.
        fs::remove_dir_all(&committed_dst).unwrap();

        let deadline = Instant::now() + Duration::from_secs(3);
        let reclaimed = loop {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for promo-failed unit"
            );
            send_message(&m2, &Message::RequestWork).unwrap();
            match recv_message::<_, Message>(&mut r2).unwrap() {
                Message::WorkUnit(Some(a)) => break a,
                Message::WaitForWork { .. } => thread::sleep(Duration::from_millis(20)),
                other => panic!("unexpected message: {:?}", other),
            }
        };
        assert_eq!(reclaimed.work_unit_id, a1.work_unit_id);
        complete_assigned_unit(&m2, &reclaimed, true);
        send_message(&m2, &Message::RequestWork).unwrap();
        assert!(matches!(
            recv_message::<_, Message>(&mut r2).unwrap(),
            Message::WorkUnit(None)
        ));

        let out = ctrl_handle.join().unwrap().unwrap();
        assert!(out.is_complete);
    }

    // Subcase D: Heartbeat timeout requeues unit for waiting worker.
    {
        let tmp = TempTestDir::new("straggler_timeout");
        let ckpt = tmp.path_str("ckpt.json");
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![0],
            end_bound: vec![1],
        };

        let ctrl_addr = addr.clone();
        let ctrl_cfg = cfg.clone();
        let ctrl_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: ckpt,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            let opts = ControllerRunOptions {
                shutdown_flag: Some(&shutdown),
                heartbeat_timeout_override: Some(1),
                ..ControllerRunOptions::default()
            };
            run_controller_with_options(&ctrl_addr, vec![u0], &ckpt_cfg, &ctrl_cfg, token, opts)
        });
        thread::sleep(Duration::from_millis(40));

        // Silent straggler claims unit 0 and keeps TCP open without sending heartbeats.
        let (mut r_silent, m_silent) = connect_and_handshake(&addr, token, &cfg);
        send_message(&m_silent, &Message::RequestWork).unwrap();
        let a_silent = match recv_message::<_, Message>(&mut r_silent).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("expected WorkUnit, got {:?}", other),
        };

        // Waiting worker receives WaitForWork, then claims unit once timeout monitor requeues it.
        let (mut r_wait, m_wait) = connect_and_handshake(&addr, token, &cfg);
        send_message(&m_wait, &Message::RequestWork).unwrap();
        assert!(matches!(
            recv_message::<_, Message>(&mut r_wait).unwrap(),
            Message::WaitForWork { .. }
        ));

        let deadline = Instant::now() + Duration::from_secs(6);
        let reclaimed = loop {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for heartbeat-timeout requeue"
            );
            send_message(&m_wait, &Message::RequestWork).unwrap();
            match recv_message::<_, Message>(&mut r_wait).unwrap() {
                Message::WorkUnit(Some(a)) => break a,
                Message::WaitForWork { .. } => thread::sleep(Duration::from_millis(50)),
                other => panic!("unexpected message: {:?}", other),
            }
        };
        assert_eq!(reclaimed.work_unit_id, a_silent.work_unit_id);
        complete_assigned_unit(&m_wait, &reclaimed, false);
        send_message(&m_wait, &Message::RequestWork).unwrap();
        assert!(matches!(
            recv_message::<_, Message>(&mut r_wait).unwrap(),
            Message::WorkUnit(None)
        ));

        drop(r_silent);
        drop(m_silent);
        let out = ctrl_handle.join().unwrap().unwrap();
        assert!(out.is_complete);
    }
}

#[test]
fn test_worker_shutdown_during_wait_for_work_exits_promptly() {
    const SLOTS: usize = 2;
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let cfg = test_handshake_config();
    let token = "wait-shutdown-token";

    let server_cfg = cfg.clone();
    let server_handle = thread::spawn(move || {
        let mut handles = Vec::new();
        for _ in 0..SLOTS {
            let (mut stream, _) = listener.accept().unwrap();
            let cfg_c = server_cfg.clone();
            handles.push(thread::spawn(move || {
                mock_controller_handshake(&mut stream, token, &cfg_c).unwrap();
                let req: Message = recv_message(&mut stream).unwrap();
                assert!(matches!(req, Message::RequestWork));
                write_framed_msg(
                    &mut stream,
                    &Message::WaitForWork {
                        retry_after_ms: 10_000,
                    },
                )
                .unwrap();
                // Keep socket alive until worker closes on shutdown.
                let _ = recv_message::<_, Message>(&mut stream);
            }));
        }
        for h in handles {
            let _ = h.join();
        }
    });

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let policy = ReconnectPolicy::default();
    let shutdown = Arc::new(AtomicBool::new(false));
    let shutdown_trigger = Arc::clone(&shutdown);
    let trigger = thread::spawn(move || {
        thread::sleep(Duration::from_millis(80));
        shutdown_trigger.store(true, Ordering::Release);
    });

    let start = Instant::now();
    let out = run_in_rayon_pool(SLOTS, || {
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
    .expect("worker should exit cleanly when shutdown_flag fires during WaitForWork");
    let elapsed = start.elapsed();

    trigger.join().unwrap();
    server_handle.join().unwrap();

    assert!(out.interrupted_by_signal);
    assert!(
        elapsed < Duration::from_secs(2),
        "WaitForWork sleep must be interrupted promptly by shutdown_flag, elapsed {:?}",
        elapsed
    );
}

#[test]
fn test_worker_active_partition_backbone_drops_prior_partition_on_switch() {
    let fixture = minimal_worker_fixture();
    let active_backbone: RwLock<Option<ActivePartitionBackbone>> = RwLock::new(None);

    let (_, bb_div3, _) = get_or_load_partition_backbone(
        &active_backbone,
        crate::obstruction::Mod3Partition::DivisibleBy3,
        &fixture.components,
    );
    let weak_div3 = Arc::downgrade(&bb_div3);
    assert!(
        weak_div3.upgrade().is_some(),
        "DivisibleBy3 backbone must stay alive while cached"
    );
    drop(bb_div3);

    // Switching to CoprimeTo3 must drop the DivisibleBy3 SearchBackbone so at most one
    // partition's backbone resides in RAM at a time.
    let (_, bb_cop3, _) = get_or_load_partition_backbone(
        &active_backbone,
        crate::obstruction::Mod3Partition::CoprimeTo3,
        &fixture.components,
    );
    assert!(
        weak_div3.upgrade().is_none(),
        "DivisibleBy3 SearchBackbone must be dropped before/when CoprimeTo3 is loaded"
    );
    let weak_cop3 = Arc::downgrade(&bb_cop3);
    assert!(weak_cop3.upgrade().is_some());
    drop(bb_cop3);
    assert!(
        weak_cop3.upgrade().is_some(),
        "CoprimeTo3 backbone remains cached in active_backbone slot"
    );
}

#[test]
fn test_controller_drains_divisible_by_3_before_dispatching_coprime_to_3() {
    let tmp = TempTestDir::new("div3_drain");
    let ckpt = tmp.path_str("ckpt.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "div3-drain-token";

    let d0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let d1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };
    let c0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![0],
        end_bound: vec![1],
    };

    let ctrl_addr = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        // Deliberately pass CoprimeTo3 first to verify controller still drains DivisibleBy3 first.
        run_controller_with_config(
            &ctrl_addr,
            vec![c0, d0, d1],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &shutdown,
        )
    });
    thread::sleep(Duration::from_millis(40));

    let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
    send_message(&m1, &Message::RequestWork).unwrap();
    let a1 = match recv_message::<_, Message>(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("expected DivisibleBy3 unit, got {:?}", other),
    };
    assert_eq!(
        a1.range.partition,
        crate::obstruction::Mod3Partition::DivisibleBy3
    );

    let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);
    send_message(&m2, &Message::RequestWork).unwrap();
    let a2 = match recv_message::<_, Message>(&mut r2).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("expected second DivisibleBy3 unit, got {:?}", other),
    };
    assert_eq!(
        a2.range.partition,
        crate::obstruction::Mod3Partition::DivisibleBy3
    );

    // Worker 2 finishes its DivisibleBy3 unit while Worker 1 still holds the other DivisibleBy3 unit.
    complete_assigned_unit(&m2, &a2, false);

    // Controller MUST NOT dispatch CoprimeTo3 while a DivisibleBy3 unit is active; it sends WaitForWork.
    send_message(&m2, &Message::RequestWork).unwrap();
    assert!(
        matches!(
            recv_message::<_, Message>(&mut r2).unwrap(),
            Message::WaitForWork { .. }
        ),
        "controller must send WaitForWork instead of CoprimeTo3 while DivisibleBy3 is still active"
    );

    // Once Worker 1 finishes the last DivisibleBy3 unit, CoprimeTo3 is released.
    complete_assigned_unit(&m1, &a1, false);
    let deadline = Instant::now() + Duration::from_secs(3);
    let a_cop = loop {
        assert!(
            Instant::now() < deadline,
            "timed out waiting for CoprimeTo3 unit"
        );
        send_message(&m2, &Message::RequestWork).unwrap();
        match recv_message::<_, Message>(&mut r2).unwrap() {
            Message::WorkUnit(Some(a)) => break a,
            Message::WaitForWork { .. } => thread::sleep(Duration::from_millis(20)),
            other => panic!("unexpected message: {:?}", other),
        }
    };
    assert_eq!(
        a_cop.range.partition,
        crate::obstruction::Mod3Partition::CoprimeTo3
    );
    complete_assigned_unit(&m2, &a_cop, false);

    send_message(&m2, &Message::RequestWork).unwrap();
    assert!(matches!(
        recv_message::<_, Message>(&mut r2).unwrap(),
        Message::WorkUnit(None)
    ));

    let out = ctrl_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
}

#[test]
fn test_single_pass_witness_and_sidecar_batch_encoding_matches_serde_json_and_roundtrips() {
    let lattice = vec![
        serde_json::json!({"dimension": 3, "t": "lat_0"}),
        serde_json::json!({"dimension": 4, "t": "lat_1"}),
        serde_json::json!({"dimension": 5, "t": "lat_2"}),
    ];
    let comp = vec![
        CompositenessWitness {
            candidate: "15".to_string(),
            witness_type: "factor".to_string(),
            witness: "3".to_string(),
        },
        CompositenessWitness {
            candidate: "21".to_string(),
            witness_type: "factor".to_string(),
            witness: "3".to_string(),
        },
        CompositenessWitness {
            candidate: "35".to_string(),
            witness_type: "factor".to_string(),
            witness: "5".to_string(),
        },
    ];

    // Tight target size forces multiple chunks while preserving exact Message::WitnessBatch JSON.
    let mut witness_payloads: Vec<Vec<u8>> = Vec::new();
    encode_witness_batches_with(7, 42, &lattice, &comp, 180, |buf| {
        witness_payloads.push(buf.to_vec());
        Ok(())
    })
    .expect("encode witness batches");
    assert!(
        witness_payloads.len() >= 2,
        "expected multiple witness batches, got {}",
        witness_payloads.len()
    );

    let mut reassembled_lat = Vec::new();
    let mut reassembled_comp = Vec::new();
    for payload in &witness_payloads {
        let mut framed = Vec::new();
        write_framed_payload(&mut framed, payload).unwrap();
        let mut cursor = std::io::Cursor::new(framed);
        let decoded: Message = recv_message(&mut cursor).unwrap();
        // Verify exact serde_json parity with Message::WitnessBatch.
        let expected_value = serde_json::to_value(&decoded).unwrap();
        let raw_value: serde_json::Value = serde_json::from_slice(payload).unwrap();
        assert_eq!(raw_value, expected_value);

        match decoded {
            Message::WitnessBatch {
                work_unit_id,
                attempt_id,
                lattice_witnesses,
                compositeness_witnesses,
            } => {
                assert_eq!(work_unit_id, 7);
                assert_eq!(attempt_id, 42);
                reassembled_lat.extend(lattice_witnesses);
                reassembled_comp.extend(compositeness_witnesses);
            }
            other => panic!("expected WitnessBatch, got {:?}", other),
        }
    }
    assert_eq!(reassembled_lat, lattice);
    assert_eq!(reassembled_comp, comp);

    let candidates: Vec<UnresolvedCandidateRecord> = (0..4)
        .map(|i| UnresolvedCandidateRecord {
            n_l: format!("{}", 9 + i),
            z: format!("{}", 1000 + i),
            required_s_r: format!("{}", 2000 + i),
            reason: format!("partial_factorization_{}", i),
        })
        .collect();

    let mut sidecar_payloads: Vec<Vec<u8>> = Vec::new();
    encode_sidecar_batches_with(9, 99, &candidates, 220, |buf| {
        sidecar_payloads.push(buf.to_vec());
        Ok(())
    })
    .expect("encode sidecar batches");
    assert!(
        sidecar_payloads.len() >= 2,
        "expected multiple sidecar batches, got {}",
        sidecar_payloads.len()
    );

    let mut reassembled_sidecars = Vec::new();
    for payload in &sidecar_payloads {
        let mut framed = Vec::new();
        write_framed_payload(&mut framed, payload).unwrap();
        let mut cursor = std::io::Cursor::new(framed);
        let decoded: Message = recv_message(&mut cursor).unwrap();
        let expected_value = serde_json::to_value(&decoded).unwrap();
        let raw_value: serde_json::Value = serde_json::from_slice(payload).unwrap();
        assert_eq!(raw_value, expected_value);

        match decoded {
            Message::SidecarBatch {
                work_unit_id,
                attempt_id,
                candidates: chunk,
            } => {
                assert_eq!(work_unit_id, 9);
                assert_eq!(attempt_id, 99);
                reassembled_sidecars.extend(chunk);
            }
            other => panic!("expected SidecarBatch, got {:?}", other),
        }
    }
    assert_eq!(reassembled_sidecars, candidates);
}

#[test]
fn test_controller_delivers_events_asynchronously_via_stdout_reporter_channel() {
    let tmp = TempTestDir::new("async_reporter");
    let ckpt = tmp.path_str("ckpt.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "async-reporter-token";
    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };

    let (tx, rx) = crossbeam_channel::bounded::<crate::events::SearchEvent>(128);
    let ctrl_addr = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        let opts = ControllerRunOptions {
            shutdown_flag: Some(&shutdown),
            event_sender: Some(&tx),
            ..ControllerRunOptions::default()
        };
        run_controller_with_options(&ctrl_addr, vec![u0], &ckpt_cfg, &ctrl_cfg, token, opts)
    });
    thread::sleep(Duration::from_millis(40));

    let (mut reader, stream_mutex) = connect_and_handshake(&addr, token, &cfg);
    send_message(&stream_mutex, &Message::RequestWork).unwrap();
    let a0 = match recv_message::<_, Message>(&mut reader).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("expected WorkUnit, got {:?}", other),
    };
    complete_assigned_unit(&stream_mutex, &a0, false);
    send_message(&stream_mutex, &Message::RequestWork).unwrap();
    assert!(matches!(
        recv_message::<_, Message>(&mut reader).unwrap(),
        Message::WorkUnit(None)
    ));

    let out = ctrl_handle.join().unwrap().unwrap();
    assert!(out.is_complete);

    let events: Vec<crate::events::SearchEvent> = rx.try_iter().collect();
    assert!(
        events
            .iter()
            .any(|e| matches!(e, crate::events::SearchEvent::DFSComplete { .. })),
        "expected DFSComplete event delivered via async reporter channel, got {:?}",
        events
    );
    assert!(
        events
            .iter()
            .any(|e| matches!(e, crate::events::SearchEvent::Phase { phase: 4, .. })),
        "expected Phase 4 completion event delivered via async reporter channel, got {:?}",
        events
    );
}

#[test]
fn test_assign_canonical_work_unit_ids_sorts_by_partition_and_is_order_independent() {
    let div3_a = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let div3_b = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };
    let cop3_a = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let cop3_b = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![1],
        end_bound: vec![2],
    };

    let order_1 = vec![
        cop3_b.clone(),
        div3_b.clone(),
        cop3_a.clone(),
        div3_a.clone(),
    ];
    let order_2 = vec![
        div3_a.clone(),
        cop3_a.clone(),
        div3_b.clone(),
        cop3_b.clone(),
    ];

    let ids_1 = assign_canonical_work_unit_ids(&order_1);
    let ids_2 = assign_canonical_work_unit_ids(&order_2);

    assert_eq!(ids_1, ids_2);
    assert_eq!(ids_1[&div3_a], 0);
    assert_eq!(ids_1[&div3_b], 1);
    assert_eq!(ids_1[&cop3_a], 2);
    assert_eq!(ids_1[&cop3_b], 3);
}

#[test]
fn test_end_to_end_distributed_matches_standalone_trace_hash_and_sidecar() {
    crate::lean_ffi::initialize_lean_runtime();
    let sieve_limit = 50usize;
    let max_exponent = 4u32;
    let target_min = Uint::from_u32(10).pow(18);
    let target_bound = Uint::from_u32(10).pow(22);
    let threshold = Uint::from_u128(2_500);
    let illegal_z_valuations =
        crate::raycast::generate_illegal_z_valuations(sieve_limit as u64, max_exponent);

    let (div3_sieve, cop3_sieve) = crate::sieve::phase1_dual_partition_sieve_with_trace(
        sieve_limit,
        max_exponent,
        target_bound,
        None,
        None,
    );
    let build_partition_data = |partition: crate::obstruction::Mod3Partition| {
        let sieve_result = match partition {
            crate::obstruction::Mod3Partition::DivisibleBy3 => &div3_sieve,
            crate::obstruction::Mod3Partition::CoprimeTo3 => &cop3_sieve,
        };
        let valid_components = sieve_result.components.clone();
        let sigma_cache = sieve_result.sigma_cache.clone();
        let mut suffix_abundance = vec![0u128; valid_components.len() + 1];
        for (k, slot) in suffix_abundance.iter_mut().enumerate() {
            *slot = crate::lean_ffi::get_static_suffix_bound(k as u32);
        }
        let total_weight_scaled: usize = valid_components
            .iter()
            .map(|c| (10_000_000.0 / ((c.p as f64) * (c.p as f64))) as usize)
            .sum();
        let max_idx_3 = valid_components.iter().rposition(|c| c.p == 3).unwrap_or(0);
        let max_idx_5 = valid_components.iter().rposition(|c| c.p == 5).unwrap_or(0);
        let units = generate_work_units(&valid_components, &target_bound, 1, partition);
        (
            valid_components,
            sigma_cache,
            suffix_abundance,
            total_weight_scaled,
            max_idx_3,
            max_idx_5,
            units,
        )
    };

    let (div3_vc, div3_sigma, div3_suffix, div3_weight, div3_max3, div3_max5, mut units) =
        build_partition_data(crate::obstruction::Mod3Partition::DivisibleBy3);
    let (cop3_vc, cop3_sigma, cop3_suffix, cop3_weight, cop3_max3, cop3_max5, cop3_units) =
        build_partition_data(crate::obstruction::Mod3Partition::CoprimeTo3);
    units.extend(cop3_units);

    let max_suffix_len = div3_suffix.len().max(cop3_suffix.len());
    let mut shared_suffix = vec![0u128; max_suffix_len];
    for (k, slot) in shared_suffix.iter_mut().enumerate() {
        *slot = crate::lean_ffi::get_static_suffix_bound(k as u32);
    }

    let cfg = HandshakeConfig {
        target_min_log10: 18,
        target_max_log10: 22,
        sieve_limit,
        max_exponent,
        prefix_stop: 2_500,
        proof_mode: "verified".to_string(),
        manifest_hash: "parity_manifest".to_string(),
        verified_logic_hash: "parity_logic".to_string(),
    };

    let tmp = TempTestDir::new("standalone_vs_distributed_parity");

    // 1. Run standalone mode with trace enabled.
    let standalone_ckpt = tmp.path_str("standalone_ckpt.json");
    let standalone_trace = tmp.path_str("standalone_trace.jsonl");
    let standalone_shutdown = AtomicBool::new(false);
    let standalone_cfg = crate::standalone::StandaloneCheckpointConfig {
        checkpoint_path: standalone_ckpt,
        no_resume: false,
        checkpoint_interval_sec: 1,
        trace_enabled: true,
    };
    let standalone_out = run_in_rayon_pool(2, || {
        crate::standalone::run_standalone_with_checkpoint(
            &div3_vc,
            &div3_sigma,
            &cop3_vc,
            &cop3_sigma,
            &threshold,
            &target_min,
            &target_bound,
            &illegal_z_valuations,
            &shared_suffix,
            None,
            &standalone_cfg,
            &cfg,
            &standalone_shutdown,
        )
    })
    .expect("standalone run must succeed");
    assert!(standalone_out.is_complete);
    let standalone_trace_hash =
        merge_committed_traces_with_hash(&standalone_out.committed_trace_paths, &standalone_trace)
            .unwrap();
    let standalone_sidecar_path = tmp.path_str("standalone_sidecar.log");
    crate::distributed_sidecar::merge_committed_sidecars(
        &standalone_out.committed_sidecar_paths,
        &standalone_sidecar_path,
    )
    .unwrap();
    let standalone_sidecar = fs::read_to_string(&standalone_sidecar_path).unwrap_or_default();

    // 2. Run distributed mode (controller + 2-slot Rayon worker) with trace enabled.
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);
    let token = "parity-secret";
    let dist_ckpt = tmp.path_str("dist_ckpt.json");
    let dist_trace = tmp.path_str("dist_trace.jsonl");

    let ctrl_addr = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = units.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: dist_ckpt,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &ctrl_addr, ctrl_units, &ckpt_cfg, &ctrl_cfg, token, &shutdown,
        )
    });
    thread::sleep(Duration::from_millis(40));

    let div3_ctx = PartitionWorkerContext {
        components: &div3_vc,
        suffix_abundance: &div3_suffix,
        total_weight_scaled: div3_weight,
        sigma_cache: &div3_sigma,
        max_idx_3: div3_max3,
        max_idx_5: div3_max5,
    };
    let cop3_ctx = PartitionWorkerContext {
        components: &cop3_vc,
        suffix_abundance: &cop3_suffix,
        total_weight_scaled: cop3_weight,
        sigma_cache: &cop3_sigma,
        max_idx_3: cop3_max3,
        max_idx_5: cop3_max5,
    };
    let worker_shutdown = AtomicBool::new(false);
    let worker_out = run_in_rayon_pool(2, || {
        run_worker_with_policy_and_trace(
            &addr,
            &div3_ctx,
            &cop3_ctx,
            &threshold,
            &target_min,
            &target_bound,
            &illegal_z_valuations,
            &cfg,
            token,
            ReconnectPolicy {
                initial_backoff: Duration::from_millis(20),
                max_backoff: Duration::from_millis(60),
                max_consecutive_failures: 5,
            },
            Duration::from_secs(1),
            true,
            &worker_shutdown,
        )
    })
    .expect("distributed multi-slot worker must succeed");
    assert!(!worker_out.interrupted_by_signal);

    let dist_out = ctrl_handle.join().unwrap().unwrap();
    assert!(dist_out.is_complete);
    let dist_trace_hash =
        merge_committed_traces_with_hash(&dist_out.committed_trace_paths, &dist_trace).unwrap();
    let dist_sidecar_path = tmp.path_str("dist_sidecar.log");
    crate::distributed_sidecar::merge_committed_sidecars(
        &dist_out.committed_sidecar_paths,
        &dist_sidecar_path,
    )
    .unwrap();
    let dist_sidecar = fs::read_to_string(&dist_sidecar_path).unwrap_or_default();

    // 3. Assert bit-for-bit trace SHA-256 parity, telemetry parity, and canonical sidecar parity.
    assert_eq!(
        dist_trace_hash, standalone_trace_hash,
        "distributed trace.jsonl SHA-256 must match standalone bit-for-bit"
    );
    assert_eq!(dist_sidecar, standalone_sidecar);
    assert_eq!(
        dist_out.telemetry.total_branches,
        standalone_out.telemetry.total_branches
    );
    assert_eq!(
        dist_out.telemetry.abundance_pruned,
        standalone_out.telemetry.abundance_pruned
    );
    assert_eq!(
        dist_out.telemetry.raycast_pruned,
        standalone_out.telemetry.raycast_pruned
    );
    assert_eq!(
        dist_out.telemetry.boundary_pruned,
        standalone_out.telemetry.boundary_pruned
    );

    cleanup_staging_dir(&standalone_out.staging_dir);
    cleanup_staging_dir(&dist_out.staging_dir);
}
