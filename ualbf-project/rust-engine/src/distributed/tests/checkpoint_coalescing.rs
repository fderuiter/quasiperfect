use super::*;

#[test]
fn test_heartbeat_and_request_work_nonblocking_during_checkpoint_io() {
    let tmp = TempTestDir::new("nonblocking_io");
    let checkpoint = tmp.path_str("test_checkpoint_nonblocking_io.json");

    let num_units = 16usize;
    let units: Vec<RangeWorkUnit> = (0..num_units)
        .map(|i| RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![i as u64],
            end_bound: vec![(i + 1) as u64],
        })
        .collect();

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "nonblocking-io-token";

    // Channel barrier: pause the background writer on its very first checkpoint write
    // to simulate slow sync_all() disk I/O. If any state mutex were held during disk I/O,
    // concurrent RequestWork or Heartbeat RPCs below would block until the 1s read timeout.
    let (write_started_tx, write_started_rx) = crossbeam_channel::bounded::<()>(1);
    let (allow_finish_tx, allow_finish_rx) = crossbeam_channel::bounded::<()>(1);
    let sync_count = Arc::new(AtomicUsize::new(0));
    let sync_count_hook = Arc::clone(&sync_count);

    let hook: Arc<dyn Fn() + Send + Sync> = Arc::new(move || {
        let n = sync_count_hook.fetch_add(1, Ordering::SeqCst);
        if n == 0 {
            let _ = write_started_tx.send(());
            let _ = allow_finish_rx.recv_timeout(Duration::from_secs(5));
        }
    });

    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = units.clone();
    let checkpoint_clone = checkpoint.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config_impl(
            &addr_clone,
            ctrl_units,
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            ControllerRunOptions {
                shutdown_flag: Some(&shutdown),
                checkpoint_interval_sec: 0,
                ..ControllerRunOptions::default()
            },
            Some(hook),
            None,
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Worker 1 requests the first unit, triggering the first background checkpoint write.
    let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
    r1.set_read_timeout(Some(Duration::from_secs(1))).unwrap();
    send_message(&m1, &Message::RequestWork).unwrap();
    let a1 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit for worker 1, got {:?}", other),
    };

    // Wait until the background writer is actively blocked inside write_checkpoint_schema.
    write_started_rx
        .recv_timeout(Duration::from_secs(5))
        .expect("Background checkpoint writer should have started writing");

    // While checkpoint I/O is blocked, Worker 1 sends a burst of Heartbeats and Worker 2
    // performs multiple RequestWork + Heartbeat + DFSComplete cycles.
    let burst_start = Instant::now();
    for _ in 0..10 {
        send_message(&m1, &Message::Heartbeat).unwrap();
    }

    let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);
    r2.set_read_timeout(Some(Duration::from_secs(1))).unwrap();
    let mut completed_during_io = 0usize;
    for _ in 0..5 {
        send_message(&m2, &Message::RequestWork).unwrap();
        let a = match recv_message(&mut r2).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!(
                "RequestWork stalled or failed during checkpoint I/O: {:?}",
                other
            ),
        };
        send_message(&m2, &Message::Heartbeat).unwrap();
        send_message(
            &m2,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 10,
                ap: 1,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: a.range,
            }),
        )
        .unwrap();
        completed_during_io += 1;
    }
    assert_eq!(completed_during_io, 5);
    assert!(
            burst_start.elapsed() < Duration::from_secs(1),
            "Concurrent Heartbeat and RequestWork burst should complete promptly while checkpoint I/O is in flight"
        );

    // Release the blocked checkpoint writer and complete all remaining work units.
    allow_finish_tx.send(()).unwrap();

    send_message(
        &m1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 10,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a1.range,
        }),
    )
    .unwrap();

    loop {
        send_message(&m2, &Message::RequestWork).unwrap();
        match recv_message(&mut r2).unwrap() {
            Message::WorkUnit(Some(a)) => {
                send_message(
                    &m2,
                    &Message::Event(crate::events::SearchEvent::DFSComplete {
                        total_branches: 10,
                        ap: 1,
                        rp: 0,
                        bp: 0,
                        math_interruptions: 0,
                        range: a.range,
                    }),
                )
                .unwrap();
            }
            Message::WorkUnit(None) => break,
            other => panic!("Unexpected reply: {:?}", other),
        }
    }

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.is_complete);
    assert_eq!(ctrl_out.completed_ranges.len(), num_units);

    // Verify clean-exit flush wrote the complete final state to disk.
    let content = fs::read_to_string(&checkpoint).unwrap();
    let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
    assert_eq!(schema.completed.len(), num_units);
    assert!(schema.pending.is_empty());
    assert!(schema.active.is_empty());

    // Verify coalescing: 16 units * 2 state mutations = 32 mutations, but significantly fewer sync_all calls.
    let total_syncs = sync_count.load(Ordering::SeqCst);
    assert!(
        total_syncs > 0 && total_syncs < num_units * 2,
        "Expected coalesced checkpoint writes (< {}), got {}",
        num_units * 2,
        total_syncs
    );

    cleanup_staging_dir(&ctrl_out.staging_dir);
}

#[test]
fn test_clean_exit_flushes_final_checkpoint_on_retry_exhaustion() {
    let tmp = TempTestDir::new("flush_retry_exhaustion");
    let checkpoint = tmp.path_str("test_checkpoint_flush_retry_exhaustion.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![7],
        end_bound: vec![11],
    };
    let addr_clone = addr.clone();
    let u1_clone = u1.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(&addr_clone, vec![u1_clone], &checkpoint_clone)
    });
    thread::sleep(Duration::from_millis(50));

    let (mut reader, mutex) = connect_and_handshake(&addr, "", &test_handshake_config());
    for _ in 0..=DEFAULT_MAX_RETRIES {
        send_message(&mutex, &Message::RequestWork).unwrap();
        let a = match recv_message(&mut reader).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
            &mutex,
            &Message::Event(crate::events::SearchEvent::DFSInterrupted {
                total_branches: 5,
                ap: 0,
                rp: 0,
                bp: 0,
                math_interruptions: 1,
                error_metadata: "Persistent error".to_string(),
                range: a.range,
            }),
        )
        .unwrap();
    }

    let (_tel, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(!is_complete);
    assert!(ranges.is_empty());

    // Immediately inspect checkpoint on disk with no extra sleep: clean exit must have flushed it.
    let content = fs::read_to_string(&checkpoint).unwrap();
    let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
    assert_eq!(schema.pending, vec![u1.clone()]);
    assert!(schema.active.is_empty());
    assert!(schema.completed.is_empty());
    assert_eq!(schema.retries, vec![(u1, DEFAULT_MAX_RETRIES + 1)]);
}

#[test]
fn test_concurrent_multi_worker_checkpoint_coalescing() {
    let tmp = TempTestDir::new("checkpoint_coalescing");
    let checkpoint = tmp.path_str("bench_checkpoint_throughput.json");

    let num_units = 400usize;
    let num_workers = 8usize;
    let units: Vec<RangeWorkUnit> = (0..num_units)
        .map(|i| RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![i as u64, (i * 2) as u64],
            end_bound: vec![(i + 1) as u64, ((i + 1) * 2) as u64],
        })
        .collect();

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "bench-token";
    let sync_count = Arc::new(AtomicU64::new(0));
    let sync_count_hook = Arc::clone(&sync_count);
    let hook: Arc<dyn Fn() + Send + Sync> = Arc::new(move || {
        sync_count_hook.fetch_add(1, Ordering::Relaxed);
    });

    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = units.clone();
    let checkpoint_clone = checkpoint.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config_impl(
            &addr_clone,
            ctrl_units,
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            ControllerRunOptions {
                shutdown_flag: Some(&shutdown),
                ..ControllerRunOptions::default()
            },
            Some(hook),
            None,
        )
    });
    thread::sleep(Duration::from_millis(50));

    let wall_start = Instant::now();
    let mut worker_handles = Vec::new();
    for _ in 0..num_workers {
        let w_addr = addr.clone();
        let w_cfg = cfg.clone();
        worker_handles.push(thread::spawn(move || {
            let (mut reader, mutex) = connect_and_handshake(&w_addr, token, &w_cfg);
            let mut rpc_latencies_us = Vec::new();
            loop {
                let t0 = Instant::now();
                if send_message(&mutex, &Message::RequestWork).is_err() {
                    break;
                }
                let msg: Message = match recv_message(&mut reader) {
                    Ok(m) => m,
                    Err(_) => break,
                };
                rpc_latencies_us.push(t0.elapsed().as_micros() as u64);
                match msg {
                    Message::WorkUnit(Some(assignment)) => {
                        let _ = send_message(&mutex, &Message::Heartbeat);
                        let _ = send_message(
                            &mutex,
                            &Message::Event(crate::events::SearchEvent::DFSComplete {
                                total_branches: 10,
                                ap: 1,
                                rp: 1,
                                bp: 0,
                                math_interruptions: 0,
                                range: assignment.range,
                            }),
                        );
                    }
                    Message::WaitForWork { retry_after_ms } => {
                        thread::sleep(Duration::from_millis(retry_after_ms.min(20)));
                    }
                    Message::WorkUnit(None) => break,
                    _ => {}
                }
            }
            rpc_latencies_us
        }));
    }

    let mut all_latencies_us = Vec::new();
    for h in worker_handles {
        all_latencies_us.extend(h.join().unwrap());
    }
    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    let wall_ms = wall_start.elapsed().as_secs_f64() * 1000.0;
    let sync_calls = sync_count.load(Ordering::SeqCst);

    assert!(ctrl_out.is_complete);
    assert_eq!(ctrl_out.completed_ranges.len(), num_units);
    assert!(
        sync_calls > 0 && sync_calls <= (num_units * 2 + num_workers) as u64,
        "Unexpected sync_all call count: {}",
        sync_calls
    );

    let content = fs::read_to_string(&checkpoint).unwrap();
    let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
    assert_eq!(schema.completed.len(), num_units);
    assert!(schema.pending.is_empty());
    assert!(schema.active.is_empty());

    all_latencies_us.sort_unstable();
    let n = all_latencies_us.len();
    let p50 = all_latencies_us[n / 2] as f64 / 1000.0;
    let p95 = all_latencies_us[(n * 95) / 100] as f64 / 1000.0;
    let p99 = all_latencies_us[(n * 99) / 100] as f64 / 1000.0;
    let max_ms = *all_latencies_us.last().unwrap() as f64 / 1000.0;

    println!(
            "BENCH_RESULT units={} workers={} rpcs={} wall_ms={:.2} p50_ms={:.3} p95_ms={:.3} p99_ms={:.3} max_ms={:.3} sync_all_calls={}",
            num_units, num_workers, n, wall_ms, p50, p95, p99, max_ms, sync_calls
        );

    cleanup_staging_dir(&ctrl_out.staging_dir);
}

#[test]
fn test_raw_controller_snapshot_sorts_committed_units_off_lock() {
    let units: Vec<RangeWorkUnit> = (0..4)
        .map(|i| RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![i as u64],
            end_bound: vec![(i + 1) as u64],
        })
        .collect();

    let mut committed_map = HashMap::new();
    for (idx, range) in units.iter().enumerate().rev() {
        committed_map.insert(
            range.clone(),
            CommittedUnitArtifact {
                work_unit_id: idx,
                range: range.clone(),
                telemetry: CommittedUnitTelemetry {
                    total_branches: 10 + idx,
                    abundance_pruned: 1,
                    raycast_pruned: 0,
                    boundary_pruned: 0,
                },
                trace_path: None,
                witnesses_path: None,
                sidecar_path: None,
            },
        );
    }

    let queue = vec![units[0].clone()];
    let active_workers = HashMap::new();
    let completed_set: HashSet<RangeWorkUnit> = units.iter().cloned().collect();
    let retry_counts = HashMap::new();
    let cfg = test_handshake_config();

    let raw = capture_raw_checkpoint_snapshot(
        &queue,
        &active_workers,
        &completed_set,
        &retry_counts,
        &committed_map,
        7,
    );
    assert_eq!(raw.committed_units.len(), 4);
    assert_eq!(raw.next_attempt_id, 7);

    let schema = raw.into_checkpoint_schema(Some(cfg.clone()));
    let ids: Vec<usize> = schema
        .committed_units
        .iter()
        .map(|u| u.work_unit_id)
        .collect();
    assert_eq!(ids, vec![0, 1, 2, 3]);
    assert_eq!(schema.next_attempt_id, 7);
    assert_eq!(schema.handshake_config, Some(cfg));
}

#[test]
fn test_controller_checkpoint_interval_throttling_shutdown_flush_and_resume() {
    let tmp = TempTestDir::new("controller_interval_throttle");
    let checkpoint = tmp.path_str("controller_throttled_checkpoint.json");

    let num_units = 8usize;
    let units: Vec<RangeWorkUnit> = (0..num_units)
        .map(|i| RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![i as u64],
            end_bound: vec![(i + 1) as u64],
        })
        .collect();

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "throttle-test-token";
    let shutdown_flag = Arc::new(AtomicBool::new(false));
    let flush_times: Arc<Mutex<Vec<Instant>>> = Arc::new(Mutex::new(Vec::new()));
    let flush_times_hook = Arc::clone(&flush_times);
    let hook: Arc<dyn Fn() + Send + Sync> = Arc::new(move || {
        flush_times_hook.lock().unwrap().push(Instant::now());
    });

    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = units.clone();
    let checkpoint_clone = checkpoint.clone();
    let shutdown_ctrl = Arc::clone(&shutdown_flag);
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone,
            no_resume: false,
        };
        run_controller_with_config_impl(
            &addr_clone,
            ctrl_units,
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            ControllerRunOptions {
                shutdown_flag: Some(shutdown_ctrl.as_ref()),
                drain_timeout: Duration::from_secs(2),
                checkpoint_interval_sec: 1,
                ..ControllerRunOptions::default()
            },
            Some(hook),
            None,
        )
    });
    thread::sleep(Duration::from_millis(50));

    let (mut reader, writer) = connect_and_handshake(&addr, token, &cfg);
    reader
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();

    // Helper closure to request and complete one unit.
    let mut complete_one = || {
        send_message(&writer, &Message::RequestWork).unwrap();
        let a = match recv_message(&mut reader).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
            &writer,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 10,
                ap: 1,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: a.range,
            }),
        )
        .unwrap();
    };

    // Burst 1: complete 2 units quickly. Because checkpoint_interval_sec == 1, no flush should have run yet.
    complete_one();
    complete_one();
    thread::sleep(Duration::from_millis(150));
    assert_eq!(
        flush_times.lock().unwrap().len(),
        0,
        "Checkpoint writer must throttle flushes before the 1s interval elapses"
    );

    // Wait for the first 1s interval to elapse and observe exactly 1 coalesced flush.
    let deadline1 = Instant::now() + Duration::from_secs(3);
    while flush_times.lock().unwrap().is_empty() && Instant::now() < deadline1 {
        thread::sleep(Duration::from_millis(25));
    }
    assert_eq!(
        flush_times.lock().unwrap().len(),
        1,
        "Expected first throttled checkpoint flush after 1s interval"
    );

    // Burst 2: complete 2 more units immediately after flush 1. No second flush should fire yet.
    complete_one();
    complete_one();
    thread::sleep(Duration::from_millis(150));
    assert_eq!(
        flush_times.lock().unwrap().len(),
        1,
        "Second flush must be throttled until at least 1s after first flush"
    );

    // Wait for the second 1s interval to elapse and verify spacing between intermediate flushes.
    let deadline2 = Instant::now() + Duration::from_secs(3);
    while flush_times.lock().unwrap().len() < 2 && Instant::now() < deadline2 {
        thread::sleep(Duration::from_millis(25));
    }
    {
        let times = flush_times.lock().unwrap();
        assert_eq!(times.len(), 2, "Expected second throttled checkpoint flush");
        let spacing = times[1].duration_since(times[0]);
        assert!(
            spacing >= Duration::from_millis(950),
            "Intermediate flushes must be spaced by at least ~1s, got {:?}",
            spacing
        );
    }

    // Burst 3: complete 1 more unit (5 completed total, 3 remaining) and immediately trigger shutdown_flag.
    // Shutdown must bypass the remaining 1s interval and flush the final dirty state before returning.
    complete_one();
    thread::sleep(Duration::from_millis(50));
    let shutdown_triggered_at = Instant::now();
    shutdown_flag.store(true, Ordering::Release);

    let first_out = ctrl_handle.join().unwrap().unwrap();
    let shutdown_elapsed = shutdown_triggered_at.elapsed();
    assert!(
        shutdown_elapsed < Duration::from_millis(900),
        "Shutdown flush should bypass remaining flush interval, took {:?}",
        shutdown_elapsed
    );
    assert!(first_out.interrupted_by_signal);
    assert!(!first_out.is_complete);
    assert_eq!(first_out.completed_work_units, 5);

    // Confirm final flush occurred during shutdown and checkpoint on disk reflects all 5 completed units.
    assert!(
        flush_times.lock().unwrap().len() >= 3,
        "Expected immediate final flush on shutdown"
    );
    let saved_json = fs::read_to_string(&checkpoint).unwrap();
    let saved_schema: CheckpointSchema = serde_json::from_str(&saved_json).unwrap();
    assert_eq!(saved_schema.completed.len(), 5);
    assert_eq!(saved_schema.pending.len(), 3);
    assert!(saved_schema.active.is_empty());
    assert_eq!(saved_schema.committed_units.len(), 5);
    assert_eq!(saved_schema.handshake_config, Some(cfg.clone()));

    // Resume a second controller from the saved checkpoint and finish the remaining 3 units.
    let listener2 = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr2 = listener2.local_addr().unwrap().to_string();
    drop(listener2);

    let addr2_clone = addr2.clone();
    let ctrl_cfg2 = cfg.clone();
    let ctrl_units2 = units.clone();
    let checkpoint_clone2 = checkpoint.clone();
    let ctrl_handle2 = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone2,
            no_resume: false,
        };
        let shutdown2 = AtomicBool::new(false);
        run_controller_with_options(
            &addr2_clone,
            ctrl_units2,
            &ckpt_cfg,
            &ctrl_cfg2,
            token,
            ControllerRunOptions {
                shutdown_flag: Some(&shutdown2),
                checkpoint_interval_sec: 1,
                ..ControllerRunOptions::default()
            },
        )
    });
    thread::sleep(Duration::from_millis(50));

    let (mut reader2, writer2) = connect_and_handshake(&addr2, token, &cfg);
    reader2
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();
    let mut resumed_completed = 0usize;
    loop {
        send_message(&writer2, &Message::RequestWork).unwrap();
        match recv_message(&mut reader2).unwrap() {
            Message::WorkUnit(Some(a)) => {
                send_message(
                    &writer2,
                    &Message::Event(crate::events::SearchEvent::DFSComplete {
                        total_branches: 10,
                        ap: 1,
                        rp: 0,
                        bp: 0,
                        math_interruptions: 0,
                        range: a.range,
                    }),
                )
                .unwrap();
                resumed_completed += 1;
            }
            Message::WorkUnit(None) => break,
            other => panic!("Unexpected reply on resume: {:?}", other),
        }
    }
    assert_eq!(resumed_completed, 3);

    let resumed_out = ctrl_handle2.join().unwrap().unwrap();
    assert!(resumed_out.is_complete);
    assert!(!resumed_out.interrupted_by_signal);
    assert_eq!(resumed_out.completed_work_units, num_units);
    assert_eq!(resumed_out.completed_ranges.len(), num_units);
    assert_eq!(resumed_out.telemetry.total_branches, num_units * 10);
    assert_eq!(resumed_out.telemetry.abundance_pruned, num_units);

    let final_json = fs::read_to_string(&checkpoint).unwrap();
    let final_schema: CheckpointSchema = serde_json::from_str(&final_json).unwrap();
    assert_eq!(final_schema.completed.len(), num_units);
    assert!(final_schema.pending.is_empty());
    assert!(final_schema.active.is_empty());
    assert_eq!(final_schema.committed_units.len(), num_units);
    assert_eq!(final_schema.handshake_config, Some(cfg));

    cleanup_staging_dir(&resumed_out.staging_dir);
}
