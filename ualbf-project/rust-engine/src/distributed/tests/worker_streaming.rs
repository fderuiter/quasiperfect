use super::*;

fn read_vm_hwm_kib() -> Option<u64> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            return rest.split_whitespace().next()?.parse::<u64>().ok();
        }
    }
    None
}

#[test]
#[ignore = "Manual multi-unit worker throughput and peak RSS benchmark"]
fn bench_multi_unit_worker_throughput_and_memory() {
    const NUM_UNITS: usize = 500;
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let cfg = test_handshake_config();
    let token = "bench-worker-token";
    let server_cfg = cfg.clone();

    let server_handle = thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

        let mut trace_chunks = 0usize;
        let mut trace_lines = 0usize;
        for unit_id in 0..NUM_UNITS {
            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            let range = RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![],
                end_bound: vec![],
            };
            write_framed_msg(
                &mut stream,
                &Message::WorkUnit(Some(WorkAssignment {
                    work_unit_id: unit_id,
                    attempt_id: (unit_id + 1) as u64,
                    range,
                })),
            )
            .unwrap();

            loop {
                match recv_message::<_, Message>(&mut stream).unwrap() {
                    Message::TraceChunk { lines, .. } => {
                        trace_chunks += 1;
                        trace_lines += lines.len();
                    }
                    Message::Event(crate::events::SearchEvent::DFSComplete { .. }) => break,
                    _ => {}
                }
            }
        }

        let req_end: Message = recv_message(&mut stream).unwrap();
        assert!(matches!(req_end, Message::RequestWork));
        write_framed_msg(&mut stream, &Message::WorkUnit(None)).unwrap();
        (trace_chunks, trace_lines)
    });

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let shutdown = AtomicBool::new(false);
    let hwm_before = read_vm_hwm_kib().unwrap_or(0);
    let start = Instant::now();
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
            ReconnectPolicy::default(),
            &shutdown,
        )
    })
    .expect("benchmark worker should complete cleanly");
    let elapsed = start.elapsed();
    let hwm_after = read_vm_hwm_kib().unwrap_or(0);
    let (trace_chunks, trace_lines) = server_handle.join().unwrap();

    assert_eq!(out.explored_ranges.len(), NUM_UNITS);
    let units_per_sec = NUM_UNITS as f64 / elapsed.as_secs_f64();
    println!(
        "BENCH_RESULT units={} elapsed_ms={:.2} throughput_units_per_sec={:.1} trace_chunks={} trace_lines={} vm_hwm_before_kib={} vm_hwm_after_kib={}",
        NUM_UNITS,
        elapsed.as_secs_f64() * 1000.0,
        units_per_sec,
        trace_chunks,
        trace_lines,
        hwm_before,
        hwm_after,
    );
}

#[test]
fn test_inline_trace_buffer_chunks_reuses_capacity_and_latches_transport_error() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();

    let server_handle = thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        let mut received = Vec::new();
        loop {
            match recv_message::<_, Message>(&mut stream) {
                Ok(Message::TraceChunk {
                    work_unit_id,
                    attempt_id,
                    seq,
                    lines,
                }) => {
                    received.push((work_unit_id, attempt_id, seq, lines));
                }
                Ok(Message::ReleaseWork { .. }) => break,
                Ok(other) => panic!("Unexpected message: {:?}", other),
                Err(e) => panic!("Unexpected read error: {}", e),
            }
        }
        received
    });

    let client = TcpStream::connect(addr).unwrap();
    let stream_mutex = Arc::new(Mutex::new(client));

    let mut buf = InlineTraceBuffer::new();
    // Unit 1: push enough data to trigger multiple chunks (> STREAM_CHUNK_TARGET_BYTES)
    buf.begin_unit(10, 1, Arc::clone(&stream_mutex));
    let big_line = "x".repeat(STREAM_CHUNK_TARGET_BYTES / 2 + 128);
    buf.push_line(big_line.clone());
    buf.push_line(big_line.clone());
    buf.push_line("tail_unit_1".to_string());
    buf.finish_unit(true).unwrap();

    let cap_after_unit1 = buf.capacity();
    assert!(
        cap_after_unit1 > 0,
        "InlineTraceBuffer must retain Vec capacity after finish_unit"
    );
    assert!(buf.is_stream_ok());

    // Unit 2: verify seq resets to 0 and capacity is preserved
    buf.begin_unit(11, 2, Arc::clone(&stream_mutex));
    buf.push_line("unit_2_line_a".to_string());
    buf.push_line("unit_2_line_b".to_string());
    buf.finish_unit(true).unwrap();
    assert!(
        buf.capacity() >= cap_after_unit1,
        "InlineTraceBuffer must reuse capacity across work units"
    );

    // Signal end of stream to server
    send_message(
        &stream_mutex,
        &Message::ReleaseWork {
            work_unit_id: 0,
            attempt_id: 0,
        },
    )
    .unwrap();

    let chunks = server_handle.join().unwrap();
    assert_eq!(
        chunks.len(),
        3,
        "Expected 2 chunks for unit 10 + 1 chunk for unit 11"
    );
    assert_eq!((chunks[0].0, chunks[0].1, chunks[0].2), (10, 1, 0));
    assert_eq!(chunks[0].3.len(), 1);
    assert_eq!((chunks[1].0, chunks[1].1, chunks[1].2), (10, 1, 1));
    assert_eq!(chunks[1].3.len(), 2);
    assert_eq!(chunks[1].3[1], "tail_unit_1");
    assert_eq!((chunks[2].0, chunks[2].1, chunks[2].2), (11, 2, 0));
    assert_eq!(chunks[2].3, vec!["unit_2_line_a", "unit_2_line_b"]);

    // Transport error latching: shut down write half and verify stream_ok flips to false
    // without panicking or blocking further writes, and finish_unit propagates the error.
    let _ = stream_mutex
        .lock()
        .unwrap()
        .shutdown(std::net::Shutdown::Both);
    buf.begin_unit(12, 3, Arc::clone(&stream_mutex));
    buf.push_line(big_line.clone());
    buf.push_line(big_line);
    assert!(
        !buf.is_stream_ok(),
        "InlineTraceBuffer must latch stream_ok=false on transport error"
    );
    buf.push_line("ignored_after_error".to_string());
    assert!(
        buf.finish_unit(true).is_err(),
        "InlineTraceBuffer::finish_unit must return Err when trace transport failed"
    );
}

#[test]
fn test_inline_trace_buffer_final_flush_failure_returns_err() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let server_handle = thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        drop(stream);
    });

    let client = TcpStream::connect(addr).unwrap();
    server_handle.join().unwrap();
    let stream_mutex = Arc::new(Mutex::new(client));
    let _ = stream_mutex
        .lock()
        .unwrap()
        .shutdown(std::net::Shutdown::Both);

    let mut buf = InlineTraceBuffer::new();
    buf.begin_unit(7, 1, Arc::clone(&stream_mutex));
    // Push a small line that stays buffered until finish_unit(true)
    buf.push_line("{\"event\":\"node\",\"id\":1}".to_string());
    assert!(
        buf.is_stream_ok(),
        "Buffered line should not have triggered a chunk send yet"
    );

    let flush_res = buf.finish_unit(true);
    assert!(
        flush_res.is_err(),
        "Final flush on broken TCP stream must return Err so worker aborts DFSComplete"
    );
    assert!(!buf.is_stream_ok());
}

#[test]
fn test_worker_connection_session_heartbeats_flush_ordering_and_raii_drop() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();

    let server_handle = thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(3)))
            .unwrap();

        let mut msgs = Vec::new();
        while let Ok(msg) = recv_message::<_, Message>(&mut stream) {
            msgs.push(msg);
        }
        msgs
    });

    let client = TcpStream::connect(addr).unwrap();
    let stream_mutex = Arc::new(Mutex::new(client));

    {
        let session =
            WorkerConnectionSession::spawn(Arc::clone(&stream_mutex), Duration::from_millis(50));

        // Idle period before any unit starts: no heartbeats should be emitted.
        thread::sleep(Duration::from_millis(130));
        send_message(
            &stream_mutex,
            &Message::ReleaseWork {
                work_unit_id: 1,
                attempt_id: 1,
            },
        )
        .unwrap();

        // Active unit period: heartbeats should be emitted and events forwarded before flush ack.
        session.begin_unit();
        thread::sleep(Duration::from_millis(140));
        for phase in 1..=3 {
            session
                .event_sender()
                .send(crate::events::SearchEvent::Phase {
                    phase,
                    name: format!("phase_{}", phase),
                })
                .unwrap();
        }
        session.flush_unit();

        // Sentinel sent immediately after flush_unit() must arrive AFTER all 3 SearchEvents.
        send_message(
            &stream_mutex,
            &Message::ReleaseWork {
                work_unit_id: 2,
                attempt_id: 2,
            },
        )
        .unwrap();

        // Idle period after flush_unit(): no more heartbeats should be emitted.
        thread::sleep(Duration::from_millis(130));
        // RAII Drop joins the persistent thread here.
    }

    let _ = stream_mutex
        .lock()
        .unwrap()
        .shutdown(std::net::Shutdown::Both);
    drop(stream_mutex);

    let msgs = server_handle.join().unwrap();

    let sentinel1_pos = msgs
        .iter()
        .position(|m| {
            matches!(
                m,
                Message::ReleaseWork {
                    work_unit_id: 1,
                    ..
                }
            )
        })
        .expect("sentinel 1 must be received");
    let sentinel2_pos = msgs
        .iter()
        .position(|m| {
            matches!(
                m,
                Message::ReleaseWork {
                    work_unit_id: 2,
                    ..
                }
            )
        })
        .expect("sentinel 2 must be received");

    // 1. No heartbeats before begin_unit()
    assert!(
        !msgs[..sentinel1_pos]
            .iter()
            .any(|m| matches!(m, Message::Heartbeat)),
        "Must not emit Heartbeat while idle before unit starts"
    );

    // 2. At least one Heartbeat during active unit
    let active_slice = &msgs[sentinel1_pos + 1..sentinel2_pos];
    assert!(
        active_slice.iter().any(|m| matches!(m, Message::Heartbeat)),
        "Must emit Heartbeat while unit is active"
    );

    // 3. All 3 SearchEvents arrived before sentinel 2 (i.e. before flush_unit returned)
    let event_phases: Vec<u32> = active_slice
        .iter()
        .filter_map(|m| match m {
            Message::Event(crate::events::SearchEvent::Phase { phase, .. }) => Some(*phase),
            _ => None,
        })
        .collect();
    assert_eq!(
        event_phases,
        vec![1, 2, 3],
        "All in-flight SearchEvents must arrive in order before flush_unit() returns"
    );

    // 4. No heartbeats after flush_unit()
    assert!(
        !msgs[sentinel2_pos + 1..]
            .iter()
            .any(|m| matches!(m, Message::Heartbeat)),
        "Must not emit Heartbeat while idle after flush_unit()"
    );
}

#[test]
fn test_worker_multi_unit_trace_assembly_and_reconnect_recovery() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let cfg = test_handshake_config();
    let token = "multi-unit-trace-reconnect-token";
    let server_cfg = cfg.clone();

    let server_handle = thread::spawn(move || {
        // Connection 1: serve units 0 and 1, then drop connection on next RequestWork.
        let mut unit_traces: std::collections::HashMap<usize, Vec<(u64, Vec<String>)>> =
            std::collections::HashMap::new();
        {
            let (mut stream, _) = listener.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

            for (unit_id, attempt_id) in [(0usize, 1u64), (1usize, 2u64)] {
                let req: Message = recv_message(&mut stream).unwrap();
                assert!(matches!(req, Message::RequestWork));
                let range = RangeWorkUnit {
                    partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                    start_bound: vec![],
                    end_bound: vec![],
                };
                write_framed_msg(
                    &mut stream,
                    &Message::WorkUnit(Some(WorkAssignment {
                        work_unit_id: unit_id,
                        attempt_id,
                        range,
                    })),
                )
                .unwrap();

                let mut expected_seq = 0u64;
                loop {
                    match recv_message::<_, Message>(&mut stream).unwrap() {
                        Message::TraceChunk {
                            work_unit_id,
                            attempt_id: got_attempt,
                            seq,
                            lines,
                        } => {
                            assert_eq!(work_unit_id, unit_id);
                            assert_eq!(got_attempt, attempt_id);
                            assert_eq!(seq, expected_seq);
                            expected_seq += 1;
                            unit_traces.entry(unit_id).or_default().push((seq, lines));
                        }
                        Message::Event(crate::events::SearchEvent::DFSComplete { .. }) => break,
                        _ => {}
                    }
                }
            }

            // Read next RequestWork and abruptly drop connection to trigger reconnect.
            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            drop(stream);
        }

        // Connection 2: accept reconnected worker, serve unit 2, then send WorkUnit(None).
        {
            let (mut stream, _) = listener.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            let range = RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![],
                end_bound: vec![],
            };
            write_framed_msg(
                &mut stream,
                &Message::WorkUnit(Some(WorkAssignment {
                    work_unit_id: 2,
                    attempt_id: 3,
                    range,
                })),
            )
            .unwrap();

            let mut expected_seq = 0u64;
            loop {
                match recv_message::<_, Message>(&mut stream).unwrap() {
                    Message::TraceChunk {
                        work_unit_id,
                        attempt_id: got_attempt,
                        seq,
                        lines,
                    } => {
                        assert_eq!(work_unit_id, 2);
                        assert_eq!(got_attempt, 3);
                        assert_eq!(seq, expected_seq);
                        expected_seq += 1;
                        unit_traces.entry(2).or_default().push((seq, lines));
                    }
                    Message::Event(crate::events::SearchEvent::DFSComplete { .. }) => break,
                    _ => {}
                }
            }

            let req_end: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req_end, Message::RequestWork));
            write_framed_msg(&mut stream, &Message::WorkUnit(None)).unwrap();
        }

        unit_traces
    });

    // Use threshold=5 so 3^2=9 >= threshold triggers a trace event on every unit.
    let mut fixture = minimal_worker_fixture();
    fixture.threshold = Uint::from_u64(5);
    fixture.target_min = Uint::from_u64(5);
    let ctx = fixture.partition_ctx();
    let policy = ReconnectPolicy {
        initial_backoff: Duration::from_millis(15),
        max_backoff: Duration::from_millis(60),
        max_consecutive_failures: 5,
    };
    let shutdown = AtomicBool::new(false);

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
    .expect("worker must recover across reconnect and complete all 3 units");

    let unit_traces = server_handle.join().unwrap();
    assert_eq!(out.explored_ranges.len(), 3);
    assert_eq!(out.telemetry.math_interruptions, 0);
    assert!(!out.interrupted_by_signal);

    if !cfg!(feature = "allow-unverified-stub-fallback")
        && should_worker_enable_trace(crate::policy::get_safe_config().enable_trace)
    {
        for unit_id in 0..3usize {
            let chunks = unit_traces
                .get(&unit_id)
                .unwrap_or_else(|| panic!("Expected trace chunks for unit {}", unit_id));
            assert!(!chunks.is_empty());
            assert_eq!(chunks[0].0, 0, "seq must start at 0 for unit {}", unit_id);
            for (_, lines) in chunks {
                assert!(!lines.is_empty());
                for line in lines {
                    let parsed: serde_json::Value =
                        serde_json::from_str(line).expect("trace line must be valid JSON");
                    assert_eq!(
                        parsed["work_unit_id"].as_u64(),
                        Some(unit_id as u64),
                        "trace line work_unit_id must match assigned unit"
                    );
                }
            }
        }
    }
}

#[test]
fn test_byte_budget_batcher_splits_and_preserves_oversized_items() {
    let mut batcher: ByteBudgetBatcher<Vec<usize>> = ByteBudgetBatcher::new(10);
    batcher.push(6, |b| b.push(1));
    batcher.push(4, |b| b.push(2));
    // Next item pushes cur_bytes over 10 -> flushes [1, 2] and starts new batch with 3.
    batcher.push(3, |b| b.push(3));
    // Single item larger than max_bytes flushes [3] and still emits [4] on its own.
    batcher.push(25, |b| b.push(4));
    batcher.push(2, |b| b.push(5));

    let batches = batcher.finish(|b| !b.is_empty());
    assert_eq!(batches, vec![vec![1, 2], vec![3], vec![4], vec![5]]);

    // Empty batcher returns no batches.
    let empty_batcher: ByteBudgetBatcher<Vec<usize>> = ByteBudgetBatcher::new(10);
    assert!(empty_batcher.finish(|b| !b.is_empty()).is_empty());
}

#[test]
fn test_build_witness_batches_pure_chunking_and_empty_short_circuit() {
    assert!(build_witness_batches(1, 2, vec![], vec![], 1024).is_empty());

    let lattice = vec![
        serde_json::json!({"id": 1, "payload": "aaaaaaaaaa"}),
        serde_json::json!({"id": 2, "payload": "bbbbbbbbbb"}),
    ];
    let comp = vec![
        CompositenessWitness {
            candidate: "91".to_string(),
            witness_type: "miller_rabin".to_string(),
            witness: "2".to_string(),
        },
        CompositenessWitness {
            candidate: "143".to_string(),
            witness_type: "miller_rabin".to_string(),
            witness: "3".to_string(),
        },
    ];

    // Large budget packs both lattice and compositeness witnesses into one WitnessBatch.
    let single = build_witness_batches(7, 9, lattice.clone(), comp.clone(), 4096);
    assert_eq!(single.len(), 1);
    match &single[0] {
        Message::WitnessBatch {
            work_unit_id,
            attempt_id,
            lattice_witnesses,
            compositeness_witnesses,
        } => {
            assert_eq!((*work_unit_id, *attempt_id), (7, 9));
            assert_eq!(lattice_witnesses.len(), 2);
            assert_eq!(compositeness_witnesses.len(), 2);
        }
        other => panic!("Expected WitnessBatch, got {:?}", other),
    }

    // Tight budget splits across multiple batches without dropping or reordering any items.
    let split = build_witness_batches(7, 9, lattice.clone(), comp.clone(), 40);
    assert!(
        split.len() >= 3,
        "Expected tight budget to split into >= 3 batches, got {}",
        split.len()
    );
    let mut got_lattice = Vec::new();
    let mut got_comp = Vec::new();
    for msg in split {
        match msg {
            Message::WitnessBatch {
                work_unit_id,
                attempt_id,
                lattice_witnesses,
                compositeness_witnesses,
            } => {
                assert_eq!((work_unit_id, attempt_id), (7, 9));
                assert!(!lattice_witnesses.is_empty() || !compositeness_witnesses.is_empty());
                got_lattice.extend(lattice_witnesses);
                got_comp.extend(compositeness_witnesses);
            }
            other => panic!("Expected WitnessBatch, got {:?}", other),
        }
    }
    assert_eq!(got_lattice, lattice);
    assert_eq!(got_comp.len(), comp.len());
    assert_eq!(got_comp[0].candidate, comp[0].candidate);
    assert_eq!(got_comp[1].candidate, comp[1].candidate);
}

#[test]
fn test_build_sidecar_batches_pure_chunking_and_empty_short_circuit() {
    assert!(build_sidecar_batches(3, 4, vec![], 1024).is_empty());

    let recs: Vec<crate::sidecar_resolver::UnresolvedCandidateRecord> = (0..5)
        .map(|i| crate::sidecar_resolver::UnresolvedCandidateRecord {
            n_l: format!("{}", 9 + i),
            z: "49".to_string(),
            required_s_r: "7".to_string(),
            reason: format!("candidate_{}", i),
        })
        .collect();

    let split = build_sidecar_batches(3, 4, recs.clone(), 120);
    assert!(
        split.len() >= 3,
        "Expected tight sidecar budget to split into >= 3 batches, got {}",
        split.len()
    );
    let mut flat = Vec::new();
    for msg in split {
        match msg {
            Message::SidecarBatch {
                work_unit_id,
                attempt_id,
                candidates,
            } => {
                assert_eq!((work_unit_id, attempt_id), (3, 4));
                assert!(!candidates.is_empty());
                flat.extend(candidates);
            }
            other => panic!("Expected SidecarBatch, got {:?}", other),
        }
    }
    assert_eq!(flat.len(), recs.len());
    for (got, expected) in flat.iter().zip(recs.iter()) {
        assert_eq!(got.n_l, expected.n_l);
        assert_eq!(got.reason, expected.reason);
    }
}
