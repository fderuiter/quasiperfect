use super::*;

#[test]
fn test_hmac_sha256_rfc4231_vectors() {
    // RFC 4231 Test Case 1
    let key1 = [0x0bu8; 20];
    let data1 = b"Hi There";
    let expected1 = "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7";
    assert_eq!(hex::encode(hmac_sha256(&key1, data1)), expected1);

    // RFC 4231 Test Case 2
    let key2 = b"Jefe";
    let data2 = b"what do ya want for nothing?";
    let expected2 = "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843";
    assert_eq!(hex::encode(hmac_sha256(key2, data2)), expected2);
}

#[test]
fn test_handshake_rejection_invalid_token_and_config_mismatch() {
    let _tmp = TempTestDir::new("handshake_reject");
    let checkpoint = _tmp.path_str("checkpoint_test_handshake_reject.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let base_cfg = HandshakeConfig {
        target_min_log10: 37,
        target_max_log10: 43,
        sieve_limit: 200,
        max_exponent: 4,
        prefix_stop: 100_000_000_000,
        proof_mode: "axiomatic".to_string(),
        manifest_hash: "manifest_abc".to_string(),
        verified_logic_hash: "logic_xyz".to_string(),
    };
    let token = "super-secret-cluster-token";

    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![],
        end_bound: vec![],
    };

    let addr_clone = addr.clone();
    let ctrl_cfg = base_cfg.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone,
            no_resume: false,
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

    // 1. Invalid token
    {
        let client = TcpStream::connect(&addr).unwrap();
        let mut reader = client.try_clone().unwrap();
        let mutex = Arc::new(Mutex::new(client));
        let err =
            perform_worker_handshake(&mut reader, &mutex, "wrong-token", &base_cfg).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
        assert!(err.to_string().contains("Authentication failed"));
    }

    // 2. Mismatched sieve_limit
    {
        let mut bad_cfg = base_cfg.clone();
        bad_cfg.sieve_limit = 999;
        let client = TcpStream::connect(&addr).unwrap();
        let mut reader = client.try_clone().unwrap();
        let mutex = Arc::new(Mutex::new(client));
        let err = perform_worker_handshake(&mut reader, &mutex, token, &bad_cfg).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
        assert!(err.to_string().contains("sieve_limit"));
    }

    // 3. Mismatched proof_mode
    {
        let mut bad_cfg = base_cfg.clone();
        bad_cfg.proof_mode = "pure".to_string();
        let client = TcpStream::connect(&addr).unwrap();
        let mut reader = client.try_clone().unwrap();
        let mutex = Arc::new(Mutex::new(client));
        let err = perform_worker_handshake(&mut reader, &mutex, token, &bad_cfg).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
        assert!(err.to_string().contains("proof_mode"));
    }

    // 4. Mismatched verified_logic_hash
    {
        let mut bad_cfg = base_cfg.clone();
        bad_cfg.verified_logic_hash = "tampered_hash".to_string();
        let client = TcpStream::connect(&addr).unwrap();
        let mut reader = client.try_clone().unwrap();
        let mutex = Arc::new(Mutex::new(client));
        let err = perform_worker_handshake(&mut reader, &mutex, token, &bad_cfg).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
        assert!(err.to_string().contains("verified_logic_hash"));
    }

    // 5. Unauthenticated RequestWork (skipping Hello)
    {
        let client = TcpStream::connect(&addr).unwrap();
        let mut reader = client.try_clone().unwrap();
        let mutex = Arc::new(Mutex::new(client));
        let challenge: Message = recv_message(&mut reader).unwrap();
        assert!(matches!(challenge, Message::HelloChallenge { .. }));
        send_message(&mutex, &Message::RequestWork).unwrap();
        let ack: Message = recv_message(&mut reader).unwrap();
        match ack {
            Message::HelloAck {
                accepted: false,
                error: Some(msg),
            } => assert!(msg.contains("Handshake required")),
            other => panic!("Expected rejected HelloAck, got {:?}", other),
        }
    }

    // 6. Valid worker connects and finishes cleanly
    let (mut reader, mutex) = connect_and_handshake(&addr, token, &base_cfg);
    send_message(&mutex, &Message::RequestWork).unwrap();
    let assignment = match recv_message(&mut reader).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
        &mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 42,
            ap: 4,
            rp: 2,
            bp: 1,
            math_interruptions: 0,
            range: assignment.range,
        }),
    )
    .unwrap();

    let out = controller_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.telemetry.total_branches, 42);
    assert_eq!(out.telemetry.math_interruptions, 0);
    cleanup_staging_dir(&out.staging_dir);
}

#[test]
fn test_trace_assembly_and_witness_transactional_commits_across_retries() {
    let tmp = TempTestDir::new("trace_witness");
    let checkpoint = tmp.path_str("checkpoint_test_trace_witness.json");
    let merged_trace = tmp.path_str("test_merged_distributed_trace.jsonl");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "trace-witness-token";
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
            vec![u0.clone(), u1.clone()],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &shutdown,
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Worker 1 takes first unit, streams staged trace + witnesses, then fails with DFSInterrupted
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
                lines: vec![format!(
                    r#"{{"work_unit_id":{},"step_index":0,"factors":[3],"n_l":"9","s_l":"13","reason":"target_bound","verification_status":"lean: stale_attempt"}}"#,
                    a1.work_unit_id
                )],
            },
        )
        .unwrap();
    send_message(
        &m1,
        &Message::WitnessBatch {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            lattice_witnesses: vec![serde_json::json!({"dimension": 3, "t": "stale"})],
            compositeness_witnesses: vec![CompositenessWitness {
                candidate: "999".to_string(),
                witness_type: "factor".to_string(),
                witness: "3".to_string(),
            }],
        },
    )
    .unwrap();
    send_message(
        &m1,
        &Message::Event(crate::events::SearchEvent::DFSInterrupted {
            total_branches: 77,
            ap: 7,
            rp: 3,
            bp: 1,
            math_interruptions: 2,
            error_metadata: "Transient worker failure".to_string(),
            range: a1.range.clone(),
        }),
    )
    .unwrap();

    thread::sleep(Duration::from_millis(50));

    // Worker 2 retries the unit cleanly and also completes the remaining unit
    let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);
    for step_base in [0u64, 10u64] {
        send_message(&m2, &Message::RequestWork).unwrap();
        let a = match recv_message(&mut r2).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
                &m2,
                &Message::TraceChunk {
                    work_unit_id: a.work_unit_id,
                    attempt_id: a.attempt_id,
                    seq: 0,
                    lines: vec![format!(
                        r#"{{"work_unit_id":{},"step_index":{},"factors":[3,5],"n_l":"225","s_l":"403","reason":"target_bound","verification_status":"lean: clean_attempt"}}"#,
                        a.work_unit_id, step_base
                    )],
                },
            )
            .unwrap();
        send_message(
            &m2,
            &Message::WitnessBatch {
                work_unit_id: a.work_unit_id,
                attempt_id: a.attempt_id,
                lattice_witnesses: vec![serde_json::json!({
                    "dimension": 3,
                    "t": format!("clean_unit_{}", a.work_unit_id)
                })],
                compositeness_witnesses: vec![CompositenessWitness {
                    candidate: (15 + a.work_unit_id as u64).to_string(),
                    witness_type: "factor".to_string(),
                    witness: "3".to_string(),
                }],
            },
        )
        .unwrap();
        send_message(
            &m2,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 25,
                ap: 2,
                rp: 1,
                bp: 1,
                math_interruptions: 0,
                range: a.range,
            }),
        )
        .unwrap();
    }

    let out = controller_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.telemetry.total_branches, 50);
    assert_eq!(out.telemetry.abundance_pruned, 4);
    assert_eq!(out.telemetry.raycast_pruned, 2);
    assert_eq!(out.telemetry.boundary_pruned, 2);
    assert_eq!(out.telemetry.math_interruptions, 0);
    assert_eq!(out.interruption_diagnostics.len(), 1);

    // Verify witnesses: only the 2 clean units, zero stale or duplicate witnesses
    assert_eq!(out.lattice_witnesses.len(), 2);
    assert_eq!(out.lattice_witnesses[0]["t"], "clean_unit_0");
    assert_eq!(out.lattice_witnesses[1]["t"], "clean_unit_1");
    assert_eq!(out.compositeness_witnesses.len(), 2);
    assert_eq!(out.compositeness_witnesses[0].candidate, "15");
    assert_eq!(out.compositeness_witnesses[1].candidate, "16");

    // Merge traces and verify canonical order and absence of stale lines
    merge_committed_traces(&out.committed_trace_paths, &merged_trace).unwrap();
    let merged_content = fs::read_to_string(&merged_trace).unwrap();
    let lines: Vec<&str> = merged_content.lines().collect();
    assert_eq!(lines.len(), 2);
    assert!(!merged_content.contains("stale_attempt"));
    assert!(lines[0].contains(r#""work_unit_id":0"#));
    assert!(lines[1].contains(r#""work_unit_id":1"#));

    cleanup_staging_dir(&out.staging_dir);
}

#[test]
fn test_end_to_end_controller_two_workers_real_dfs_and_trace_assembly() {
    crate::lean_ffi::initialize_lean_runtime();
    let sieve_limit = 50usize;
    let max_exponent = 4u32;
    let target_min = crate::types::Uint::from_u32(10).pow(18);
    let target_bound = crate::types::Uint::from_u32(10).pow(22);
    let threshold = crate::types::Uint::from_u128(2_500);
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
    assert!(units.len() >= 2);

    let cfg = HandshakeConfig {
        target_min_log10: 18,
        target_max_log10: 22,
        sieve_limit,
        max_exponent,
        prefix_stop: 2_500,
        proof_mode: "verified".to_string(),
        manifest_hash: "e2e_manifest".to_string(),
        verified_logic_hash: "e2e_logic".to_string(),
    };
    let token = "e2e-two-worker-secret";

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    drop(listener);
    let addr = format!("127.0.0.1:{}", port);

    let tmp = TempTestDir::new("e2e_two_workers");
    let checkpoint = tmp.path_str("test_e2e_two_workers_checkpoint.json");
    let merged_trace = tmp.path_str("test_e2e_two_workers_trace.jsonl");

    let ctrl_addr = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = units.clone();
    let checkpoint_clone = checkpoint.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &ctrl_addr, ctrl_units, &ckpt_cfg, &ctrl_cfg, token, &shutdown,
        )
    });
    thread::sleep(Duration::from_millis(50));

    let mut worker_handles = Vec::new();
    for _ in 0..2 {
        let w_addr = addr.clone();
        let w_div3_vc = div3_vc.clone();
        let w_div3_sigma = div3_sigma.clone();
        let w_div3_suffix = div3_suffix.clone();
        let w_cop3_vc = cop3_vc.clone();
        let w_cop3_sigma = cop3_sigma.clone();
        let w_cop3_suffix = cop3_suffix.clone();
        let w_thresh = threshold;
        let w_tmin = target_min;
        let w_tbound = target_bound;
        let w_illegal = illegal_z_valuations.clone();
        let w_cfg = cfg.clone();
        worker_handles.push(thread::spawn(move || {
            let div3_ctx = PartitionWorkerContext {
                components: &w_div3_vc,
                suffix_abundance: &w_div3_suffix,
                total_weight_scaled: div3_weight,
                sigma_cache: &w_div3_sigma,
                max_idx_3: div3_max3,
                max_idx_5: div3_max5,
            };
            let cop3_ctx = PartitionWorkerContext {
                components: &w_cop3_vc,
                suffix_abundance: &w_cop3_suffix,
                total_weight_scaled: cop3_weight,
                sigma_cache: &w_cop3_sigma,
                max_idx_3: cop3_max3,
                max_idx_5: cop3_max5,
            };
            let shutdown = AtomicBool::new(false);
            run_in_rayon_pool(2, || {
                run_worker(
                    &w_addr, &div3_ctx, &cop3_ctx, &w_thresh, &w_tmin, &w_tbound, &w_illegal,
                    &w_cfg, token, &shutdown,
                )
            })
        }));
    }

    for h in worker_handles {
        let worker_out = h.join().unwrap().expect("worker should complete cleanly");
        assert_eq!(worker_out.telemetry.math_interruptions, 0);
    }

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.is_complete);
    assert_eq!(ctrl_out.telemetry.math_interruptions, 0);
    assert_eq!(ctrl_out.completed_ranges.len(), units.len());
    if !cfg!(feature = "allow-unverified-stub-fallback") {
        assert!(ctrl_out.telemetry.total_branches > 0);
    }

    // Verify dual-partition completeness and path continuity via verification_lib
    verify_both_partitions_complete(&ctrl_out.completed_ranges)
        .expect("both divisible_by_3 and coprime_to_3 partitions must be complete");
    let ranges_json = serde_json::to_string(&ctrl_out.completed_ranges).unwrap();
    verification_lib::compute_path_continuity(&ranges_json).expect("path continuity must hold");

    // Merge committed traces into canonical trace.jsonl and verify JSONL validity
    merge_committed_traces(&ctrl_out.committed_trace_paths, &merged_trace).unwrap();
    let merged = fs::read_to_string(&merged_trace).unwrap();
    let lines: Vec<&str> = merged.lines().filter(|l| !l.trim().is_empty()).collect();
    if !cfg!(feature = "allow-unverified-stub-fallback") {
        assert!(!lines.is_empty(), "merged trace.jsonl must be non-empty");
    }
    for line in &lines {
        let v: serde_json::Value =
            serde_json::from_str(line).expect("each trace line must be valid JSON");
        let uid = v
            .get("work_unit_id")
            .and_then(|x| x.as_u64())
            .expect("work_unit_id must be present");
        assert!((uid as usize) < units.len());
    }

    cleanup_staging_dir(&ctrl_out.staging_dir);
    assert!(!ctrl_out.staging_dir.exists());
}

#[test]
fn test_verify_both_partitions_complete_rejects_single_partition() {
    let div3_only = vec![RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![],
        end_bound: vec![],
    }];
    let err =
        verify_both_partitions_complete(&div3_only).expect_err("single partition must be rejected");
    assert!(err.contains("coprime_to_3"), "unexpected error: {}", err);

    let cop3_only = vec![RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![],
        end_bound: vec![],
    }];
    let err =
        verify_both_partitions_complete(&cop3_only).expect_err("single partition must be rejected");
    assert!(err.contains("divisible_by_3"), "unexpected error: {}", err);

    let both = vec![
        RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![],
            end_bound: vec![],
        },
        RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::CoprimeTo3,
            start_bound: vec![],
            end_bound: vec![],
        },
    ];
    assert!(verify_both_partitions_complete(&both).is_ok());
}
