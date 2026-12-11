use super::*;

#[test]
fn test_legacy_checkpoint_without_sidecar_path_deserializes_cleanly() {
    let tmp_dir = TempTestDir::new("legacy_ckpt");
    let ckpt_path = tmp_dir.path().join("legacy_checkpoint.json");

    // Build a real CheckpointSchema JSON and explicitly strip `sidecar_path` from
    // `committed_units[0]` to simulate a legacy checkpoint file written before this field existed.
    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let schema = CheckpointSchema {
        active: vec![],
        pending: vec![],
        completed: vec![u0.clone()],
        retries: vec![],
        committed_units: vec![CommittedUnitArtifact {
            work_unit_id: 0,
            range: u0,
            telemetry: CommittedUnitTelemetry {
                total_branches: 42,
                abundance_pruned: 5,
                raycast_pruned: 2,
                boundary_pruned: 1,
            },
            trace_path: Some("/tmp/old_trace.jsonl".to_string()),
            witnesses_path: None,
            sidecar_path: None,
        }],
        next_attempt_id: 2,
        handshake_config: None,
    };
    let mut legacy_json = serde_json::to_value(&schema).unwrap();
    legacy_json["committed_units"][0]
        .as_object_mut()
        .unwrap()
        .remove("sidecar_path");
    assert!(legacy_json["committed_units"][0]
        .get("sidecar_path")
        .is_none());
    fs::write(&ckpt_path, serde_json::to_string(&legacy_json).unwrap()).unwrap();

    let loaded = load_checkpoint_state(&ckpt_path.to_string_lossy(), vec![]);
    assert!(loaded.loaded_from_disk);
    assert!(!loaded.was_corrupt);
    assert_eq!(loaded.committed_units.len(), 1);
    let art = loaded.committed_units.values().next().unwrap();
    assert_eq!(art.work_unit_id, 0);
    assert_eq!(art.sidecar_path, None);
    assert_eq!(art.telemetry.total_branches, 42);
}

#[test]
fn test_distributed_matching_unresolved_candidate_emits_candidate_and_hashes_sidecar() {
    use crate::biguint_verify::sigma_square_from_sorted_factors_biguint;
    use crate::sidecar_resolver::{
        run_sidecar_post_pass, SidecarResolutionBudget, UnresolvedCandidateRecord,
    };
    use num_bigint::BigUint;
    use num_traits::One;

    let tmp_dir = TempTestDir::new("dist_match");
    let ckpt_path = tmp_dir.path().join("dist_match_ckpt.json");
    let sidecar_path = tmp_dir.path().join("dist_match_sidecar.log");

    // Seed a Phase 1 overflow entry in the controller's sidecar log.
    let overflow_line = serde_json::to_string(&crate::events::SearchEvent::Overflow {
        p: "1000003".to_string(),
        pow: 120,
    })
    .unwrap();
    fs::write(&sidecar_path, format!("{}\n", overflow_line)).unwrap();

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

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "sidecar-match-token";

    let ctrl_addr = addr.clone();
    let ctrl_ckpt = ckpt_path.to_string_lossy().to_string();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = vec![u0.clone(), u1.clone()];
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ctrl_ckpt,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &ctrl_addr, ctrl_units, &ckpt_cfg, &ctrl_cfg, token, &shutdown,
        )
    });

    thread::sleep(std::time::Duration::from_millis(40));

    // Construct a matching >256-bit unresolved candidate.
    let p1 = BigUint::from(100_003u64);
    let p2 = (BigUint::one() << 127usize) - BigUint::one();
    let z = &p1 * &p2 * &p2;
    let exact_s_r = sigma_square_from_sorted_factors_biguint(&[p1.clone(), p2.clone(), p2.clone()]);
    let matching_rec = UnresolvedCandidateRecord {
        n_l: "9".to_string(),
        z: z.to_string(),
        required_s_r: exact_s_r.to_string(),
        reason: "partial_factorization".to_string(),
    };

    // First worker sends a SidecarBatch then disconnects without DFSComplete:
    // its uncommitted records must be discarded and never pollute sidecar_hash.
    {
        let (mut reader, stream_mutex) = connect_and_handshake(&addr, token, &cfg);
        send_message(&stream_mutex, &Message::RequestWork).unwrap();
        let assignment = match recv_message::<_, Message>(&mut reader).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
            &stream_mutex,
            &Message::SidecarBatch {
                work_unit_id: assignment.work_unit_id,
                attempt_id: assignment.attempt_id,
                candidates: vec![UnresolvedCandidateRecord {
                    n_l: "777".to_string(),
                    z: "15".to_string(),
                    required_s_r: "1".to_string(),
                    reason: "abandoned_worker_must_be_discarded".to_string(),
                }],
            },
        )
        .unwrap();
        // Drop connection without sending DFSComplete.
    }

    thread::sleep(std::time::Duration::from_millis(40));

    // Healthy worker completes both units, injecting the matching candidate on unit 0.
    let (mut reader, stream_mutex) = connect_and_handshake(&addr, token, &cfg);
    loop {
        send_message(&stream_mutex, &Message::RequestWork).unwrap();
        match recv_message::<_, Message>(&mut reader) {
            Ok(Message::WorkUnit(Some(assignment))) => {
                if assignment.work_unit_id == 0 {
                    stream_sidecar_candidates_in_batches(
                        &stream_mutex,
                        assignment.work_unit_id,
                        assignment.attempt_id,
                        vec![matching_rec.clone()],
                    )
                    .unwrap();
                }
                send_message(
                    &stream_mutex,
                    &Message::Event(crate::events::SearchEvent::DFSComplete {
                        total_branches: 10,
                        ap: 1,
                        rp: 1,
                        bp: 0,
                        math_interruptions: 0,
                        range: assignment.range,
                    }),
                )
                .unwrap();
            }
            Ok(Message::WorkUnit(None)) | Err(_) => break,
            other => panic!("Unexpected message: {:?}", other),
        }
    }

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.is_complete);
    assert_eq!(ctrl_out.committed_sidecar_paths.len(), 1);

    merge_committed_sidecars(
        &ctrl_out.committed_sidecar_paths,
        &sidecar_path.to_string_lossy(),
    )
    .unwrap();
    let merged_content = fs::read_to_string(&sidecar_path).unwrap();
    assert!(merged_content.contains("1000003"));
    assert!(merged_content.contains(&z.to_string()));
    assert!(!merged_content.contains("abandoned_worker_must_be_discarded"));

    crate::sidecar_resolver::clear_pending_unresolved_candidates();
    let (tx, rx) = crossbeam_channel::unbounded();
    let summary = run_sidecar_post_pass(
        &sidecar_path.to_string_lossy(),
        SidecarResolutionBudget::default(),
        Some(&tx),
    )
    .unwrap();
    assert_eq!(summary.total_candidates, 1);
    assert_eq!(summary.matches_found, 1);
    assert_eq!(summary.unresolved_count, 0);
    let emitted = rx
        .try_recv()
        .expect("Controller post-pass must emit SearchEvent::Candidate");
    assert!(matches!(
        emitted,
        crate::events::SearchEvent::Candidate { .. }
    ));

    let sidecar_bytes = fs::read(&sidecar_path).unwrap();
    let expected_hash = hex::encode(Sha256::digest(&sidecar_bytes));
    assert_eq!(
        crate::compute_sidecar_hash(&sidecar_path.to_string_lossy()),
        expected_hash
    );
}

#[test]
fn test_distributed_unresolvable_candidate_blocks_certificate_signing() {
    use crate::sidecar_resolver::{SidecarResolutionBudget, UnresolvedCandidateRecord};
    use num_bigint::BigUint;
    use num_traits::One;

    let tmp_dir = TempTestDir::new("dist_unresolvable");
    let ckpt_path = tmp_dir.path().join("dist_unresolvable_ckpt.json");
    let sidecar_path = tmp_dir.path().join("dist_unresolvable_sidecar.log");

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "sidecar-unresolvable-token";

    let ctrl_addr = addr.clone();
    let ctrl_ckpt = ckpt_path.to_string_lossy().to_string();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = vec![u0];
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ctrl_ckpt,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &ctrl_addr, ctrl_units, &ckpt_cfg, &ctrl_cfg, token, &shutdown,
        )
    });

    thread::sleep(std::time::Duration::from_millis(40));

    // 196-bit hard semiprime that cannot factor under a tiny rho budget.
    let p1 = (BigUint::one() << 89usize) - BigUint::one();
    let p2 = (BigUint::one() << 107usize) - BigUint::one();
    let hard_z = (&p1 * &p2).to_string();

    let (mut reader, stream_mutex) = connect_and_handshake(&addr, token, &cfg);
    send_message(&stream_mutex, &Message::RequestWork).unwrap();
    let assignment = match recv_message::<_, Message>(&mut reader).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    stream_sidecar_candidates_in_batches(
        &stream_mutex,
        assignment.work_unit_id,
        assignment.attempt_id,
        vec![UnresolvedCandidateRecord {
            n_l: "9".to_string(),
            z: hard_z,
            required_s_r: "123456789".to_string(),
            reason: "rho_exhausted".to_string(),
        }],
    )
    .unwrap();
    send_message(
        &stream_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 15,
            ap: 2,
            rp: 1,
            bp: 0,
            math_interruptions: 0,
            range: assignment.range,
        }),
    )
    .unwrap();

    let mut ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.is_complete);
    assert_eq!(ctrl_out.telemetry.math_interruptions, 0);

    merge_committed_sidecars(
        &ctrl_out.committed_sidecar_paths,
        &sidecar_path.to_string_lossy(),
    )
    .unwrap();

    let tiny_budget = SidecarResolutionBudget {
        trial_division_limit: 100,
        pollard_rho_max_iterations: 5,
        pollard_rho_restarts: 1,
        pocklington_max_bases: 5,
    };
    crate::sidecar_resolver::clear_pending_unresolved_candidates();
    let (summary_opt, sidecar_hash) = crate::resolve_merged_sidecar_and_hash(
        &sidecar_path.to_string_lossy(),
        tiny_budget,
        None,
        &mut ctrl_out.telemetry,
    );
    let summary = summary_opt.expect("post-pass must return summary");
    assert_eq!(summary.unresolved_count, 1);
    assert_eq!(ctrl_out.telemetry.math_interruptions, 1);
    assert!(!sidecar_hash.is_empty());
    assert!(
        crate::validate_certificate_readiness(
            ctrl_out.telemetry.math_interruptions,
            ctrl_out.telemetry.math_interruptions > 0,
        )
        .is_err(),
        "Controller must refuse to sign formal_certificate.json when unresolved candidates remain"
    );
}

#[test]
fn test_sidecar_batch_chunking_stays_below_max_frame_size_and_controller_recovers_missing_sidecar()
{
    use crate::sidecar_resolver::UnresolvedCandidateRecord;

    // 1. Verify stream_sidecar_candidates_in_batches splits >1 MiB into multiple frames
    //    each strictly below MAX_FRAME_SIZE.
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let receiver = thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        let mut frames = 0usize;
        let mut total_recs = 0usize;
        while let Ok(msg) = recv_message::<_, Message>(&mut stream) {
            if let Message::SidecarBatch { candidates, .. } = msg {
                let wire = serde_json::to_vec(&candidates).unwrap();
                assert!(wire.len() < MAX_FRAME_SIZE);
                frames += 1;
                total_recs += candidates.len();
            }
        }
        (frames, total_recs)
    });

    let client = TcpStream::connect(addr).unwrap();
    let stream_mutex = Arc::new(Mutex::new(client));
    let big_pad = "9".repeat(200_000);
    let recs: Vec<UnresolvedCandidateRecord> = (0..8)
        .map(|i| UnresolvedCandidateRecord {
            n_l: format!("{}", i),
            z: big_pad.clone(),
            required_s_r: "1".to_string(),
            reason: "oversized_test".to_string(),
        })
        .collect();
    stream_sidecar_candidates_in_batches(&stream_mutex, 0, 1, recs).unwrap();
    drop(stream_mutex);

    let (frames, total_recs) = receiver.join().unwrap();
    assert!(
        frames >= 2,
        "Expected chunked SidecarBatch frames, got {}",
        frames
    );
    assert_eq!(total_recs, 8);

    // 2. Verify controller checkpoint resume re-queues a committed unit whose sidecar file is missing.
    let tmp_dir = TempTestDir::new("ctrl_missing_sidecar");
    let ckpt_path = tmp_dir.path().join("ctrl_missing_sidecar_ckpt.json");
    let missing_path = tmp_dir.path().join("deleted_unit_0_sidecar.jsonl");

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let schema = CheckpointSchema {
        active: vec![],
        pending: vec![],
        completed: vec![u0.clone()],
        retries: vec![],
        committed_units: vec![CommittedUnitArtifact {
            work_unit_id: 0,
            range: u0.clone(),
            telemetry: CommittedUnitTelemetry::default(),
            trace_path: None,
            witnesses_path: None,
            sidecar_path: Some(missing_path.to_string_lossy().to_string()),
        }],
        next_attempt_id: 3,
        handshake_config: None,
    };
    fs::write(&ckpt_path, serde_json::to_string(&schema).unwrap()).unwrap();

    let ctrl_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let ctrl_addr = ctrl_listener.local_addr().unwrap().to_string();
    drop(ctrl_listener);

    let cfg = test_handshake_config();
    let token = "ctrl-recover-token";
    let ctrl_addr_clone = ctrl_addr.clone();
    let ctrl_ckpt = ckpt_path.to_string_lossy().to_string();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = vec![u0.clone()];
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ctrl_ckpt,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &ctrl_addr_clone,
            ctrl_units,
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &shutdown,
        )
    });

    thread::sleep(std::time::Duration::from_millis(40));

    let (mut reader, w_stream) = connect_and_handshake(&ctrl_addr, token, &cfg);
    send_message(&w_stream, &Message::RequestWork).unwrap();
    let assignment = match recv_message::<_, Message>(&mut reader).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected re-queued WorkUnit(Some), got {:?}", other),
    };
    assert_eq!(assignment.range, u0);
    stream_sidecar_candidates_in_batches(
        &w_stream,
        assignment.work_unit_id,
        assignment.attempt_id,
        vec![UnresolvedCandidateRecord {
            n_l: "9".to_string(),
            z: "15".to_string(),
            required_s_r: "1".to_string(),
            reason: "recomputed_after_missing_sidecar".to_string(),
        }],
    )
    .unwrap();
    send_message(
        &w_stream,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 10,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: assignment.range,
        }),
    )
    .unwrap();

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.is_complete);
    assert_eq!(ctrl_out.committed_sidecar_paths.len(), 1);
    assert!(Path::new(&ctrl_out.committed_sidecar_paths[0].1).exists());
}

#[test]
fn test_distributed_e2e_real_worker_and_controller_raycast_sidecar_resolution() {
    use crate::sidecar_resolver::SidecarResolutionBudget;

    crate::lean_ffi::initialize_lean_runtime();

    let tmp = TempTestDir::new("dist_e2e_real_raycast_sidecar");
    let ckpt_path = tmp.path().join("dist_e2e_raycast_ckpt.json");
    let sidecar_path = tmp.path().join("dist_e2e_raycast_sidecar.log");

    // z = M_61^3 is a 183-bit odd composite that exceeds fast-path Pollard-rho in
    // phase4_exact_ray_casting (deferred to sidecar with math_interruptions == 0) and
    // is cleanly resolved via perfect-power splitting + Pocklington in resolve_merged_sidecar_and_hash.
    let m61 = (Uint::one() << 61u32) - Uint::one();
    let z_unresolved = m61 * m61 * m61;
    let target_min = z_unresolved * z_unresolved;
    let target_bound = (z_unresolved + Uint::one()) * (z_unresolved + Uint::one());
    let stop_threshold = Uint::from_u32(9);

    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![],
        end_bound: vec![],
    };

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "dist-e2e-raycast-sidecar-token";

    let ctrl_addr = addr.clone();
    let ctrl_ckpt = ckpt_path.to_string_lossy().to_string();
    let ctrl_cfg = cfg.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ctrl_ckpt,
            no_resume: true,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &ctrl_addr,
            vec![unit],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &shutdown,
        )
    });

    thread::sleep(Duration::from_millis(40));

    let w_addr = addr.clone();
    let w_cfg = cfg.clone();
    let worker_handle = thread::spawn(move || {
        let div3_components = vec![PrimePower {
            p: 3,
            two_e: 2,
            val: Uint::from_u32(9),
            sigma: Uint::from_u32(13),
            sigma_factors: vec![Uint::from_u32(13)],
            needs_rho: vec![],
            abundance_fp: 1_444_444_444_444,
        }];
        let empty_components: Vec<PrimePower> = vec![];
        let suffix_abundance = vec![2_000_000_000_000u128; 4];
        let sigma_cache = SigmaCache::new();
        let div3_ctx = PartitionWorkerContext {
            components: &div3_components,
            suffix_abundance: &suffix_abundance,
            total_weight_scaled: 1,
            sigma_cache: &sigma_cache,
            max_idx_3: 0,
            max_idx_5: 0,
        };
        let cop3_ctx = PartitionWorkerContext {
            components: &empty_components,
            suffix_abundance: &suffix_abundance,
            total_weight_scaled: 1,
            sigma_cache: &sigma_cache,
            max_idx_3: 0,
            max_idx_5: 0,
        };
        let shutdown = AtomicBool::new(false);
        run_in_rayon_pool(1, || {
            run_worker(
                &w_addr,
                &div3_ctx,
                &cop3_ctx,
                &stop_threshold,
                &target_min,
                &target_bound,
                &[],
                &w_cfg,
                token,
                &shutdown,
            )
        })
    });

    let worker_out = worker_handle
        .join()
        .unwrap()
        .expect("real worker should complete cleanly");
    assert_eq!(worker_out.telemetry.math_interruptions, 0);

    let mut ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(
        ctrl_out.is_complete,
        "Controller must commit unit with deferred raycast candidate"
    );
    assert_eq!(ctrl_out.telemetry.math_interruptions, 0);
    assert_eq!(ctrl_out.committed_sidecar_paths.len(), 1);

    merge_committed_sidecars(
        &ctrl_out.committed_sidecar_paths,
        &sidecar_path.to_string_lossy(),
    )
    .unwrap();
    let merged_content = fs::read_to_string(&sidecar_path).unwrap();
    assert!(
        merged_content.contains(&z_unresolved.to_string()),
        "Merged distributed sidecar must contain streamed candidate z = M_61^3"
    );

    crate::sidecar_resolver::clear_pending_unresolved_candidates();
    let (summary_opt, sidecar_hash) = crate::certificate::resolve_merged_sidecar_and_hash(
        &sidecar_path.to_string_lossy(),
        SidecarResolutionBudget::default(),
        None,
        &mut ctrl_out.telemetry,
    );
    let summary = summary_opt.expect("Sidecar post-pass summary must be present");
    assert_eq!(summary.total_candidates, 1);
    assert_eq!(summary.resolved_non_matches, 1);
    assert_eq!(summary.unresolved_count, 0);
    assert_eq!(ctrl_out.telemetry.math_interruptions, 0);
    assert!(!sidecar_hash.is_empty());
    assert!(crate::validate_certificate_readiness(
        ctrl_out.telemetry.math_interruptions,
        ctrl_out.telemetry.math_interruptions > 0,
    )
    .is_ok());

    cleanup_staging_dir(&ctrl_out.staging_dir);
}
