use super::*;

#[test]
fn test_run_controller_telemetry_and_ranges() {
    let _tmp = TempTestDir::new("telemetry");
    let checkpoint = _tmp.path_str("checkpoint_test_telemetry.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let unit1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };
    let unit2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![2],
        end_bound: vec![3],
    };

    let addr_clone = addr.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(&addr_clone, vec![unit1, unit2], &checkpoint_clone)
    });

    thread::sleep(Duration::from_millis(50));

    let (mut client_reader, client_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg1: Message = recv_message(&mut client_reader).unwrap();
    let work1 = match msg1 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 50,
            ap: 5,
            rp: 2,
            bp: 1,
            math_interruptions: 1,
            range: work1.clone(),
        }),
    )
    .unwrap();

    // Task was re-queued due to math_interruptions > 0; request it again and complete it
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg1_retry: Message = recv_message(&mut client_reader).unwrap();
    let work1_retry = match msg1_retry {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 50,
            ap: 5,
            rp: 3,
            bp: 1,
            math_interruptions: 0,
            range: work1_retry,
        }),
    )
    .unwrap();

    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg2: Message = recv_message(&mut client_reader).unwrap();
    let work2 = match msg2 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 100,
            ap: 10,
            rp: 5,
            bp: 2,
            math_interruptions: 3,
            range: work2.clone(),
        }),
    )
    .unwrap();

    // Task was re-queued due to math_interruptions > 0; request it again and complete it
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg2_retry: Message = recv_message(&mut client_reader).unwrap();
    let work2_retry = match msg2_retry {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 100,
            ap: 10,
            rp: 5,
            bp: 2,
            math_interruptions: 0,
            range: work2_retry,
        }),
    )
    .unwrap();

    let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(is_complete);
    assert_eq!(telemetry.total_branches, 150);
    assert_eq!(telemetry.abundance_pruned, 15);
    assert_eq!(telemetry.raycast_pruned, 8);
    assert_eq!(telemetry.boundary_pruned, 3);
    assert_eq!(telemetry.math_interruptions, 0);
    assert_eq!(ranges.len(), 2);
}

#[test]
fn test_duplicate_work_request_requeues_task() {
    let _tmp = TempTestDir::new("duplicate");
    let checkpoint = _tmp.path_str("checkpoint_test_duplicate.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let unit1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![10],
        end_bound: vec![20],
    };
    let unit2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![20],
        end_bound: vec![30],
    };

    let addr_clone = addr.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(&addr_clone, vec![unit1, unit2], &checkpoint_clone)
    });

    thread::sleep(Duration::from_millis(50));

    let (mut client_reader, client_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    // First RequestWork
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg1: Message = recv_message(&mut client_reader).unwrap();
    let _first_work = match msg1 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit on first request"),
    };

    // Send duplicate RequestWork before completing first_work
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg2: Message = recv_message(&mut client_reader).unwrap();
    let replacement_work = match msg2 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit on duplicate request"),
    };

    // Complete the replacement work unit
    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 50,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: replacement_work,
        }),
    )
    .unwrap();

    // Request and complete the remaining work unit
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg3: Message = recv_message(&mut client_reader).unwrap();
    let final_work = match msg3 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit on final request"),
    };

    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 50,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: final_work,
        }),
    )
    .unwrap();

    let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(is_complete);
    assert_eq!(telemetry.total_branches, 100);
    assert_eq!(ranges.len(), 2);
}

#[test]
fn test_lagging_worker_event_rejection() {
    let _tmp = TempTestDir::new("lagging");
    let checkpoint = _tmp.path_str("checkpoint_test_lagging.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let unit1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![10],
        end_bound: vec![20],
    };

    let addr_clone = addr.clone();
    let unit1_clone = unit1.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(&addr_clone, vec![unit1_clone], &checkpoint_clone)
    });

    thread::sleep(Duration::from_millis(50));

    let (mut client_reader, client_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg1: Message = recv_message(&mut client_reader).unwrap();
    let real_work = match msg1 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    // Client attempts to report completion for an invalid / non-matching range [99, 100]
    let invalid_work = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![99],
        end_bound: vec![100],
    };

    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 50,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: invalid_work,
        }),
    )
    .unwrap();

    thread::sleep(Duration::from_millis(50));

    // Now report completion with the valid matching range so controller can finish
    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 100,
            ap: 5,
            rp: 2,
            bp: 1,
            math_interruptions: 0,
            range: real_work,
        }),
    )
    .unwrap();

    let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(is_complete);
    assert_eq!(telemetry.total_branches, 100);
    assert_eq!(ranges.len(), 1);
    assert_eq!(ranges[0], unit1);
}

#[test]
fn test_requeued_task_completion_deduplication() {
    let _tmp = TempTestDir::new("dedup");
    let checkpoint = _tmp.path_str("checkpoint_test_dedup.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let unit1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![100],
        end_bound: vec![200],
    };
    let unit2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![200],
        end_bound: vec![300],
    };

    let addr_clone = addr.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(
            &addr_clone,
            vec![unit1.clone(), unit2.clone()],
            &checkpoint_clone,
        )
    });

    thread::sleep(Duration::from_millis(50));

    // Client 1 connects and requests work
    let (mut client1_reader, client1_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    send_message(&client1_mutex, &Message::RequestWork).unwrap();
    let msg1: Message = recv_message(&mut client1_reader).unwrap();
    let work_assigned_to_c1 = match msg1 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    // Client 1 closes connection without completing (task is recovered by controller)
    drop(client1_reader);
    drop(client1_mutex);

    thread::sleep(Duration::from_millis(50));

    // Client 2 connects and requests work (gets recovered task)
    let (mut client2_reader, client2_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    send_message(&client2_mutex, &Message::RequestWork).unwrap();
    let msg2: Message = recv_message(&mut client2_reader).unwrap();
    let work_assigned_to_c2_first = match msg2 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };
    assert_eq!(work_assigned_to_c1, work_assigned_to_c2_first);

    // Client 2 completes first task
    send_message(
        &client2_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 150,
            ap: 10,
            rp: 5,
            bp: 2,
            math_interruptions: 0,
            range: work_assigned_to_c2_first.clone(),
        }),
    )
    .unwrap();

    // Client 2 requests second task
    send_message(&client2_mutex, &Message::RequestWork).unwrap();
    let msg3: Message = recv_message(&mut client2_reader).unwrap();
    let work_assigned_to_c2_second = match msg3 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    // Client 2 completes second task
    send_message(
        &client2_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 250,
            ap: 20,
            rp: 10,
            bp: 4,
            math_interruptions: 0,
            range: work_assigned_to_c2_second,
        }),
    )
    .unwrap();

    let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(is_complete);
    assert_eq!(telemetry.total_branches, 400);
    assert_eq!(ranges.len(), 2);
}

#[test]
fn test_bounded_task_requeue_on_dfs_interrupted() {
    let _tmp = TempTestDir::new("interrupted");
    let checkpoint = _tmp.path_str("checkpoint_test_interrupted.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![10, 20],
        end_bound: vec![30, 40],
    };
    let work_units = vec![u1.clone()];

    let addr_clone = addr.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(&addr_clone, work_units, &checkpoint_clone)
    });
    thread::sleep(Duration::from_millis(50));

    let (mut client_reader, client_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    // 1st request -> work unit assigned
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg: Message = recv_message(&mut client_reader).unwrap();
    let task1 = match msg {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };
    assert_eq!(task1, u1);

    // 1st result -> DFSInterrupted
    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSInterrupted {
            total_branches: 10,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 1,
            error_metadata: "Evaluation interruption".to_string(),
            range: task1.clone(),
        }),
    )
    .unwrap();

    thread::sleep(Duration::from_millis(50));

    // 2nd request -> task re-queued and reassigned
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg2: Message = recv_message(&mut client_reader).unwrap();
    let task2 = match msg2 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };
    assert_eq!(task2, u1);

    // 2nd result -> DFSComplete
    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 20,
            ap: 2,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: task2,
        }),
    )
    .unwrap();

    let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(is_complete);
    assert_eq!(telemetry.total_branches, 20);
    assert_eq!(telemetry.abundance_pruned, 2);
    assert_eq!(telemetry.math_interruptions, 0);
    assert_eq!(ranges.len(), 1);
}

#[test]
fn test_bounded_task_requeue_exceed_max_retries() {
    let _tmp = TempTestDir::new("exceed");
    let checkpoint = _tmp.path_str("checkpoint_test_exceed.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![100, 200],
        end_bound: vec![300, 400],
    };
    let work_units = vec![u1.clone()];

    let addr_clone = addr.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(&addr_clone, work_units, &checkpoint_clone)
    });
    thread::sleep(Duration::from_millis(50));

    let (mut client_reader, client_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    // Attempt 1..=4 interruptions (exceeding DEFAULT_MAX_RETRIES = 3)
    for i in 1..=4 {
        send_message(&client_mutex, &Message::RequestWork).unwrap();
        let msg: Message = recv_message(&mut client_reader).unwrap();
        let task = match msg {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit on attempt {}", i),
        };
        assert_eq!(task, u1);

        send_message(
            &client_mutex,
            &Message::Event(crate::events::SearchEvent::DFSInterrupted {
                total_branches: 5,
                ap: 0,
                rp: 0,
                bp: 0,
                math_interruptions: 1,
                error_metadata: "Persistent evaluation error".to_string(),
                range: task,
            }),
        )
        .unwrap();

        thread::sleep(Duration::from_millis(50));
    }

    let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(!is_complete);
    assert_eq!(telemetry.math_interruptions, 4);
    assert!(ranges.is_empty()); // Range was NOT completed
}

#[test]
fn test_run_controller_incomplete_run_returns_false() {
    let tmp = TempTestDir::new("incomplete");
    let checkpoint = tmp.path_str("checkpoint.json");

    // 1. Test total_units == 0 returns is_complete == false
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let (_, _, is_complete_empty) =
        run_controller_with_checkpoint(&addr, vec![], &checkpoint).unwrap();
    assert!(!is_complete_empty);

    // 2. Test invalid bind address returns error
    let unit1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };
    let bind_res =
        run_controller_with_checkpoint("invalid_address:99999", vec![unit1], &checkpoint);
    assert!(bind_res.is_err());

    // 3. Test partial checkpoint resumption returns error on invalid address
    let unit_done = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![10],
        end_bound: vec![20],
    };
    let unit_pending = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![20],
        end_bound: vec![30],
    };
    save_checkpoint(
        &checkpoint,
        std::slice::from_ref(&unit_pending),
        &HashMap::new(),
        &HashSet::from([unit_done.clone()]),
        &HashMap::new(),
        &HashMap::new(),
        1,
    );

    let res_partial = run_controller_with_checkpoint("invalid_address:99999", vec![], &checkpoint);
    assert!(res_partial.is_err());
    assert!(fs::metadata(&checkpoint).is_ok());
}

#[test]
fn test_run_controller_socket_bind_error() {
    let tmp = TempTestDir::new("bind_error");
    let checkpoint = tmp.path_str("checkpoint.json");
    let bound_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = bound_listener.local_addr().unwrap().to_string();

    let res = run_controller_with_checkpoint(&addr, vec![], &checkpoint);
    assert!(res.is_err());
    match res {
        Err(ControllerError::BindError { addr: err_addr, .. }) => {
            assert_eq!(err_addr, addr);
        }
        _ => panic!("Expected ControllerError::BindError"),
    }
}

#[test]
fn test_distributed_adaptive_bundle_controller_multilevel_and_resume() {
    use crate::dfs_tree::{emit_adaptive_sharded_proof_tree_bundle, AdaptiveShardConfig};
    use crate::distributed::bundle_controller::{
        run_bundle_controller, BundleControllerOptions, DISTRIBUTED_BUNDLE_CHECKPOINT_FILE,
    };
    use crate::proof_tree_io::ProofTreeBundleManifest;

    let bound = crate::types::Uint::from_u128(1_000_000_000_000u128);
    let adaptive_cfg = AdaptiveShardConfig {
        initial_shard_depth: 1,
        max_shard_nodes: 25,
        max_shard_bytes: 64 * 1024,
        split_depth_step: 2,
    };

    // Baseline local adaptive bundle for manifest parity comparison.
    let local_dir = TempTestDir::new("dist_bundle_local_ref");
    let local_summary =
        emit_adaptive_sharded_proof_tree_bundle(bound, local_dir.path(), adaptive_cfg, None, false)
            .expect("local adaptive bundle should succeed");
    assert!(local_summary.sub_skeleton_shards > 0);
    assert!(local_summary.max_level >= 1);

    // Distributed run with 2 concurrent worker connections.
    let dist_dir = TempTestDir::new("dist_bundle_run");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let handshake_cfg = test_handshake_config();
    let token = "bundle-test-secret".to_string();
    let ctrl_addr = addr.clone();
    let ctrl_dir = dist_dir.path().to_path_buf();
    let ctrl_hs = handshake_cfg.clone();
    let ctrl_tok = token.clone();

    let ctrl_handle = thread::spawn(move || {
        run_bundle_controller(
            &ctrl_addr,
            bound,
            &ctrl_dir,
            &ctrl_hs,
            &ctrl_tok,
            BundleControllerOptions {
                shutdown_flag: None,
                drain_timeout: Duration::from_secs(5),
                initial_shard_depth: adaptive_cfg.initial_shard_depth,
                adaptive_config: adaptive_cfg,
                no_resume: false,
                heartbeat_timeout_override: Some(30),
            },
        )
    });

    thread::sleep(Duration::from_millis(50));

    // Spawn 2 workers using the real worker protocol loop.
    let mut worker_handles = Vec::new();
    for _ in 0..2 {
        let w_addr = addr.clone();
        let w_hs = handshake_cfg.clone();
        let w_tok = token.clone();
        worker_handles.push(thread::spawn(move || {
            let empty_comps: Vec<crate::types::PrimePower> = Vec::new();
            let empty_suffix: Vec<u128> = vec![1];
            let sigma_cache = crate::math_utils::SigmaCache::new();
            let div3_ctx = PartitionWorkerContext {
                components: &empty_comps,
                suffix_abundance: &empty_suffix,
                total_weight_scaled: 0,
                sigma_cache: &sigma_cache,
                max_idx_3: 0,
                max_idx_5: 0,
            };
            let coprime3_ctx = PartitionWorkerContext {
                components: &empty_comps,
                suffix_abundance: &empty_suffix,
                total_weight_scaled: 0,
                sigma_cache: &sigma_cache,
                max_idx_3: 0,
                max_idx_5: 0,
            };
            let stop_threshold = crate::types::Uint::from_u64(1);
            let target_min = crate::types::Uint::from_u64(1);
            let shutdown = AtomicBool::new(false);
            run_in_rayon_pool(1, || {
                run_worker_with_policy_and_trace(
                    &w_addr,
                    &div3_ctx,
                    &coprime3_ctx,
                    &stop_threshold,
                    &target_min,
                    &bound,
                    &[],
                    &w_hs,
                    &w_tok,
                    ReconnectPolicy {
                        initial_backoff: Duration::from_millis(10),
                        max_backoff: Duration::from_millis(50),
                        max_consecutive_failures: 10,
                    },
                    Duration::from_secs(1),
                    false,
                    &shutdown,
                )
            })
            .expect("bundle worker should exit cleanly")
        }));
    }

    let ctrl_out = ctrl_handle
        .join()
        .unwrap()
        .expect("bundle controller should succeed");
    for h in worker_handles {
        let _ = h.join().unwrap();
    }

    assert!(ctrl_out.is_complete);
    assert!(!ctrl_out.interrupted_by_signal);
    let dist_summary = ctrl_out.summary.expect("completed bundle summary");
    assert_eq!(dist_summary.manifest_sha256, local_summary.manifest_sha256);
    assert_eq!(dist_summary.root_sha256, local_summary.root_sha256);
    assert_eq!(dist_summary.shard_count, local_summary.shard_count);
    assert_eq!(dist_summary.max_level, local_summary.max_level);
    assert_eq!(
        dist_summary.sub_skeleton_shards,
        local_summary.sub_skeleton_shards
    );
    assert!(!dist_dir
        .path()
        .join(DISTRIBUTED_BUNDLE_CHECKPOINT_FILE)
        .exists());

    // Verify resume path: interrupt controller immediately before workers finish, verify checkpoint
    // exists, then resume and verify identical manifest_sha256.
    let resume_dir = TempTestDir::new("dist_bundle_resume");
    let listener2 = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr2 = listener2.local_addr().unwrap().to_string();
    drop(listener2);

    let pre_shutdown = AtomicBool::new(true);
    let interrupted = run_bundle_controller(
        &addr2,
        bound,
        resume_dir.path(),
        &handshake_cfg,
        &token,
        BundleControllerOptions {
            shutdown_flag: Some(&pre_shutdown),
            drain_timeout: Duration::from_millis(50),
            initial_shard_depth: adaptive_cfg.initial_shard_depth,
            adaptive_config: adaptive_cfg,
            no_resume: false,
            heartbeat_timeout_override: Some(30),
        },
    )
    .expect("interrupted bundle controller should save checkpoint cleanly");
    assert!(interrupted.interrupted_by_signal);
    assert!(!interrupted.is_complete);
    assert!(resume_dir
        .path()
        .join(DISTRIBUTED_BUNDLE_CHECKPOINT_FILE)
        .exists());

    let listener3 = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr3 = listener3.local_addr().unwrap().to_string();
    drop(listener3);
    let resume_addr = addr3.clone();
    let resume_dir_path = resume_dir.path().to_path_buf();
    let resume_hs = handshake_cfg.clone();
    let resume_tok = token.clone();
    let resume_ctrl = thread::spawn(move || {
        run_bundle_controller(
            &resume_addr,
            bound,
            &resume_dir_path,
            &resume_hs,
            &resume_tok,
            BundleControllerOptions {
                shutdown_flag: None,
                drain_timeout: Duration::from_secs(5),
                initial_shard_depth: adaptive_cfg.initial_shard_depth,
                adaptive_config: adaptive_cfg,
                no_resume: false,
                heartbeat_timeout_override: Some(30),
            },
        )
    });
    thread::sleep(Duration::from_millis(50));

    let empty_comps: Vec<crate::types::PrimePower> = Vec::new();
    let empty_suffix: Vec<u128> = vec![1];
    let sigma_cache = crate::math_utils::SigmaCache::new();
    let div3_ctx = PartitionWorkerContext {
        components: &empty_comps,
        suffix_abundance: &empty_suffix,
        total_weight_scaled: 0,
        sigma_cache: &sigma_cache,
        max_idx_3: 0,
        max_idx_5: 0,
    };
    let coprime3_ctx = PartitionWorkerContext {
        components: &empty_comps,
        suffix_abundance: &empty_suffix,
        total_weight_scaled: 0,
        sigma_cache: &sigma_cache,
        max_idx_3: 0,
        max_idx_5: 0,
    };
    let stop_threshold = crate::types::Uint::from_u64(1);
    let target_min = crate::types::Uint::from_u64(1);
    let shutdown = AtomicBool::new(false);
    run_in_rayon_pool(1, || {
        run_worker_with_policy_and_trace(
            &addr3,
            &div3_ctx,
            &coprime3_ctx,
            &stop_threshold,
            &target_min,
            &bound,
            &[],
            &handshake_cfg,
            &token,
            ReconnectPolicy {
                initial_backoff: Duration::from_millis(10),
                max_backoff: Duration::from_millis(50),
                max_consecutive_failures: 10,
            },
            Duration::from_secs(1),
            false,
            &shutdown,
        )
    })
    .expect("resume worker should exit cleanly");

    let resumed_out = resume_ctrl
        .join()
        .unwrap()
        .expect("resumed bundle controller should succeed");
    assert!(resumed_out.is_complete);
    let resumed_summary = resumed_out.summary.expect("resumed bundle summary");
    assert_eq!(
        resumed_summary.manifest_sha256,
        local_summary.manifest_sha256
    );
    assert!(!resume_dir
        .path()
        .join(DISTRIBUTED_BUNDLE_CHECKPOINT_FILE)
        .exists());

    let manifest: ProofTreeBundleManifest =
        serde_json::from_slice(&fs::read(&resumed_summary.manifest_path).unwrap()).unwrap();
    assert_eq!(manifest.shards.len(), local_summary.shard_count);
}

#[test]
fn test_bundle_controller_shutdown_bounded_with_unfinished_handshake() {
    use crate::distributed::bundle_controller::{run_bundle_controller, BundleControllerOptions};

    let dist_dir = TempTestDir::new("dist_bundle_bounded_shutdown");
    let bound = crate::types::Uint::from_u64(10_000_000);
    let adaptive_cfg = crate::dfs_tree::AdaptiveShardConfig {
        initial_shard_depth: 1,
        max_shard_nodes: 256,
        max_shard_bytes: 128 * 1024,
        split_depth_step: 1,
    };

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let handshake_cfg = test_handshake_config();
    let token = "bounded-shutdown-token".to_string();
    let shutdown_flag = Arc::new(AtomicBool::new(false));

    let ctrl_addr = addr.clone();
    let ctrl_dir = dist_dir.path().to_path_buf();
    let ctrl_hs = handshake_cfg.clone();
    let ctrl_tok = token.clone();
    let ctrl_shutdown = Arc::clone(&shutdown_flag);
    let ctrl_handle = thread::spawn(move || {
        run_bundle_controller(
            &ctrl_addr,
            bound,
            &ctrl_dir,
            &ctrl_hs,
            &ctrl_tok,
            BundleControllerOptions {
                shutdown_flag: Some(&ctrl_shutdown),
                drain_timeout: Duration::from_millis(50),
                initial_shard_depth: adaptive_cfg.initial_shard_depth,
                adaptive_config: adaptive_cfg,
                no_resume: false,
                heartbeat_timeout_override: Some(30),
            },
        )
    });

    // Connect a client BEFORE shutdown and stall after reading HelloChallenge (unfinished handshake).
    let mut stalled_pre = {
        let start = Instant::now();
        loop {
            match TcpStream::connect(&addr) {
                Ok(s) => break s,
                Err(_) if start.elapsed() < Duration::from_secs(2) => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(e) => panic!("Failed to connect pre-shutdown stalled client: {}", e),
            }
        }
    };
    stalled_pre
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();
    match recv_message::<_, Message>(&mut stalled_pre).unwrap() {
        Message::HelloChallenge { .. } => {}
        other => panic!(
            "Expected HelloChallenge for pre-shutdown client, got {:?}",
            other
        ),
    }

    // Trigger shutdown while stalled_pre is mid-handshake (never sends Hello).
    let shutdown_started = Instant::now();
    shutdown_flag.store(true, Ordering::Release);

    // Wait briefly so the controller enters its shutdown drain loop.
    thread::sleep(Duration::from_millis(25));

    // Connect a second client DURING shutdown drain and leave its handshake unfinished too.
    let mut stalled_during = TcpStream::connect(&addr).unwrap();
    stalled_during
        .set_read_timeout(Some(Duration::from_secs(1)))
        .unwrap();
    match recv_message::<_, Message>(&mut stalled_during).unwrap() {
        Message::HelloChallenge { .. } => {}
        other => panic!(
            "Expected HelloChallenge for during-shutdown stalled client, got {:?}",
            other
        ),
    }

    // Connect a responsive late worker during shutdown drain and verify it still receives
    // the clean draining HelloAck rather than an abrupt reset.
    let mut responsive = TcpStream::connect(&addr).unwrap();
    responsive
        .set_read_timeout(Some(Duration::from_secs(1)))
        .unwrap();
    responsive
        .set_write_timeout(Some(Duration::from_secs(1)))
        .unwrap();
    let nonce = match recv_message::<_, Message>(&mut responsive).unwrap() {
        Message::HelloChallenge { nonce } => nonce,
        other => panic!(
            "Expected HelloChallenge for responsive worker, got {:?}",
            other
        ),
    };
    let auth_tag = compute_handshake_hmac(&token, &nonce, &handshake_cfg);
    let responsive_mutex = Arc::new(Mutex::new(responsive.try_clone().unwrap()));
    send_message(
        &responsive_mutex,
        &Message::Hello {
            nonce,
            auth_tag,
            config: handshake_cfg.clone(),
        },
    )
    .unwrap();
    match recv_message::<_, Message>(&mut responsive).unwrap() {
        Message::HelloAck {
            accepted: false,
            error: Some(err),
        } => {
            assert!(
                err.to_lowercase().contains("draining"),
                "Expected draining rejection reason, got: {}",
                err
            );
        }
        other => panic!(
            "Expected draining HelloAck for responsive worker during shutdown, got {:?}",
            other
        ),
    }

    // Keep both stalled_pre and stalled_during open while joining controller to prove
    // shutdown completes within its bound without waiting for stalled peers to close.
    let ctrl_out = ctrl_handle
        .join()
        .unwrap()
        .expect("bundle controller should shut down cleanly within bound");
    let elapsed = shutdown_started.elapsed();
    drop(stalled_pre);
    drop(stalled_during);

    assert!(ctrl_out.interrupted_by_signal);
    assert!(!ctrl_out.is_complete);
    assert!(
        elapsed < Duration::from_secs(2),
        "Bundle controller shutdown with unfinished handshakes took {:?}, exceeding bound",
        elapsed
    );
}
