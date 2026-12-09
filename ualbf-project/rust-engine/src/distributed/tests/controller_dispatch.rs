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
