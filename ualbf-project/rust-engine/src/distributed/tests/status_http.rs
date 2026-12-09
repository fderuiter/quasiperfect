use super::*;

#[test]
fn test_controller_status_snapshot_and_http_endpoints() {
    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5],
        end_bound: vec![7],
    };
    let u2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![7],
        end_bound: vec![11],
    };

    let work_queue = Arc::new(Mutex::new(vec![u2.clone()]));
    let mut active_map = HashMap::new();
    active_map.insert(
        7,
        ActiveWorkerState {
            work_unit_id: 1,
            attempt_id: 4,
            active_task: u1.clone(),
            last_heartbeat: Instant::now() - Duration::from_secs(2),
        },
    );
    let active_workers = Arc::new(Mutex::new(active_map));
    let mut completed_map = HashSet::new();
    completed_map.insert(u0.clone());
    let completed_set = Arc::new(Mutex::new(completed_map));
    let mut retry_map = HashMap::new();
    retry_map.insert(u1.clone(), 2);
    let retry_counts = Arc::new(Mutex::new(retry_map));
    let mut hb_map = HashMap::new();
    hb_map.insert(7, Instant::now() - Duration::from_secs(2));
    let worker_heartbeats = Arc::new(Mutex::new(hb_map));

    let state = Arc::new(ControllerStatusState {
        work_queue,
        active_workers,
        completed_set,
        retry_counts,
        worker_heartbeats,
        total_units: 3,
        initial_completed: 0,
        started_at: Instant::now() - Duration::from_secs(4),
    });

    let snap = state.snapshot();
    assert_eq!(snap.total_units, 3);
    assert_eq!(snap.completed, 1);
    assert_eq!(snap.pending, 1);
    assert_eq!(snap.active_workers, 1);
    assert_eq!(snap.retries, 2);
    assert!(snap.elapsed_sec >= 3.5);
    assert!(snap.units_per_sec > 0.0);
    assert!(snap.eta_sec.unwrap() > 0.0);
    assert_eq!(snap.workers.len(), 1);
    assert_eq!(snap.workers[0].worker_id, 7);
    assert_eq!(snap.workers[0].work_unit_id, 1);
    assert_eq!(snap.workers[0].attempt_id, 4);
    assert!(snap.workers[0].heartbeat_age_sec >= 1.5);

    // Bind an ephemeral HTTP listener and exercise all status routes & auth
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let state_srv = Arc::clone(&state);
    let srv_handle = thread::spawn(move || {
        for _ in 0..6 {
            let (stream, _) = listener.accept().unwrap();
            handle_status_http_connection(stream, &state_srv, "secret-token");
        }
    });

    // 1. /healthz returns 200 without auth
    let (code, body) = send_http_request(&addr, "GET /healthz HTTP/1.1\r\nHost: localhost\r\n\r\n");
    assert_eq!(code, 200);
    assert_eq!(body.trim(), "ok");

    // 2. /status without token returns 401
    let (code, _) = send_http_request(&addr, "GET /status HTTP/1.1\r\nHost: localhost\r\n\r\n");
    assert_eq!(code, 401);

    // 3. /status with wrong token returns 401
    let (code, _) = send_http_request(
        &addr,
        "GET /status HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer wrong\r\n\r\n",
    );
    assert_eq!(code, 401);

    // 4. /status with valid bearer token returns 200 and valid ControllerStatusSnapshot JSON
    let (code, body) = send_http_request(
        &addr,
        "GET /status HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer secret-token\r\n\r\n",
    );
    assert_eq!(code, 200);
    let parsed: ControllerStatusSnapshot =
        serde_json::from_str(&body).expect("valid ControllerStatusSnapshot JSON");
    assert_eq!(parsed.total_units, 3);
    assert_eq!(parsed.completed, 1);
    assert_eq!(parsed.pending, 1);
    assert_eq!(parsed.active_workers, 1);
    assert_eq!(parsed.retries, 2);
    assert!(!body.contains("secret-token"));

    // 5. POST /status returns 405 Method Not Allowed
    let (code, _) = send_http_request(&addr, "POST /status HTTP/1.1\r\nHost: localhost\r\n\r\n");
    assert_eq!(code, 405);

    // 6. GET /unknown returns 404 Not Found
    let (code, _) = send_http_request(&addr, "GET /unknown HTTP/1.1\r\nHost: localhost\r\n\r\n");
    assert_eq!(code, 404);

    srv_handle.join().unwrap();
}

#[test]
fn test_controller_live_periodic_status_and_http_shutdown() {
    let ctrl_probe = TcpListener::bind("127.0.0.1:0").unwrap();
    let ctrl_addr = ctrl_probe.local_addr().unwrap().to_string();
    drop(ctrl_probe);

    let status_probe = TcpListener::bind("127.0.0.1:0").unwrap();
    let status_addr = status_probe.local_addr().unwrap().to_string();
    drop(status_probe);

    let tmp_dir = TempTestDir::new("ctrl_status");
    let ckpt_str = tmp_dir.path_str("ctrl_status_test.json");

    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let cfg = HandshakeConfig::default_from_policy();
    let token = "live-status-token";

    let emitted_events: Arc<Mutex<Vec<crate::events::SearchEvent>>> =
        Arc::new(Mutex::new(Vec::new()));
    let emitted_hook_ref = Arc::clone(&emitted_events);
    let status_hook: Arc<dyn Fn(&crate::events::SearchEvent) + Send + Sync> = Arc::new(move |ev| {
        emitted_hook_ref.lock().unwrap().push(ev.clone());
    });

    let ctrl_addr_clone = ctrl_addr.clone();
    let status_addr_clone = status_addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_unit = unit.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt_str,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config_impl(
            &ctrl_addr_clone,
            vec![ctrl_unit],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            ControllerRunOptions {
                shutdown_flag: Some(&shutdown),
                status_addr: Some(&status_addr_clone),
                status_interval_sec: 1,
                ..ControllerRunOptions::default()
            },
            None,
            Some(status_hook),
        )
    });
    thread::sleep(Duration::from_millis(80));

    // Check /healthz and /status while controller is running
    let (code, body) = send_http_request(
        &status_addr,
        "GET /healthz HTTP/1.1\r\nHost: localhost\r\n\r\n",
    );
    assert_eq!(code, 200);
    assert_eq!(body.trim(), "ok");

    // Connect a worker and request the single unit so active_workers == 1
    let (mut r1, m1) = connect_and_handshake(&ctrl_addr, token, &cfg);
    send_message(&m1, &Message::RequestWork).unwrap();
    let assignment = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };

    // Wait slightly over 1s so at least one periodic ControllerStatus event fires
    thread::sleep(Duration::from_millis(1150));

    let (code, body) = send_http_request(
            &status_addr,
            "GET /status HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer live-status-token\r\n\r\n",
        );
    assert_eq!(code, 200);
    let live_snap: ControllerStatusSnapshot = serde_json::from_str(&body).unwrap();
    assert_eq!(live_snap.total_units, 1);
    assert_eq!(live_snap.completed, 0);
    assert_eq!(live_snap.pending, 0);
    assert_eq!(live_snap.active_workers, 1);
    assert_eq!(live_snap.workers.len(), 1);
    assert_eq!(live_snap.workers[0].work_unit_id, assignment.work_unit_id);
    assert_eq!(live_snap.workers[0].attempt_id, assignment.attempt_id);

    // Complete the work unit so controller shuts down cleanly
    send_message(
        &m1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 10,
            ap: 2,
            rp: 1,
            bp: 0,
            math_interruptions: 0,
            range: unit.clone(),
        }),
    )
    .unwrap();

    let ctrl_out = ctrl_handle
        .join()
        .unwrap()
        .expect("controller should finish cleanly");
    assert!(ctrl_out.is_complete);

    // Verify periodic ControllerStatus event was emitted
    let events = emitted_events.lock().unwrap();
    assert!(
        !events.is_empty(),
        "Expected at least one periodic ControllerStatus event"
    );
    match &events[0] {
        crate::events::SearchEvent::ControllerStatus {
            total_units,
            active_workers,
            elapsed_sec,
            ..
        } => {
            assert_eq!(*total_units, 1);
            assert_eq!(*active_workers, 1);
            assert!(*elapsed_sec >= 0.9);
        }
        other => panic!("Expected ControllerStatus event, got {:?}", other),
    }

    // Verify HTTP status listener shut down cleanly (port can no longer be connected to)
    assert!(
        TcpStream::connect(&status_addr).is_err(),
        "Expected HTTP status listener to close cleanly on controller shutdown"
    );
}

#[test]
fn test_inspect_checkpoint_controller_standalone_and_errors() {
    let tmp_dir = TempTestDir::new("inspect_ckpt");
    let dir = tmp_dir.path();

    // 1. Controller checkpoint with active, pending, completed, retries, and committed telemetry
    let ctrl_ckpt = dir.join("controller_ckpt.json");
    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5],
        end_bound: vec![7],
    };
    let u2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![7],
        end_bound: vec![11],
    };
    let ctrl_schema = CheckpointSchema {
        active: vec![u1.clone()],
        pending: vec![u2.clone()],
        completed: vec![u0.clone()],
        retries: vec![(u1.clone(), 2)],
        committed_units: vec![CommittedUnitArtifact {
            work_unit_id: 0,
            range: u0.clone(),
            telemetry: CommittedUnitTelemetry {
                total_branches: 1234,
                abundance_pruned: 100,
                raycast_pruned: 50,
                boundary_pruned: 12,
            },
            trace_path: None,
            witnesses_path: None,
            sidecar_path: None,
        }],
        next_attempt_id: 5,
        handshake_config: Some(HandshakeConfig::default_from_policy()),
    };
    write_checkpoint_atomic(ctrl_ckpt.to_str().unwrap(), &ctrl_schema).unwrap();

    let summary = inspect_checkpoint(ctrl_ckpt.to_str().unwrap()).unwrap();
    assert_eq!(summary.total_units, 3);
    assert_eq!(summary.completed_units, 1);
    assert_eq!(summary.active_units, 1);
    assert_eq!(summary.pending_units, 1);
    assert_eq!(summary.committed_units, 1);
    assert_eq!(summary.retried_units, 1);
    assert_eq!(summary.total_retries, 2);
    assert_eq!(summary.next_attempt_id, 5);
    assert_eq!(summary.committed_telemetry.total_branches, 1234);
    assert_eq!(summary.committed_telemetry.abundance_pruned, 100);
    assert_eq!(summary.committed_telemetry.raycast_pruned, 50);
    assert_eq!(summary.committed_telemetry.boundary_pruned, 12);

    let formatted = format_checkpoint_inspection(&summary);
    assert!(formatted.contains("total=3, completed=1, active=1, pending=1, committed=1"));
    assert!(formatted.contains("total_retries=2"));
    assert!(formatted.contains("total_branches=1234"));
    assert!(formatted.contains("Active Work Unit Bounds:"));

    // 2. Standalone checkpoint (empty retries, active=[] when cleanly paused)
    let standalone_ckpt = dir.join("standalone_ckpt.json");
    let standalone_schema = CheckpointSchema {
        active: vec![],
        pending: vec![u2.clone()],
        completed: vec![u0.clone(), u1.clone()],
        retries: vec![],
        committed_units: vec![
            CommittedUnitArtifact {
                work_unit_id: 0,
                range: u0,
                telemetry: CommittedUnitTelemetry {
                    total_branches: 500,
                    abundance_pruned: 20,
                    raycast_pruned: 10,
                    boundary_pruned: 1,
                },
                trace_path: None,
                witnesses_path: None,
                sidecar_path: None,
            },
            CommittedUnitArtifact {
                work_unit_id: 1,
                range: u1,
                telemetry: CommittedUnitTelemetry {
                    total_branches: 700,
                    abundance_pruned: 30,
                    raycast_pruned: 15,
                    boundary_pruned: 2,
                },
                trace_path: None,
                witnesses_path: None,
                sidecar_path: None,
            },
        ],
        next_attempt_id: 3,
        handshake_config: None,
    };
    write_checkpoint_atomic(standalone_ckpt.to_str().unwrap(), &standalone_schema).unwrap();
    let standalone_summary = inspect_checkpoint(standalone_ckpt.to_str().unwrap()).unwrap();
    assert_eq!(standalone_summary.total_units, 3);
    assert_eq!(standalone_summary.completed_units, 2);
    assert_eq!(standalone_summary.active_units, 0);
    assert_eq!(standalone_summary.pending_units, 1);
    assert_eq!(standalone_summary.committed_telemetry.total_branches, 1200);
    assert!(run_inspect_checkpoint(standalone_ckpt.to_str().unwrap()).is_ok());

    // 3. Missing file error
    let missing = dir.join("does_not_exist.json");
    assert!(inspect_checkpoint(missing.to_str().unwrap()).is_err());

    // 4. Corrupt JSON error
    let corrupt = dir.join("corrupt.json");
    std::fs::write(&corrupt, "{ not valid json").unwrap();
    assert!(inspect_checkpoint(corrupt.to_str().unwrap()).is_err());
}
