use super::super::*;
use super::*;

#[test]
fn test_standalone_checkpoint_coalescing_nonblocking_with_slow_disk() {
    let tmp = TempTestDir::new("slow_disk_coalesce");
    let ckpt = tmp.path().join("coalesce_ckpt.json");
    let units = sample_units(16);
    let handshake = sample_handshake();

    let (write_started_tx, write_started_rx) = crossbeam_channel::bounded::<()>(1);
    let (allow_finish_tx, allow_finish_rx) = crossbeam_channel::bounded::<()>(1);
    let write_count = Arc::new(AtomicUsize::new(0));
    let write_count_hook = Arc::clone(&write_count);

    let hooks = StandalonePersistHooks {
        on_checkpoint_write: Some(Arc::new(move |_schema| {
            let n = write_count_hook.fetch_add(1, Ordering::SeqCst);
            if n == 0 {
                let _ = write_started_tx.send(());
                let _ = allow_finish_rx.recv_timeout(Duration::from_secs(5));
            }
            Ok(())
        })),
        on_witness_write: None,
    };

    let completed_in_executor = Arc::new(AtomicUsize::new(0));
    let completed_in_executor_worker = Arc::clone(&completed_in_executor);
    let ckpt_str = ckpt.to_string_lossy().to_string();
    let units_clone = units.clone();
    let handshake_clone = handshake.clone();

    let runner = std::thread::spawn(move || {
        let flag = AtomicBool::new(false);
        let cfg = StandaloneCheckpointConfig {
            checkpoint_path: ckpt_str,
            checkpoint_interval_sec: 0,
            no_resume: true,
            trace_enabled: false,
        };
        run_standalone_with_executor_impl(
            units_clone,
            &cfg,
            &handshake_clone,
            &flag,
            move |_unit_id, _attempt_id, _range, _staged_trace, _flag| {
                completed_in_executor_worker.fetch_add(1, Ordering::SeqCst);
                UnitExecutionOutcome {
                    telemetry: CommittedUnitTelemetry {
                        total_branches: 10,
                        abundance_pruned: 1,
                        raycast_pruned: 0,
                        boundary_pruned: 0,
                    },
                    math_interruptions: 0,
                    lattice_witnesses: vec![],
                    compositeness_witnesses: vec![],
                    unresolved_candidates: vec![],
                }
            },
            hooks,
        )
    });

    // Wait until the background persistence thread is blocked on its first checkpoint write.
    write_started_rx
        .recv_timeout(Duration::from_secs(5))
        .expect("Background checkpoint writer should start writing");

    // While the first checkpoint write is blocked (simulating slow file.sync_all()),
    // Rayon workers must complete all remaining work units without stalling.
    let deadline = Instant::now() + Duration::from_secs(2);
    while completed_in_executor.load(Ordering::SeqCst) < units.len() && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(5));
    }
    assert_eq!(
        completed_in_executor.load(Ordering::SeqCst),
        units.len(),
        "Rayon workers must complete all units without blocking on checkpoint sync_all()"
    );

    // Release the blocked background writer and verify clean completion & coalescing.
    allow_finish_tx.send(()).unwrap();
    let out = runner.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.completed_work_units, units.len());
    let total_writes = write_count.load(Ordering::SeqCst);
    assert!(
        total_writes >= 1 && total_writes < units.len(),
        "Expected rapid completions to coalesce into fewer than {} checkpoint writes, got {}",
        units.len(),
        total_writes
    );

    let saved_schema: CheckpointSchema =
        serde_json::from_str(&std::fs::read_to_string(&ckpt).unwrap()).unwrap();
    assert_eq!(saved_schema.completed.len(), units.len());
}

#[test]
fn test_standalone_witness_durability_ordering() {
    let tmp = TempTestDir::new("witness_durability");
    let ckpt = tmp.path().join("witness_ckpt.json");
    let units = sample_units(12);
    let handshake = sample_handshake();

    let checked_snapshots = Arc::new(AtomicUsize::new(0));
    let checked_snapshots_hook = Arc::clone(&checked_snapshots);

    let hooks = StandalonePersistHooks {
        on_checkpoint_write: Some(Arc::new(move |schema| {
            for art in &schema.committed_units {
                let wp = art
                    .witnesses_path
                    .as_deref()
                    .expect("Committed unit must record witnesses_path");
                let bytes = std::fs::read(wp).unwrap_or_else(|e| {
                    panic!(
                        "Witness file '{}' must exist on disk before checkpoint references unit {}: {}",
                        wp, art.work_unit_id, e
                    )
                });
                let parsed: StagedAttemptWitnesses = serde_json::from_slice(&bytes)
                    .expect("Witness file must be valid parseable JSON");
                assert_eq!(parsed.compositeness_witnesses.len(), 1);
                assert_eq!(
                    parsed.compositeness_witnesses[0].candidate,
                    ((art.work_unit_id as u64) * 100 + 9).to_string()
                );
                assert_eq!(parsed.lattice_witnesses.len(), 1);
                if let Some(ref tp) = art.trace_path {
                    assert!(
                        Path::new(tp).exists(),
                        "Committed trace '{}' must exist before checkpoint write",
                        tp
                    );
                }
            }
            checked_snapshots_hook.fetch_add(1, Ordering::SeqCst);
            Ok(())
        })),
        on_witness_write: None,
    };

    let flag = AtomicBool::new(false);
    let cfg = StandaloneCheckpointConfig {
        checkpoint_path: ckpt.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: true,
        trace_enabled: true,
    };

    let out = run_standalone_with_executor_impl(
        units.clone(),
        &cfg,
        &handshake,
        &flag,
        |unit_id, _attempt_id, _range, staged_trace, _flag| {
            if let Some(p) = staged_trace {
                std::fs::write(p, format!("{{\"work_unit_id\":{}}}\n", unit_id)).unwrap();
            }
            UnitExecutionOutcome {
                telemetry: CommittedUnitTelemetry {
                    total_branches: 5,
                    abundance_pruned: 1,
                    raycast_pruned: 0,
                    boundary_pruned: 0,
                },
                math_interruptions: 0,
                lattice_witnesses: vec![serde_json::json!({"unit": unit_id})],
                compositeness_witnesses: vec![CompositenessWitness {
                    candidate: ((unit_id as u64) * 100 + 9).to_string(),
                    witness_type: "factor".to_string(),
                    witness: "3".to_string(),
                }],
                unresolved_candidates: vec![],
            }
        },
        hooks,
    )
    .unwrap();

    assert!(out.is_complete);
    assert!(checked_snapshots.load(Ordering::SeqCst) >= 1);
    assert_eq!(out.compositeness_witnesses.len(), units.len());
    assert_eq!(out.lattice_witnesses.len(), units.len());

    let saved_schema: CheckpointSchema =
        serde_json::from_str(&std::fs::read_to_string(&ckpt).unwrap()).unwrap();
    assert_eq!(saved_schema.committed_units.len(), units.len());
    for art in &saved_schema.committed_units {
        let wp = art.witnesses_path.as_deref().unwrap();
        let parsed: StagedAttemptWitnesses =
            serde_json::from_slice(&std::fs::read(wp).unwrap()).unwrap();
        assert_eq!(parsed.compositeness_witnesses.len(), 1);
    }
}

#[test]
fn test_standalone_background_checkpoint_error_aborts_and_returns_err() {
    let tmp = TempTestDir::new("bg_ckpt_err");
    let ckpt = tmp.path().join("err_ckpt.json");
    let units = sample_units(32);
    let handshake = sample_handshake();

    let hooks = StandalonePersistHooks {
        on_checkpoint_write: Some(Arc::new(|_schema| {
            Err(std::io::Error::other("injected checkpoint disk full"))
        })),
        on_witness_write: None,
    };

    let executed = Arc::new(AtomicUsize::new(0));
    let executed_worker = Arc::clone(&executed);
    let flag = AtomicBool::new(false);
    let cfg = StandaloneCheckpointConfig {
        checkpoint_path: ckpt.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: true,
        trace_enabled: false,
    };

    let res = run_standalone_with_executor_impl(
        units.clone(),
        &cfg,
        &handshake,
        &flag,
        move |_unit_id, _attempt_id, _range, _staged_trace, _flag| {
            let n = executed_worker.fetch_add(1, Ordering::SeqCst);
            if n > 0 {
                std::thread::sleep(Duration::from_millis(20));
            }
            UnitExecutionOutcome {
                telemetry: CommittedUnitTelemetry::default(),
                math_interruptions: 0,
                lattice_witnesses: vec![],
                compositeness_witnesses: vec![],
                unresolved_candidates: vec![],
            }
        },
        hooks,
    );

    let err = res
        .err()
        .expect("Background checkpoint write error must propagate as Err");
    assert!(
        err.contains("injected checkpoint disk full"),
        "Unexpected error message: {}",
        err
    );
    assert!(
        executed.load(Ordering::SeqCst) < units.len(),
        "Workers should stop after background checkpoint error instead of running all {} units",
        units.len()
    );
}

#[test]
fn test_standalone_background_witness_error_aborts_and_returns_err() {
    let tmp = TempTestDir::new("bg_witness_err");
    let ckpt = tmp.path().join("err_witness_ckpt.json");
    let units = sample_units(32);
    let handshake = sample_handshake();

    let checkpoint_writes = Arc::new(AtomicUsize::new(0));
    let checkpoint_writes_hook = Arc::clone(&checkpoint_writes);

    let hooks = StandalonePersistHooks {
        on_checkpoint_write: Some(Arc::new(move |_schema| {
            checkpoint_writes_hook.fetch_add(1, Ordering::SeqCst);
            Ok(())
        })),
        on_witness_write: Some(Arc::new(|_path, _payload| {
            Err(std::io::Error::other("injected witness io failure"))
        })),
    };

    let executed = Arc::new(AtomicUsize::new(0));
    let executed_worker = Arc::clone(&executed);
    let flag = AtomicBool::new(false);
    let cfg = StandaloneCheckpointConfig {
        checkpoint_path: ckpt.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: true,
        trace_enabled: false,
    };

    let res = run_standalone_with_executor_impl(
        units.clone(),
        &cfg,
        &handshake,
        &flag,
        move |unit_id, _attempt_id, _range, _staged_trace, _flag| {
            let n = executed_worker.fetch_add(1, Ordering::SeqCst);
            if n > 0 {
                std::thread::sleep(Duration::from_millis(20));
            }
            UnitExecutionOutcome {
                telemetry: CommittedUnitTelemetry::default(),
                math_interruptions: 0,
                lattice_witnesses: vec![],
                compositeness_witnesses: vec![CompositenessWitness {
                    candidate: ((unit_id as u64) * 10 + 9).to_string(),
                    witness_type: "factor".to_string(),
                    witness: "3".to_string(),
                }],
                unresolved_candidates: vec![],
            }
        },
        hooks,
    );

    let err = res
        .err()
        .expect("Background witness write error must propagate as Err");
    assert!(
        err.contains("injected witness io failure"),
        "Unexpected error message: {}",
        err
    );
    assert_eq!(
        checkpoint_writes.load(Ordering::SeqCst),
        0,
        "Checkpoint must never be written when witness persistence fails"
    );
    assert!(
        !ckpt.exists(),
        "Checkpoint file must not be created when witness persistence fails"
    );
}
