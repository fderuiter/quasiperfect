use super::super::*;
use super::*;
use crate::checkpoint::cleanup_stale_staged_traces;
use crate::distributed::{merge_committed_traces, staging_dir_for_checkpoint};

#[test]
fn test_standalone_interrupt_and_resume_matches_uninterrupted_byte_for_byte() {
    let tmp = TempTestDir::new("interrupt_resume");
    let ckpt_full = tmp.path().join("full_ckpt.json");
    let trace_full = tmp.path().join("full_trace.jsonl");
    let ckpt_resumed = tmp.path().join("resumed_ckpt.json");
    let trace_resumed = tmp.path().join("resumed_trace.jsonl");

    let units = sample_units(8);
    let handshake = sample_handshake();

    let deterministic_executor = |unit_id: usize,
                                  _attempt_id: u64,
                                  range: &RangeWorkUnit,
                                  staged_trace: Option<&Path>,
                                  _flag: &AtomicBool| {
        if let Some(p) = staged_trace {
            let line = serde_json::json!({
                "work_unit_id": unit_id,
                "step_index": 0,
                "event": "prune",
                "start": range.start_bound,
            });
            std::fs::write(p, format!("{}\n", line)).unwrap();
        }
        UnitExecutionOutcome {
            telemetry: CommittedUnitTelemetry {
                total_branches: 100 + unit_id,
                abundance_pruned: 10 + unit_id,
                raycast_pruned: 5 + unit_id,
                boundary_pruned: 2,
            },
            math_interruptions: 0,
            lattice_witnesses: vec![],
            compositeness_witnesses: vec![CompositenessWitness {
                candidate: ((unit_id as u64) * 10 + 9).to_string(),
                witness_type: "factor".to_string(),
                witness: "3".to_string(),
            }],
            unresolved_candidates: vec![],
        }
    };

    // 1. Uninterrupted run
    let flag_full = AtomicBool::new(false);
    let cfg_full = StandaloneCheckpointConfig {
        checkpoint_path: ckpt_full.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: false,
        trace_enabled: true,
    };
    let out_full = run_standalone_with_executor(
        units.clone(),
        &cfg_full,
        &handshake,
        &flag_full,
        deterministic_executor,
    )
    .unwrap();
    assert!(out_full.is_complete);
    assert!(!out_full.interrupted_by_signal);
    merge_committed_traces(
        &out_full.committed_trace_paths,
        &trace_full.to_string_lossy(),
    )
    .unwrap();

    // 2. Interrupted run: stop after 3 units complete
    let flag_part = AtomicBool::new(false);
    let completed_before_sigint = AtomicUsize::new(0);
    let cfg_resumed = StandaloneCheckpointConfig {
        checkpoint_path: ckpt_resumed.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: false,
        trace_enabled: true,
    };
    let out_part = run_standalone_with_executor(
        units.clone(),
        &cfg_resumed,
        &handshake,
        &flag_part,
        |unit_id, attempt_id, range, staged_trace, flag| {
            let prev = completed_before_sigint.fetch_add(1, Ordering::SeqCst);
            if prev >= 3 {
                // Simulate SIGINT arriving mid-unit: write partial staged trace, then set flag
                if let Some(p) = staged_trace {
                    let _ = std::fs::write(p, "{\"corrupt_interrupted\":true}\n");
                }
                flag.store(true, Ordering::SeqCst);
            }
            deterministic_executor(unit_id, attempt_id, range, staged_trace, flag)
        },
    )
    .unwrap();
    assert!(!out_part.is_complete);
    assert!(out_part.interrupted_by_signal);
    assert!(out_part.completed_work_units >= 1 && out_part.completed_work_units < units.len());
    assert!(ckpt_resumed.exists());

    // Verify checkpoint JSON is valid and embeds HandshakeConfig
    let saved_schema: CheckpointSchema =
        serde_json::from_str(&std::fs::read_to_string(&ckpt_resumed).unwrap()).unwrap();
    assert_eq!(saved_schema.handshake_config, Some(handshake.clone()));

    // 3. Resume run: track which units are executed to verify committed ones are NOT repeated
    let executed_on_resume: Mutex<HashSet<RangeWorkUnit>> = Mutex::new(HashSet::new());
    let flag_resume = AtomicBool::new(false);
    let out_resumed = run_standalone_with_executor(
        units.clone(),
        &cfg_resumed,
        &handshake,
        &flag_resume,
        |unit_id, attempt_id, range, staged_trace, flag| {
            executed_on_resume.lock().unwrap().insert(range.clone());
            deterministic_executor(unit_id, attempt_id, range, staged_trace, flag)
        },
    )
    .unwrap();

    assert!(out_resumed.is_complete);
    assert!(!out_resumed.interrupted_by_signal);

    // Verify previously committed units were NOT re-evaluated on resume
    let re_executed = executed_on_resume.into_inner().unwrap();
    for committed in &saved_schema.completed {
        assert!(
            !re_executed.contains(committed),
            "Committed unit {:?} should not be re-executed on resume",
            committed
        );
    }

    // Merge traces and compare byte-for-byte digest, ranges, telemetry, and witnesses
    merge_committed_traces(
        &out_resumed.committed_trace_paths,
        &trace_resumed.to_string_lossy(),
    )
    .unwrap();

    assert_eq!(sha256_file(&trace_full), sha256_file(&trace_resumed));
    assert_eq!(out_full.completed_ranges, out_resumed.completed_ranges);
    assert_eq!(
        out_full.telemetry.total_branches,
        out_resumed.telemetry.total_branches
    );
    assert_eq!(
        out_full.telemetry.abundance_pruned,
        out_resumed.telemetry.abundance_pruned
    );
    assert_eq!(
        out_full.telemetry.raycast_pruned,
        out_resumed.telemetry.raycast_pruned
    );
    assert_eq!(
        out_full.telemetry.boundary_pruned,
        out_resumed.telemetry.boundary_pruned
    );
    assert_eq!(
        out_full.compositeness_witnesses,
        out_resumed.compositeness_witnesses
    );
}

#[test]
fn test_standalone_rejects_mismatched_handshake_config() {
    let tmp = TempTestDir::new("mismatch");
    let ckpt = tmp.path().join("mismatch_ckpt.json");
    let units = sample_units(4);
    let handshake = sample_handshake();

    // Save an interrupted checkpoint
    let flag = AtomicBool::new(true);
    let cfg = StandaloneCheckpointConfig {
        checkpoint_path: ckpt.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: false,
        trace_enabled: false,
    };
    let out = run_standalone_with_executor(
        units.clone(),
        &cfg,
        &handshake,
        &flag,
        |_, _, _, _, _| unreachable!(),
    )
    .unwrap();
    assert!(!out.is_complete);

    // Try resuming with different target_max_log10, sieve_limit, proof_mode, manifest_hash
    for mut bad_cfg in [
        {
            let mut c = handshake.clone();
            c.target_max_log10 = 44;
            c
        },
        {
            let mut c = handshake.clone();
            c.sieve_limit = 999;
            c
        },
        {
            let mut c = handshake.clone();
            c.proof_mode = "pure".to_string();
            c
        },
        {
            let mut c = handshake.clone();
            c.manifest_hash = "different_hash".to_string();
            c
        },
    ] {
        let resume_flag = AtomicBool::new(false);
        let res = run_standalone_with_executor(
            units.clone(),
            &cfg,
            &bad_cfg,
            &resume_flag,
            |_, _, _, _, _| unreachable!(),
        );
        let err = res.err().expect("Expected parity mismatch error");
        assert!(
            err.contains("--no-resume"),
            "Error should instruct --no-resume: {}",
            err
        );
        bad_cfg.target_min_log10 += 1;
    }
}

#[test]
fn test_standalone_corrupt_checkpoint_requires_no_resume() {
    let tmp = TempTestDir::new("corrupt");
    let ckpt = tmp.path().join("corrupt_ckpt.json");
    std::fs::write(&ckpt, "{ truncated invalid json").unwrap();

    let units = sample_units(2);
    let handshake = sample_handshake();
    let flag = AtomicBool::new(false);

    let cfg_resume = StandaloneCheckpointConfig {
        checkpoint_path: ckpt.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: false,
        trace_enabled: false,
    };
    let err = run_standalone_with_executor(
        units.clone(),
        &cfg_resume,
        &handshake,
        &flag,
        |_, _, _, _, _| unreachable!(),
    )
    .err()
    .expect("Corrupt checkpoint should error when resuming");
    assert!(err.contains("corrupt") && err.contains("--no-resume"));

    // With --no-resume, it succeeds cleanly
    let cfg_fresh = StandaloneCheckpointConfig {
        checkpoint_path: ckpt.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: true,
        trace_enabled: false,
    };
    let out =
        run_standalone_with_executor(units, &cfg_fresh, &handshake, &flag, |_, _, _, _, _| {
            UnitExecutionOutcome {
                telemetry: CommittedUnitTelemetry {
                    total_branches: 10,
                    abundance_pruned: 1,
                    raycast_pruned: 2,
                    boundary_pruned: 0,
                },
                math_interruptions: 0,
                lattice_witnesses: vec![],
                compositeness_witnesses: vec![],
                unresolved_candidates: vec![],
            }
        })
        .unwrap();
    assert!(out.is_complete);
    assert_eq!(out.telemetry.total_branches, 20);
}

#[test]
fn test_run_standalone_with_checkpoint_direct_and_scoped_witnesses() {
    let tmp = TempTestDir::new("direct_checkpoint");
    let ckpt = tmp.path().join("direct_ckpt.json");

    // Verify ScopedCompositenessWitnessGuard isolates witnesses per thread
    {
        let guard = ScopedCompositenessWitnessGuard::begin();
        crate::math::factorization::add_compositeness_witness(CompositenessWitness {
            candidate: "15".to_string(),
            witness_type: "factor".to_string(),
            witness: "3".to_string(),
        });
        let captured = guard.take();
        assert_eq!(captured.len(), 1);
        assert_eq!(captured[0].candidate, "15");
    }

    // Verify stale staged trace cleanup preserves committed traces
    let staging = staging_dir_for_checkpoint(&ckpt.to_string_lossy());
    std::fs::create_dir_all(&staging).unwrap();
    let stale = staged_trace_path(&staging, 0, 1);
    let committed = committed_trace_path(&staging, 0);
    std::fs::write(&stale, "stale\n").unwrap();
    std::fs::write(&committed, "committed\n").unwrap();
    cleanup_stale_staged_traces(&staging);
    assert!(!stale.exists());
    assert!(committed.exists());

    // Exercise run_standalone_with_checkpoint end-to-end with a small component list
    let div3_comps = vec![
        PrimePower {
            p: 3,
            two_e: 2,
            val: Uint::from_u64(9),
            sigma: Uint::from_u64(13),
            abundance_fp: 0,
            sigma_factors: vec![Uint::from_u64(13)],
            needs_rho: vec![],
        },
        PrimePower {
            p: 5,
            two_e: 2,
            val: Uint::from_u64(25),
            sigma: Uint::from_u64(31),
            abundance_fp: 0,
            sigma_factors: vec![Uint::from_u64(31)],
            needs_rho: vec![],
        },
    ];
    let coprime3_comps = vec![PrimePower {
        p: 5,
        two_e: 2,
        val: Uint::from_u64(25),
        sigma: Uint::from_u64(31),
        abundance_fp: 0,
        sigma_factors: vec![Uint::from_u64(31)],
        needs_rho: vec![],
    }];
    let stop_threshold = Uint::from_u64(1_000_000);
    let target_min = Uint::from_u32(10).pow(35);
    let target_bound = Uint::from_u32(10).pow(43);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
    let sigma_cache: SigmaCache = HashMap::new();
    let handshake = sample_handshake();
    let flag = AtomicBool::new(false);
    let cfg = StandaloneCheckpointConfig {
        checkpoint_path: ckpt.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: true,
        trace_enabled: true,
    };

    let out = run_standalone_with_checkpoint(
        &div3_comps,
        &sigma_cache,
        &coprime3_comps,
        &sigma_cache,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        None,
        &cfg,
        &handshake,
        &flag,
    )
    .unwrap();
    assert!(out.is_complete);
    assert!(!out.interrupted_by_signal);
    assert!(out.total_work_units > 0);
    assert_eq!(out.completed_work_units, out.total_work_units);
    assert!(
        crate::distributed::verify_both_partitions_complete(&out.completed_ranges).is_ok(),
        "Expected both Mod3Partition covers to be complete, got {:?}",
        out.completed_ranges
    );
}

#[test]
fn test_standalone_executes_div3_partition_before_coprime3_partition() {
    use crate::obstruction::Mod3Partition;
    use std::sync::Mutex;

    let tmp = TempTestDir::new("partition_order");
    let ckpt = tmp.path().join("partition_order_ckpt.json");

    // Deliberately interleave DivisibleBy3 and CoprimeTo3 units in the input slice.
    let units = vec![
        RangeWorkUnit {
            partition: Mod3Partition::CoprimeTo3,
            start_bound: vec![],
            end_bound: vec![7],
        },
        RangeWorkUnit {
            partition: Mod3Partition::DivisibleBy3,
            start_bound: vec![],
            end_bound: vec![5],
        },
        RangeWorkUnit {
            partition: Mod3Partition::CoprimeTo3,
            start_bound: vec![7],
            end_bound: vec![],
        },
        RangeWorkUnit {
            partition: Mod3Partition::DivisibleBy3,
            start_bound: vec![5],
            end_bound: vec![],
        },
    ];

    let handshake = sample_handshake();
    let flag = AtomicBool::new(false);
    let cfg = StandaloneCheckpointConfig {
        checkpoint_path: ckpt.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: true,
        trace_enabled: false,
    };

    let execution_order = Mutex::new(Vec::<Mod3Partition>::new());
    let out = run_standalone_with_executor(
        units,
        &cfg,
        &handshake,
        &flag,
        |_id, _attempt, unit, _, _| {
            execution_order.lock().unwrap().push(unit.partition);
            UnitExecutionOutcome {
                telemetry: CommittedUnitTelemetry {
                    total_branches: 1,
                    abundance_pruned: 0,
                    raycast_pruned: 0,
                    boundary_pruned: 0,
                },
                math_interruptions: 0,
                lattice_witnesses: vec![],
                compositeness_witnesses: vec![],
                unresolved_candidates: vec![],
            }
        },
    )
    .unwrap();

    assert!(out.is_complete);
    let order = execution_order.into_inner().unwrap();
    assert_eq!(
        order,
        vec![
            Mod3Partition::DivisibleBy3,
            Mod3Partition::DivisibleBy3,
            Mod3Partition::CoprimeTo3,
            Mod3Partition::CoprimeTo3,
        ],
        "All DivisibleBy3 work units must finish before any CoprimeTo3 work unit begins"
    );
}
