use super::super::*;
use super::*;

#[test]
fn test_standalone_resume_with_unresolved_candidate_matches_uninterrupted_byte_for_byte() {
    use crate::distributed::merge_committed_sidecars;
    use crate::sidecar_resolver::{run_sidecar_post_pass, SidecarResolutionBudget};
    use num_bigint::BigUint;
    use num_traits::One;

    let tmp = TempTestDir::new("sidecar_resume_parity");
    let ckpt_full = tmp.path().join("full_ckpt.json");
    let sidecar_full = tmp.path().join("full_sidecar.log");
    let ckpt_resumed = tmp.path().join("resumed_ckpt.json");
    let sidecar_resumed = tmp.path().join("resumed_sidecar.log");

    let units = sample_units(8);
    let handshake = sample_handshake();

    // Phase 1 overflow entry written before Phase 2 starts (recreated on resume).
    let phase1_overflow = serde_json::to_string(&crate::events::SearchEvent::Overflow {
        p: "1000003".to_string(),
        pow: 100,
    })
    .unwrap();

    // Hard semiprime that stays unresolved under tiny budget so math_interruptions > 0.
    let p1 = (BigUint::one() << 89usize) - BigUint::one();
    let p2 = (BigUint::one() << 107usize) - BigUint::one();
    let hard_z = (&p1 * &p2).to_string();

    let make_outcome = |unit_id: usize| {
        let mut candidates = Vec::new();
        if unit_id == 7 {
            // Popped first so it is committed before SIGINT in the interrupted run.
            candidates.push(UnresolvedCandidateRecord {
                n_l: "9".to_string(),
                z: hard_z.clone(),
                required_s_r: "123456789".to_string(),
                reason: "rho_exhausted".to_string(),
            });
        } else {
            candidates.push(UnresolvedCandidateRecord {
                n_l: format!("{}", 9 + 2 * unit_id),
                z: "15".to_string(),
                required_s_r: "999999".to_string(),
                reason: format!("partial_factorization_u{}", unit_id),
            });
        }
        UnitExecutionOutcome {
            telemetry: CommittedUnitTelemetry {
                total_branches: 50 + unit_id,
                abundance_pruned: 5,
                raycast_pruned: 3,
                boundary_pruned: 1,
            },
            math_interruptions: 0,
            lattice_witnesses: vec![],
            compositeness_witnesses: vec![],
            unresolved_candidates: candidates,
        }
    };

    let tiny_budget = SidecarResolutionBudget {
        trial_division_limit: 100,
        pollard_rho_max_iterations: 5,
        pollard_rho_restarts: 1,
        pocklington_max_bases: 5,
    };

    // 1. Uninterrupted run
    std::fs::write(&sidecar_full, format!("{}\n", phase1_overflow)).unwrap();
    let flag_full = AtomicBool::new(false);
    let cfg_full = StandaloneCheckpointConfig {
        checkpoint_path: ckpt_full.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: true,
        trace_enabled: false,
    };
    let out_full = run_standalone_with_executor(
        units.clone(),
        &cfg_full,
        &handshake,
        &flag_full,
        |unit_id, _, _, _, _| make_outcome(unit_id),
    )
    .unwrap();
    assert!(out_full.is_complete);
    merge_committed_sidecars(
        &out_full.committed_sidecar_paths,
        &sidecar_full.to_string_lossy(),
    )
    .unwrap();
    crate::sidecar_resolver::clear_pending_unresolved_candidates();
    let summary_full =
        run_sidecar_post_pass(&sidecar_full.to_string_lossy(), tiny_budget, None).unwrap();
    let interruptions_full = out_full
        .telemetry
        .math_interruptions
        .saturating_add(summary_full.unresolved_count);
    let hash_full = sha256_file(&sidecar_full);

    // 2. Interrupted run: commit at least 2 units (with unresolved candidates) then SIGINT.
    // Also verify that an interrupted unit's candidate never pollutes the merged sidecar.
    let flag_part = AtomicBool::new(false);
    let cfg_resumed = StandaloneCheckpointConfig {
        checkpoint_path: ckpt_resumed.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: false,
        trace_enabled: false,
    };
    let seen_units = AtomicUsize::new(0);
    let out_part = run_standalone_with_executor(
        units.clone(),
        &cfg_resumed,
        &handshake,
        &flag_part,
        |unit_id, _, _, _, flag| {
            let prev = seen_units.fetch_add(1, Ordering::SeqCst);
            if prev >= 2 {
                flag.store(true, Ordering::SeqCst);
                return UnitExecutionOutcome {
                    telemetry: CommittedUnitTelemetry::default(),
                    math_interruptions: 0,
                    lattice_witnesses: vec![],
                    compositeness_witnesses: vec![],
                    unresolved_candidates: vec![UnresolvedCandidateRecord {
                        n_l: "999".to_string(),
                        z: "9999".to_string(),
                        required_s_r: "1".to_string(),
                        reason: "interrupted_attempt_must_not_persist".to_string(),
                    }],
                };
            }
            make_outcome(unit_id)
        },
    )
    .unwrap();
    assert!(!out_part.is_complete);
    assert!(out_part.interrupted_by_signal);
    assert!(out_part.completed_work_units >= 1 && out_part.completed_work_units < units.len());
    assert!(ckpt_resumed.exists());

    // 3. Resume: simulate sieve::init_sidecar_logger truncating sidecar_resumed.log and
    // rewriting only Phase 1 overflow entries on startup.
    std::fs::write(&sidecar_resumed, format!("{}\n", phase1_overflow)).unwrap();
    let flag_resume = AtomicBool::new(false);
    let out_resumed = run_standalone_with_executor(
        units,
        &cfg_resumed,
        &handshake,
        &flag_resume,
        |unit_id, _, _, _, _| make_outcome(unit_id),
    )
    .unwrap();
    assert!(out_resumed.is_complete);
    merge_committed_sidecars(
        &out_resumed.committed_sidecar_paths,
        &sidecar_resumed.to_string_lossy(),
    )
    .unwrap();
    crate::sidecar_resolver::clear_pending_unresolved_candidates();
    let summary_resumed =
        run_sidecar_post_pass(&sidecar_resumed.to_string_lossy(), tiny_budget, None).unwrap();
    let interruptions_resumed = out_resumed
        .telemetry
        .math_interruptions
        .saturating_add(summary_resumed.unresolved_count);
    let hash_resumed = sha256_file(&sidecar_resumed);

    assert_eq!(hash_full, hash_resumed);
    assert_eq!(interruptions_full, interruptions_resumed);
    assert_eq!(interruptions_resumed, 1);
    assert!(crate::validate_certificate_readiness(
        interruptions_resumed,
        interruptions_resumed > 0
    )
    .is_err());
}

#[test]
fn test_standalone_recovery_requeues_unit_with_deleted_staged_sidecar() {
    use crate::distributed::merge_committed_sidecars;

    let tmp = TempTestDir::new("missing_sidecar_recovery");
    let ckpt = tmp.path().join("recovery_ckpt.json");
    let merged_sidecar = tmp.path().join("merged_sidecar.log");
    let units = sample_units(4);
    let handshake = sample_handshake();

    let make_outcome = |unit_id: usize| UnitExecutionOutcome {
        telemetry: CommittedUnitTelemetry {
            total_branches: 20 + unit_id,
            abundance_pruned: 2,
            raycast_pruned: 1,
            boundary_pruned: 0,
        },
        math_interruptions: 0,
        lattice_witnesses: vec![],
        compositeness_witnesses: vec![],
        unresolved_candidates: vec![UnresolvedCandidateRecord {
            n_l: format!("{}", 9 + 2 * unit_id),
            z: format!("{}", 1001 + unit_id),
            required_s_r: "777".to_string(),
            reason: format!("unit_{}_candidate", unit_id),
        }],
    };

    let cfg = StandaloneCheckpointConfig {
        checkpoint_path: ckpt.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: false,
        trace_enabled: false,
    };

    // Run 1: commit some units, then interrupt so checkpoint & staged sidecars are saved.
    let flag1 = AtomicBool::new(false);
    let seen = AtomicUsize::new(0);
    let out1 = run_standalone_with_executor(
        units.clone(),
        &cfg,
        &handshake,
        &flag1,
        |unit_id, _, _, _, flag| {
            if seen.fetch_add(1, Ordering::SeqCst) >= 2 {
                flag.store(true, Ordering::SeqCst);
            }
            make_outcome(unit_id)
        },
    )
    .unwrap();
    assert!(!out1.is_complete);
    assert!(out1.completed_work_units >= 1);

    // Delete one committed unit's staged sidecar file before resume.
    let saved: CheckpointSchema =
        serde_json::from_str(&std::fs::read_to_string(&ckpt).unwrap()).unwrap();
    let target_art = saved
        .committed_units
        .iter()
        .find(|a| a.sidecar_path.is_some())
        .expect("At least one committed unit must have a staged sidecar file");
    let deleted_unit_id = target_art.work_unit_id;
    let deleted_sidecar_path = target_art.sidecar_path.as_ref().unwrap();
    assert!(Path::new(deleted_sidecar_path).exists());
    std::fs::remove_file(deleted_sidecar_path).unwrap();
    assert!(!Path::new(deleted_sidecar_path).exists());

    // Run 2: resume and verify the unit with the missing sidecar file is re-executed.
    let re_executed_ids: Mutex<Vec<usize>> = Mutex::new(Vec::new());
    let flag2 = AtomicBool::new(false);
    let out2 = run_standalone_with_executor(
        units.clone(),
        &cfg,
        &handshake,
        &flag2,
        |unit_id, _, _, _, _| {
            re_executed_ids.lock().unwrap().push(unit_id);
            make_outcome(unit_id)
        },
    )
    .unwrap();
    assert!(out2.is_complete);
    assert!(
        re_executed_ids
            .into_inner()
            .unwrap()
            .contains(&deleted_unit_id),
        "Unit {} with deleted staged sidecar must be re-queued and recomputed on resume",
        deleted_unit_id
    );
    assert_eq!(out2.committed_sidecar_paths.len(), units.len());
    assert!(Path::new(deleted_sidecar_path).exists());

    merge_committed_sidecars(
        &out2.committed_sidecar_paths,
        &merged_sidecar.to_string_lossy(),
    )
    .unwrap();
    let merged_content = std::fs::read_to_string(&merged_sidecar).unwrap();
    for unit_id in 0..units.len() {
        assert!(
            merged_content.contains(&format!("unit_{}_candidate", unit_id)),
            "Merged sidecar missing recomputed unit {}",
            unit_id
        );
    }
}

#[test]
fn test_standalone_math_interruption_terminates_after_max_retries() {
    let tmp = TempTestDir::new("math_interruption_retry_cap");
    let ckpt = tmp.path().join("retry_cap_ckpt.json");
    let units = sample_units(1);
    let handshake = sample_handshake();
    let cfg = StandaloneCheckpointConfig {
        checkpoint_path: ckpt.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: true,
        trace_enabled: false,
    };

    // 1. Persistent math_interruptions > 0 must terminate after DEFAULT_MAX_RETRIES (3) retries
    //    (initial attempt + 3 retries = 4 total attempts), set is_complete = false, and preserve checkpoint.
    let attempts = AtomicUsize::new(0);
    let flag = AtomicBool::new(false);
    let out =
        run_standalone_with_executor(units.clone(), &cfg, &handshake, &flag, |_, _, _, _, _| {
            attempts.fetch_add(1, Ordering::SeqCst);
            UnitExecutionOutcome {
                telemetry: CommittedUnitTelemetry::default(),
                math_interruptions: 1,
                lattice_witnesses: vec![],
                compositeness_witnesses: vec![],
                unresolved_candidates: vec![],
            }
        })
        .unwrap();

    assert_eq!(
        attempts.load(Ordering::SeqCst),
        DEFAULT_MAX_RETRIES + 1,
        "Standalone runner must attempt initial execution plus DEFAULT_MAX_RETRIES retries"
    );
    assert!(!out.is_complete);
    assert!(!out.interrupted_by_signal);
    assert_eq!(out.telemetry.math_interruptions, DEFAULT_MAX_RETRIES + 1);
    assert!(out.completed_ranges.is_empty());
    assert!(
        ckpt.exists(),
        "Checkpoint must be preserved on retry exhaustion"
    );

    let saved: CheckpointSchema =
        serde_json::from_str(&std::fs::read_to_string(&ckpt).unwrap()).unwrap();
    assert_eq!(saved.pending, units);
    assert!(saved.active.is_empty());
    assert!(saved.completed.is_empty());
    assert_eq!(
        saved.retries,
        vec![(units[0].clone(), DEFAULT_MAX_RETRIES + 1)]
    );

    // 2. Transient math_interruptions > 0 that succeeds within DEFAULT_MAX_RETRIES must recover cleanly.
    let transient_ckpt = tmp.path().join("transient_retry_ckpt.json");
    let transient_cfg = StandaloneCheckpointConfig {
        checkpoint_path: transient_ckpt.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: true,
        trace_enabled: false,
    };
    let transient_attempts = AtomicUsize::new(0);
    let out_recovered = run_standalone_with_executor(
        units.clone(),
        &transient_cfg,
        &handshake,
        &flag,
        |_, _, _, _, _| {
            let n = transient_attempts.fetch_add(1, Ordering::SeqCst);
            UnitExecutionOutcome {
                telemetry: CommittedUnitTelemetry {
                    total_branches: 10,
                    abundance_pruned: 1,
                    raycast_pruned: 0,
                    boundary_pruned: 0,
                },
                math_interruptions: if n < 2 { 1 } else { 0 },
                lattice_witnesses: vec![],
                compositeness_witnesses: vec![],
                unresolved_candidates: vec![],
            }
        },
    )
    .unwrap();
    assert_eq!(transient_attempts.load(Ordering::SeqCst), 3);
    assert!(out_recovered.is_complete);
    assert_eq!(out_recovered.telemetry.math_interruptions, 0);
    assert_eq!(out_recovered.completed_ranges.len(), 1);
}

#[test]
fn test_standalone_e2e_real_raycast_defers_and_resolves_sidecar_candidate() {
    use crate::distributed::merge_committed_sidecars;
    use crate::sidecar_resolver::{run_sidecar_post_pass, SidecarResolutionBudget};

    crate::lean_ffi::initialize_lean_runtime();

    let tmp = TempTestDir::new("e2e_real_raycast_sidecar");
    let ckpt = tmp.path().join("e2e_raycast_ckpt.json");
    let merged_sidecar = tmp.path().join("e2e_raycast_sidecar.log");

    // z = M_61^3 = (2^61 - 1)^3 is a 183-bit odd composite (> 2^128, < 2^256).
    // Fast-path Pollard-rho in phase4_exact_ray_casting cannot factor M_61^3 within its budget,
    // so it records an UnresolvedCandidateRecord and returns Handled with math_interruptions = 0.
    // In run_sidecar_post_pass, BigUint perfect-power splitting (nth_root(3)) + Pocklington
    // primality proof on M_61 (where M_61 - 1 = 2 * (2^60 - 1) is 1321-smooth) resolves it cleanly.
    let m61 = (Uint::one() << 61u32) - Uint::one();
    let z_unresolved = m61 * m61 * m61;
    let target_min = z_unresolved * z_unresolved;
    let target_max = (z_unresolved + Uint::one()) * (z_unresolved + Uint::one());

    // div3 partition has a single component p=3 (n_l=9, s_l=13) where 2*9*z^2 + 1 ≡ 0 (mod 13)
    // has no quadratic residue solutions (instant Handled), while empty coprime3 partition
    // enters phase4_exact_ray_casting directly on root prefix (n_l=1, s_l=1) over [z, z+1].
    let div3_components = vec![PrimePower {
        p: 3,
        two_e: 2,
        val: Uint::from_u32(9),
        sigma: Uint::from_u32(13),
        sigma_factors: vec![Uint::from_u32(13)],
        needs_rho: vec![],
        abundance_fp: 1_444_444_444_444,
    }];
    let coprime3_components: Vec<PrimePower> = vec![];
    let sigma_cache = SigmaCache::new();
    let stop_threshold = Uint::from_u32(9);
    let suffix_abundance = vec![2_000_000_000_000u128; 4];

    let cfg = StandaloneCheckpointConfig {
        checkpoint_path: ckpt.to_string_lossy().to_string(),
        checkpoint_interval_sec: 0,
        no_resume: true,
        trace_enabled: false,
    };
    let handshake = sample_handshake();
    let shutdown = AtomicBool::new(false);

    let out = run_standalone_with_checkpoint(
        &div3_components,
        &sigma_cache,
        &coprime3_components,
        &sigma_cache,
        &stop_threshold,
        &target_min,
        &target_max,
        &[],
        &suffix_abundance,
        None,
        &cfg,
        &handshake,
        &shutdown,
    )
    .unwrap();

    assert!(
        out.is_complete,
        "Standalone run with deferred raycast candidate must complete without deadlocking"
    );
    assert_eq!(out.telemetry.math_interruptions, 0);
    assert!(
        !out.committed_sidecar_paths.is_empty(),
        "Expected committed sidecar artifact for deferred raycast candidate"
    );

    merge_committed_sidecars(
        &out.committed_sidecar_paths,
        &merged_sidecar.to_string_lossy(),
    )
    .unwrap();
    let merged_content = std::fs::read_to_string(&merged_sidecar).unwrap();
    assert!(
        merged_content.contains(&z_unresolved.to_string()),
        "Merged sidecar must contain deferred candidate z = M_61^3"
    );

    crate::sidecar_resolver::clear_pending_unresolved_candidates();
    let summary = run_sidecar_post_pass(
        &merged_sidecar.to_string_lossy(),
        SidecarResolutionBudget::default(),
        None,
    )
    .unwrap();
    assert_eq!(summary.total_candidates, 1);
    assert_eq!(summary.resolved_non_matches, 1);
    assert_eq!(summary.unresolved_count, 0);
}
