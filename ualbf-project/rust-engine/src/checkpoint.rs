use crate::distributed::{
    cleanup_staging_dir, load_checkpoint_state, staging_dir_for_checkpoint, CommittedUnitArtifact,
    HandshakeConfig, RangeWorkUnit,
};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

/// Normalized checkpoint state produced by [`prepare_checkpoint_state`] for both
/// standalone and distributed controller execution modes.
pub struct PreparedCheckpoint {
    pub initial_queue: Vec<RangeWorkUnit>,
    pub completed: Vec<RangeWorkUnit>,
    pub retries: HashMap<RangeWorkUnit, usize>,
    pub committed_units: HashMap<RangeWorkUnit, CommittedUnitArtifact>,
    pub next_attempt_id: u64,
    pub loaded_from_disk: bool,
    pub staging_dir: PathBuf,
}

/// Removes orphaned `staged_unit_*.jsonl` and `.tmp` files left behind by an interrupted or crashed run.
pub fn cleanup_stale_staged_traces(staging_dir: &Path) {
    let Ok(entries) = std::fs::read_dir(staging_dir) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if (name_str.starts_with("staged_unit_") && name_str.ends_with(".jsonl"))
            || name_str.ends_with(".tmp")
        {
            let _ = std::fs::remove_file(entry.path());
        }
    }
}

/// Re-queues any committed work unit whose recorded committed trace file is missing or unreadable on disk,
/// preventing a resumed run from merging a truncated `trace.jsonl`.
pub fn requeue_missing_committed_traces(
    initial_queue: &mut Vec<RangeWorkUnit>,
    completed: &mut Vec<RangeWorkUnit>,
    committed_units: &mut HashMap<RangeWorkUnit, CommittedUnitArtifact>,
) -> usize {
    let mut missing_ranges = Vec::new();
    for (range, art) in committed_units.iter() {
        if let Some(ref tp) = art.trace_path {
            if std::fs::File::open(tp).is_err() {
                missing_ranges.push(range.clone());
            }
        }
    }
    if missing_ranges.is_empty() {
        return 0;
    }
    let missing_set: HashSet<RangeWorkUnit> = missing_ranges.iter().cloned().collect();
    completed.retain(|r| !missing_set.contains(r));
    for r in &missing_ranges {
        committed_units.remove(r);
        initial_queue.push(r.clone());
    }
    missing_ranges.len()
}

/// Re-queues any committed work unit whose recorded committed witness file is missing, unreadable,
/// or invalid JSON on disk, preventing a resumed run from dropping witnesses before certification.
pub fn requeue_missing_or_corrupt_committed_witnesses(
    initial_queue: &mut Vec<RangeWorkUnit>,
    completed: &mut Vec<RangeWorkUnit>,
    committed_units: &mut HashMap<RangeWorkUnit, CommittedUnitArtifact>,
) -> usize {
    let mut invalid_ranges = Vec::new();
    for (range, art) in committed_units.iter() {
        if let Some(ref wp) = art.witnesses_path {
            let valid = std::fs::read(wp)
                .ok()
                .and_then(|bytes| {
                    serde_json::from_slice::<crate::distributed::StagedAttemptWitnesses>(&bytes)
                        .ok()
                })
                .is_some();
            if !valid {
                invalid_ranges.push(range.clone());
            }
        }
    }
    if invalid_ranges.is_empty() {
        return 0;
    }
    invalid_ranges.sort_by(|a, b| {
        a.partition
            .cmp(&b.partition)
            .then_with(|| a.start_bound.cmp(&b.start_bound))
            .then_with(|| a.end_bound.cmp(&b.end_bound))
    });
    let invalid_set: HashSet<RangeWorkUnit> = invalid_ranges.iter().cloned().collect();
    completed.retain(|r| !invalid_set.contains(r));
    for r in &invalid_ranges {
        committed_units.remove(r);
        initial_queue.push(r.clone());
    }
    invalid_ranges.len()
}

/// Re-queues any committed work unit whose recorded committed sidecar file is missing or unreadable on disk,
/// preventing a resumed run from dropping unresolved candidates before certification.
pub fn requeue_missing_committed_sidecars(
    initial_queue: &mut Vec<RangeWorkUnit>,
    completed: &mut Vec<RangeWorkUnit>,
    committed_units: &mut HashMap<RangeWorkUnit, CommittedUnitArtifact>,
) -> usize {
    let mut missing_ranges = Vec::new();
    for (range, art) in committed_units.iter() {
        if let Some(ref sp) = art.sidecar_path {
            if std::fs::File::open(sp).is_err() {
                missing_ranges.push(range.clone());
            }
        }
    }
    if missing_ranges.is_empty() {
        return 0;
    }
    missing_ranges.sort_by(|a, b| {
        a.partition
            .cmp(&b.partition)
            .then_with(|| a.start_bound.cmp(&b.start_bound))
            .then_with(|| a.end_bound.cmp(&b.end_bound))
    });
    let missing_set: HashSet<RangeWorkUnit> = missing_ranges.iter().cloned().collect();
    completed.retain(|r| !missing_set.contains(r));
    for r in &missing_ranges {
        committed_units.remove(r);
        initial_queue.push(r.clone());
    }
    missing_ranges.len()
}

/// Removes both the staging directory and the checkpoint file upon clean completion
/// (or when discarding prior state under `--no-resume`).
pub fn cleanup_completed_checkpoint(checkpoint_path: &str, staging_dir: &Path) {
    cleanup_staging_dir(staging_dir);
    if Path::new(checkpoint_path).exists() {
        let _ = std::fs::remove_file(checkpoint_path);
    }
}

/// Enforces the unified checkpoint startup policy for both standalone and controller modes:
/// - `--no-resume`: removes any existing checkpoint file and staging directory and starts fresh.
/// - Corrupt/truncated checkpoint: fails closed without overwriting the file.
/// - Mismatched `HandshakeConfig`: fails closed without overwriting the file.
/// - Valid resume: cleans stale staged traces and optionally re-queues units whose committed
///   trace files are missing on disk.
pub fn prepare_checkpoint_state(
    checkpoint_path: &str,
    no_resume: bool,
    verify_committed_traces: bool,
    default_units: Vec<RangeWorkUnit>,
    handshake_config: &HandshakeConfig,
) -> Result<PreparedCheckpoint, String> {
    let staging_dir = staging_dir_for_checkpoint(checkpoint_path);

    if no_resume {
        cleanup_completed_checkpoint(checkpoint_path, &staging_dir);
        return Ok(PreparedCheckpoint {
            initial_queue: default_units,
            completed: Vec::new(),
            retries: HashMap::new(),
            committed_units: HashMap::new(),
            next_attempt_id: 1,
            loaded_from_disk: false,
            staging_dir,
        });
    }

    if !Path::new(checkpoint_path).exists() {
        return Ok(PreparedCheckpoint {
            initial_queue: default_units,
            completed: Vec::new(),
            retries: HashMap::new(),
            committed_units: HashMap::new(),
            next_attempt_id: 1,
            loaded_from_disk: false,
            staging_dir,
        });
    }

    let loaded = load_checkpoint_state(checkpoint_path, default_units);
    if loaded.was_corrupt {
        return Err(format!(
            "Checkpoint file '{}' is corrupt or truncated. Pass --no-resume to discard it and start a fresh search, or specify a different --checkpoint-path.",
            checkpoint_path
        ));
    }
    if let Some(ref saved_cfg) = loaded.handshake_config {
        if let Err(mismatch) = saved_cfg.verify_parity(handshake_config) {
            return Err(format!(
                "Refusing to resume from '{}': {}. Pass --no-resume to start a fresh search or choose a different --checkpoint-path.",
                checkpoint_path, mismatch
            ));
        }
    }

    cleanup_stale_staged_traces(&staging_dir);

    let mut initial_queue = loaded.initial_queue;
    let mut completed = loaded.completed;
    let mut committed_units = loaded.committed_units;

    if verify_committed_traces {
        requeue_missing_committed_traces(&mut initial_queue, &mut completed, &mut committed_units);
    }
    requeue_missing_or_corrupt_committed_witnesses(
        &mut initial_queue,
        &mut completed,
        &mut committed_units,
    );
    requeue_missing_committed_sidecars(&mut initial_queue, &mut completed, &mut committed_units);

    Ok(PreparedCheckpoint {
        initial_queue,
        completed,
        retries: loaded.retries,
        committed_units,
        next_attempt_id: loaded.next_attempt_id.max(1),
        loaded_from_disk: loaded.loaded_from_disk,
        staging_dir,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::distributed::{write_checkpoint_atomic, CheckpointSchema, CommittedUnitTelemetry};
    use crate::obstruction::Mod3Partition;

    fn sample_unit(start: u64, end: u64) -> RangeWorkUnit {
        RangeWorkUnit {
            partition: Mod3Partition::DivisibleBy3,
            start_bound: vec![start],
            end_bound: vec![end],
        }
    }

    fn temp_checkpoint_path(tag: &str) -> PathBuf {
        std::env::temp_dir().join(format!(
            "ualbf_checkpoint_lifecycle_{}_{}.json",
            tag,
            std::process::id()
        ))
    }

    #[test]
    fn test_prepare_fresh_when_checkpoint_missing() {
        let ckpt = temp_checkpoint_path("missing");
        let ckpt_str = ckpt.to_string_lossy().to_string();
        let staging = staging_dir_for_checkpoint(&ckpt_str);
        cleanup_completed_checkpoint(&ckpt_str, &staging);

        let cfg = HandshakeConfig::default_from_policy();
        let units = vec![sample_unit(1, 2), sample_unit(2, 3)];
        let prepared =
            prepare_checkpoint_state(&ckpt_str, false, true, units.clone(), &cfg).unwrap();

        assert!(!prepared.loaded_from_disk);
        assert_eq!(prepared.initial_queue, units);
        assert!(prepared.completed.is_empty());
        assert!(prepared.committed_units.is_empty());
        assert_eq!(prepared.next_attempt_id, 1);
    }

    #[test]
    fn test_prepare_no_resume_discards_checkpoint_and_staging() {
        let ckpt = temp_checkpoint_path("no_resume");
        let ckpt_str = ckpt.to_string_lossy().to_string();
        let staging = staging_dir_for_checkpoint(&ckpt_str);
        cleanup_completed_checkpoint(&ckpt_str, &staging);

        std::fs::create_dir_all(&staging).unwrap();
        std::fs::write(staging.join("staged_unit_0_attempt_1.jsonl"), "stale\n").unwrap();
        std::fs::write(&ckpt, "{corrupt json").unwrap();

        let cfg = HandshakeConfig::default_from_policy();
        let fresh_units = vec![sample_unit(10, 20)];
        let prepared =
            prepare_checkpoint_state(&ckpt_str, true, true, fresh_units.clone(), &cfg).unwrap();

        assert!(
            !ckpt.exists(),
            "--no-resume must remove existing checkpoint"
        );
        assert!(
            !staging.exists(),
            "--no-resume must remove existing staging dir"
        );
        assert!(!prepared.loaded_from_disk);
        assert_eq!(prepared.initial_queue, fresh_units);
    }

    #[test]
    fn test_prepare_rejects_corrupt_checkpoint_without_overwriting() {
        let ckpt = temp_checkpoint_path("corrupt");
        let ckpt_str = ckpt.to_string_lossy().to_string();
        let staging = staging_dir_for_checkpoint(&ckpt_str);
        cleanup_completed_checkpoint(&ckpt_str, &staging);

        let original_bytes = "{not valid json!!!";
        std::fs::write(&ckpt, original_bytes).unwrap();

        let cfg = HandshakeConfig::default_from_policy();
        let err =
            match prepare_checkpoint_state(&ckpt_str, false, true, vec![sample_unit(1, 2)], &cfg) {
                Ok(_) => panic!("expected corrupt checkpoint to fail"),
                Err(e) => e,
            };
        assert!(err.contains("corrupt") && err.contains("--no-resume"));
        assert_eq!(
            std::fs::read_to_string(&ckpt).unwrap(),
            original_bytes,
            "corrupt checkpoint file must not be overwritten"
        );

        cleanup_completed_checkpoint(&ckpt_str, &staging);
    }

    #[test]
    fn test_prepare_rejects_mismatched_handshake_config() {
        let ckpt = temp_checkpoint_path("mismatch");
        let ckpt_str = ckpt.to_string_lossy().to_string();
        let staging = staging_dir_for_checkpoint(&ckpt_str);
        cleanup_completed_checkpoint(&ckpt_str, &staging);

        let saved_cfg = HandshakeConfig::default_from_policy();
        let mut current_cfg = saved_cfg.clone();
        current_cfg.target_max_log10 = saved_cfg.target_max_log10 + 1;

        let schema = CheckpointSchema {
            active: vec![],
            pending: vec![sample_unit(1, 2)],
            completed: vec![],
            retries: vec![],
            committed_units: vec![],
            next_attempt_id: 2,
            handshake_config: Some(saved_cfg),
        };
        write_checkpoint_atomic(&ckpt_str, &schema).unwrap();
        let before = std::fs::read_to_string(&ckpt).unwrap();

        let err = match prepare_checkpoint_state(
            &ckpt_str,
            false,
            true,
            vec![sample_unit(1, 2)],
            &current_cfg,
        ) {
            Ok(_) => panic!("expected mismatched handshake config to fail"),
            Err(e) => e,
        };
        assert!(err.contains("Refusing to resume") && err.contains("--no-resume"));
        assert_eq!(std::fs::read_to_string(&ckpt).unwrap(), before);

        cleanup_completed_checkpoint(&ckpt_str, &staging);
    }

    #[test]
    fn test_prepare_cleans_stale_staged_traces_and_requeues_missing_committed_traces() {
        let ckpt = temp_checkpoint_path("requeue");
        let ckpt_str = ckpt.to_string_lossy().to_string();
        let staging = staging_dir_for_checkpoint(&ckpt_str);
        cleanup_completed_checkpoint(&ckpt_str, &staging);

        std::fs::create_dir_all(&staging).unwrap();
        let stale_trace = staging.join("staged_unit_0_attempt_1.jsonl");
        let present_committed = staging.join("committed_unit_0.jsonl");
        let missing_committed = staging.join("committed_unit_1.jsonl");
        std::fs::write(&stale_trace, "{}\n").unwrap();
        std::fs::write(&present_committed, "{}\n").unwrap();

        let u0 = sample_unit(1, 2);
        let u1 = sample_unit(2, 3);
        let cfg = HandshakeConfig::default_from_policy();
        let schema = CheckpointSchema {
            active: vec![],
            pending: vec![],
            completed: vec![u0.clone(), u1.clone()],
            retries: vec![],
            committed_units: vec![
                CommittedUnitArtifact {
                    work_unit_id: 0,
                    range: u0.clone(),
                    telemetry: CommittedUnitTelemetry::default(),
                    trace_path: Some(present_committed.to_string_lossy().to_string()),
                    witnesses_path: None,
                    sidecar_path: None,
                },
                CommittedUnitArtifact {
                    work_unit_id: 1,
                    range: u1.clone(),
                    telemetry: CommittedUnitTelemetry::default(),
                    trace_path: Some(missing_committed.to_string_lossy().to_string()),
                    witnesses_path: None,
                    sidecar_path: None,
                },
            ],
            next_attempt_id: 5,
            handshake_config: Some(cfg.clone()),
        };
        write_checkpoint_atomic(&ckpt_str, &schema).unwrap();

        let prepared =
            prepare_checkpoint_state(&ckpt_str, false, true, vec![u0.clone(), u1.clone()], &cfg)
                .unwrap();

        assert!(prepared.loaded_from_disk);
        assert!(
            !stale_trace.exists(),
            "stale staged_unit_*.jsonl must be removed on resume"
        );
        assert!(
            present_committed.exists(),
            "committed trace file must be preserved"
        );
        assert_eq!(prepared.completed, vec![u0.clone()]);
        assert_eq!(prepared.initial_queue, vec![u1.clone()]);
        assert!(prepared.committed_units.contains_key(&u0));
        assert!(!prepared.committed_units.contains_key(&u1));
        assert_eq!(prepared.next_attempt_id, 5);

        cleanup_completed_checkpoint(&ckpt_str, &staging);
        assert!(!ckpt.exists());
        assert!(!staging.exists());
    }

    #[test]
    fn test_prepare_requeues_missing_or_corrupt_witnesses_and_cleans_attempt_tmp_files() {
        let ckpt = temp_checkpoint_path("witness_requeue");
        let ckpt_str = ckpt.to_string_lossy().to_string();
        let staging = staging_dir_for_checkpoint(&ckpt_str);
        cleanup_completed_checkpoint(&ckpt_str, &staging);

        std::fs::create_dir_all(&staging).unwrap();
        let valid_witness = staging.join("committed_unit_0_witnesses.json");
        let missing_witness = staging.join("committed_unit_1_witnesses.json");
        let corrupt_witness = staging.join("committed_unit_2_witnesses.json");
        let stale_witness_tmp = staging.join("committed_unit_0_witnesses.json.attempt_7.tmp");
        let stale_sidecar_tmp = staging.join("committed_unit_0_sidecar.jsonl.attempt_7.tmp");

        std::fs::write(
            &valid_witness,
            r#"{"lattice_witnesses":[],"compositeness_witnesses":[]}"#,
        )
        .unwrap();
        std::fs::write(&corrupt_witness, "{not valid json").unwrap();
        std::fs::write(&stale_witness_tmp, "partial").unwrap();
        std::fs::write(&stale_sidecar_tmp, "partial").unwrap();

        let u0 = sample_unit(1, 2);
        let u1 = sample_unit(2, 3);
        let u2 = sample_unit(3, 4);
        let cfg = HandshakeConfig::default_from_policy();
        let schema = CheckpointSchema {
            active: vec![],
            pending: vec![],
            completed: vec![u0.clone(), u1.clone(), u2.clone()],
            retries: vec![],
            committed_units: vec![
                CommittedUnitArtifact {
                    work_unit_id: 0,
                    range: u0.clone(),
                    telemetry: CommittedUnitTelemetry::default(),
                    trace_path: None,
                    witnesses_path: Some(valid_witness.to_string_lossy().to_string()),
                    sidecar_path: None,
                },
                CommittedUnitArtifact {
                    work_unit_id: 1,
                    range: u1.clone(),
                    telemetry: CommittedUnitTelemetry::default(),
                    trace_path: None,
                    witnesses_path: Some(missing_witness.to_string_lossy().to_string()),
                    sidecar_path: None,
                },
                CommittedUnitArtifact {
                    work_unit_id: 2,
                    range: u2.clone(),
                    telemetry: CommittedUnitTelemetry::default(),
                    trace_path: None,
                    witnesses_path: Some(corrupt_witness.to_string_lossy().to_string()),
                    sidecar_path: None,
                },
            ],
            next_attempt_id: 8,
            handshake_config: Some(cfg.clone()),
        };
        write_checkpoint_atomic(&ckpt_str, &schema).unwrap();

        let prepared = prepare_checkpoint_state(
            &ckpt_str,
            false,
            true,
            vec![u0.clone(), u1.clone(), u2.clone()],
            &cfg,
        )
        .unwrap();

        assert!(
            !stale_witness_tmp.exists(),
            "attempt-scoped witness .tmp file must be cleaned up on resume"
        );
        assert!(
            !stale_sidecar_tmp.exists(),
            "attempt-scoped sidecar .tmp file must be cleaned up on resume"
        );
        assert_eq!(prepared.completed, vec![u0.clone()]);
        assert_eq!(prepared.initial_queue, vec![u1.clone(), u2.clone()]);
        assert!(prepared.committed_units.contains_key(&u0));
        assert!(!prepared.committed_units.contains_key(&u1));
        assert!(!prepared.committed_units.contains_key(&u2));

        cleanup_completed_checkpoint(&ckpt_str, &staging);
    }
}
