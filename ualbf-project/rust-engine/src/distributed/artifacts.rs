use std::collections::{HashMap, HashSet};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use super::checkpoint::{
    aggregate_committed_unit_artifacts, CommittedUnitArtifact, StagedAttemptWitnesses,
    WitnessLoadPolicy,
};
use super::controller::ControllerRunOutput;
use super::protocol::{ControllerError, RangeWorkUnit};

use crate::distributed_sidecar::write_sidecar_records_atomic_with_sync;
pub use crate::distributed_sidecar::{
    committed_sidecar_path, merge_committed_sidecars, write_sidecar_records_atomic,
};

pub fn staging_dir_for_checkpoint(checkpoint_path: &str) -> PathBuf {
    PathBuf::from(format!("{}.staging", checkpoint_path))
}

pub fn staged_trace_path(staging_dir: &Path, work_unit_id: usize, attempt_id: u64) -> PathBuf {
    staging_dir.join(format!(
        "staged_unit_{}_attempt_{}.jsonl",
        work_unit_id, attempt_id
    ))
}

pub fn committed_trace_path(staging_dir: &Path, work_unit_id: usize) -> PathBuf {
    staging_dir.join(format!("committed_unit_{}.jsonl", work_unit_id))
}

pub fn committed_witnesses_path(staging_dir: &Path, work_unit_id: usize) -> PathBuf {
    staging_dir.join(format!("committed_unit_{}_witnesses.json", work_unit_id))
}

#[derive(Default)]
pub(super) struct StagedTraceState {
    pub(super) writer: Option<BufWriter<std::fs::File>>,
    pub(super) expected_seq: u64,
    pub(super) has_written: bool,
    pub(super) failure: Option<String>,
}

pub(super) type StagedTraceMap = HashMap<(usize, u64), Arc<Mutex<StagedTraceState>>>;
pub(super) type StagedSidecarMap =
    HashMap<(usize, u64), Vec<crate::sidecar_resolver::UnresolvedCandidateRecord>>;
pub(super) type PromotedUnitPaths = (Option<String>, Option<String>, Option<String>);

pub(super) fn write_witnesses_atomic_with_sync(
    dest: &Path,
    attempt_id: u64,
    witnesses: &StagedAttemptWitnesses,
    sync: bool,
) -> std::io::Result<()> {
    let json = serde_json::to_vec(witnesses)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
    let tmp_path = PathBuf::from(format!(
        "{}.attempt_{}.tmp",
        dest.to_string_lossy(),
        attempt_id
    ));
    let write_res = (|| -> std::io::Result<()> {
        {
            let mut file = std::fs::File::create(&tmp_path)?;
            file.write_all(&json)?;
            file.flush()?;
            if sync {
                file.sync_all()?;
            }
        }
        std::fs::rename(&tmp_path, dest)?;
        Ok(())
    })();
    if write_res.is_err() {
        let _ = std::fs::remove_file(&tmp_path);
    }
    write_res
}

#[cfg(test)]
pub(super) fn write_witnesses_atomic(
    dest: &Path,
    attempt_id: u64,
    witnesses: &StagedAttemptWitnesses,
) -> std::io::Result<()> {
    write_witnesses_atomic_with_sync(dest, attempt_id, witnesses, true)
}

/// Syncs the staging directory metadata so all promoted unit artifacts are durable
/// before a checkpoint file referencing them is atomically renamed into place.
pub(super) fn sync_staging_dir(staging_dir: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        match std::fs::File::open(staging_dir) {
            Ok(dir) => dir.sync_all(),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(e),
        }
    }
    #[cfg(not(unix))]
    {
        let _ = staging_dir;
        Ok(())
    }
}

pub(super) fn discard_staged_attempt(
    staging_dir: &Path,
    staged_traces: &Mutex<StagedTraceMap>,
    staged_witnesses: &Mutex<HashMap<(usize, u64), StagedAttemptWitnesses>>,
    staged_sidecars: &Mutex<StagedSidecarMap>,
    work_unit_id: usize,
    attempt_id: u64,
) {
    let trace_state = staged_traces
        .lock()
        .ok()
        .and_then(|mut map| map.remove(&(work_unit_id, attempt_id)));
    if let Some(state_mutex) = trace_state {
        if let Ok(mut st) = state_mutex.lock() {
            st.writer.take();
        }
    }
    let trace_file = staged_trace_path(staging_dir, work_unit_id, attempt_id);
    if trace_file.exists() {
        let _ = std::fs::remove_file(&trace_file);
    }
    let witness_tmp = PathBuf::from(format!(
        "{}.attempt_{}.tmp",
        committed_witnesses_path(staging_dir, work_unit_id).to_string_lossy(),
        attempt_id
    ));
    if witness_tmp.exists() {
        let _ = std::fs::remove_file(&witness_tmp);
    }
    let sidecar_tmp = PathBuf::from(format!(
        "{}.attempt_{}.tmp",
        committed_sidecar_path(staging_dir, work_unit_id).to_string_lossy(),
        attempt_id
    ));
    if sidecar_tmp.exists() {
        let _ = std::fs::remove_file(&sidecar_tmp);
    }
    if let Ok(mut map) = staged_witnesses.lock() {
        map.remove(&(work_unit_id, attempt_id));
    }
    if let Ok(mut map) = staged_sidecars.lock() {
        map.remove(&(work_unit_id, attempt_id));
    }
}

pub fn cleanup_staging_dir(staging_dir: &Path) {
    if staging_dir.exists() {
        let _ = std::fs::remove_dir_all(staging_dir);
    }
}

pub(super) fn promote_unit_artifacts(
    staging_dir: &Path,
    work_unit_id: usize,
    attempt_id: u64,
    staged_traces: &Mutex<StagedTraceMap>,
    staged_witnesses: &Mutex<HashMap<(usize, u64), StagedAttemptWitnesses>>,
    staged_sidecars: &Mutex<StagedSidecarMap>,
) -> std::io::Result<PromotedUnitPaths> {
    let mut promoted_trace: Option<PathBuf> = None;
    let mut promoted_witnesses: Option<PathBuf> = None;

    let result = (|| -> std::io::Result<PromotedUnitPaths> {
        let staged_trace = staged_trace_path(staging_dir, work_unit_id, attempt_id);
        let trace_state = staged_traces
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .remove(&(work_unit_id, attempt_id));

        let mut has_staged_trace = false;
        if let Some(state_mutex) = trace_state {
            let mut st = state_mutex
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some(reason) = st.failure.clone() {
                st.writer.take();
                return Err(std::io::Error::other(reason));
            }
            if let Some(mut writer) = st.writer.take() {
                writer.flush()?;
                drop(writer);
            }
            has_staged_trace = st.has_written;
        } else if staged_trace.exists() {
            has_staged_trace = true;
        }

        let tp = if has_staged_trace || staged_trace.exists() {
            let dst = committed_trace_path(staging_dir, work_unit_id);
            std::fs::rename(&staged_trace, &dst)?;
            promoted_trace = Some(dst.clone());
            Some(dst.to_string_lossy().to_string())
        } else {
            None
        };

        let staged_w = staged_witnesses
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .remove(&(work_unit_id, attempt_id));
        let wp = if let Some(w) = staged_w {
            if !w.lattice_witnesses.is_empty() || !w.compositeness_witnesses.is_empty() {
                std::fs::create_dir_all(staging_dir)?;
                let dst = committed_witnesses_path(staging_dir, work_unit_id);
                write_witnesses_atomic_with_sync(&dst, attempt_id, &w, false)?;
                promoted_witnesses = Some(dst.clone());
                Some(dst.to_string_lossy().to_string())
            } else {
                None
            }
        } else {
            None
        };

        let staged_s = staged_sidecars
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .remove(&(work_unit_id, attempt_id));
        let sp = if let Some(recs) = staged_s {
            if !recs.is_empty() {
                std::fs::create_dir_all(staging_dir)?;
                let dst = committed_sidecar_path(staging_dir, work_unit_id);
                write_sidecar_records_atomic_with_sync(&dst, attempt_id, &recs, false)?;
                Some(dst.to_string_lossy().to_string())
            } else {
                None
            }
        } else {
            None
        };

        Ok((tp, wp, sp))
    })();

    if result.is_err() {
        if let Some(p) = promoted_trace {
            let _ = std::fs::remove_file(p);
        }
        if let Some(p) = promoted_witnesses {
            let _ = std::fs::remove_file(p);
        }
    }

    result
}

#[allow(clippy::too_many_arguments)]
pub(super) fn aggregate_controller_output(
    committed_units: &HashMap<RangeWorkUnit, CommittedUnitArtifact>,
    completed_set: &HashSet<RangeWorkUnit>,
    is_complete: bool,
    interrupted_by_signal: bool,
    unrecovered_math_interruptions: usize,
    interruption_diagnostics: Vec<String>,
    staging_dir: PathBuf,
    total_work_units: usize,
) -> Result<ControllerRunOutput, ControllerError> {
    let completed_count = completed_set.len();
    let mut aggregated = aggregate_committed_unit_artifacts(
        committed_units,
        unrecovered_math_interruptions,
        WitnessLoadPolicy::FailClosed,
    )
    .map_err(ControllerError::ArtifactAggregationError)?;

    // If any units were present in completed_set from a legacy checkpoint without committed_units entries, include them in ranges
    if aggregated.completed_ranges.len() < completed_count {
        let existing: HashSet<RangeWorkUnit> =
            aggregated.completed_ranges.iter().cloned().collect();
        for r in completed_set.iter() {
            if !existing.contains(r) {
                aggregated.completed_ranges.push(r.clone());
            }
        }
    }

    Ok(ControllerRunOutput {
        telemetry: aggregated.telemetry,
        completed_ranges: aggregated.completed_ranges,
        is_complete,
        interrupted_by_signal,
        committed_trace_paths: aggregated.committed_trace_paths,
        committed_sidecar_paths: aggregated.committed_sidecar_paths,
        lattice_witnesses: aggregated.lattice_witnesses,
        compositeness_witnesses: aggregated.compositeness_witnesses,
        interruption_diagnostics,
        staging_dir,
        total_work_units,
        completed_work_units: completed_count,
    })
}
