use crate::math::factorization::CompositenessWitness;
use crate::types::{PrimePower, Uint, UintExt};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::io::{BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

use super::protocol::{HandshakeConfig, RangeWorkUnit};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct WorkUnitExpansionState {
    pub(super) n_l: Uint,
    pub(super) s_l: Uint,
    pub(super) last_idx: usize,
    pub(super) factors: Vec<u64>,
}

pub fn generate_work_units(
    components: &[PrimePower],
    target_bound: &Uint,
    depth_limit: usize,
    partition: crate::obstruction::Mod3Partition,
) -> Vec<RangeWorkUnit> {
    let mut paths: Vec<Vec<u64>> = Vec::new();
    for (i, comp) in components.iter().enumerate() {
        if partition == crate::obstruction::Mod3Partition::DivisibleBy3 && comp.p != 3 {
            continue;
        }
        if partition == crate::obstruction::Mod3Partition::CoprimeTo3 && comp.p == 3 {
            continue;
        }
        let mut curr = WorkUnitExpansionState {
            n_l: comp.val,
            s_l: comp.sigma,
            last_idx: i + 1,
            factors: vec![comp.p],
        };
        expand_work_units(
            &mut curr,
            components,
            target_bound,
            depth_limit,
            0,
            &mut paths,
        );
    }

    // Sort paths lexicographically and deduplicate
    paths.sort();
    paths.dedup();

    let mut ranges = Vec::new();
    if paths.is_empty() {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: vec![],
        });
    } else {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: paths[0].clone(),
        });
        for i in 0..paths.len() - 1 {
            ranges.push(RangeWorkUnit {
                partition,
                start_bound: paths[i].clone(),
                end_bound: paths[i + 1].clone(),
            });
        }
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: paths.last().unwrap().clone(),
            end_bound: vec![],
        });
    }
    ranges
}

/// Checks primality for recursive work-unit prime boundary generation.
fn is_small_odd_prime(n: u64) -> bool {
    if n < 2 || n.is_multiple_of(2) {
        return n == 2;
    }
    let mut d = 3u64;
    while d.saturating_mul(d) <= n {
        if n.is_multiple_of(d) {
            return false;
        }
        d += 2;
    }
    true
}

/// Recursively expands prime-factor prefix paths for complete subtree partitioning
/// without depending on a finite pre-sieved `components` array.
fn expand_recursive_subtree_paths(
    prefix: &mut Vec<u64>,
    prefix_prod: Uint,
    min_next_prime: u64,
    target_bound: &Uint,
    depth_limit: usize,
    max_branch_primes: usize,
    paths: &mut Vec<Vec<u64>>,
) {
    if prefix_prod > *target_bound {
        return;
    }
    if prefix.len() > depth_limit {
        paths.push(prefix.clone());
        return;
    }
    let mut emitted = 0usize;
    let mut p = if min_next_prime <= 3 {
        3
    } else if min_next_prime.is_multiple_of(2) {
        min_next_prime + 1
    } else {
        min_next_prime
    };
    while emitted < max_branch_primes {
        if is_small_odd_prime(p) {
            let p_sq = Uint::from_u64(p) * Uint::from_u64(p);
            match prefix_prod.checked_mul(p_sq) {
                Some(next_prod) if next_prod <= *target_bound => {
                    prefix.push(p);
                    expand_recursive_subtree_paths(
                        prefix,
                        next_prod,
                        p + 2,
                        target_bound,
                        depth_limit,
                        max_branch_primes,
                        paths,
                    );
                    prefix.pop();
                    emitted += 1;
                }
                _ => break,
            }
        }
        match p.checked_add(2) {
            Some(next_p) => p = next_p,
            None => break,
        }
    }
}

/// Generates a complete, continuous partition of recursive search subtrees
/// (`[] -> p_0 -> p_1 -> ... -> []`) for `partition` directly from the dynamic
/// prime-square magnitude budget, without slicing a finite `components` array.
pub fn generate_recursive_work_units(
    target_bound: &Uint,
    depth_limit: usize,
    partition: crate::obstruction::Mod3Partition,
) -> Vec<RangeWorkUnit> {
    const MAX_BRANCH_PRIMES: usize = 32;
    let mut paths: Vec<Vec<u64>> = Vec::new();

    match partition {
        crate::obstruction::Mod3Partition::DivisibleBy3 => {
            let nine = Uint::from_u64(9);
            if nine <= *target_bound {
                let mut prefix = vec![3u64];
                expand_recursive_subtree_paths(
                    &mut prefix,
                    nine,
                    5,
                    target_bound,
                    depth_limit,
                    MAX_BRANCH_PRIMES,
                    &mut paths,
                );
            }
        }
        crate::obstruction::Mod3Partition::CoprimeTo3 => {
            let mut prefix = Vec::new();
            expand_recursive_subtree_paths(
                &mut prefix,
                Uint::one(),
                5,
                target_bound,
                depth_limit,
                MAX_BRANCH_PRIMES,
                &mut paths,
            );
        }
    }

    paths.sort();
    paths.dedup();

    let mut ranges = Vec::new();
    if paths.is_empty() {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: vec![],
        });
    } else {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: paths[0].clone(),
        });
        for i in 0..paths.len() - 1 {
            ranges.push(RangeWorkUnit {
                partition,
                start_bound: paths[i].clone(),
                end_bound: paths[i + 1].clone(),
            });
        }
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: paths.last().unwrap().clone(),
            end_bound: vec![],
        });
    }
    ranges
}

pub(super) fn expand_work_units(
    curr: &mut WorkUnitExpansionState,
    components: &[PrimePower],
    target_bound: &Uint,
    depth_limit: usize,
    depth: usize,
    paths: &mut Vec<Vec<u64>>,
) {
    if curr.n_l > *target_bound {
        return;
    }
    if depth >= depth_limit {
        paths.push(curr.factors.clone());
        return;
    }

    let saved_n_l = curr.n_l;
    let saved_s_l = curr.s_l;
    let saved_last_idx = curr.last_idx;
    let saved_factors_len = curr.factors.len();

    for i in saved_last_idx..components.len() {
        let comp = &components[i];
        if !curr.factors.contains(&comp.p) {
            if let Some(next_n_l) = saved_n_l.checked_mul(comp.val) {
                if next_n_l <= *target_bound {
                    if let Some(next_s_l) = saved_s_l.checked_mul(comp.sigma) {
                        curr.n_l = next_n_l;
                        curr.s_l = next_s_l;
                        curr.last_idx = i + 1;
                        curr.factors.push(comp.p);

                        expand_work_units(
                            curr,
                            components,
                            target_bound,
                            depth_limit,
                            depth + 1,
                            paths,
                        );

                        curr.n_l = saved_n_l;
                        curr.s_l = saved_s_l;
                        curr.last_idx = saved_last_idx;
                        curr.factors.truncate(saved_factors_len);
                    }
                }
            }
        }
    }
}

pub const DEFAULT_MAX_RETRIES: usize = 3;

pub(super) struct ActiveWorkerState {
    pub(super) work_unit_id: usize,
    pub(super) attempt_id: u64,
    pub(super) active_task: RangeWorkUnit,
    pub(super) last_heartbeat: Instant,
}

pub(crate) struct CheckpointWriterState {
    pub(crate) dirty_version: u64,
    pub(crate) shutdown: bool,
}

#[derive(Clone)]
pub(crate) struct CheckpointNotifier {
    pub(crate) state: Arc<(Mutex<CheckpointWriterState>, Condvar)>,
}

impl CheckpointNotifier {
    pub(crate) fn new(initially_dirty: bool) -> Self {
        Self {
            state: Arc::new((
                Mutex::new(CheckpointWriterState {
                    dirty_version: if initially_dirty { 1 } else { 0 },
                    shutdown: false,
                }),
                Condvar::new(),
            )),
        }
    }

    pub(crate) fn mark_dirty(&self) {
        let (lock, cvar) = &*self.state;
        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
        st.dirty_version = st.dirty_version.wrapping_add(1);
        cvar.notify_one();
    }

    pub(crate) fn shutdown(&self) {
        let (lock, cvar) = &*self.state;
        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
        st.shutdown = true;
        cvar.notify_one();
    }

    /// Waits until `dirty_version != written_version` and either `min_interval` has elapsed
    /// since `last_flush` or `shutdown` has been signaled. Returns `Some(target_version)`
    /// when a flush should proceed, or `None` when shut down with no remaining dirty updates.
    pub(crate) fn wait_for_flush(
        &self,
        written_version: u64,
        min_interval: Duration,
        last_flush: Instant,
    ) -> Option<u64> {
        let (lock, cvar) = &*self.state;
        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
        loop {
            if st.dirty_version == written_version {
                if st.shutdown {
                    return None;
                }
                st = cvar.wait(st).unwrap_or_else(|e| e.into_inner());
                continue;
            }
            if st.shutdown || min_interval.is_zero() {
                return Some(st.dirty_version);
            }
            let elapsed = last_flush.elapsed();
            if elapsed >= min_interval {
                return Some(st.dirty_version);
            }
            let remaining = min_interval - elapsed;
            let (guard, _timeout_res) = cvar
                .wait_timeout(st, remaining)
                .unwrap_or_else(|e| e.into_inner());
            st = guard;
        }
    }
}

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq, Default)]
pub struct CommittedUnitTelemetry {
    pub total_branches: usize,
    pub abundance_pruned: usize,
    pub raycast_pruned: usize,
    pub boundary_pruned: usize,
}

#[derive(Serialize, Deserialize, Debug, Clone)]
pub struct CommittedUnitArtifact {
    pub work_unit_id: usize,
    pub range: RangeWorkUnit,
    pub telemetry: CommittedUnitTelemetry,
    #[serde(default)]
    pub trace_path: Option<String>,
    #[serde(default)]
    pub witnesses_path: Option<String>,
    #[serde(default)]
    pub sidecar_path: Option<String>,
}

#[derive(Serialize, Deserialize, Debug, Clone, Default)]
pub struct StagedAttemptWitnesses {
    #[serde(default)]
    pub lattice_witnesses: Vec<serde_json::Value>,
    #[serde(default)]
    pub compositeness_witnesses: Vec<CompositenessWitness>,
}

/// Controls how `aggregate_committed_unit_artifacts` handles missing or corrupt
/// committed witness JSON files.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WitnessLoadPolicy {
    FailClosed,
    BestEffort,
}

/// Aggregated telemetry, ranges, artifact paths, and witnesses collected from
/// committed work units in canonical `work_unit_id` order.
pub struct AggregatedUnitArtifacts {
    pub telemetry: crate::dfs_tree::DfsTelemetry,
    pub completed_ranges: Vec<RangeWorkUnit>,
    pub committed_trace_paths: Vec<(usize, String)>,
    pub committed_sidecar_paths: Vec<(usize, String)>,
    pub lattice_witnesses: Vec<serde_json::Value>,
    pub compositeness_witnesses: Vec<CompositenessWitness>,
}

/// Aggregates committed work-unit artifacts in canonical `work_unit_id` order:
/// sums `DfsTelemetry` counters, collects trace and sidecar paths, and loads
/// `StagedAttemptWitnesses` JSON files according to `witness_policy`.
pub fn aggregate_committed_unit_artifacts(
    committed_units: &HashMap<RangeWorkUnit, CommittedUnitArtifact>,
    unrecovered_math_interruptions: usize,
    witness_policy: WitnessLoadPolicy,
) -> Result<AggregatedUnitArtifacts, String> {
    let mut committed_list: Vec<CommittedUnitArtifact> =
        committed_units.values().cloned().collect();
    committed_list.sort_by_key(|a| a.work_unit_id);

    let mut total_branches = 0usize;
    let mut abundance_pruned = 0usize;
    let mut raycast_pruned = 0usize;
    let mut boundary_pruned = 0usize;
    let mut completed_ranges = Vec::with_capacity(committed_list.len());
    let mut committed_trace_paths = Vec::new();
    let mut committed_sidecar_paths = Vec::new();
    let mut lattice_witnesses = Vec::new();
    let mut compositeness_witnesses = Vec::new();

    for art in &committed_list {
        total_branches += art.telemetry.total_branches;
        abundance_pruned += art.telemetry.abundance_pruned;
        raycast_pruned += art.telemetry.raycast_pruned;
        boundary_pruned += art.telemetry.boundary_pruned;
        completed_ranges.push(art.range.clone());
        if let Some(ref tp) = art.trace_path {
            committed_trace_paths.push((art.work_unit_id, tp.clone()));
        }
        if let Some(ref sp) = art.sidecar_path {
            committed_sidecar_paths.push((art.work_unit_id, sp.clone()));
        }
        if let Some(ref wp) = art.witnesses_path {
            let bytes = match std::fs::read(wp) {
                Ok(b) => b,
                Err(e) => match witness_policy {
                    WitnessLoadPolicy::FailClosed => {
                        return Err(format!(
                            "Failed to read committed witness artifact '{}' for work unit {}: {}",
                            wp, art.work_unit_id, e
                        ));
                    }
                    WitnessLoadPolicy::BestEffort => continue,
                },
            };
            let w = match serde_json::from_slice::<StagedAttemptWitnesses>(&bytes) {
                Ok(parsed) => parsed,
                Err(e) => match witness_policy {
                    WitnessLoadPolicy::FailClosed => {
                        return Err(format!(
                            "Failed to parse committed witness artifact '{}' for work unit {}: {}",
                            wp, art.work_unit_id, e
                        ));
                    }
                    WitnessLoadPolicy::BestEffort => continue,
                },
            };
            lattice_witnesses.extend(w.lattice_witnesses);
            compositeness_witnesses.extend(w.compositeness_witnesses);
        }
    }

    Ok(AggregatedUnitArtifacts {
        telemetry: crate::dfs_tree::DfsTelemetry {
            total_branches,
            abundance_pruned,
            raycast_pruned,
            search_space_density: 0.0,
            math_interruptions: unrecovered_math_interruptions,
            boundary_pruned,
        },
        completed_ranges,
        committed_trace_paths,
        committed_sidecar_paths,
        lattice_witnesses,
        compositeness_witnesses,
    })
}

#[derive(Serialize, Deserialize, Debug, Clone)]
pub struct CheckpointSchema {
    pub active: Vec<RangeWorkUnit>,
    pub pending: Vec<RangeWorkUnit>,
    #[serde(default)]
    pub completed: Vec<RangeWorkUnit>,
    #[serde(default)]
    pub retries: Vec<(RangeWorkUnit, usize)>,
    #[serde(default)]
    pub committed_units: Vec<CommittedUnitArtifact>,
    #[serde(default)]
    pub next_attempt_id: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub handshake_config: Option<HandshakeConfig>,
}

#[derive(Debug, Clone)]
pub struct ControllerCheckpointConfig {
    pub checkpoint_path: String,
    pub no_resume: bool,
}

#[derive(Serialize, Deserialize, Debug, Clone)]
pub struct CheckpointInspectionSummary {
    pub checkpoint_path: String,
    pub total_units: usize,
    pub completed_units: usize,
    pub active_units: usize,
    pub pending_units: usize,
    pub committed_units: usize,
    pub retried_units: usize,
    pub total_retries: usize,
    pub next_attempt_id: u64,
    pub committed_telemetry: CommittedUnitTelemetry,
    pub handshake_config: Option<HandshakeConfig>,
    pub active_ranges: Vec<RangeWorkUnit>,
}

pub fn inspect_checkpoint(path: &str) -> Result<CheckpointInspectionSummary, String> {
    let content = std::fs::read_to_string(path)
        .map_err(|e| format!("Failed to read checkpoint '{}': {}", path, e))?;
    let schema: CheckpointSchema = serde_json::from_str(&content)
        .map_err(|e| format!("Failed to parse CheckpointSchema from '{}': {}", path, e))?;

    let mut committed_telemetry = CommittedUnitTelemetry::default();
    for unit in &schema.committed_units {
        committed_telemetry.total_branches = committed_telemetry
            .total_branches
            .saturating_add(unit.telemetry.total_branches);
        committed_telemetry.abundance_pruned = committed_telemetry
            .abundance_pruned
            .saturating_add(unit.telemetry.abundance_pruned);
        committed_telemetry.raycast_pruned = committed_telemetry
            .raycast_pruned
            .saturating_add(unit.telemetry.raycast_pruned);
        committed_telemetry.boundary_pruned = committed_telemetry
            .boundary_pruned
            .saturating_add(unit.telemetry.boundary_pruned);
    }

    let completed_units = schema.completed.len();
    let active_units = schema.active.len();
    let pending_units = schema.pending.len();
    let total_units = completed_units + active_units + pending_units;
    let retried_units = schema.retries.len();
    let total_retries: usize = schema.retries.iter().map(|(_, count)| *count).sum();

    Ok(CheckpointInspectionSummary {
        checkpoint_path: path.to_string(),
        total_units,
        completed_units,
        active_units,
        pending_units,
        committed_units: schema.committed_units.len(),
        retried_units,
        total_retries,
        next_attempt_id: schema.next_attempt_id,
        committed_telemetry,
        handshake_config: schema.handshake_config,
        active_ranges: schema.active,
    })
}

pub fn format_checkpoint_inspection(summary: &CheckpointInspectionSummary) -> String {
    let mut out = String::new();
    out.push_str("=== Checkpoint Inspection ===\n");
    out.push_str(&format!("Path: {}\n", summary.checkpoint_path));
    out.push_str(&format!(
        "Work Units: total={}, completed={}, active={}, pending={}, committed={}\n",
        summary.total_units,
        summary.completed_units,
        summary.active_units,
        summary.pending_units,
        summary.committed_units
    ));
    out.push_str(&format!(
        "Retries: total_retries={}, retried_units={}, next_attempt_id={}\n",
        summary.total_retries, summary.retried_units, summary.next_attempt_id
    ));
    out.push_str(&format!(
        "Committed Telemetry: total_branches={}, abundance_pruned={}, raycast_pruned={}, boundary_pruned={}\n",
        summary.committed_telemetry.total_branches,
        summary.committed_telemetry.abundance_pruned,
        summary.committed_telemetry.raycast_pruned,
        summary.committed_telemetry.boundary_pruned
    ));
    if let Some(cfg) = &summary.handshake_config {
        out.push_str(&format!(
            "Search Config: target=10^{}..10^{}, sieve_limit={}, max_exponent={}, prefix_stop={}, proof_mode={}\n",
            cfg.target_min_log10,
            cfg.target_max_log10,
            cfg.sieve_limit,
            cfg.max_exponent,
            cfg.prefix_stop,
            cfg.proof_mode
        ));
    }
    if !summary.active_ranges.is_empty() {
        out.push_str("Active Work Unit Bounds:\n");
        for (idx, range) in summary.active_ranges.iter().enumerate() {
            out.push_str(&format!(
                "  [{}] partition={:?} start={:?} end={:?}\n",
                idx, range.partition, range.start_bound, range.end_bound
            ));
        }
    }
    out
}

pub fn run_inspect_checkpoint(path: &str) -> Result<(), String> {
    let summary = inspect_checkpoint(path)?;
    print!("{}", format_checkpoint_inspection(&summary));
    Ok(())
}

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

pub use crate::distributed_sidecar::{
    committed_sidecar_path, merge_committed_sidecars, write_sidecar_records_atomic,
};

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

pub fn assign_canonical_work_unit_ids(units: &[RangeWorkUnit]) -> HashMap<RangeWorkUnit, usize> {
    let mut canonical: Vec<RangeWorkUnit> = units.to_vec();
    canonical.sort_by(|a, b| {
        a.partition
            .cmp(&b.partition)
            .then_with(|| a.start_bound.cmp(&b.start_bound))
            .then_with(|| a.end_bound.cmp(&b.end_bound))
    });
    canonical.dedup();
    canonical
        .into_iter()
        .enumerate()
        .map(|(idx, range)| (range, idx))
        .collect()
}

pub fn merge_committed_traces_with_hash(
    trace_paths: &[(usize, String)],
    output_path: &str,
) -> std::io::Result<String> {
    let mut sorted = trace_paths.to_vec();
    sorted.sort_by_key(|(unit_id, _)| *unit_id);

    let mut total_bytes: usize = 0;
    for (_, path_str) in &sorted {
        let p = Path::new(path_str);
        if let Ok(meta) = std::fs::metadata(p) {
            total_bytes = total_bytes
                .saturating_add(meta.len() as usize)
                .saturating_add(1);
        }
    }

    let mut buffer = String::with_capacity(total_bytes);
    for (_, path_str) in &sorted {
        let p = Path::new(path_str);
        if !p.exists() {
            return Err(std::io::Error::new(
                std::io::ErrorKind::NotFound,
                format!("Committed trace artifact missing: '{}'", path_str),
            ));
        }
        let mut in_file = std::fs::File::open(p)?;
        in_file.read_to_string(&mut buffer)?;
        if !buffer.is_empty() && !buffer.ends_with('\n') {
            buffer.push('\n');
        }
    }

    crate::trace::canonicalize_trace_content_to_file(&buffer, output_path)
}

#[cfg(test)]
pub fn merge_committed_traces(
    trace_paths: &[(usize, String)],
    output_path: &str,
) -> std::io::Result<()> {
    merge_committed_traces_with_hash(trace_paths, output_path)?;
    Ok(())
}

pub struct LoadedCheckpoint {
    pub initial_queue: Vec<RangeWorkUnit>,
    pub completed: Vec<RangeWorkUnit>,
    pub retries: HashMap<RangeWorkUnit, usize>,
    pub committed_units: HashMap<RangeWorkUnit, CommittedUnitArtifact>,
    pub next_attempt_id: u64,
    pub loaded_from_disk: bool,
    pub handshake_config: Option<HandshakeConfig>,
    pub was_corrupt: bool,
}

pub fn load_checkpoint_state(
    checkpoint_path: &str,
    default_units: Vec<RangeWorkUnit>,
) -> LoadedCheckpoint {
    if let Ok(content) = std::fs::read_to_string(checkpoint_path) {
        println!("Resuming from {}", checkpoint_path);
        // Try to parse as the new unified checkpoint schema first
        if let Ok(schema) = serde_json::from_str::<CheckpointSchema>(&content) {
            let mut initial_queue = schema.pending;
            // The controller must put recovered active tasks at the front of the queue to prioritize their execution.
            // Since work_queue.pop() removes elements from the end of the vector, appending active units to the end
            // puts them at the "front" of execution priority.
            initial_queue.extend(schema.active);
            let retries: HashMap<RangeWorkUnit, usize> = schema.retries.into_iter().collect();
            let committed_units: HashMap<RangeWorkUnit, CommittedUnitArtifact> = schema
                .committed_units
                .into_iter()
                .map(|art| (art.range.clone(), art))
                .collect();
            LoadedCheckpoint {
                initial_queue,
                completed: schema.completed,
                retries,
                committed_units,
                next_attempt_id: schema.next_attempt_id.max(1),
                loaded_from_disk: true,
                handshake_config: schema.handshake_config,
                was_corrupt: false,
            }
        } else if let Ok(legacy_units) = serde_json::from_str::<Vec<RangeWorkUnit>>(&content) {
            // Fallback parsing: convert flat legacy format into unassigned tasks
            LoadedCheckpoint {
                initial_queue: legacy_units,
                completed: vec![],
                retries: HashMap::new(),
                committed_units: HashMap::new(),
                next_attempt_id: 1,
                loaded_from_disk: true,
                handshake_config: None,
                was_corrupt: false,
            }
        } else {
            // Reject corrupt or invalid JSON files by ignoring/falling back to generated units
            eprintln!(
                "Warning: corrupt or invalid checkpoint file {}. Falling back to generated units.",
                checkpoint_path
            );
            LoadedCheckpoint {
                initial_queue: default_units,
                completed: vec![],
                retries: HashMap::new(),
                committed_units: HashMap::new(),
                next_attempt_id: 1,
                loaded_from_disk: false,
                handshake_config: None,
                was_corrupt: true,
            }
        }
    } else {
        LoadedCheckpoint {
            initial_queue: default_units,
            completed: vec![],
            retries: HashMap::new(),
            committed_units: HashMap::new(),
            next_attempt_id: 1,
            loaded_from_disk: false,
            handshake_config: None,
            was_corrupt: false,
        }
    }
}

#[cfg(test)]
pub fn load_checkpoint_or_fallback(
    checkpoint_path: &str,
    default_units: Vec<RangeWorkUnit>,
) -> (
    Vec<RangeWorkUnit>,
    Vec<RangeWorkUnit>,
    HashMap<RangeWorkUnit, usize>,
    bool,
) {
    let loaded = load_checkpoint_state(checkpoint_path, default_units);
    (
        loaded.initial_queue,
        loaded.completed,
        loaded.retries,
        loaded.loaded_from_disk,
    )
}

pub(super) struct RawControllerSnapshot {
    pub(super) active: Vec<RangeWorkUnit>,
    pub(super) pending: Vec<RangeWorkUnit>,
    pub(super) completed: Vec<RangeWorkUnit>,
    pub(super) retries: Vec<(RangeWorkUnit, usize)>,
    pub(super) committed_units: Vec<CommittedUnitArtifact>,
    pub(super) next_attempt_id: u64,
}

impl RawControllerSnapshot {
    pub(super) fn into_checkpoint_schema(
        mut self,
        handshake_config: Option<HandshakeConfig>,
    ) -> CheckpointSchema {
        self.committed_units.sort_by_key(|a| a.work_unit_id);
        CheckpointSchema {
            active: self.active,
            pending: self.pending,
            completed: self.completed,
            retries: self.retries,
            committed_units: self.committed_units,
            next_attempt_id: self.next_attempt_id,
            handshake_config,
        }
    }
}

/// Clones raw controller state collections under a brief lock.
/// Sorting, JSON serialization, and disk I/O execute off-lock via `into_checkpoint_schema`.
pub(super) fn capture_raw_checkpoint_snapshot(
    queue: &[RangeWorkUnit],
    active_workers: &HashMap<usize, ActiveWorkerState>,
    completed_set: &HashSet<RangeWorkUnit>,
    retry_counts: &HashMap<RangeWorkUnit, usize>,
    committed_units: &HashMap<RangeWorkUnit, CommittedUnitArtifact>,
    next_attempt_id: u64,
) -> RawControllerSnapshot {
    let active: Vec<RangeWorkUnit> = active_workers
        .values()
        .map(|w| w.active_task.clone())
        .collect();
    let pending = queue.to_vec();
    let completed: Vec<RangeWorkUnit> = completed_set.iter().cloned().collect();
    let retries: Vec<(RangeWorkUnit, usize)> =
        retry_counts.iter().map(|(k, v)| (k.clone(), *v)).collect();
    let committed_units: Vec<CommittedUnitArtifact> = committed_units.values().cloned().collect();
    RawControllerSnapshot {
        active,
        pending,
        completed,
        retries,
        committed_units,
        next_attempt_id,
    }
}

#[cfg(test)]
pub(super) fn build_checkpoint_schema(
    queue: &[RangeWorkUnit],
    active_workers: &HashMap<usize, ActiveWorkerState>,
    completed_set: &HashSet<RangeWorkUnit>,
    retry_counts: &HashMap<RangeWorkUnit, usize>,
    committed_units: &HashMap<RangeWorkUnit, CommittedUnitArtifact>,
    next_attempt_id: u64,
    handshake_config: Option<HandshakeConfig>,
) -> CheckpointSchema {
    capture_raw_checkpoint_snapshot(
        queue,
        active_workers,
        completed_set,
        retry_counts,
        committed_units,
        next_attempt_id,
    )
    .into_checkpoint_schema(handshake_config)
}

pub fn write_checkpoint_atomic(
    checkpoint_path: &str,
    schema: &CheckpointSchema,
) -> std::io::Result<()> {
    let json = serde_json::to_string(schema)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
    let temp_path = format!("{}.tmp", checkpoint_path);
    let mut file = std::fs::File::create(&temp_path)?;
    file.write_all(json.as_bytes())?;
    file.sync_all()?; // Ensure durability before renaming
    drop(file);
    std::fs::rename(&temp_path, checkpoint_path)?;
    Ok(())
}

pub fn write_checkpoint_schema(
    checkpoint_path: &str,
    schema: &CheckpointSchema,
    #[cfg(test)] on_write_hook: Option<&(dyn Fn() + Send + Sync)>,
) {
    if let Ok(json) = serde_json::to_string(schema) {
        let temp_path = format!("{}.tmp", checkpoint_path);
        if let Ok(mut file) = std::fs::File::create(&temp_path) {
            if file.write_all(json.as_bytes()).is_ok() {
                #[cfg(test)]
                if let Some(hook) = on_write_hook {
                    hook();
                }
                let _ = file.sync_all(); // Ensure durability before renaming
                drop(file);
                let _ = std::fs::rename(&temp_path, checkpoint_path);
            }
        }
    }
}

#[cfg(test)]
pub(super) fn save_checkpoint(
    checkpoint_path: &str,
    queue: &[RangeWorkUnit],
    active_workers: &HashMap<usize, ActiveWorkerState>,
    completed_set: &HashSet<RangeWorkUnit>,
    retry_counts: &HashMap<RangeWorkUnit, usize>,
    committed_units: &HashMap<RangeWorkUnit, CommittedUnitArtifact>,
    next_attempt_id: u64,
) {
    let schema = build_checkpoint_schema(
        queue,
        active_workers,
        completed_set,
        retry_counts,
        committed_units,
        next_attempt_id,
        None,
    );
    write_checkpoint_schema(checkpoint_path, &schema, None);
}
