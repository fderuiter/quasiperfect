use crate::math::factorization::CompositenessWitness;
use crate::types::{PrimePower, Uint};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

use super::protocol::{HandshakeConfig, RangeWorkUnit};

pub const DEFAULT_TARGET_WORK_UNITS_PER_PARTITION: usize = 1024;

fn coalesce_second_prime_boundaries(
    root_p: u64,
    second_primes: &[u64],
    max_boundaries: usize,
) -> Vec<Vec<u64>> {
    if second_primes.is_empty() || max_boundaries == 0 {
        return Vec::new();
    }
    if second_primes.len() <= max_boundaries {
        return second_primes.iter().map(|&q| vec![root_p, q]).collect();
    }

    let m = second_primes.len();
    let mut suffix_w = vec![0.0f64; m + 1];
    for idx in (0..m).rev() {
        let q = second_primes[idx] as f64;
        suffix_w[idx] = suffix_w[idx + 1] + 1.0 / (q * q);
    }

    let mut boundaries = Vec::with_capacity(max_boundaries);
    let mut rem_buckets = max_boundaries + 1;
    let mut bucket_start = 0usize;
    while rem_buckets > 1 && bucket_start < m {
        let target_w = suffix_w[bucket_start] / (rem_buckets as f64);
        let mut acc_w = 0.0f64;
        let mut idx = bucket_start;
        // Ensure at least 1 prime per bucket and leave at least (rem_buckets - 1) primes remaining.
        let max_end = m - (rem_buckets - 1);
        while idx < max_end {
            let q = second_primes[idx] as f64;
            acc_w += 1.0 / (q * q);
            idx += 1;
            if acc_w >= target_w {
                break;
            }
        }
        if idx < m {
            boundaries.push(vec![root_p, second_primes[idx]]);
        }
        bucket_start = idx;
        rem_buckets -= 1;
    }
    boundaries
}

pub fn generate_work_units(
    components: &[PrimePower],
    target_bound: &Uint,
    target_units: usize,
    partition: crate::obstruction::Mod3Partition,
) -> Vec<RangeWorkUnit> {
    let cap = target_units.max(1);
    if cap == 1 {
        return vec![RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: vec![],
        }];
    }

    // Collect sorted unique primes that fit within target_bound, keeping the minimum component value per prime.
    let mut min_val_by_prime: BTreeMap<u64, Uint> = BTreeMap::new();
    for comp in components {
        if comp.val > *target_bound {
            continue;
        }
        min_val_by_prime
            .entry(comp.p)
            .and_modify(|existing| {
                if comp.val < *existing {
                    *existing = comp.val;
                }
            })
            .or_insert(comp.val);
    }

    let max_boundaries = cap - 1;
    let boundaries: Vec<Vec<u64>> = match partition {
        crate::obstruction::Mod3Partition::DivisibleBy3 => {
            let Some(&min_val_3) = min_val_by_prime.get(&3) else {
                return vec![RangeWorkUnit {
                    partition,
                    start_bound: vec![],
                    end_bound: vec![],
                }];
            };
            let second_primes: Vec<u64> = min_val_by_prime
                .iter()
                .filter_map(|(&p, &val_p)| {
                    if p == 3 {
                        return None;
                    }
                    min_val_3
                        .checked_mul(val_p)
                        .filter(|prod| prod <= target_bound)
                        .map(|_| p)
                })
                .collect();
            coalesce_second_prime_boundaries(3, &second_primes, max_boundaries)
        }
        crate::obstruction::Mod3Partition::CoprimeTo3 => {
            let primes: Vec<(u64, Uint)> = min_val_by_prime
                .into_iter()
                .filter(|&(p, _)| p != 3)
                .collect();
            let m = primes.len();
            if m == 0 {
                return vec![RangeWorkUnit {
                    partition,
                    start_bound: vec![],
                    end_bound: vec![],
                }];
            }

            let mut suffix_w = vec![0.0f64; m + 1];
            for idx in (0..m).rev() {
                let p = primes[idx].0 as f64;
                suffix_w[idx] = suffix_w[idx + 1] + 1.0 / (p * p);
            }

            let mut out = Vec::with_capacity(max_boundaries);
            let mut second_primes_buf = Vec::new();
            let mut rem_units = cap;
            let mut i = 0usize;

            while i < m && rem_units > 1 {
                let (p_i, val_i) = primes[i];
                let w_i = 1.0 / ((p_i as f64) * (p_i as f64));
                let rem_w = suffix_w[i];
                let share = if rem_w > 0.0 {
                    (w_i / rem_w) * (rem_units as f64)
                } else {
                    1.0
                };

                if share >= 1.5 {
                    let max_alloc = if i + 1 < m { rem_units - 1 } else { rem_units };
                    let alloc = (share.round() as usize).clamp(1, max_alloc);
                    if alloc >= 2 {
                        second_primes_buf.clear();
                        for &(q, val_q) in &primes[(i + 1)..] {
                            if val_i
                                .checked_mul(val_q)
                                .is_some_and(|prod| prod <= *target_bound)
                            {
                                second_primes_buf.push(q);
                            }
                        }
                        let internal =
                            coalesce_second_prime_boundaries(p_i, &second_primes_buf, alloc - 1);
                        let units_used = internal.len() + 1;
                        out.extend(internal);
                        rem_units -= units_used;
                        i += 1;
                        if i < m {
                            out.push(vec![primes[i].0]);
                        }
                        continue;
                    }
                }

                // Single prime or tail-prime coalescing into a contiguous single-prime range.
                let target_w = rem_w / (rem_units as f64);
                let max_end = if m - i > rem_units - 1 {
                    m - (rem_units - 1)
                } else {
                    i + 1
                };
                let mut acc_w = 0.0f64;
                let mut j = i;
                while j < max_end {
                    let p = primes[j].0 as f64;
                    acc_w += 1.0 / (p * p);
                    j += 1;
                    if acc_w >= target_w {
                        break;
                    }
                }
                rem_units -= 1;
                i = j;
                if i < m {
                    out.push(vec![primes[i].0]);
                }
            }
            out
        }
    };

    let mut ranges = Vec::with_capacity(boundaries.len() + 1);
    if boundaries.is_empty() {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: vec![],
        });
    } else {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: boundaries[0].clone(),
        });
        for i in 0..boundaries.len() - 1 {
            ranges.push(RangeWorkUnit {
                partition,
                start_bound: boundaries[i].clone(),
                end_bound: boundaries[i + 1].clone(),
            });
        }
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: boundaries.last().unwrap().clone(),
            end_bound: vec![],
        });
    }
    ranges
}

pub const DEFAULT_MAX_RETRIES: usize = 3;

pub(super) struct ActiveWorkerState {
    pub(super) work_unit_id: usize,
    pub(super) attempt_id: u64,
    pub(super) active_task: RangeWorkUnit,
    #[allow(dead_code)]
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

pub(super) type StagedSidecarMap =
    HashMap<(usize, u64), Vec<crate::sidecar_resolver::UnresolvedCandidateRecord>>;
pub(super) type PromotedUnitPaths = (Option<String>, Option<String>, Option<String>);

pub(super) fn discard_staged_attempt(
    staging_dir: &Path,
    staged_witnesses: &Mutex<HashMap<(usize, u64), StagedAttemptWitnesses>>,
    staged_sidecars: &Mutex<StagedSidecarMap>,
    work_unit_id: usize,
    attempt_id: u64,
) {
    let trace_file = staged_trace_path(staging_dir, work_unit_id, attempt_id);
    if trace_file.exists() {
        let _ = std::fs::remove_file(&trace_file);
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
        a.start_bound
            .cmp(&b.start_bound)
            .then_with(|| a.end_bound.cmp(&b.end_bound))
    });
    canonical.dedup();
    canonical
        .into_iter()
        .enumerate()
        .map(|(idx, range)| (range, idx))
        .collect()
}

pub fn merge_committed_traces(
    trace_paths: &[(usize, String)],
    output_path: &str,
) -> std::io::Result<()> {
    let mut sorted = trace_paths.to_vec();
    sorted.sort_by_key(|(unit_id, _)| *unit_id);

    {
        let out_file = std::fs::File::create(output_path)?;
        let mut writer = BufWriter::new(out_file);
        for (_, path_str) in &sorted {
            let p = Path::new(path_str);
            if !p.exists() {
                continue;
            }
            let in_file = std::fs::File::open(p)?;
            let reader = BufReader::new(in_file);
            for line_res in reader.lines() {
                let line = line_res?;
                let trimmed = line.trim();
                if !trimmed.is_empty() {
                    writer.write_all(trimmed.as_bytes())?;
                    writer.write_all(b"\n")?;
                }
            }
        }
        writer.flush()?;
    }

    crate::trace::canonicalize_trace_file(output_path)?;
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

#[allow(dead_code)]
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

pub(super) fn build_checkpoint_schema(
    queue: &[RangeWorkUnit],
    active_workers: &HashMap<usize, ActiveWorkerState>,
    completed_set: &HashSet<RangeWorkUnit>,
    retry_counts: &HashMap<RangeWorkUnit, usize>,
    committed_units: &HashMap<RangeWorkUnit, CommittedUnitArtifact>,
    next_attempt_id: u64,
    handshake_config: Option<HandshakeConfig>,
) -> CheckpointSchema {
    let active: Vec<RangeWorkUnit> = active_workers
        .values()
        .map(|w| w.active_task.clone())
        .collect();
    let pending = queue.to_vec();
    let completed: Vec<RangeWorkUnit> = completed_set.iter().cloned().collect();
    let retries: Vec<(RangeWorkUnit, usize)> =
        retry_counts.iter().map(|(k, v)| (k.clone(), *v)).collect();
    let mut committed_vec: Vec<CommittedUnitArtifact> = committed_units.values().cloned().collect();
    committed_vec.sort_by_key(|a| a.work_unit_id);
    CheckpointSchema {
        active,
        pending,
        completed,
        retries,
        committed_units: committed_vec,
        next_attempt_id,
        handshake_config,
    }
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
