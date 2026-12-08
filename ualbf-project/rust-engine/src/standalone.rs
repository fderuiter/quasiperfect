use crate::dfs_tree::DfsTelemetry;
use crate::distributed::{
    assign_canonical_work_unit_ids, cleanup_staging_dir, committed_trace_path,
    committed_witnesses_path, generate_work_units, load_checkpoint_state, staged_trace_path,
    staging_dir_for_checkpoint, write_checkpoint_atomic, CheckpointSchema, CommittedUnitArtifact,
    CommittedUnitTelemetry, HandshakeConfig, RangeWorkUnit, StagedAttemptWitnesses,
};
use crate::math::factorization::{CompositenessWitness, ScopedCompositenessWitnessGuard};
use crate::math_utils::SigmaCache;
use crate::schema_generated::Prefix;
use crate::types::{Int, PrimePower, Uint, UintExt};
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

#[derive(Debug, Clone)]
pub struct StandaloneCheckpointConfig {
    pub checkpoint_path: String,
    pub checkpoint_interval_sec: u64,
    pub no_resume: bool,
    pub trace_enabled: bool,
}

pub struct StandaloneRunOutput {
    pub telemetry: DfsTelemetry,
    pub completed_ranges: Vec<RangeWorkUnit>,
    pub is_complete: bool,
    pub interrupted_by_signal: bool,
    pub committed_trace_paths: Vec<(usize, String)>,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub lattice_witnesses: Vec<serde_json::Value>,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub compositeness_witnesses: Vec<CompositenessWitness>,
    pub staging_dir: PathBuf,
    pub total_work_units: usize,
    pub completed_work_units: usize,
}

pub struct UnitExecutionOutcome {
    pub telemetry: CommittedUnitTelemetry,
    pub math_interruptions: usize,
    pub lattice_witnesses: Vec<serde_json::Value>,
    pub compositeness_witnesses: Vec<CompositenessWitness>,
}

struct StandaloneState {
    pending: Vec<RangeWorkUnit>,
    active: HashMap<usize, RangeWorkUnit>,
    completed: HashSet<RangeWorkUnit>,
    committed_units: HashMap<RangeWorkUnit, CommittedUnitArtifact>,
    next_attempt_id: u64,
    unrecovered_math_interruptions: usize,
    dirty: bool,
    last_flush: Instant,
}

impl StandaloneState {
    fn snapshot_schema(&self, handshake_config: &HandshakeConfig) -> CheckpointSchema {
        let mut active: Vec<RangeWorkUnit> = self.active.values().cloned().collect();
        active.sort_by(|a, b| {
            a.partition
                .cmp(&b.partition)
                .then_with(|| a.start_bound.cmp(&b.start_bound))
                .then_with(|| a.end_bound.cmp(&b.end_bound))
        });
        let pending = self.pending.clone();
        let mut completed: Vec<RangeWorkUnit> = self.completed.iter().cloned().collect();
        completed.sort_by(|a, b| {
            a.partition
                .cmp(&b.partition)
                .then_with(|| a.start_bound.cmp(&b.start_bound))
                .then_with(|| a.end_bound.cmp(&b.end_bound))
        });
        let mut committed_vec: Vec<CommittedUnitArtifact> =
            self.committed_units.values().cloned().collect();
        committed_vec.sort_by_key(|a| a.work_unit_id);

        CheckpointSchema {
            active,
            pending,
            completed,
            retries: Vec::new(),
            committed_units: committed_vec,
            next_attempt_id: self.next_attempt_id,
            handshake_config: Some(handshake_config.clone()),
        }
    }
}

fn cleanup_stale_staged_traces(staging_dir: &Path) {
    let Ok(entries) = std::fs::read_dir(staging_dir) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if name_str.starts_with("staged_unit_") && name_str.ends_with(".jsonl") {
            let _ = std::fs::remove_file(entry.path());
        }
    }
}

fn write_witnesses_atomic(dest: &Path, witnesses: &StagedAttemptWitnesses) -> std::io::Result<()> {
    let json = serde_json::to_vec(witnesses)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
    let tmp_path = PathBuf::from(format!("{}.tmp", dest.to_string_lossy()));
    let mut file = std::fs::File::create(&tmp_path)?;
    file.write_all(&json)?;
    file.sync_all()?;
    drop(file);
    std::fs::rename(&tmp_path, dest)?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub fn run_standalone_with_checkpoint(
    div3_components: &[PrimePower],
    div3_sigma_cache: &SigmaCache,
    coprime3_components: &[PrimePower],
    coprime3_sigma_cache: &SigmaCache,
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    suffix_abundance: &[u128],
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    checkpoint_cfg: &StandaloneCheckpointConfig,
    handshake_config: &HandshakeConfig,
    shutdown_flag: &AtomicBool,
) -> Result<StandaloneRunOutput, String> {
    if let Some(r) = reporter {
        let _ = r.send(crate::events::SearchEvent::Phase {
            phase: 2,
            name: "Fused DFS Construction & Ray-Casting (Checkpointed Standalone)".to_string(),
        });
    }

    let depth_limit = 1;
    let mut default_units = generate_work_units(
        div3_components,
        target_bound,
        depth_limit,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    default_units.extend(generate_work_units(
        coprime3_components,
        target_bound,
        depth_limit,
        crate::obstruction::Mod3Partition::CoprimeTo3,
    ));

    let div3_max_idx_3 = div3_components.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let div3_max_idx_5 = div3_components.iter().rposition(|c| c.p == 5).unwrap_or(0);
    let div3_total_weight_scaled: usize = div3_components
        .iter()
        .map(|c| (10_000_000.0 / ((c.p as f64) * (c.p as f64))) as usize)
        .sum();
    let div3_lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(div3_components.len())
            .collect(),
    );
    let div3_backbone = Arc::new(crate::backbone::SearchBackbone::new(
        div3_components,
        &div3_lazy_cache,
    ));
    let div3_mask_len = if !div3_components.is_empty() {
        div3_backbone.compatibility_matrix[0].len()
    } else {
        1
    };

    let coprime3_max_idx_5 = coprime3_components
        .iter()
        .rposition(|c| c.p == 5)
        .unwrap_or(0);
    let coprime3_total_weight_scaled: usize = coprime3_components
        .iter()
        .map(|c| (10_000_000.0 / ((c.p as f64) * (c.p as f64))) as usize)
        .sum();
    let coprime3_lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(coprime3_components.len())
            .collect(),
    );
    let coprime3_backbone = Arc::new(crate::backbone::SearchBackbone::new(
        coprime3_components,
        &coprime3_lazy_cache,
    ));
    let coprime3_mask_len = if !coprime3_components.is_empty() {
        coprime3_backbone.compatibility_matrix[0].len()
    } else {
        1
    };

    let active_primes: Arc<[AtomicU64]> = std::iter::repeat_with(|| AtomicU64::new(0))
        .take(crate::profile::get_profile().active_prime_slots)
        .collect::<Arc<[AtomicU64]>>();

    run_standalone_with_executor(
        default_units,
        checkpoint_cfg,
        handshake_config,
        shutdown_flag,
        |work_unit_id, _attempt_id, range_bound, staged_trace, flag| {
            let (
                components,
                sigma_cache,
                max_idx_3,
                max_idx_5,
                total_weight_scaled,
                lazy_cache,
                backbone,
                mask_len,
            ) = match range_bound.partition {
                crate::obstruction::Mod3Partition::DivisibleBy3 => (
                    div3_components,
                    div3_sigma_cache,
                    div3_max_idx_3,
                    div3_max_idx_5,
                    div3_total_weight_scaled,
                    &div3_lazy_cache,
                    &div3_backbone,
                    div3_mask_len,
                ),
                crate::obstruction::Mod3Partition::CoprimeTo3 => (
                    coprime3_components,
                    coprime3_sigma_cache,
                    0,
                    coprime3_max_idx_5,
                    coprime3_total_weight_scaled,
                    &coprime3_lazy_cache,
                    &coprime3_backbone,
                    coprime3_mask_len,
                ),
            };

            let mut prefix = Prefix {
                n_l: Uint::from_u32(1),
                s_l: Uint::from_u32(1),
                last_idx: 0,
                factors: vec![],
                sigma_factors: vec![],
                sigma_factors_u64: vec![],
                active_mask: vec![u64::MAX; mask_len].into(),
                sigma_mod24: 1,
            };

            let count = AtomicUsize::new(0);
            let pruned_count = AtomicUsize::new(0);
            let abundance_pruned = AtomicUsize::new(0);
            let boundary_pruned = AtomicUsize::new(0);
            let completed_weight_scaled = AtomicUsize::new(0);
            let math_interruptions = AtomicUsize::new(0);

            let trace_writer =
                staged_trace.map(|p| crate::trace::TraceWriter::new(&p.to_string_lossy()));
            let trace_tx = trace_writer.as_ref().map(|tw| tw.sender.clone());

            let comp_guard = ScopedCompositenessWitnessGuard::begin();
            #[cfg(feature = "lattice")]
            let lattice_guard = crate::lattice::ScopedLatticeWitnessGuard::begin();

            let start_bound = if range_bound.start_bound.is_empty() {
                None
            } else {
                Some(range_bound.start_bound.as_slice())
            };
            let end_bound = if range_bound.end_bound.is_empty() {
                None
            } else {
                Some(range_bound.end_bound.as_slice())
            };

            crate::dfs_tree::explore_prefix_with_shutdown(
                start_bound,
                end_bound,
                &mut prefix,
                components,
                stop_threshold,
                target_min,
                target_bound,
                illegal_valuations,
                suffix_abundance,
                &count,
                &pruned_count,
                &abundance_pruned,
                &boundary_pruned,
                &completed_weight_scaled,
                &math_interruptions,
                total_weight_scaled,
                &active_primes,
                0,
                sigma_cache,
                reporter,
                max_idx_3,
                max_idx_5,
                lazy_cache,
                backbone,
                trace_tx.as_ref(),
                work_unit_id,
                range_bound.partition,
                Some(flag),
            );

            drop(trace_tx);
            if let Some(tw) = trace_writer {
                let _ = tw.finish();
            }

            let compositeness_witnesses = comp_guard.take();
            #[cfg(feature = "lattice")]
            let lattice_witnesses: Vec<serde_json::Value> = lattice_guard
                .take()
                .into_iter()
                .filter_map(|w| serde_json::to_value(w).ok())
                .collect();
            #[cfg(not(feature = "lattice"))]
            let lattice_witnesses: Vec<serde_json::Value> = Vec::new();

            UnitExecutionOutcome {
                telemetry: CommittedUnitTelemetry {
                    total_branches: count.load(Ordering::Relaxed),
                    abundance_pruned: abundance_pruned.load(Ordering::Relaxed),
                    raycast_pruned: pruned_count.load(Ordering::Relaxed),
                    boundary_pruned: boundary_pruned.load(Ordering::Relaxed),
                },
                math_interruptions: math_interruptions.load(Ordering::Relaxed),
                lattice_witnesses,
                compositeness_witnesses,
            }
        },
    )
}

pub fn run_standalone_with_executor<F>(
    default_units: Vec<RangeWorkUnit>,
    checkpoint_cfg: &StandaloneCheckpointConfig,
    handshake_config: &HandshakeConfig,
    shutdown_flag: &AtomicBool,
    executor: F,
) -> Result<StandaloneRunOutput, String>
where
    F: Fn(usize, u64, &RangeWorkUnit, Option<&Path>, &AtomicBool) -> UnitExecutionOutcome
        + Sync
        + Send,
{
    let checkpoint_path = &checkpoint_cfg.checkpoint_path;
    let staging_dir = staging_dir_for_checkpoint(checkpoint_path);

    let (mut initial_queue, mut completed_vec, mut committed_units, next_attempt_id) =
        if checkpoint_cfg.no_resume {
            cleanup_staging_dir(&staging_dir);
            if Path::new(checkpoint_path).exists() {
                let _ = std::fs::remove_file(checkpoint_path);
            }
            (default_units, Vec::new(), HashMap::new(), 1u64)
        } else if Path::new(checkpoint_path).exists() {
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
            (
                loaded.initial_queue,
                loaded.completed,
                loaded.committed_units,
                loaded.next_attempt_id.max(1),
            )
        } else {
            (default_units, Vec::new(), HashMap::new(), 1u64)
        };

    // If a committed unit claims a staged trace file that is missing on disk, re-queue it
    // so the resumed run never produces a truncated trace.jsonl.
    if checkpoint_cfg.trace_enabled {
        let mut missing_ranges = Vec::new();
        for (range, art) in &committed_units {
            if let Some(ref tp) = art.trace_path {
                if !Path::new(tp).exists() {
                    missing_ranges.push(range.clone());
                }
            }
        }
        if !missing_ranges.is_empty() {
            let missing_set: HashSet<RangeWorkUnit> = missing_ranges.iter().cloned().collect();
            completed_vec.retain(|r| !missing_set.contains(r));
            for r in &missing_ranges {
                committed_units.remove(r);
                initial_queue.push(r.clone());
            }
        }
    }

    let mut all_known_units = initial_queue.clone();
    all_known_units.extend(completed_vec.iter().cloned());
    let unit_id_map = assign_canonical_work_unit_ids(&all_known_units);
    let total_units = unit_id_map.len();

    let completed_set: HashSet<RangeWorkUnit> = completed_vec.into_iter().collect();

    if total_units > 0 {
        std::fs::create_dir_all(&staging_dir).map_err(|e| {
            format!(
                "Failed to create checkpoint staging directory '{}': {}",
                staging_dir.display(),
                e
            )
        })?;
    }

    let state = Mutex::new(StandaloneState {
        pending: initial_queue,
        active: HashMap::new(),
        completed: completed_set,
        committed_units,
        next_attempt_id,
        unrecovered_math_interruptions: 0,
        dirty: false,
        last_flush: Instant::now(),
    });

    let flush_interval = Duration::from_secs(checkpoint_cfg.checkpoint_interval_sec);
    let flush_lock: Mutex<()> = Mutex::new(());
    let flush_error: Mutex<Option<String>> = Mutex::new(None);
    let num_workers = rayon::current_num_threads().max(1);

    rayon::scope(|s| {
        for _ in 0..num_workers {
            s.spawn(|_| loop {
                if shutdown_flag.load(Ordering::Acquire) {
                    break;
                }

                let popped = {
                    let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
                    if shutdown_flag.load(Ordering::Acquire) {
                        None
                    } else if let Some(unit) = st.pending.pop() {
                        let work_unit_id = *unit_id_map.get(&unit).unwrap_or(&0);
                        let attempt_id = st.next_attempt_id;
                        st.next_attempt_id = st.next_attempt_id.saturating_add(1);
                        st.active.insert(work_unit_id, unit.clone());
                        Some((work_unit_id, attempt_id, unit))
                    } else {
                        None
                    }
                };

                let Some((work_unit_id, attempt_id, unit)) = popped else {
                    break;
                };

                let staged_trace = checkpoint_cfg
                    .trace_enabled
                    .then(|| staged_trace_path(&staging_dir, work_unit_id, attempt_id));

                let outcome = executor(
                    work_unit_id,
                    attempt_id,
                    &unit,
                    staged_trace.as_deref(),
                    shutdown_flag,
                );

                let interrupted_by_signal = shutdown_flag.load(Ordering::Acquire);
                if interrupted_by_signal || outcome.math_interruptions > 0 {
                    if let Some(ref tp) = staged_trace {
                        if tp.exists() {
                            let _ = std::fs::remove_file(tp);
                        }
                    }
                    let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
                    st.active.remove(&work_unit_id);
                    st.pending.push(unit);
                    if !interrupted_by_signal {
                        st.unrecovered_math_interruptions += outcome.math_interruptions;
                    }
                    st.dirty = true;
                    if interrupted_by_signal {
                        break;
                    }
                    continue;
                }

                // Unit completed cleanly: stage/promote trace and witnesses before committing.
                let committed_trace = if let Some(ref staged_p) = staged_trace {
                    if staged_p.exists() {
                        let dst = committed_trace_path(&staging_dir, work_unit_id);
                        if let Err(e) = std::fs::rename(staged_p, &dst) {
                            let mut err_slot =
                                flush_error.lock().unwrap_or_else(|e| e.into_inner());
                            if err_slot.is_none() {
                                *err_slot = Some(format!(
                                    "Failed to commit trace for work unit {}: {}",
                                    work_unit_id, e
                                ));
                            }
                            let _ = std::fs::remove_file(staged_p);
                            let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
                            st.active.remove(&work_unit_id);
                            st.pending.push(unit);
                            st.dirty = true;
                            break;
                        }
                        Some(dst.to_string_lossy().to_string())
                    } else {
                        None
                    }
                } else {
                    None
                };

                let committed_witnesses = if !outcome.lattice_witnesses.is_empty()
                    || !outcome.compositeness_witnesses.is_empty()
                {
                    let dst = committed_witnesses_path(&staging_dir, work_unit_id);
                    let payload = StagedAttemptWitnesses {
                        lattice_witnesses: outcome.lattice_witnesses,
                        compositeness_witnesses: outcome.compositeness_witnesses,
                    };
                    if let Err(e) = write_witnesses_atomic(&dst, &payload) {
                        let mut err_slot = flush_error.lock().unwrap_or_else(|e| e.into_inner());
                        if err_slot.is_none() {
                            *err_slot = Some(format!(
                                "Failed to commit witnesses for work unit {}: {}",
                                work_unit_id, e
                            ));
                        }
                        let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
                        st.active.remove(&work_unit_id);
                        st.pending.push(unit);
                        st.dirty = true;
                        break;
                    }
                    Some(dst.to_string_lossy().to_string())
                } else {
                    None
                };

                let should_flush = {
                    let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
                    st.active.remove(&work_unit_id);
                    let is_new = st.completed.insert(unit.clone());
                    if is_new {
                        st.committed_units.insert(
                            unit.clone(),
                            CommittedUnitArtifact {
                                work_unit_id,
                                range: unit,
                                telemetry: outcome.telemetry,
                                trace_path: committed_trace,
                                witnesses_path: committed_witnesses,
                            },
                        );
                    }
                    st.dirty = true;
                    checkpoint_cfg.checkpoint_interval_sec == 0
                        || st.last_flush.elapsed() >= flush_interval
                };

                if should_flush {
                    let _flush_guard = flush_lock.lock().unwrap_or_else(|e| e.into_inner());
                    let schema_opt = {
                        let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
                        if st.dirty
                            && (checkpoint_cfg.checkpoint_interval_sec == 0
                                || st.last_flush.elapsed() >= flush_interval)
                        {
                            st.last_flush = Instant::now();
                            st.dirty = false;
                            Some(st.snapshot_schema(handshake_config))
                        } else {
                            None
                        }
                    };
                    if let Some(schema) = schema_opt {
                        if let Err(e) = write_checkpoint_atomic(checkpoint_path, &schema) {
                            let mut err_slot =
                                flush_error.lock().unwrap_or_else(|e| e.into_inner());
                            if err_slot.is_none() {
                                *err_slot = Some(format!(
                                    "Failed to write atomic checkpoint '{}': {}",
                                    checkpoint_path, e
                                ));
                            }
                            break;
                        }
                    }
                }
            });
        }
    });

    if let Some(err) = flush_error.into_inner().unwrap_or_else(|e| e.into_inner()) {
        return Err(err);
    }

    let st = state.into_inner().unwrap_or_else(|e| e.into_inner());
    let interrupted_by_signal = shutdown_flag.load(Ordering::Acquire);
    let completed_work_units = st.completed.len();
    let is_complete = total_units > 0
        && completed_work_units >= total_units
        && st.pending.is_empty()
        && st.active.is_empty()
        && st.unrecovered_math_interruptions == 0
        && !interrupted_by_signal;

    // Always flush checkpoint atomically when interrupted, incomplete, or dirty.
    if !is_complete || st.dirty {
        let final_schema = st.snapshot_schema(handshake_config);
        write_checkpoint_atomic(checkpoint_path, &final_schema).map_err(|e| {
            format!(
                "Failed to flush final checkpoint '{}': {}",
                checkpoint_path, e
            )
        })?;
    }

    // Aggregate telemetry, ranges, trace paths, and witnesses deterministically by work_unit_id.
    let mut committed_list: Vec<CommittedUnitArtifact> =
        st.committed_units.values().cloned().collect();
    committed_list.sort_by_key(|a| a.work_unit_id);

    let mut total_branches = 0usize;
    let mut abundance_pruned = 0usize;
    let mut raycast_pruned = 0usize;
    let mut boundary_pruned = 0usize;
    let mut completed_ranges = Vec::with_capacity(committed_list.len());
    let mut committed_trace_paths = Vec::new();
    let mut all_lattice_witnesses = Vec::new();
    let mut all_compositeness_witnesses = Vec::new();

    for art in &committed_list {
        total_branches += art.telemetry.total_branches;
        abundance_pruned += art.telemetry.abundance_pruned;
        raycast_pruned += art.telemetry.raycast_pruned;
        boundary_pruned += art.telemetry.boundary_pruned;
        completed_ranges.push(art.range.clone());
        if let Some(ref tp) = art.trace_path {
            committed_trace_paths.push((art.work_unit_id, tp.clone()));
        }
        if let Some(ref wp) = art.witnesses_path {
            if let Ok(bytes) = std::fs::read(wp) {
                if let Ok(w) = serde_json::from_slice::<StagedAttemptWitnesses>(&bytes) {
                    all_lattice_witnesses.extend(w.lattice_witnesses);
                    all_compositeness_witnesses.extend(w.compositeness_witnesses);
                }
            }
        }
    }

    completed_ranges.sort_by(|a, b| {
        a.partition
            .cmp(&b.partition)
            .then_with(|| a.start_bound.cmp(&b.start_bound))
            .then_with(|| a.end_bound.cmp(&b.end_bound))
    });

    Ok(StandaloneRunOutput {
        telemetry: DfsTelemetry {
            total_branches,
            abundance_pruned,
            raycast_pruned,
            search_space_density: 0.0,
            math_interruptions: st.unrecovered_math_interruptions,
            boundary_pruned,
        },
        completed_ranges,
        is_complete,
        interrupted_by_signal,
        committed_trace_paths,
        lattice_witnesses: all_lattice_witnesses,
        compositeness_witnesses: all_compositeness_witnesses,
        staging_dir,
        total_work_units: total_units,
        completed_work_units,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::distributed::merge_committed_traces;
    use sha2::{Digest, Sha256};

    fn sample_handshake() -> HandshakeConfig {
        HandshakeConfig {
            target_min_log10: 37,
            target_max_log10: 43,
            sieve_limit: 500,
            max_exponent: 4,
            prefix_stop: 1_000_000,
            proof_mode: "axiomatic".to_string(),
            manifest_hash: "manifest_abc123".to_string(),
            verified_logic_hash: "logic_def456".to_string(),
        }
    }

    fn sample_units(n: usize) -> Vec<RangeWorkUnit> {
        (0..n)
            .map(|i| RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![(i as u64) * 2 + 3],
                end_bound: vec![(i as u64) * 2 + 5],
            })
            .collect()
    }

    fn sha256_file(path: &Path) -> String {
        let bytes = std::fs::read(path).expect("file must exist for hashing");
        let mut hasher = Sha256::new();
        hasher.update(&bytes);
        hex::encode(hasher.finalize())
    }

    struct TempTestDir(PathBuf);

    impl TempTestDir {
        fn new(label: &str) -> Self {
            static COUNTER: AtomicU64 = AtomicU64::new(0);
            let id = COUNTER.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "ualbf_standalone_{}_{}_{}",
                label,
                std::process::id(),
                id
            ));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }

        fn path(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for TempTestDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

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
                    candidate: (unit_id as u64) * 10 + 9,
                    witness_type: "factor".to_string(),
                    witness: 3,
                }],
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
                candidate: 15,
                witness_type: "factor".to_string(),
                witness: 3,
            });
            let captured = guard.take();
            assert_eq!(captured.len(), 1);
            assert_eq!(captured[0].candidate, 15);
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
}
