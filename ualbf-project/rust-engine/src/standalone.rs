use crate::checkpoint::prepare_checkpoint_state;
use crate::dfs_tree::DfsTelemetry;
use crate::distributed::{
    assign_canonical_work_unit_ids, committed_sidecar_path, committed_trace_path,
    committed_witnesses_path, generate_work_units, staged_trace_path, write_checkpoint_atomic,
    write_sidecar_records_atomic, CheckpointNotifier, CheckpointSchema, CommittedUnitArtifact,
    CommittedUnitTelemetry, HandshakeConfig, RangeWorkUnit, StagedAttemptWitnesses,
    DEFAULT_MAX_RETRIES,
};
use crate::math::factorization::{CompositenessWitness, ScopedCompositenessWitnessGuard};
use crate::math_utils::SigmaCache;
use crate::schema_generated::Prefix;
use crate::sidecar_resolver::{ScopedUnresolvedCandidateGuard, UnresolvedCandidateRecord};
use crate::types::{Int, PrimePower, Uint, UintExt};
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock};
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
    pub committed_sidecar_paths: Vec<(usize, String)>,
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
    pub unresolved_candidates: Vec<UnresolvedCandidateRecord>,
}

struct StandaloneState {
    pending: Vec<RangeWorkUnit>,
    active: HashMap<usize, RangeWorkUnit>,
    completed: HashSet<RangeWorkUnit>,
    retries: HashMap<RangeWorkUnit, usize>,
    committed_units: HashMap<RangeWorkUnit, CommittedUnitArtifact>,
    pending_witnesses: Vec<(PathBuf, StagedAttemptWitnesses)>,
    next_attempt_id: u64,
    unit_interruption_counts: HashMap<RangeWorkUnit, usize>,
    dirty: bool,
}

struct RawStandaloneSnapshot {
    active: Vec<RangeWorkUnit>,
    pending: Vec<RangeWorkUnit>,
    completed: Vec<RangeWorkUnit>,
    retries: Vec<(RangeWorkUnit, usize)>,
    committed_units: Vec<CommittedUnitArtifact>,
    next_attempt_id: u64,
    pending_witnesses: Vec<(PathBuf, StagedAttemptWitnesses)>,
}

impl StandaloneState {
    /// Clones raw collections and drains pending witnesses under a brief lock.
    /// Sorting and disk I/O happen off-lock on the background persistence thread.
    fn take_raw_snapshot(&mut self) -> RawStandaloneSnapshot {
        self.dirty = false;
        RawStandaloneSnapshot {
            active: self.active.values().cloned().collect(),
            pending: self.pending.clone(),
            completed: self.completed.iter().cloned().collect(),
            retries: self.retries.iter().map(|(k, v)| (k.clone(), *v)).collect(),
            committed_units: self.committed_units.values().cloned().collect(),
            next_attempt_id: self.next_attempt_id,
            pending_witnesses: std::mem::take(&mut self.pending_witnesses),
        }
    }
}

impl RawStandaloneSnapshot {
    fn into_checkpoint_schema(mut self, handshake_config: &HandshakeConfig) -> CheckpointSchema {
        self.active.sort_by(|a, b| {
            a.partition
                .cmp(&b.partition)
                .then_with(|| a.start_bound.cmp(&b.start_bound))
                .then_with(|| a.end_bound.cmp(&b.end_bound))
        });
        self.completed.sort_by(|a, b| {
            a.partition
                .cmp(&b.partition)
                .then_with(|| a.start_bound.cmp(&b.start_bound))
                .then_with(|| a.end_bound.cmp(&b.end_bound))
        });
        self.retries.sort_by(|(a, _), (b, _)| {
            a.partition
                .cmp(&b.partition)
                .then_with(|| a.start_bound.cmp(&b.start_bound))
                .then_with(|| a.end_bound.cmp(&b.end_bound))
        });
        self.committed_units.sort_by_key(|a| a.work_unit_id);

        CheckpointSchema {
            active: self.active,
            pending: self.pending,
            completed: self.completed,
            retries: self.retries,
            committed_units: self.committed_units,
            next_attempt_id: self.next_attempt_id,
            handshake_config: Some(handshake_config.clone()),
        }
    }
}

#[cfg(test)]
type CheckpointWriteHook = Arc<dyn Fn(&CheckpointSchema) -> std::io::Result<()> + Send + Sync>;

#[cfg(test)]
type WitnessWriteHook =
    Arc<dyn Fn(&Path, &StagedAttemptWitnesses) -> std::io::Result<()> + Send + Sync>;

#[cfg(test)]
#[derive(Default)]
struct StandalonePersistHooks {
    on_checkpoint_write: Option<CheckpointWriteHook>,
    on_witness_write: Option<WitnessWriteHook>,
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
        crate::events::send_event(
            r,
            crate::events::SearchEvent::Phase {
                phase: 2,
                name: "Fused DFS Construction & Ray-Casting (Checkpointed Standalone)".to_string(),
            },
        );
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

    let coprime3_max_idx_5 = coprime3_components
        .iter()
        .rposition(|c| c.p == 5)
        .unwrap_or(0);
    let coprime3_total_weight_scaled: usize = coprime3_components
        .iter()
        .map(|c| (10_000_000.0 / ((c.p as f64) * (c.p as f64))) as usize)
        .sum();

    struct ActivePartitionBackbone {
        partition: crate::obstruction::Mod3Partition,
        lazy_cache: crate::backbone::LazyFactorCache,
        backbone: Arc<crate::backbone::SearchBackbone>,
        mask_len: usize,
    }

    // Hold at most one partition's SearchBackbone in memory at a time.
    // Because `run_standalone_with_executor_impl` drains DivisibleBy3 before starting
    // CoprimeTo3, replacing the slot drops the prior partition's last Arc reference
    // before allocating the next partition's compatibility_matrix.
    let active_backbone: RwLock<Option<ActivePartitionBackbone>> = RwLock::new(None);

    let active_primes: Arc<[AtomicU64]> = std::iter::repeat_with(|| AtomicU64::new(0))
        .take(crate::profile::get_profile().active_prime_slots)
        .collect::<Arc<[AtomicU64]>>();

    run_standalone_with_executor(
        default_units,
        checkpoint_cfg,
        handshake_config,
        shutdown_flag,
        |work_unit_id, _attempt_id, range_bound, staged_trace, flag| {
            let (components, sigma_cache, max_idx_3, max_idx_5, total_weight_scaled) =
                match range_bound.partition {
                    crate::obstruction::Mod3Partition::DivisibleBy3 => (
                        div3_components,
                        div3_sigma_cache,
                        div3_max_idx_3,
                        div3_max_idx_5,
                        div3_total_weight_scaled,
                    ),
                    crate::obstruction::Mod3Partition::CoprimeTo3 => (
                        coprime3_components,
                        coprime3_sigma_cache,
                        0,
                        coprime3_max_idx_5,
                        coprime3_total_weight_scaled,
                    ),
                };

            let (lazy_cache, backbone, mask_len) = {
                let fast_hit = {
                    let guard = active_backbone.read().unwrap_or_else(|e| e.into_inner());
                    guard
                        .as_ref()
                        .filter(|slot| slot.partition == range_bound.partition)
                        .map(|slot| {
                            (
                                Arc::clone(&slot.lazy_cache),
                                Arc::clone(&slot.backbone),
                                slot.mask_len,
                            )
                        })
                };
                if let Some(hit) = fast_hit {
                    hit
                } else {
                    let mut guard = active_backbone.write().unwrap_or_else(|e| e.into_inner());
                    let needs_build = guard
                        .as_ref()
                        .is_none_or(|slot| slot.partition != range_bound.partition);
                    if needs_build {
                        // Explicitly drop the previous partition's backbone before allocating the next.
                        *guard = None;
                        let new_lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
                            std::iter::repeat_with(std::sync::OnceLock::new)
                                .take(components.len())
                                .collect(),
                        );
                        let new_backbone = Arc::new(crate::backbone::SearchBackbone::new(
                            components,
                            &new_lazy_cache,
                        ));
                        let new_mask_len = if !components.is_empty() {
                            new_backbone.compatibility_matrix[0].len()
                        } else {
                            1
                        };
                        *guard = Some(ActivePartitionBackbone {
                            partition: range_bound.partition,
                            lazy_cache: new_lazy_cache,
                            backbone: new_backbone,
                            mask_len: new_mask_len,
                        });
                    }
                    let slot = guard
                        .as_ref()
                        .expect("active partition backbone initialized");
                    (
                        Arc::clone(&slot.lazy_cache),
                        Arc::clone(&slot.backbone),
                        slot.mask_len,
                    )
                }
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
                euler_num: Uint::one(),
                euler_den: Uint::one(),
                euler_overflowed: false,
            };

            let count = AtomicUsize::new(0);
            let pruned_count = AtomicUsize::new(0);
            let abundance_pruned = AtomicUsize::new(0);
            let boundary_pruned = AtomicUsize::new(0);
            let completed_weight_scaled = AtomicUsize::new(0);
            let math_interruptions = AtomicUsize::new(0);

            let trace_sink = staged_trace.map(|p| {
                crate::trace::TraceSink::open_direct(p).unwrap_or_else(|e| {
                    panic!(
                        "Failed to create staged trace file '{}': {}",
                        p.display(),
                        e
                    )
                })
            });

            let comp_guard = ScopedCompositenessWitnessGuard::begin();
            let sidecar_guard = ScopedUnresolvedCandidateGuard::begin();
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
                &lazy_cache,
                &backbone,
                trace_sink.as_ref(),
                work_unit_id,
                range_bound.partition,
                Some(flag),
            );

            if let Some(sink) = trace_sink {
                let _ = sink.finish();
            }

            let compositeness_witnesses = comp_guard.take();
            let unresolved_candidates = sidecar_guard.take();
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
                unresolved_candidates,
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
    run_standalone_with_executor_impl(
        default_units,
        checkpoint_cfg,
        handshake_config,
        shutdown_flag,
        executor,
        #[cfg(test)]
        StandalonePersistHooks::default(),
    )
}

#[allow(clippy::too_many_arguments)]
fn spawn_standalone_checkpoint_writer(
    notifier: CheckpointNotifier,
    state: Arc<Mutex<StandaloneState>>,
    persist_error: Arc<Mutex<Option<String>>>,
    persist_abort: Arc<AtomicBool>,
    checkpoint_path: String,
    handshake_config: HandshakeConfig,
    flush_interval: Duration,
    #[cfg(test)] hooks: StandalonePersistHooks,
) -> std::thread::JoinHandle<()> {
    std::thread::spawn(move || {
        let mut written_version: u64 = 0;
        let mut last_flush = Instant::now();
        while let Some(target_version) =
            notifier.wait_for_flush(written_version, flush_interval, last_flush)
        {
            if persist_abort.load(Ordering::Acquire) {
                break;
            }

            // Clone raw state collections and drain pending witnesses under a brief lock.
            // Sorting, JSON serialization, and disk I/O all execute off-lock.
            let raw_snapshot = {
                let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
                st.take_raw_snapshot()
            };

            // Persist and sync every pending witness file before writing any checkpoint
            // that references those units' `witnesses_path`.
            let mut witness_err = None;
            for (dst, payload) in &raw_snapshot.pending_witnesses {
                #[cfg(test)]
                if let Some(ref hook) = hooks.on_witness_write {
                    if let Err(e) = hook(dst, payload) {
                        witness_err = Some(format!(
                            "Failed to commit witnesses to '{}': {}",
                            dst.display(),
                            e
                        ));
                        break;
                    }
                }
                if let Err(e) = write_witnesses_atomic(dst, payload) {
                    witness_err = Some(format!(
                        "Failed to commit witnesses to '{}': {}",
                        dst.display(),
                        e
                    ));
                    break;
                }
            }
            if let Some(err_msg) = witness_err {
                let mut err_slot = persist_error.lock().unwrap_or_else(|e| e.into_inner());
                if err_slot.is_none() {
                    *err_slot = Some(err_msg);
                }
                persist_abort.store(true, Ordering::Release);
                break;
            }

            let schema = raw_snapshot.into_checkpoint_schema(&handshake_config);

            #[cfg(test)]
            if let Some(ref hook) = hooks.on_checkpoint_write {
                if let Err(e) = hook(&schema) {
                    let mut err_slot = persist_error.lock().unwrap_or_else(|e| e.into_inner());
                    if err_slot.is_none() {
                        *err_slot = Some(format!(
                            "Failed to write atomic checkpoint '{}': {}",
                            checkpoint_path, e
                        ));
                    }
                    persist_abort.store(true, Ordering::Release);
                    break;
                }
            }

            if let Err(e) = write_checkpoint_atomic(&checkpoint_path, &schema) {
                let mut err_slot = persist_error.lock().unwrap_or_else(|e| e.into_inner());
                if err_slot.is_none() {
                    *err_slot = Some(format!(
                        "Failed to write atomic checkpoint '{}': {}",
                        checkpoint_path, e
                    ));
                }
                persist_abort.store(true, Ordering::Release);
                break;
            }

            last_flush = Instant::now();
            written_version = target_version;
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn handle_standalone_unit_interruption(
    state: &Arc<Mutex<StandaloneState>>,
    checkpoint_notifier: &CheckpointNotifier,
    retry_exhausted: &Arc<AtomicBool>,
    work_unit_id: usize,
    unit: RangeWorkUnit,
    staged_trace: Option<&Path>,
    math_interruptions: usize,
    interrupted_by_signal: bool,
    aborted_by_persist: bool,
) -> bool {
    if let Some(tp) = staged_trace {
        if tp.exists() {
            let _ = std::fs::remove_file(tp);
        }
    }
    let exceeded_retries = {
        let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
        st.active.remove(&work_unit_id);
        let exceeded = if !interrupted_by_signal && !aborted_by_persist {
            *st.unit_interruption_counts.entry(unit.clone()).or_insert(0) += math_interruptions;
            let current_retries = st.retries.entry(unit.clone()).or_insert(0);
            *current_retries += 1;
            let attempt_count = *current_retries;
            if attempt_count > DEFAULT_MAX_RETRIES {
                eprintln!(
                    "FATAL: Standalone work unit {:?} exceeded maximum retry limit ({}/{}). Stopping search execution.",
                    unit, attempt_count, DEFAULT_MAX_RETRIES
                );
                retry_exhausted.store(true, Ordering::Release);
                true
            } else {
                eprintln!(
                    "Standalone work unit {:?} interrupted due to {} math error(s); attempt {}/{}. Re-queueing task.",
                    unit, math_interruptions, attempt_count, DEFAULT_MAX_RETRIES
                );
                false
            }
        } else {
            false
        };
        st.pending.push(unit);
        st.dirty = true;
        exceeded
    };
    if !aborted_by_persist {
        checkpoint_notifier.mark_dirty();
    }
    interrupted_by_signal
        || aborted_by_persist
        || exceeded_retries
        || retry_exhausted.load(Ordering::Acquire)
}

#[allow(clippy::too_many_arguments)]
fn commit_standalone_unit_artifacts(
    state: &Arc<Mutex<StandaloneState>>,
    checkpoint_notifier: &CheckpointNotifier,
    persist_error: &Arc<Mutex<Option<String>>>,
    persist_abort: &Arc<AtomicBool>,
    staging_dir: &Path,
    work_unit_id: usize,
    attempt_id: u64,
    unit: RangeWorkUnit,
    staged_trace: Option<&Path>,
    outcome: UnitExecutionOutcome,
) -> bool {
    let committed_trace = if let Some(staged_p) = staged_trace {
        if staged_p.exists() {
            let dst = committed_trace_path(staging_dir, work_unit_id);
            if let Err(e) = std::fs::rename(staged_p, &dst) {
                let mut err_slot = persist_error.lock().unwrap_or_else(|e| e.into_inner());
                if err_slot.is_none() {
                    *err_slot = Some(format!(
                        "Failed to commit trace for work unit {}: {}",
                        work_unit_id, e
                    ));
                }
                persist_abort.store(true, Ordering::Release);
                let _ = std::fs::remove_file(staged_p);
                let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
                st.active.remove(&work_unit_id);
                st.pending.push(unit);
                st.dirty = true;
                return false;
            }
            Some(dst.to_string_lossy().to_string())
        } else {
            None
        }
    } else {
        None
    };

    let committed_sidecar = if !outcome.unresolved_candidates.is_empty() {
        let dst = committed_sidecar_path(staging_dir, work_unit_id);
        if let Err(e) =
            write_sidecar_records_atomic(&dst, attempt_id, &outcome.unresolved_candidates)
        {
            let mut err_slot = persist_error.lock().unwrap_or_else(|e| e.into_inner());
            if err_slot.is_none() {
                *err_slot = Some(format!(
                    "Failed to commit sidecar artifact for work unit {}: {}",
                    work_unit_id, e
                ));
            }
            persist_abort.store(true, Ordering::Release);
            let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
            st.active.remove(&work_unit_id);
            st.pending.push(unit);
            st.dirty = true;
            return false;
        }
        Some(dst.to_string_lossy().to_string())
    } else {
        None
    };

    let pending_witness =
        if !outcome.lattice_witnesses.is_empty() || !outcome.compositeness_witnesses.is_empty() {
            let dst = committed_witnesses_path(staging_dir, work_unit_id);
            let dst_str = dst.to_string_lossy().to_string();
            let payload = StagedAttemptWitnesses {
                lattice_witnesses: outcome.lattice_witnesses,
                compositeness_witnesses: outcome.compositeness_witnesses,
            };
            Some((dst, dst_str, payload))
        } else {
            None
        };

    {
        let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
        st.active.remove(&work_unit_id);
        st.retries.remove(&unit);
        st.unit_interruption_counts.remove(&unit);
        let is_new = st.completed.insert(unit.clone());
        if is_new {
            let witnesses_path = if let Some((dst, dst_str, payload)) = pending_witness {
                st.pending_witnesses.push((dst, payload));
                Some(dst_str)
            } else {
                None
            };
            st.committed_units.insert(
                unit.clone(),
                CommittedUnitArtifact {
                    work_unit_id,
                    range: unit,
                    telemetry: outcome.telemetry,
                    trace_path: committed_trace,
                    witnesses_path,
                    sidecar_path: committed_sidecar,
                },
            );
        }
        st.dirty = true;
    }

    checkpoint_notifier.mark_dirty();
    true
}

fn aggregate_standalone_output(
    st: StandaloneState,
    staging_dir: PathBuf,
    total_units: usize,
    interrupted_by_signal: bool,
    retry_exhausted: bool,
) -> StandaloneRunOutput {
    let completed_work_units = st.completed.len();
    let unrecovered_math_interruptions: usize = st.unit_interruption_counts.values().sum();
    let is_complete = total_units > 0
        && completed_work_units >= total_units
        && st.pending.is_empty()
        && st.active.is_empty()
        && unrecovered_math_interruptions == 0
        && !interrupted_by_signal
        && !retry_exhausted;

    let mut committed_list: Vec<CommittedUnitArtifact> =
        st.committed_units.values().cloned().collect();
    committed_list.sort_by_key(|a| a.work_unit_id);

    let mut total_branches = 0usize;
    let mut abundance_pruned = 0usize;
    let mut raycast_pruned = 0usize;
    let mut boundary_pruned = 0usize;
    let mut completed_ranges = Vec::with_capacity(committed_list.len());
    let mut committed_trace_paths = Vec::new();
    let mut committed_sidecar_paths = Vec::new();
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
        if let Some(ref sp) = art.sidecar_path {
            committed_sidecar_paths.push((art.work_unit_id, sp.clone()));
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

    StandaloneRunOutput {
        telemetry: DfsTelemetry {
            total_branches,
            abundance_pruned,
            raycast_pruned,
            search_space_density: 0.0,
            math_interruptions: unrecovered_math_interruptions,
            boundary_pruned,
        },
        completed_ranges,
        is_complete,
        interrupted_by_signal,
        committed_trace_paths,
        committed_sidecar_paths,
        lattice_witnesses: all_lattice_witnesses,
        compositeness_witnesses: all_compositeness_witnesses,
        staging_dir,
        total_work_units: total_units,
        completed_work_units,
    }
}

fn run_standalone_with_executor_impl<F>(
    default_units: Vec<RangeWorkUnit>,
    checkpoint_cfg: &StandaloneCheckpointConfig,
    handshake_config: &HandshakeConfig,
    shutdown_flag: &AtomicBool,
    executor: F,
    #[cfg(test)] hooks: StandalonePersistHooks,
) -> Result<StandaloneRunOutput, String>
where
    F: Fn(usize, u64, &RangeWorkUnit, Option<&Path>, &AtomicBool) -> UnitExecutionOutcome
        + Sync
        + Send,
{
    let checkpoint_path = &checkpoint_cfg.checkpoint_path;
    let prepared = prepare_checkpoint_state(
        checkpoint_path,
        checkpoint_cfg.no_resume,
        checkpoint_cfg.trace_enabled,
        default_units,
        handshake_config,
    )?;
    let staging_dir = prepared.staging_dir;
    let initial_queue = prepared.initial_queue;
    let completed_vec = prepared.completed;
    let initial_retries = prepared.retries;
    let committed_units = prepared.committed_units;
    let next_attempt_id = prepared.next_attempt_id;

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

    let state = Arc::new(Mutex::new(StandaloneState {
        pending: initial_queue,
        active: HashMap::new(),
        completed: completed_set,
        retries: initial_retries,
        committed_units,
        pending_witnesses: Vec::new(),
        next_attempt_id,
        unit_interruption_counts: HashMap::new(),
        dirty: false,
    }));

    let flush_interval = Duration::from_secs(checkpoint_cfg.checkpoint_interval_sec);
    let checkpoint_notifier = CheckpointNotifier::new(false);
    let persist_error: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
    let persist_abort = Arc::new(AtomicBool::new(false));
    let retry_exhausted = Arc::new(AtomicBool::new(false));

    let writer_handle = spawn_standalone_checkpoint_writer(
        checkpoint_notifier.clone(),
        Arc::clone(&state),
        Arc::clone(&persist_error),
        Arc::clone(&persist_abort),
        checkpoint_path.to_string(),
        handshake_config.clone(),
        flush_interval,
        #[cfg(test)]
        hooks,
    );

    let num_workers = rayon::current_num_threads().max(1);

    // Execute DivisibleBy3 and CoprimeTo3 in sequential partition phases so standalone
    // mode holds at most one SearchBackbone in memory at a time.
    let partition_phases = [
        crate::obstruction::Mod3Partition::DivisibleBy3,
        crate::obstruction::Mod3Partition::CoprimeTo3,
    ];
    for phase_partition in partition_phases {
        if shutdown_flag.load(Ordering::Acquire)
            || persist_abort.load(Ordering::Acquire)
            || retry_exhausted.load(Ordering::Acquire)
        {
            break;
        }
        let has_phase_work = {
            let st = state.lock().unwrap_or_else(|e| e.into_inner());
            st.pending.iter().any(|u| u.partition == phase_partition)
        };
        if !has_phase_work {
            continue;
        }

        rayon::scope(|s| {
            for _ in 0..num_workers {
                s.spawn(|_| loop {
                    if shutdown_flag.load(Ordering::Acquire)
                        || persist_abort.load(Ordering::Acquire)
                        || retry_exhausted.load(Ordering::Acquire)
                    {
                        break;
                    }

                    let popped = {
                        let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
                        if shutdown_flag.load(Ordering::Acquire)
                            || persist_abort.load(Ordering::Acquire)
                            || retry_exhausted.load(Ordering::Acquire)
                        {
                            None
                        } else if let Some(idx) = st
                            .pending
                            .iter()
                            .rposition(|u| u.partition == phase_partition)
                        {
                            let unit = st.pending.remove(idx);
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
                    let aborted_by_persist = persist_abort.load(Ordering::Acquire);
                    if interrupted_by_signal || aborted_by_persist || outcome.math_interruptions > 0
                    {
                        if handle_standalone_unit_interruption(
                            &state,
                            &checkpoint_notifier,
                            &retry_exhausted,
                            work_unit_id,
                            unit,
                            staged_trace.as_deref(),
                            outcome.math_interruptions,
                            interrupted_by_signal,
                            aborted_by_persist,
                        ) {
                            break;
                        }
                        continue;
                    }

                    if !commit_standalone_unit_artifacts(
                        &state,
                        &checkpoint_notifier,
                        &persist_error,
                        &persist_abort,
                        &staging_dir,
                        work_unit_id,
                        attempt_id,
                        unit,
                        staged_trace.as_deref(),
                        outcome,
                    ) {
                        break;
                    }
                });
            }
        });
    }

    let interrupted_by_signal = shutdown_flag.load(Ordering::Acquire);
    if !persist_abort.load(Ordering::Acquire) {
        let needs_final_flush = {
            let st = state.lock().unwrap_or_else(|e| e.into_inner());
            let completed_work_units = st.completed.len();
            let unrecovered_math_interruptions: usize = st.unit_interruption_counts.values().sum();
            let is_complete = total_units > 0
                && completed_work_units >= total_units
                && st.pending.is_empty()
                && st.active.is_empty()
                && unrecovered_math_interruptions == 0
                && !interrupted_by_signal
                && !retry_exhausted.load(Ordering::Acquire);
            !is_complete || st.dirty || !st.pending_witnesses.is_empty()
        };
        if needs_final_flush {
            checkpoint_notifier.mark_dirty();
        }
    }

    checkpoint_notifier.shutdown();
    let _ = writer_handle.join();

    if let Some(err) = persist_error
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()
    {
        return Err(err);
    }

    let st = Arc::try_unwrap(state)
        .unwrap_or_else(|_| panic!("background checkpoint writer has exited"))
        .into_inner()
        .unwrap_or_else(|e| e.into_inner());
    Ok(aggregate_standalone_output(
        st,
        staging_dir,
        total_units,
        interrupted_by_signal,
        retry_exhausted.load(Ordering::Acquire),
    ))
}

#[cfg(test)]
#[path = "standalone_tests/mod.rs"]
mod tests;
