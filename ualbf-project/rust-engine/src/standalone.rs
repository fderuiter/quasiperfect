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
                lazy_cache,
                backbone,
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

    let writer_handle = {
        let notifier = checkpoint_notifier.clone();
        let state_writer = Arc::clone(&state);
        let persist_error_writer = Arc::clone(&persist_error);
        let persist_abort_writer = Arc::clone(&persist_abort);
        let checkpoint_path_writer = checkpoint_path.to_string();
        let handshake_config_writer = handshake_config.clone();
        #[cfg(test)]
        let hooks_writer = hooks;

        std::thread::spawn(move || {
            let mut written_version: u64 = 0;
            let mut last_flush = Instant::now();
            while let Some(target_version) =
                notifier.wait_for_flush(written_version, flush_interval, last_flush)
            {
                if persist_abort_writer.load(Ordering::Acquire) {
                    break;
                }

                // Clone raw state collections and drain pending witnesses under a brief lock.
                // Sorting, JSON serialization, and disk I/O all execute off-lock.
                let raw_snapshot = {
                    let mut st = state_writer.lock().unwrap_or_else(|e| e.into_inner());
                    st.take_raw_snapshot()
                };

                // Persist and sync every pending witness file before writing any checkpoint
                // that references those units' `witnesses_path`.
                let mut witness_err = None;
                for (dst, payload) in &raw_snapshot.pending_witnesses {
                    #[cfg(test)]
                    if let Some(ref hook) = hooks_writer.on_witness_write {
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
                    let mut err_slot = persist_error_writer
                        .lock()
                        .unwrap_or_else(|e| e.into_inner());
                    if err_slot.is_none() {
                        *err_slot = Some(err_msg);
                    }
                    persist_abort_writer.store(true, Ordering::Release);
                    break;
                }

                let schema = raw_snapshot.into_checkpoint_schema(&handshake_config_writer);

                #[cfg(test)]
                if let Some(ref hook) = hooks_writer.on_checkpoint_write {
                    if let Err(e) = hook(&schema) {
                        let mut err_slot = persist_error_writer
                            .lock()
                            .unwrap_or_else(|e| e.into_inner());
                        if err_slot.is_none() {
                            *err_slot = Some(format!(
                                "Failed to write atomic checkpoint '{}': {}",
                                checkpoint_path_writer, e
                            ));
                        }
                        persist_abort_writer.store(true, Ordering::Release);
                        break;
                    }
                }

                if let Err(e) = write_checkpoint_atomic(&checkpoint_path_writer, &schema) {
                    let mut err_slot = persist_error_writer
                        .lock()
                        .unwrap_or_else(|e| e.into_inner());
                    if err_slot.is_none() {
                        *err_slot = Some(format!(
                            "Failed to write atomic checkpoint '{}': {}",
                            checkpoint_path_writer, e
                        ));
                    }
                    persist_abort_writer.store(true, Ordering::Release);
                    break;
                }

                last_flush = Instant::now();
                written_version = target_version;
            }
        })
    };

    let num_workers = rayon::current_num_threads().max(1);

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
                let aborted_by_persist = persist_abort.load(Ordering::Acquire);
                if interrupted_by_signal || aborted_by_persist || outcome.math_interruptions > 0 {
                    if let Some(ref tp) = staged_trace {
                        if tp.exists() {
                            let _ = std::fs::remove_file(tp);
                        }
                    }
                    let exceeded_retries = {
                        let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
                        st.active.remove(&work_unit_id);
                        let exceeded = if !interrupted_by_signal && !aborted_by_persist {
                            *st.unit_interruption_counts
                                .entry(unit.clone())
                                .or_insert(0) += outcome.math_interruptions;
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
                                    unit, outcome.math_interruptions, attempt_count, DEFAULT_MAX_RETRIES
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
                    if interrupted_by_signal
                        || aborted_by_persist
                        || exceeded_retries
                        || retry_exhausted.load(Ordering::Acquire)
                    {
                        break;
                    }
                    continue;
                }

                // Unit completed cleanly: promote staged trace before marking committed.
                let committed_trace = if let Some(ref staged_p) = staged_trace {
                    if staged_p.exists() {
                        let dst = committed_trace_path(&staging_dir, work_unit_id);
                        if let Err(e) = std::fs::rename(staged_p, &dst) {
                            let mut err_slot =
                                persist_error.lock().unwrap_or_else(|e| e.into_inner());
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
                            break;
                        }
                        Some(dst.to_string_lossy().to_string())
                    } else {
                        None
                    }
                } else {
                    None
                };

                // Unit completed cleanly: atomically promote sidecar records before marking committed.
                let committed_sidecar = if !outcome.unresolved_candidates.is_empty() {
                    let dst = committed_sidecar_path(&staging_dir, work_unit_id);
                    if let Err(e) = write_sidecar_records_atomic(
                        &dst,
                        attempt_id,
                        &outcome.unresolved_candidates,
                    ) {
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
                        break;
                    }
                    Some(dst.to_string_lossy().to_string())
                } else {
                    None
                };

                // Offload atomic witness persistence to the background persistence thread.
                let pending_witness = if !outcome.lattice_witnesses.is_empty()
                    || !outcome.compositeness_witnesses.is_empty()
                {
                    let dst = committed_witnesses_path(&staging_dir, work_unit_id);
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
                        let witnesses_path = if let Some((dst, dst_str, payload)) = pending_witness
                        {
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
            });
        }
    });

    let interrupted_by_signal = shutdown_flag.load(Ordering::Acquire);

    // Ensure final checkpoint and any pending witnesses are durably flushed before returning
    // whenever interrupted, incomplete, or dirty (unless a persistence error already aborted).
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
    let completed_work_units = st.completed.len();
    let unrecovered_math_interruptions: usize = st.unit_interruption_counts.values().sum();
    let is_complete = total_units > 0
        && completed_work_units >= total_units
        && st.pending.is_empty()
        && st.active.is_empty()
        && unrecovered_math_interruptions == 0
        && !interrupted_by_signal
        && !retry_exhausted.load(Ordering::Acquire);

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

    Ok(StandaloneRunOutput {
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
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::checkpoint::cleanup_stale_staged_traces;
    use crate::distributed::{merge_committed_traces, staging_dir_for_checkpoint};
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
        while completed_in_executor.load(Ordering::SeqCst) < units.len()
            && Instant::now() < deadline
        {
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
                        (art.work_unit_id as u64) * 100 + 9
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
                        candidate: (unit_id as u64) * 100 + 9,
                        witness_type: "factor".to_string(),
                        witness: 3,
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
                        candidate: (unit_id as u64) * 10 + 9,
                        witness_type: "factor".to_string(),
                        witness: 3,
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
        let out = run_standalone_with_executor(
            units.clone(),
            &cfg,
            &handshake,
            &flag,
            |_, _, _, _, _| {
                attempts.fetch_add(1, Ordering::SeqCst);
                UnitExecutionOutcome {
                    telemetry: CommittedUnitTelemetry::default(),
                    math_interruptions: 1,
                    lattice_witnesses: vec![],
                    compositeness_witnesses: vec![],
                    unresolved_candidates: vec![],
                }
            },
        )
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
}
