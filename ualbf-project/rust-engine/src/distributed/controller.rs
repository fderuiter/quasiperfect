use crate::math::factorization::CompositenessWitness;
use std::collections::{HashMap, HashSet};
use std::io::{BufWriter, Write};
use std::net::TcpListener;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use super::artifacts::{
    aggregate_controller_output, discard_staged_attempt, promote_unit_artifacts, staged_trace_path,
    sync_staging_dir, PromotedUnitPaths, StagedSidecarMap, StagedTraceMap, StagedTraceState,
};
use super::checkpoint::{
    assign_canonical_work_unit_ids, capture_raw_checkpoint_snapshot, write_checkpoint_schema,
    ActiveWorkerState, CheckpointNotifier, CommittedUnitArtifact, CommittedUnitTelemetry,
    ControllerCheckpointConfig, StagedAttemptWitnesses, DEFAULT_MAX_RETRIES,
};
use super::protocol::{
    compute_handshake_hmac, constant_time_eq, generate_controller_nonce, recv_message,
    send_message, ControllerError, HandshakeConfig, Message, RangeWorkUnit, WorkAssignment,
    DEFAULT_WAIT_FOR_WORK_RETRY_MS,
};
use super::status_http::{spawn_controller_status_http_server, ControllerStatusState};

pub struct ControllerRunOutput {
    pub telemetry: crate::dfs_tree::DfsTelemetry,
    pub completed_ranges: Vec<RangeWorkUnit>,
    pub is_complete: bool,
    pub interrupted_by_signal: bool,
    pub committed_trace_paths: Vec<(usize, String)>,
    pub committed_sidecar_paths: Vec<(usize, String)>,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub lattice_witnesses: Vec<serde_json::Value>,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub compositeness_witnesses: Vec<CompositenessWitness>,
    pub interruption_diagnostics: Vec<String>,
    pub staging_dir: PathBuf,
    pub total_work_units: usize,
    pub completed_work_units: usize,
}

#[cfg(test)]
pub fn run_controller_with_checkpoint(
    addr: &str,
    units: Vec<RangeWorkUnit>,
    checkpoint_path: &str,
) -> Result<(crate::dfs_tree::DfsTelemetry, Vec<RangeWorkUnit>, bool), ControllerError> {
    let cfg = crate::policy::get_safe_config();
    let handshake_cfg = HandshakeConfig::default_from_policy();
    let checkpoint_cfg = ControllerCheckpointConfig {
        checkpoint_path: checkpoint_path.to_string(),
        no_resume: false,
    };
    let shutdown_flag = AtomicBool::new(false);
    let out = run_controller_with_config(
        addr,
        units,
        &checkpoint_cfg,
        &handshake_cfg,
        &cfg.cluster_token,
        &shutdown_flag,
    )?;
    if out.is_complete {
        crate::checkpoint::cleanup_completed_checkpoint(checkpoint_path, &out.staging_dir);
    }
    Ok((out.telemetry, out.completed_ranges, out.is_complete))
}

/// Runtime configuration options for controller execution, unifying signal-driven
/// drain controls, checkpoint flush throttling, and periodic/HTTP status reporting
/// into a single extensible struct.
pub struct ControllerRunOptions<'a> {
    pub shutdown_flag: Option<&'a AtomicBool>,
    pub drain_timeout: Duration,
    pub status_addr: Option<&'a str>,
    pub status_interval_sec: u64,
    pub checkpoint_interval_sec: u64,
    pub event_sender: Option<&'a crossbeam_channel::Sender<crate::events::SearchEvent>>,
    #[cfg(test)]
    pub heartbeat_timeout_override: Option<u64>,
}

impl Default for ControllerRunOptions<'_> {
    fn default() -> Self {
        let safe_cfg = crate::policy::get_safe_config();
        Self {
            shutdown_flag: None,
            drain_timeout: Duration::from_secs(safe_cfg.drain_timeout_sec),
            status_addr: None,
            status_interval_sec: 30,
            checkpoint_interval_sec: safe_cfg.checkpoint_interval_sec,
            event_sender: None,
            #[cfg(test)]
            heartbeat_timeout_override: None,
        }
    }
}

#[cfg(test)]
pub fn run_controller_with_config(
    addr: &str,
    units: Vec<RangeWorkUnit>,
    checkpoint_cfg: &ControllerCheckpointConfig,
    handshake_config: &HandshakeConfig,
    cluster_token: &str,
    shutdown_flag: &AtomicBool,
) -> Result<ControllerRunOutput, ControllerError> {
    run_controller_with_options(
        addr,
        units,
        checkpoint_cfg,
        handshake_config,
        cluster_token,
        ControllerRunOptions {
            shutdown_flag: Some(shutdown_flag),
            ..ControllerRunOptions::default()
        },
    )
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub fn run_controller_with_shutdown(
    addr: &str,
    units: Vec<RangeWorkUnit>,
    checkpoint_path: &str,
    handshake_config: &HandshakeConfig,
    cluster_token: &str,
    shutdown_flag: Arc<std::sync::atomic::AtomicBool>,
    drain_timeout: Duration,
) -> Result<ControllerRunOutput, ControllerError> {
    let checkpoint_cfg = ControllerCheckpointConfig {
        checkpoint_path: checkpoint_path.to_string(),
        no_resume: false,
    };
    run_controller_with_options(
        addr,
        units,
        &checkpoint_cfg,
        handshake_config,
        cluster_token,
        ControllerRunOptions {
            shutdown_flag: Some(shutdown_flag.as_ref()),
            drain_timeout,
            ..ControllerRunOptions::default()
        },
    )
}

pub fn run_controller_with_options(
    addr: &str,
    units: Vec<RangeWorkUnit>,
    checkpoint_cfg: &ControllerCheckpointConfig,
    handshake_config: &HandshakeConfig,
    cluster_token: &str,
    options: ControllerRunOptions<'_>,
) -> Result<ControllerRunOutput, ControllerError> {
    run_controller_with_config_impl(
        addr,
        units,
        checkpoint_cfg,
        handshake_config,
        cluster_token,
        options,
        #[cfg(test)]
        None,
        #[cfg(test)]
        None,
    )
}

#[cfg(test)]
pub(super) type StatusEmitHook = Arc<dyn Fn(&crate::events::SearchEvent) + Send + Sync>;

#[derive(Clone)]
struct ControllerRuntime {
    work_queue: Arc<Mutex<Vec<RangeWorkUnit>>>,
    completed_set: Arc<Mutex<HashSet<RangeWorkUnit>>>,
    committed_units: Arc<Mutex<HashMap<RangeWorkUnit, CommittedUnitArtifact>>>,
    active_workers: Arc<Mutex<HashMap<usize, ActiveWorkerState>>>,
    worker_heartbeats: Arc<Mutex<HashMap<usize, Instant>>>,
    retry_counts: Arc<Mutex<HashMap<RangeWorkUnit, usize>>>,
    unit_id_map: Arc<HashMap<RangeWorkUnit, usize>>,
    attempt_id_counter: Arc<AtomicU64>,
    staged_traces: Arc<Mutex<StagedTraceMap>>,
    staged_witnesses: Arc<Mutex<HashMap<(usize, u64), StagedAttemptWitnesses>>>,
    staged_sidecars: Arc<Mutex<StagedSidecarMap>>,
    unit_commit_locks: Arc<Mutex<HashMap<usize, Arc<Mutex<()>>>>>,
    interruption_diagnostics: Arc<Mutex<Vec<String>>>,
    unit_interruption_counts: Arc<Mutex<HashMap<RangeWorkUnit, usize>>>,
    is_failed: Arc<AtomicBool>,
    is_finished: Arc<AtomicBool>,
    is_draining: Arc<AtomicBool>,
    checkpoint_notifier: CheckpointNotifier,
    staging_dir: PathBuf,
    expected_config: Arc<HandshakeConfig>,
    shared_token: Arc<String>,
    total_units: usize,
    event_sender: Option<crossbeam_channel::Sender<crate::events::SearchEvent>>,
}

fn emit_controller_event(
    event_sender: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    event: &crate::events::SearchEvent,
) {
    if let Some(tx) = event_sender {
        let _ = tx.try_send(event.clone());
    } else if let Ok(json) = serde_json::to_string(event) {
        println!("{}", json);
    }
}

#[allow(clippy::too_many_arguments)]
fn spawn_controller_checkpoint_writer(
    runtime: &ControllerRuntime,
    checkpoint_path: &str,
    handshake_config: &HandshakeConfig,
    flush_interval: Duration,
    #[cfg(test)] on_checkpoint_write: Option<Arc<dyn Fn() + Send + Sync>>,
) -> thread::JoinHandle<()> {
    let notifier = runtime.checkpoint_notifier.clone();
    let work_queue_writer = Arc::clone(&runtime.work_queue);
    let active_workers_writer = Arc::clone(&runtime.active_workers);
    let completed_set_writer = Arc::clone(&runtime.completed_set);
    let retry_counts_writer = Arc::clone(&runtime.retry_counts);
    let committed_units_writer = Arc::clone(&runtime.committed_units);
    let attempt_id_writer = Arc::clone(&runtime.attempt_id_counter);
    let checkpoint_path_writer = checkpoint_path.to_string();
    let staging_dir_writer = runtime.staging_dir.clone();
    let handshake_config_writer = handshake_config.clone();
    #[cfg(test)]
    let on_write_hook = on_checkpoint_write;

    thread::spawn(move || {
        let mut written_version: u64 = 0;
        let mut last_flush = Instant::now();
        while let Some(target_version) =
            notifier.wait_for_flush(written_version, flush_interval, last_flush)
        {
            // Acquire all state locks in exact lock order, clone raw collections in memory,
            // and drop all locks before off-lock sorting, JSON serialization, and disk I/O.
            let raw_snapshot = {
                let queue = work_queue_writer
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                let workers = active_workers_writer
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                let completed = completed_set_writer
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                let retries = retry_counts_writer
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                let committed = committed_units_writer
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                let next_attempt_id = attempt_id_writer.load(Ordering::Relaxed);
                capture_raw_checkpoint_snapshot(
                    &queue,
                    &workers,
                    &completed,
                    &retries,
                    &committed,
                    next_attempt_id,
                )
            };

            let schema = raw_snapshot.into_checkpoint_schema(Some(handshake_config_writer.clone()));

            // Coalesce staging durability into one barrier per checkpoint flush so no
            // checkpoint ever references an unsynced promoted unit artifact.
            if let Err(e) = sync_staging_dir(&staging_dir_writer) {
                eprintln!(
                    "WARNING: Failed to sync staging directory '{}' before checkpoint flush: {}",
                    staging_dir_writer.display(),
                    e
                );
            }

            write_checkpoint_schema(
                &checkpoint_path_writer,
                &schema,
                #[cfg(test)]
                on_write_hook.as_deref(),
            );
            last_flush = Instant::now();
            written_version = target_version;
        }
    })
}

fn spawn_controller_status_logger(
    status_state: &Arc<ControllerStatusState>,
    is_finished: &Arc<AtomicBool>,
    status_interval_sec: u64,
    event_sender: Option<crossbeam_channel::Sender<crate::events::SearchEvent>>,
    #[cfg(test)] on_status_emit: Option<StatusEmitHook>,
) -> thread::JoinHandle<()> {
    let status_state_log = Arc::clone(status_state);
    let is_finished_log = Arc::clone(is_finished);
    let interval = Duration::from_secs(status_interval_sec.max(1));
    #[cfg(test)]
    let on_emit_hook = on_status_emit;

    thread::spawn(move || {
        let mut last_emit = Instant::now();
        while !is_finished_log.load(Ordering::Relaxed) {
            std::thread::sleep(Duration::from_millis(50));
            if is_finished_log.load(Ordering::Relaxed) {
                break;
            }
            if last_emit.elapsed() >= interval {
                let snapshot = status_state_log.snapshot();
                let event = snapshot.to_search_event();
                emit_controller_event(event_sender.as_ref(), &event);
                #[cfg(test)]
                if let Some(ref hook) = on_emit_hook {
                    hook(&event);
                }
                last_emit = Instant::now();
            }
        }
    })
}

fn spawn_heartbeat_timeout_monitor(runtime: ControllerRuntime, heartbeat_timeout: u64) {
    std::thread::spawn(move || {
        let timeout = Duration::from_secs(heartbeat_timeout);
        while !runtime.is_finished.load(Ordering::Relaxed) {
            std::thread::sleep(Duration::from_secs(1));
            let now = Instant::now();
            let mut to_remove = Vec::new();
            {
                let heartbeats = runtime
                    .worker_heartbeats
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                for (&id, &last_hb) in heartbeats.iter() {
                    if now.duration_since(last_hb) > timeout {
                        to_remove.push(id);
                    }
                }
            }
            if !to_remove.is_empty() {
                let mut timed_out_states = Vec::new();
                {
                    let mut queue = runtime
                        .work_queue
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    let mut workers = runtime
                        .active_workers
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    for id in &to_remove {
                        if let Some(state) = workers.remove(id) {
                            queue.push(state.active_task.clone());
                            timed_out_states.push((*id, state));
                        }
                    }
                }
                {
                    let mut heartbeats = runtime
                        .worker_heartbeats
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    for id in &to_remove {
                        heartbeats.remove(id);
                    }
                }
                if !timed_out_states.is_empty() {
                    for (id, state) in timed_out_states {
                        println!(
                            "Worker {} timed out (unit {}, attempt {}). Discarding staged artifacts and recovering task.",
                            id, state.work_unit_id, state.attempt_id
                        );
                        discard_staged_attempt(
                            &runtime.staging_dir,
                            &runtime.staged_traces,
                            &runtime.staged_witnesses,
                            &runtime.staged_sidecars,
                            state.work_unit_id,
                            state.attempt_id,
                        );
                        runtime
                            .interruption_diagnostics
                            .lock()
                            .unwrap_or_else(std::sync::PoisonError::into_inner)
                            .push(format!(
                                "Worker {} heartbeat timeout on unit {} attempt {}",
                                id, state.work_unit_id, state.attempt_id
                            ));
                    }
                    runtime.checkpoint_notifier.mark_dirty();
                }
            }
        }
    });
}

fn verify_worker_handshake(
    worker_id: usize,
    reader: &mut std::net::TcpStream,
    stream_mutex: &Arc<Mutex<std::net::TcpStream>>,
    runtime: &ControllerRuntime,
) -> bool {
    let expected_nonce = generate_controller_nonce(worker_id);
    if send_message(
        stream_mutex,
        &Message::HelloChallenge {
            nonce: expected_nonce.clone(),
        },
    )
    .is_err()
    {
        return false;
    }

    let hello_msg: Message = match recv_message(reader) {
        Ok(m) => m,
        Err(_) => return false,
    };

    if runtime.is_draining.load(Ordering::SeqCst) {
        let err_msg = "Controller is draining; not accepting new connections".to_string();
        eprintln!("Worker {} rejected: {}", worker_id, err_msg);
        let _ = send_message(
            stream_mutex,
            &Message::HelloAck {
                accepted: false,
                error: Some(err_msg),
            },
        );
        return false;
    }

    match hello_msg {
        Message::Hello {
            nonce,
            auth_tag,
            config,
        } => {
            let expected_tag =
                compute_handshake_hmac(&runtime.shared_token, &expected_nonce, &config);
            if nonce != expected_nonce
                || !constant_time_eq(auth_tag.as_bytes(), expected_tag.as_bytes())
            {
                let err_msg = "Authentication failed: invalid cluster token or HMAC".to_string();
                eprintln!("Worker {} rejected: {}", worker_id, err_msg);
                let _ = send_message(
                    stream_mutex,
                    &Message::HelloAck {
                        accepted: false,
                        error: Some(err_msg),
                    },
                );
                return false;
            }
            if let Err(mismatch) = runtime.expected_config.verify_parity(&config) {
                eprintln!("Worker {} rejected: {}", worker_id, mismatch);
                let _ = send_message(
                    stream_mutex,
                    &Message::HelloAck {
                        accepted: false,
                        error: Some(mismatch),
                    },
                );
                return false;
            }
            send_message(
                stream_mutex,
                &Message::HelloAck {
                    accepted: true,
                    error: None,
                },
            )
            .is_ok()
        }
        _ => {
            let err_msg = "Handshake required before RequestWork or other messages".to_string();
            eprintln!("Worker {} rejected: {}", worker_id, err_msg);
            let _ = send_message(
                stream_mutex,
                &Message::HelloAck {
                    accepted: false,
                    error: Some(err_msg),
                },
            );
            false
        }
    }
}

fn handle_worker_request_work(
    worker_id: usize,
    stream_mutex: &Arc<Mutex<std::net::TcpStream>>,
    runtime: &ControllerRuntime,
) -> bool {
    let draining_or_done = runtime.is_draining.load(Ordering::SeqCst)
        || runtime.is_finished.load(Ordering::SeqCst)
        || runtime.is_failed.load(Ordering::SeqCst);
    let (old_state, reply, assigned) = {
        let mut queue = runtime
            .work_queue
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut workers = runtime
            .active_workers
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let old_state = workers.remove(&worker_id);
        if let Some(ref old) = old_state {
            queue.push(old.active_task.clone());
        }

        if draining_or_done {
            (old_state, Message::WorkUnit(None), false)
        } else {
            // Drain DivisibleBy3 units before dispatching CoprimeTo3 so multi-slot
            // workers keep at most one SearchBackbone partition resident in memory.
            let div3_idx = queue
                .iter()
                .rposition(|u| u.partition == crate::obstruction::Mod3Partition::DivisibleBy3);
            let next_work = if let Some(idx) = div3_idx {
                Some(queue.remove(idx))
            } else {
                let any_active_div3 = workers.values().any(|state| {
                    state.active_task.partition == crate::obstruction::Mod3Partition::DivisibleBy3
                });
                if any_active_div3 {
                    None
                } else {
                    queue.pop()
                }
            };

            if let Some(w) = next_work {
                let work_unit_id = *runtime.unit_id_map.get(&w).unwrap_or(&0);
                let attempt_id = runtime.attempt_id_counter.fetch_add(1, Ordering::Relaxed);
                workers.insert(
                    worker_id,
                    ActiveWorkerState {
                        work_unit_id,
                        attempt_id,
                        active_task: w.clone(),
                        last_heartbeat: Instant::now(),
                    },
                );
                let assignment = WorkAssignment {
                    work_unit_id,
                    attempt_id,
                    range: w,
                };
                (old_state, Message::WorkUnit(Some(assignment)), true)
            } else if !workers.is_empty() {
                (
                    old_state,
                    Message::WaitForWork {
                        retry_after_ms: DEFAULT_WAIT_FOR_WORK_RETRY_MS,
                    },
                    false,
                )
            } else {
                (old_state, Message::WorkUnit(None), false)
            }
        }
    };

    if let Some(ref old) = old_state {
        println!(
            "Duplicate work request from worker {}. Discarding staged attempt and re-queueing active task.",
            worker_id
        );
        discard_staged_attempt(
            &runtime.staging_dir,
            &runtime.staged_traces,
            &runtime.staged_witnesses,
            &runtime.staged_sidecars,
            old.work_unit_id,
            old.attempt_id,
        );
    }

    {
        let mut heartbeats = runtime
            .worker_heartbeats
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if assigned {
            heartbeats.insert(worker_id, Instant::now());
        } else {
            heartbeats.remove(&worker_id);
        }
    }

    if old_state.is_some() || assigned {
        runtime.checkpoint_notifier.mark_dirty();
    }

    send_message(stream_mutex, &reply).is_ok()
}

fn handle_worker_release_work(
    worker_id: usize,
    work_unit_id: usize,
    attempt_id: u64,
    runtime: &ControllerRuntime,
) {
    let released_state = {
        let mut queue = runtime
            .work_queue
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut workers = runtime
            .active_workers
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let matches_active = workers
            .get(&worker_id)
            .map(|state| state.work_unit_id == work_unit_id && state.attempt_id == attempt_id)
            .unwrap_or(false);
        if matches_active {
            let state = workers.remove(&worker_id).unwrap();
            queue.push(state.active_task.clone());
            Some(state)
        } else {
            None
        }
    };
    if let Some(state) = released_state {
        runtime
            .worker_heartbeats
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .remove(&worker_id);
        discard_staged_attempt(
            &runtime.staging_dir,
            &runtime.staged_traces,
            &runtime.staged_witnesses,
            &runtime.staged_sidecars,
            state.work_unit_id,
            state.attempt_id,
        );
        println!(
            "Worker {} cleanly released unit {} (attempt {}). Discarded staged artifacts and re-queued task.",
            worker_id, state.work_unit_id, state.attempt_id
        );
        runtime.checkpoint_notifier.mark_dirty();
    }
}

fn worker_matches_active_attempt(
    runtime: &ControllerRuntime,
    worker_id: usize,
    work_unit_id: usize,
    attempt_id: u64,
) -> bool {
    let workers = runtime
        .active_workers
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    workers
        .get(&worker_id)
        .is_some_and(|state| state.work_unit_id == work_unit_id && state.attempt_id == attempt_id)
}

fn touch_worker_heartbeat(runtime: &ControllerRuntime, worker_id: usize) {
    let mut heartbeats = runtime
        .worker_heartbeats
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if let Some(ts) = heartbeats.get_mut(&worker_id) {
        *ts = Instant::now();
    }
}

fn handle_worker_trace_chunk(
    worker_id: usize,
    work_unit_id: usize,
    attempt_id: u64,
    seq: u64,
    lines: Vec<String>,
    runtime: &ControllerRuntime,
) {
    if !worker_matches_active_attempt(runtime, worker_id, work_unit_id, attempt_id) {
        return;
    }
    touch_worker_heartbeat(runtime, worker_id);
    let trace_state = {
        let mut map = runtime
            .staged_traces
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        Arc::clone(
            map.entry((work_unit_id, attempt_id))
                .or_insert_with(|| Arc::new(Mutex::new(StagedTraceState::default()))),
        )
    };
    let mut st = trace_state
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if st.failure.is_none() {
        let path = staged_trace_path(&runtime.staging_dir, work_unit_id, attempt_id);
        if seq != st.expected_seq {
            let reason = format!(
                "TraceChunk sequence gap for unit {} attempt {}: expected seq {}, got {}",
                work_unit_id, attempt_id, st.expected_seq, seq
            );
            eprintln!("ERROR: {}", reason);
            st.failure = Some(reason);
            st.writer.take();
            let _ = std::fs::remove_file(&path);
        } else {
            st.expected_seq = st.expected_seq.saturating_add(1);
            if !lines.is_empty() {
                let write_res: std::io::Result<()> = (|| {
                    if st.writer.is_none() {
                        std::fs::create_dir_all(&runtime.staging_dir)?;
                        let file = std::fs::OpenOptions::new()
                            .create(true)
                            .write(true)
                            .truncate(true)
                            .open(&path)?;
                        st.writer = Some(BufWriter::new(file));
                    }
                    let writer = st.writer.as_mut().unwrap();
                    for line in lines {
                        writer.write_all(line.as_bytes())?;
                        writer.write_all(b"\n")?;
                    }
                    Ok(())
                })();
                if let Err(e) = write_res {
                    let reason = format!(
                        "Failed to stage trace chunk seq {} for unit {} attempt {}: {}",
                        seq, work_unit_id, attempt_id, e
                    );
                    eprintln!("ERROR: {}", reason);
                    st.failure = Some(reason);
                    st.writer.take();
                    let _ = std::fs::remove_file(&path);
                } else {
                    st.has_written = true;
                }
            }
        }
    }
}

fn handle_worker_witness_batch(
    worker_id: usize,
    work_unit_id: usize,
    attempt_id: u64,
    lattice_witnesses: Vec<serde_json::Value>,
    compositeness_witnesses: Vec<CompositenessWitness>,
    runtime: &ControllerRuntime,
) {
    if !worker_matches_active_attempt(runtime, worker_id, work_unit_id, attempt_id) {
        return;
    }
    touch_worker_heartbeat(runtime, worker_id);
    let mut map = runtime
        .staged_witnesses
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let entry = map.entry((work_unit_id, attempt_id)).or_default();
    entry.lattice_witnesses.extend(lattice_witnesses);
    entry
        .compositeness_witnesses
        .extend(compositeness_witnesses);
}

fn handle_worker_sidecar_batch(
    worker_id: usize,
    work_unit_id: usize,
    attempt_id: u64,
    candidates: Vec<crate::sidecar_resolver::UnresolvedCandidateRecord>,
    runtime: &ControllerRuntime,
) {
    if !worker_matches_active_attempt(runtime, worker_id, work_unit_id, attempt_id) {
        return;
    }
    touch_worker_heartbeat(runtime, worker_id);
    if !candidates.is_empty() {
        let mut map = runtime
            .staged_sidecars
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        map.entry((work_unit_id, attempt_id))
            .or_default()
            .extend(candidates);
    }
}

fn promote_staged_unit_artifacts(
    runtime: &ControllerRuntime,
    work_unit_id: usize,
    attempt_id: u64,
    already_completed: bool,
) -> Result<PromotedUnitPaths, std::io::Error> {
    if already_completed {
        return Ok((None, None, None));
    }
    promote_unit_artifacts(
        &runtime.staging_dir,
        work_unit_id,
        attempt_id,
        &runtime.staged_traces,
        &runtime.staged_witnesses,
        &runtime.staged_sidecars,
    )
}

#[allow(clippy::too_many_arguments)]
fn handle_worker_dfs_complete(
    worker_id: usize,
    total_branches: usize,
    ap: usize,
    rp: usize,
    bp: usize,
    range: RangeWorkUnit,
    runtime: &ControllerRuntime,
) {
    let active_info = {
        let workers = runtime
            .active_workers
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        workers.get(&worker_id).and_then(|state| {
            if state.active_task == range {
                Some((state.work_unit_id, state.attempt_id))
            } else {
                None
            }
        })
    };

    let Some((work_unit_id, attempt_id)) = active_info else {
        println!(
            "Worker {} completion event dropped: range {:?} does not match active worker task.",
            worker_id, range
        );
        return;
    };

    let unit_lock = {
        let mut locks = runtime
            .unit_commit_locks
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        Arc::clone(
            locks
                .entry(work_unit_id)
                .or_insert_with(|| Arc::new(Mutex::new(()))),
        )
    };
    let _unit_commit_guard = unit_lock
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);

    let already_completed = runtime
        .completed_set
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .contains(&range);

    // Promote staged trace, witnesses, and sidecar records outside all global state locks,
    // serialized per work_unit_id by _unit_commit_guard.
    let (trace_path, witnesses_path, sidecar_path) =
        match promote_staged_unit_artifacts(runtime, work_unit_id, attempt_id, already_completed) {
            Ok(paths) => paths,
            Err(e) => {
                eprintln!(
                "ERROR: Failed to promote artifacts for unit {} attempt {}: {}. Re-queueing unit.",
                work_unit_id, attempt_id, e
            );
                {
                    let mut queue = runtime
                        .work_queue
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    let mut workers = runtime
                        .active_workers
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    if workers
                        .get(&worker_id)
                        .map(|s| s.active_task == range && s.attempt_id == attempt_id)
                        .unwrap_or(false)
                    {
                        workers.remove(&worker_id);
                        queue.push(range.clone());
                    }
                }
                runtime
                    .worker_heartbeats
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .remove(&worker_id);
                discard_staged_attempt(
                    &runtime.staging_dir,
                    &runtime.staged_traces,
                    &runtime.staged_witnesses,
                    &runtime.staged_sidecars,
                    work_unit_id,
                    attempt_id,
                );
                runtime.checkpoint_notifier.mark_dirty();
                return;
            }
        };

    let commit_result = {
        let mut workers = runtime
            .active_workers
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut completed = runtime
            .completed_set
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut retries = runtime
            .retry_counts
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut committed = runtime
            .committed_units
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);

        let still_matches = workers
            .get(&worker_id)
            .map(|s| s.active_task == range && s.attempt_id == attempt_id)
            .unwrap_or(false);

        if still_matches {
            workers.remove(&worker_id);
            retries.remove(&range);
            let is_new = completed.insert(range.clone());
            if is_new {
                committed.insert(
                    range.clone(),
                    CommittedUnitArtifact {
                        work_unit_id,
                        range: range.clone(),
                        telemetry: CommittedUnitTelemetry {
                            total_branches,
                            abundance_pruned: ap,
                            raycast_pruned: rp,
                            boundary_pruned: bp,
                        },
                        trace_path: trace_path.clone(),
                        witnesses_path: witnesses_path.clone(),
                        sidecar_path: sidecar_path.clone(),
                    },
                );
            }
            let all_done = completed.len() >= runtime.total_units;
            Some((is_new, all_done))
        } else {
            None
        }
    };

    if let Some((is_new, all_done)) = commit_result {
        runtime
            .worker_heartbeats
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .remove(&worker_id);
        runtime
            .unit_interruption_counts
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .remove(&range);
        if !is_new {
            discard_staged_attempt(
                &runtime.staging_dir,
                &runtime.staged_traces,
                &runtime.staged_witnesses,
                &runtime.staged_sidecars,
                work_unit_id,
                attempt_id,
            );
        }
        runtime.checkpoint_notifier.mark_dirty();
        if all_done {
            emit_controller_event(
                runtime.event_sender.as_ref(),
                &crate::events::SearchEvent::Phase {
                    phase: 4,
                    name: "All work units completed".to_string(),
                },
            );
            runtime.is_finished.store(true, Ordering::SeqCst);
        }
    } else {
        if !already_completed {
            if let Some(ref p) = trace_path {
                let _ = std::fs::remove_file(p);
            }
            if let Some(ref p) = witnesses_path {
                let _ = std::fs::remove_file(p);
            }
            if let Some(ref p) = sidecar_path {
                let _ = std::fs::remove_file(p);
            }
        }
        discard_staged_attempt(
            &runtime.staging_dir,
            &runtime.staged_traces,
            &runtime.staged_witnesses,
            &runtime.staged_sidecars,
            work_unit_id,
            attempt_id,
        );
    }
}

fn handle_worker_dfs_interruption(
    worker_id: usize,
    math_interruptions: usize,
    range: RangeWorkUnit,
    error_metadata: Option<String>,
    runtime: &ControllerRuntime,
) {
    let interrupted_state = {
        let mut queue = runtime
            .work_queue
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut workers = runtime
            .active_workers
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut retries = runtime
            .retry_counts
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);

        let matches_active = workers
            .get(&worker_id)
            .map(|state| state.active_task == range)
            .unwrap_or(false);

        if matches_active {
            let active_state = workers.remove(&worker_id).unwrap();
            let current_retries = retries.entry(range.clone()).or_insert(0);
            *current_retries += 1;
            let attempt_count = *current_retries;
            queue.push(range.clone());
            Some((active_state, attempt_count))
        } else {
            None
        }
    };

    let Some((active_state, attempt_count)) = interrupted_state else {
        println!(
            "Worker {} interruption event dropped: range {:?} does not match active worker task.",
            worker_id, range
        );
        return;
    };

    runtime
        .worker_heartbeats
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .remove(&worker_id);
    discard_staged_attempt(
        &runtime.staging_dir,
        &runtime.staged_traces,
        &runtime.staged_witnesses,
        &runtime.staged_sidecars,
        active_state.work_unit_id,
        active_state.attempt_id,
    );

    *runtime
        .unit_interruption_counts
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .entry(range.clone())
        .or_insert(0) += math_interruptions;

    let (diagnostic, log_metadata) = match error_metadata {
        Some(meta) => (
            format!(
                "unit {} attempt {} interrupted ({}): {}",
                active_state.work_unit_id, active_state.attempt_id, math_interruptions, meta
            ),
            meta,
        ),
        None => (
            format!(
                "unit {} attempt {} reported nonzero math_interruptions ({})",
                active_state.work_unit_id, active_state.attempt_id, math_interruptions
            ),
            format!(
                "Work unit interrupted with {} math error(s)",
                math_interruptions
            ),
        ),
    };

    runtime
        .interruption_diagnostics
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .push(diagnostic);

    runtime.checkpoint_notifier.mark_dirty();

    if attempt_count <= DEFAULT_MAX_RETRIES {
        eprintln!(
            "Work unit interrupted due to math error ({}); attempt {}/{} for range {:?}. Discarded staged artifacts and re-queueing task.",
            log_metadata, attempt_count, DEFAULT_MAX_RETRIES, range
        );
    } else {
        eprintln!(
            "FATAL: Work unit {:?} exceeded maximum retry limit ({}/{}). Stopping search execution.",
            range, attempt_count, DEFAULT_MAX_RETRIES
        );
        runtime.is_failed.store(true, Ordering::SeqCst);
        runtime.is_finished.store(true, Ordering::SeqCst);
    }
}

fn handle_worker_search_event(
    worker_id: usize,
    event: crate::events::SearchEvent,
    runtime: &ControllerRuntime,
) {
    emit_controller_event(runtime.event_sender.as_ref(), &event);
    match event {
        crate::events::SearchEvent::DFSComplete {
            total_branches,
            ap,
            rp,
            bp,
            math_interruptions: 0,
            range,
        } => handle_worker_dfs_complete(worker_id, total_branches, ap, rp, bp, range, runtime),
        crate::events::SearchEvent::DFSInterrupted {
            math_interruptions,
            error_metadata,
            range,
            ..
        } => handle_worker_dfs_interruption(
            worker_id,
            math_interruptions,
            range,
            Some(error_metadata),
            runtime,
        ),
        crate::events::SearchEvent::DFSComplete {
            math_interruptions,
            range,
            ..
        } => handle_worker_dfs_interruption(worker_id, math_interruptions, range, None, runtime),
        _ => {}
    }
}

fn handle_worker_disconnect(worker_id: usize, runtime: &ControllerRuntime) {
    let disconnected_state = {
        let mut queue = runtime
            .work_queue
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut workers = runtime
            .active_workers
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let removed = workers.remove(&worker_id);
        if let Some(ref state) = removed {
            queue.push(state.active_task.clone());
        }
        removed
    };
    runtime
        .worker_heartbeats
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .remove(&worker_id);
    if let Some(state) = disconnected_state {
        println!(
            "Worker {} disconnected unexpectedly (unit {}, attempt {}). Discarding staged artifacts and recovering task.",
            worker_id, state.work_unit_id, state.attempt_id
        );
        discard_staged_attempt(
            &runtime.staging_dir,
            &runtime.staged_traces,
            &runtime.staged_witnesses,
            &runtime.staged_sidecars,
            state.work_unit_id,
            state.attempt_id,
        );
        runtime
            .interruption_diagnostics
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .push(format!(
                "Worker {} unexpected disconnect on unit {} attempt {}",
                worker_id, state.work_unit_id, state.attempt_id
            ));
        runtime.checkpoint_notifier.mark_dirty();
    }
}

fn handle_worker_connection(
    worker_id: usize,
    stream: std::net::TcpStream,
    runtime: ControllerRuntime,
) {
    let mut reader = match stream.try_clone() {
        Ok(r) => r,
        Err(_) => return,
    };
    let stream_mutex = Arc::new(Mutex::new(stream));

    // Step 1: Authenticated configuration handshake
    if !verify_worker_handshake(worker_id, &mut reader, &stream_mutex, &runtime) {
        return;
    }

    // Step 2: Authenticated work loop
    while let Ok(msg) = recv_message::<_, Message>(&mut reader) {
        match msg {
            Message::HelloChallenge { .. }
            | Message::Hello { .. }
            | Message::HelloAck { .. }
            | Message::WaitForWork { .. }
            | Message::WorkUnit(_) => {}
            Message::RequestWork => {
                if !handle_worker_request_work(worker_id, &stream_mutex, &runtime) {
                    break;
                }
            }
            Message::Heartbeat => {
                touch_worker_heartbeat(&runtime, worker_id);
            }
            Message::ReleaseWork {
                work_unit_id,
                attempt_id,
            } => handle_worker_release_work(worker_id, work_unit_id, attempt_id, &runtime),
            Message::TraceChunk {
                work_unit_id,
                attempt_id,
                seq,
                lines,
            } => {
                handle_worker_trace_chunk(worker_id, work_unit_id, attempt_id, seq, lines, &runtime)
            }
            Message::WitnessBatch {
                work_unit_id,
                attempt_id,
                lattice_witnesses,
                compositeness_witnesses,
            } => handle_worker_witness_batch(
                worker_id,
                work_unit_id,
                attempt_id,
                lattice_witnesses,
                compositeness_witnesses,
                &runtime,
            ),
            Message::SidecarBatch {
                work_unit_id,
                attempt_id,
                candidates,
            } => handle_worker_sidecar_batch(
                worker_id,
                work_unit_id,
                attempt_id,
                candidates,
                &runtime,
            ),
            Message::Event(event) => handle_worker_search_event(worker_id, event, &runtime),
            Message::ShardWorkUnit(_)
            | Message::ShardJsonChunk { .. }
            | Message::ShardCompleted { .. }
            | Message::ShardFailed { .. } => {}
        }
    }

    // Connection closed unexpectedly
    handle_worker_disconnect(worker_id, &runtime);
}

#[allow(clippy::too_many_arguments)]
fn finalize_controller_run(
    runtime: &ControllerRuntime,
    shutdown_flag: &AtomicBool,
    interrupted_by_signal: bool,
    checkpoint_path: &str,
    status_log_handle: thread::JoinHandle<()>,
    status_http_handle: Option<thread::JoinHandle<()>>,
    checkpoint_writer_handle: thread::JoinHandle<()>,
) -> Result<ControllerRunOutput, ControllerError> {
    // Re-queue any remaining active units and discard their staged attempts before final flush.
    let remaining_active: Vec<(usize, ActiveWorkerState)> = {
        let mut queue = runtime
            .work_queue
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut workers = runtime
            .active_workers
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let drained: Vec<(usize, ActiveWorkerState)> = workers.drain().collect();
        for (_, state) in &drained {
            queue.push(state.active_task.clone());
        }
        drained
    };
    if !remaining_active.is_empty() {
        {
            let mut heartbeats = runtime
                .worker_heartbeats
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            for (id, _) in &remaining_active {
                heartbeats.remove(id);
            }
        }
        for (_, state) in &remaining_active {
            discard_staged_attempt(
                &runtime.staging_dir,
                &runtime.staged_traces,
                &runtime.staged_witnesses,
                &runtime.staged_sidecars,
                state.work_unit_id,
                state.attempt_id,
            );
        }
    }

    // Signal shutdown to monitor, status threads, and flush final checkpoint state durably before returning.
    let interrupted_by_signal = interrupted_by_signal || shutdown_flag.load(Ordering::Acquire);
    runtime.is_finished.store(true, Ordering::SeqCst);
    if interrupted_by_signal || !remaining_active.is_empty() {
        runtime.checkpoint_notifier.mark_dirty();
    }
    let _ = status_log_handle.join();
    if let Some(handle) = status_http_handle {
        let _ = handle.join();
    }
    runtime.checkpoint_notifier.shutdown();
    let _ = checkpoint_writer_handle.join();

    let completed_count = runtime
        .completed_set
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .len();
    let is_complete = runtime.total_units > 0
        && completed_count >= runtime.total_units
        && !runtime.is_failed.load(Ordering::SeqCst)
        && !interrupted_by_signal;

    if !is_complete {
        println!(
            "Warning: Partial controller run ended. Completed {} of {} work units.",
            completed_count, runtime.total_units
        );
        println!("Preserving {} for task recovery.", checkpoint_path);
    }

    // Only report unrecovered math_interruptions for units that failed to complete
    let unrecovered_math_interruptions: usize = if is_complete {
        0
    } else {
        runtime
            .unit_interruption_counts
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .values()
            .sum()
    };

    let diagnostics = runtime
        .interruption_diagnostics
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .clone();

    let committed_map = runtime
        .committed_units
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let completed_guard = runtime
        .completed_set
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    aggregate_controller_output(
        &committed_map,
        &completed_guard,
        is_complete,
        interrupted_by_signal,
        unrecovered_math_interruptions,
        diagnostics,
        runtime.staging_dir.clone(),
        runtime.total_units,
    )
}

fn run_controller_accept_loop(
    listener: &TcpListener,
    runtime: &ControllerRuntime,
    shutdown_flag: &AtomicBool,
    drain_timeout: Duration,
) -> bool {
    listener.set_nonblocking(true).ok();

    let worker_id_counter = Arc::new(AtomicUsize::new(1));
    let mut draining = false;
    let mut drain_started_at: Option<Instant> = None;
    let mut interrupted_by_signal = false;

    while !runtime.is_finished.load(Ordering::Relaxed) {
        if !draining {
            if shutdown_flag.swap(false, Ordering::SeqCst) {
                draining = true;
                runtime.is_draining.store(true, Ordering::SeqCst);
                drain_started_at = Some(Instant::now());
                interrupted_by_signal = true;
                eprintln!(
                    "Controller received stop signal; entering drain mode (timeout: {}s)...",
                    drain_timeout.as_secs()
                );
            }
        } else {
            if shutdown_flag.swap(false, Ordering::SeqCst) {
                eprintln!(
                    "Controller received second stop signal; aborting drain wait immediately."
                );
                break;
            }
            if runtime
                .active_workers
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .is_empty()
            {
                eprintln!("Controller drain complete: no active workers remaining.");
                break;
            }
            if drain_started_at.is_some_and(|t| t.elapsed() >= drain_timeout) {
                eprintln!(
                    "Controller drain timeout ({}s) expired with active workers remaining; aborting drain wait.",
                    drain_timeout.as_secs()
                );
                break;
            }
        }
        match listener.accept() {
            Ok((stream, _)) => {
                let worker_id = worker_id_counter.fetch_add(1, Ordering::Relaxed);
                let worker_runtime = runtime.clone();
                thread::spawn(move || {
                    handle_worker_connection(worker_id, stream, worker_runtime);
                });
            }
            Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                eprintln!("Controller accept error: {}", e);
                break;
            }
        }
    }

    interrupted_by_signal
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run_controller_with_config_impl(
    addr: &str,
    units: Vec<RangeWorkUnit>,
    checkpoint_cfg: &ControllerCheckpointConfig,
    handshake_config: &HandshakeConfig,
    cluster_token: &str,
    options: ControllerRunOptions<'_>,
    #[cfg(test)] on_checkpoint_write: Option<Arc<dyn Fn() + Send + Sync>>,
    #[cfg(test)] on_status_emit: Option<StatusEmitHook>,
) -> Result<ControllerRunOutput, ControllerError> {
    let ControllerRunOptions {
        shutdown_flag,
        drain_timeout,
        status_addr,
        status_interval_sec,
        checkpoint_interval_sec,
        event_sender,
        #[cfg(test)]
        heartbeat_timeout_override,
    } = options;
    let default_shutdown_flag = AtomicBool::new(false);
    let shutdown_flag = shutdown_flag.unwrap_or(&default_shutdown_flag);
    let checkpoint_path = &checkpoint_cfg.checkpoint_path;
    let prepared = crate::checkpoint::prepare_checkpoint_state(
        checkpoint_path,
        checkpoint_cfg.no_resume,
        true,
        units,
        handshake_config,
    )
    .map_err(ControllerError::CheckpointValidationError)?;

    let staging_dir = prepared.staging_dir;

    // Build deterministic canonical work_unit_id mapping across all known units
    let mut all_known_units = prepared.initial_queue.clone();
    all_known_units.extend(prepared.completed.iter().cloned());
    let unit_id_map = Arc::new(assign_canonical_work_unit_ids(&all_known_units));

    let retry_counts = Arc::new(Mutex::new(prepared.retries));
    let is_failed = Arc::new(AtomicBool::new(false));
    let completed_set = Arc::new(Mutex::new(HashSet::<RangeWorkUnit>::from_iter(
        prepared.completed,
    )));
    let committed_units = Arc::new(Mutex::new(prepared.committed_units));
    let work_queue = Arc::new(Mutex::new(prepared.initial_queue));
    let attempt_id_counter = Arc::new(AtomicU64::new(prepared.next_attempt_id.max(1)));

    let pending_count = work_queue
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .len();
    let completed_count = completed_set
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .len();
    let initial_completed = completed_count;
    let total_units = pending_count + completed_count;

    let listener = match TcpListener::bind(addr) {
        Ok(l) => l,
        Err(e) => {
            eprintln!("Failed to bind controller to {}: {}", addr, e);
            return Err(ControllerError::BindError {
                addr: addr.to_string(),
                source: e,
            });
        }
    };

    #[cfg(test)]
    let heartbeat_timeout = heartbeat_timeout_override
        .unwrap_or_else(|| crate::policy::get_safe_config().heartbeat_timeout_sec);
    #[cfg(not(test))]
    let heartbeat_timeout = crate::policy::get_safe_config().heartbeat_timeout_sec;

    println!("Controller listening on {}", addr);
    println!(
        "Partitioned search space into {} total work units ({} pending, {} already completed).",
        total_units, pending_count, completed_count
    );

    if total_units == 0 {
        return Ok(ControllerRunOutput {
            telemetry: crate::dfs_tree::DfsTelemetry {
                total_branches: 0,
                abundance_pruned: 0,
                raycast_pruned: 0,
                search_space_density: 0.0,
                math_interruptions: 0,
                boundary_pruned: 0,
            },
            completed_ranges: Vec::new(),
            is_complete: false,
            interrupted_by_signal: false,
            committed_trace_paths: Vec::new(),
            committed_sidecar_paths: Vec::new(),
            lattice_witnesses: Vec::new(),
            compositeness_witnesses: Vec::new(),
            interruption_diagnostics: Vec::new(),
            staging_dir,
            total_work_units: 0,
            completed_work_units: 0,
        });
    }

    if pending_count == 0 && completed_count == total_units {
        println!(
            "All {} work units are already completed in checkpoint '{}'; finishing immediately without waiting for workers.",
            total_units, checkpoint_path
        );
        let committed_map = committed_units
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let completed_guard = completed_set
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        return aggregate_controller_output(
            &committed_map,
            &completed_guard,
            true,
            false,
            0,
            Vec::new(),
            staging_dir,
            total_units,
        );
    }

    let _ = std::fs::create_dir_all(&staging_dir);

    let runtime = ControllerRuntime {
        work_queue,
        completed_set,
        committed_units,
        active_workers: Arc::new(Mutex::new(HashMap::new())),
        worker_heartbeats: Arc::new(Mutex::new(HashMap::new())),
        retry_counts,
        unit_id_map,
        attempt_id_counter,
        staged_traces: Arc::new(Mutex::new(HashMap::new())),
        staged_witnesses: Arc::new(Mutex::new(HashMap::new())),
        staged_sidecars: Arc::new(Mutex::new(HashMap::new())),
        unit_commit_locks: Arc::new(Mutex::new(HashMap::new())),
        interruption_diagnostics: Arc::new(Mutex::new(Vec::new())),
        unit_interruption_counts: Arc::new(Mutex::new(HashMap::new())),
        is_failed,
        is_finished: Arc::new(AtomicBool::new(false)),
        is_draining: Arc::new(AtomicBool::new(false)),
        checkpoint_notifier: CheckpointNotifier::new(prepared.loaded_from_disk),
        staging_dir,
        expected_config: Arc::new(handshake_config.clone()),
        shared_token: Arc::new(cluster_token.to_string()),
        total_units,
        event_sender: event_sender.cloned(),
    };

    let checkpoint_writer_handle = spawn_controller_checkpoint_writer(
        &runtime,
        checkpoint_path,
        handshake_config,
        Duration::from_secs(checkpoint_interval_sec),
        #[cfg(test)]
        on_checkpoint_write,
    );

    let status_state = Arc::new(ControllerStatusState {
        work_queue: Arc::clone(&runtime.work_queue),
        active_workers: Arc::clone(&runtime.active_workers),
        completed_set: Arc::clone(&runtime.completed_set),
        retry_counts: Arc::clone(&runtime.retry_counts),
        worker_heartbeats: Arc::clone(&runtime.worker_heartbeats),
        total_units,
        initial_completed,
        started_at: Instant::now(),
    });

    let status_http_handle = match spawn_controller_status_http_server(
        status_addr,
        &status_state,
        &runtime.is_finished,
        &runtime.shared_token,
    ) {
        Ok(handle) => handle,
        Err(err) => {
            runtime.checkpoint_notifier.shutdown();
            let _ = checkpoint_writer_handle.join();
            return Err(err);
        }
    };

    let status_log_handle = spawn_controller_status_logger(
        &status_state,
        &runtime.is_finished,
        status_interval_sec,
        runtime.event_sender.clone(),
        #[cfg(test)]
        on_status_emit,
    );

    spawn_heartbeat_timeout_monitor(runtime.clone(), heartbeat_timeout);

    let interrupted_by_signal =
        run_controller_accept_loop(&listener, &runtime, shutdown_flag, drain_timeout);

    finalize_controller_run(
        &runtime,
        shutdown_flag,
        interrupted_by_signal,
        checkpoint_path,
        status_log_handle,
        status_http_handle,
        checkpoint_writer_handle,
    )
}
