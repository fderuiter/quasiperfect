use crate::math::factorization::CompositenessWitness;
use crate::math_utils::SigmaCache;
use crate::schema_generated::Prefix;
use crate::types::{Int, PrimePower, Uint, UintExt};
use std::net::TcpStream;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use super::protocol::{
    perform_worker_handshake, recv_message, send_message, HandshakeConfig, Message,
    ReconnectPolicy, WorkerError, WorkerFailure, WorkerRunOutput, WorkerRunResult,
    STREAM_CHUNK_TARGET_BYTES,
};

pub(super) fn stream_witnesses_in_batches(
    stream_mutex: &Arc<Mutex<TcpStream>>,
    work_unit_id: usize,
    attempt_id: u64,
    lattice_witnesses: Vec<serde_json::Value>,
    compositeness_witnesses: Vec<CompositenessWitness>,
) -> std::io::Result<()> {
    if lattice_witnesses.is_empty() && compositeness_witnesses.is_empty() {
        return Ok(());
    }

    let mut cur_lattice = Vec::new();
    let mut cur_comp = Vec::new();
    let mut cur_bytes = 0usize;

    for lw in lattice_witnesses {
        let sz = serde_json::to_vec(&lw).map(|v| v.len()).unwrap_or(128);
        if cur_bytes > 0 && cur_bytes + sz > STREAM_CHUNK_TARGET_BYTES {
            send_message(
                stream_mutex,
                &Message::WitnessBatch {
                    work_unit_id,
                    attempt_id,
                    lattice_witnesses: std::mem::take(&mut cur_lattice),
                    compositeness_witnesses: std::mem::take(&mut cur_comp),
                },
            )?;
            cur_bytes = 0;
        }
        cur_lattice.push(lw);
        cur_bytes += sz;
    }

    for cw in compositeness_witnesses {
        let sz = serde_json::to_vec(&cw).map(|v| v.len()).unwrap_or(64);
        if cur_bytes > 0 && cur_bytes + sz > STREAM_CHUNK_TARGET_BYTES {
            send_message(
                stream_mutex,
                &Message::WitnessBatch {
                    work_unit_id,
                    attempt_id,
                    lattice_witnesses: std::mem::take(&mut cur_lattice),
                    compositeness_witnesses: std::mem::take(&mut cur_comp),
                },
            )?;
            cur_bytes = 0;
        }
        cur_comp.push(cw);
        cur_bytes += sz;
    }

    if !cur_lattice.is_empty() || !cur_comp.is_empty() {
        send_message(
            stream_mutex,
            &Message::WitnessBatch {
                work_unit_id,
                attempt_id,
                lattice_witnesses: cur_lattice,
                compositeness_witnesses: cur_comp,
            },
        )?;
    }

    Ok(())
}

pub(super) fn stream_sidecar_candidates_in_batches(
    stream_mutex: &Arc<Mutex<TcpStream>>,
    work_unit_id: usize,
    attempt_id: u64,
    candidates: Vec<crate::sidecar_resolver::UnresolvedCandidateRecord>,
) -> std::io::Result<()> {
    if candidates.is_empty() {
        return Ok(());
    }

    let mut cur_batch = Vec::new();
    let mut cur_bytes = 0usize;

    for rec in candidates {
        let sz = serde_json::to_vec(&rec).map(|v| v.len()).unwrap_or(128);
        if cur_bytes > 0 && cur_bytes + sz > STREAM_CHUNK_TARGET_BYTES {
            send_message(
                stream_mutex,
                &Message::SidecarBatch {
                    work_unit_id,
                    attempt_id,
                    candidates: std::mem::take(&mut cur_batch),
                },
            )?;
            cur_bytes = 0;
        }
        cur_batch.push(rec);
        cur_bytes += sz;
    }

    if !cur_batch.is_empty() {
        send_message(
            stream_mutex,
            &Message::SidecarBatch {
                work_unit_id,
                attempt_id,
                candidates: cur_batch,
            },
        )?;
    }

    Ok(())
}

pub(super) fn clear_local_witness_stores() {
    #[cfg(feature = "lattice")]
    crate::lattice::clear_lattice_witnesses();
    crate::math_utils::clear_compositeness_witnesses();
}

pub(super) fn is_fatal_handshake_error(err: &std::io::Error) -> bool {
    matches!(
        err.kind(),
        std::io::ErrorKind::PermissionDenied | std::io::ErrorKind::InvalidData
    )
}

pub(super) fn is_draining_handshake_error(err: &std::io::Error) -> bool {
    err.kind() == std::io::ErrorKind::PermissionDenied
        && err.to_string().to_lowercase().contains("draining")
}

pub(super) fn sleep_interruptible(duration: Duration, shutdown_flag: &AtomicBool) -> bool {
    let deadline = Instant::now() + duration;
    while !shutdown_flag.load(Ordering::Acquire) {
        let now = Instant::now();
        if now >= deadline {
            return false;
        }
        let step = (deadline - now).min(Duration::from_millis(25));
        thread::sleep(step);
    }
    true
}

pub(super) enum ConnectOutcome {
    Connected(TcpStream, Arc<Mutex<TcpStream>>),
    ControllerDraining,
    Interrupted,
    Failed(WorkerError),
}

pub(super) fn connect_and_handshake_with_backoff(
    addr: &str,
    cluster_token: &str,
    handshake_config: &HandshakeConfig,
    policy: &ReconnectPolicy,
    consecutive_failures: &mut u32,
    shutdown_flag: &AtomicBool,
) -> ConnectOutcome {
    let max_attempts = policy.max_consecutive_failures.max(1);
    loop {
        if shutdown_flag.load(Ordering::Acquire) {
            return ConnectOutcome::Interrupted;
        }

        let attempt_err = match TcpStream::connect(addr) {
            Ok(stream) => match stream.try_clone() {
                Ok(mut reader) => {
                    let stream_mutex = Arc::new(Mutex::new(stream));
                    match perform_worker_handshake(
                        &mut reader,
                        &stream_mutex,
                        cluster_token,
                        handshake_config,
                    ) {
                        Ok(()) => {
                            println!("Connected to controller at {}", addr);
                            return ConnectOutcome::Connected(reader, stream_mutex);
                        }
                        Err(e) if is_draining_handshake_error(&e) => {
                            println!(
                                "Controller at {} is draining ({}); worker exiting cleanly.",
                                addr, e
                            );
                            return ConnectOutcome::ControllerDraining;
                        }
                        Err(e) if is_fatal_handshake_error(&e) => {
                            eprintln!("FATAL: Worker handshake with controller failed: {}", e);
                            return ConnectOutcome::Failed(WorkerError::HandshakeRejected {
                                reason: e.to_string(),
                            });
                        }
                        Err(e) => e,
                    }
                }
                Err(e) => e,
            },
            Err(e) => e,
        };

        if shutdown_flag.load(Ordering::Acquire) {
            return ConnectOutcome::Interrupted;
        }

        *consecutive_failures += 1;
        if *consecutive_failures >= max_attempts {
            eprintln!(
                "FATAL: Worker exhausted {} consecutive connection attempts to {}: {}",
                *consecutive_failures, addr, attempt_err
            );
            return ConnectOutcome::Failed(WorkerError::ConnectionExhausted {
                addr: addr.to_string(),
                attempts: *consecutive_failures,
                last_error: attempt_err,
            });
        }

        let delay = policy.backoff_for_failure(*consecutive_failures);
        eprintln!(
            "Worker connection attempt {}/{} to {} failed ({}); retrying in {:?}...",
            *consecutive_failures, max_attempts, addr, attempt_err, delay
        );
        if sleep_interruptible(delay, shutdown_flag) {
            return ConnectOutcome::Interrupted;
        }
    }
}

pub(super) fn should_worker_enable_trace(enable_trace_flag: bool) -> bool {
    cfg!(feature = "signing") || enable_trace_flag
}

pub(super) fn effective_worker_heartbeat_interval_secs(configured: u64) -> u64 {
    configured.max(1)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn reconnect_after_transport_error(
    addr: &str,
    cluster_token: &str,
    handshake_config: &HandshakeConfig,
    policy: &ReconnectPolicy,
    consecutive_failures: &mut u32,
    context: &str,
    err: std::io::Error,
    shutdown_flag: &AtomicBool,
) -> ConnectOutcome {
    clear_local_witness_stores();
    if shutdown_flag.load(Ordering::Acquire) {
        return ConnectOutcome::Interrupted;
    }
    let max_attempts = policy.max_consecutive_failures.max(1);
    *consecutive_failures += 1;
    if *consecutive_failures >= max_attempts {
        eprintln!(
            "FATAL: {} ({}); worker exhausted {} consecutive attempts to {}",
            context, err, *consecutive_failures, addr
        );
        return ConnectOutcome::Failed(WorkerError::ConnectionExhausted {
            addr: addr.to_string(),
            attempts: *consecutive_failures,
            last_error: err,
        });
    }

    let delay = policy.backoff_for_failure(*consecutive_failures);
    eprintln!(
        "{} ({}); reconnecting to {} in {:?} (attempt {}/{})...",
        context, err, addr, delay, *consecutive_failures, max_attempts
    );
    if sleep_interruptible(delay, shutdown_flag) {
        return ConnectOutcome::Interrupted;
    }
    let outcome = connect_and_handshake_with_backoff(
        addr,
        cluster_token,
        handshake_config,
        policy,
        consecutive_failures,
        shutdown_flag,
    );
    if matches!(outcome, ConnectOutcome::Connected(_, _)) {
        clear_local_witness_stores();
    }
    outcome
}

pub struct PartitionWorkerContext<'a> {
    pub components: &'a [PrimePower],
    pub suffix_abundance: &'a [u128],
    pub total_weight_scaled: usize,
    pub sigma_cache: &'a SigmaCache,
    pub max_idx_3: usize,
    pub max_idx_5: usize,
}

#[allow(clippy::too_many_arguments)]
pub fn run_worker(
    addr: &str,
    div3_ctx: &PartitionWorkerContext<'_>,
    coprime3_ctx: &PartitionWorkerContext<'_>,
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    handshake_config: &HandshakeConfig,
    cluster_token: &str,
    shutdown_flag: &AtomicBool,
) -> WorkerRunResult {
    run_worker_with_policy(
        addr,
        div3_ctx,
        coprime3_ctx,
        stop_threshold,
        target_min,
        target_bound,
        illegal_valuations,
        handshake_config,
        cluster_token,
        ReconnectPolicy::default(),
        shutdown_flag,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn run_worker_with_policy(
    addr: &str,
    div3_ctx: &PartitionWorkerContext<'_>,
    coprime3_ctx: &PartitionWorkerContext<'_>,
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    handshake_config: &HandshakeConfig,
    cluster_token: &str,
    policy: ReconnectPolicy,
    shutdown_flag: &AtomicBool,
) -> WorkerRunResult {
    use std::sync::atomic::AtomicU64;

    let active_primes: Arc<[AtomicU64]> = std::iter::repeat_with(|| AtomicU64::new(0))
        .take(crate::profile::get_profile().active_prime_slots)
        .collect();
    let div3_lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(div3_ctx.components.len())
            .collect(),
    );
    let div3_backbone = Arc::new(crate::backbone::SearchBackbone::new(
        div3_ctx.components,
        &div3_lazy_cache,
    ));
    let coprime3_lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(coprime3_ctx.components.len())
            .collect(),
    );
    let coprime3_backbone = Arc::new(crate::backbone::SearchBackbone::new(
        coprime3_ctx.components,
        &coprime3_lazy_cache,
    ));

    let mut total_branches = 0;
    let mut total_abundance_pruned = 0;
    let mut total_raycast_pruned = 0;
    let mut total_math_interruptions = 0;
    let mut total_boundary_pruned = 0;
    let mut explored_ranges = Vec::new();
    let mut consecutive_failures: u32 = 0;

    let make_telemetry = |tb, ap, rp, mi, bp| crate::dfs_tree::DfsTelemetry {
        total_branches: tb,
        abundance_pruned: ap,
        raycast_pruned: rp,
        search_space_density: 0.0,
        math_interruptions: mi,
        boundary_pruned: bp,
    };

    let (mut reader, mut stream_mutex) = match connect_and_handshake_with_backoff(
        addr,
        cluster_token,
        handshake_config,
        &policy,
        &mut consecutive_failures,
        shutdown_flag,
    ) {
        ConnectOutcome::Connected(r, m) => (r, m),
        ConnectOutcome::ControllerDraining => {
            return Ok(WorkerRunOutput {
                telemetry: make_telemetry(
                    total_branches,
                    total_abundance_pruned,
                    total_raycast_pruned,
                    total_math_interruptions,
                    total_boundary_pruned,
                ),
                explored_ranges,
                interrupted_by_signal: false,
            });
        }
        ConnectOutcome::Interrupted => {
            return Ok(WorkerRunOutput {
                telemetry: make_telemetry(
                    total_branches,
                    total_abundance_pruned,
                    total_raycast_pruned,
                    total_math_interruptions,
                    total_boundary_pruned,
                ),
                explored_ranges,
                interrupted_by_signal: true,
            });
        }
        ConnectOutcome::Failed(error) => {
            return Err(WorkerFailure {
                error,
                telemetry: make_telemetry(
                    total_branches,
                    total_abundance_pruned,
                    total_raycast_pruned,
                    total_math_interruptions,
                    total_boundary_pruned,
                ),
                explored_ranges,
            });
        }
    };

    loop {
        if shutdown_flag.load(Ordering::Acquire) {
            let _ = reader.shutdown(std::net::Shutdown::Both);
            return Ok(WorkerRunOutput {
                telemetry: make_telemetry(
                    total_branches,
                    total_abundance_pruned,
                    total_raycast_pruned,
                    total_math_interruptions,
                    total_boundary_pruned,
                ),
                explored_ranges,
                interrupted_by_signal: true,
            });
        }

        // Request work
        let req = Message::RequestWork;
        if let Err(e) = send_message(&stream_mutex, &req) {
            let _ = reader.shutdown(std::net::Shutdown::Both);
            match reconnect_after_transport_error(
                addr,
                cluster_token,
                handshake_config,
                &policy,
                &mut consecutive_failures,
                "Failed to send RequestWork to controller",
                e,
                shutdown_flag,
            ) {
                ConnectOutcome::Connected(new_reader, new_stream_mutex) => {
                    reader = new_reader;
                    stream_mutex = new_stream_mutex;
                    continue;
                }
                ConnectOutcome::ControllerDraining => {
                    return Ok(WorkerRunOutput {
                        telemetry: make_telemetry(
                            total_branches,
                            total_abundance_pruned,
                            total_raycast_pruned,
                            total_math_interruptions,
                            total_boundary_pruned,
                        ),
                        explored_ranges,
                        interrupted_by_signal: false,
                    });
                }
                ConnectOutcome::Interrupted => {
                    return Ok(WorkerRunOutput {
                        telemetry: make_telemetry(
                            total_branches,
                            total_abundance_pruned,
                            total_raycast_pruned,
                            total_math_interruptions,
                            total_boundary_pruned,
                        ),
                        explored_ranges,
                        interrupted_by_signal: true,
                    });
                }
                ConnectOutcome::Failed(error) => {
                    return Err(WorkerFailure {
                        error,
                        telemetry: make_telemetry(
                            total_branches,
                            total_abundance_pruned,
                            total_raycast_pruned,
                            total_math_interruptions,
                            total_boundary_pruned,
                        ),
                        explored_ranges,
                    });
                }
            }
        }

        let msg: Message = match recv_message(&mut reader) {
            Ok(m) => m,
            Err(e) => {
                let _ = reader.shutdown(std::net::Shutdown::Both);
                match reconnect_after_transport_error(
                    addr,
                    cluster_token,
                    handshake_config,
                    &policy,
                    &mut consecutive_failures,
                    "Worker stream error or disconnect",
                    e,
                    shutdown_flag,
                ) {
                    ConnectOutcome::Connected(new_reader, new_stream_mutex) => {
                        reader = new_reader;
                        stream_mutex = new_stream_mutex;
                        continue;
                    }
                    ConnectOutcome::ControllerDraining => {
                        return Ok(WorkerRunOutput {
                            telemetry: make_telemetry(
                                total_branches,
                                total_abundance_pruned,
                                total_raycast_pruned,
                                total_math_interruptions,
                                total_boundary_pruned,
                            ),
                            explored_ranges,
                            interrupted_by_signal: false,
                        });
                    }
                    ConnectOutcome::Interrupted => {
                        return Ok(WorkerRunOutput {
                            telemetry: make_telemetry(
                                total_branches,
                                total_abundance_pruned,
                                total_raycast_pruned,
                                total_math_interruptions,
                                total_boundary_pruned,
                            ),
                            explored_ranges,
                            interrupted_by_signal: true,
                        });
                    }
                    ConnectOutcome::Failed(error) => {
                        return Err(WorkerFailure {
                            error,
                            telemetry: make_telemetry(
                                total_branches,
                                total_abundance_pruned,
                                total_raycast_pruned,
                                total_math_interruptions,
                                total_boundary_pruned,
                            ),
                            explored_ranges,
                        });
                    }
                }
            }
        };

        match msg {
            Message::WorkUnit(Some(assignment)) => {
                let work_unit_id = assignment.work_unit_id;
                let attempt_id = assignment.attempt_id;
                let range_bound = assignment.range;
                if shutdown_flag.load(Ordering::Acquire) {
                    let _ = send_message(
                        &stream_mutex,
                        &Message::ReleaseWork {
                            work_unit_id,
                            attempt_id,
                        },
                    );
                    return Ok(WorkerRunOutput {
                        telemetry: make_telemetry(
                            total_branches,
                            total_abundance_pruned,
                            total_raycast_pruned,
                            total_math_interruptions,
                            total_boundary_pruned,
                        ),
                        explored_ranges,
                        interrupted_by_signal: true,
                    });
                }
                let partition = range_bound.partition;
                let (part_ctx, lazy_cache, backbone) = match partition {
                    crate::obstruction::Mod3Partition::DivisibleBy3 => {
                        (div3_ctx, &div3_lazy_cache, &div3_backbone)
                    }
                    crate::obstruction::Mod3Partition::CoprimeTo3 => {
                        (coprime3_ctx, &coprime3_lazy_cache, &coprime3_backbone)
                    }
                };

                // Clear process-local witness stores at the start of each work unit
                clear_local_witness_stores();

                let mask_len = if !part_ctx.components.is_empty() {
                    backbone.compatibility_matrix[0].len()
                } else {
                    1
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

                let (tx, rx) = crossbeam_channel::unbounded();
                let stream_mutex_reporter = Arc::clone(&stream_mutex);
                let reporter_thread = std::thread::spawn(move || {
                    while let Ok(msg) = rx.recv() {
                        let rep = Message::Event(msg);
                        if send_message(&stream_mutex_reporter, &rep).is_err() {
                            break;
                        }
                    }
                });

                let config = crate::policy::get_safe_config();
                let (trace_tx, trace_thread) = if should_worker_enable_trace(config.enable_trace) {
                    let (trace_tx, trace_rx) = crossbeam_channel::bounded::<crate::trace::TraceEvent>(
                        crate::trace::DEFAULT_TRACE_CAPACITY,
                    );
                    let stream_mutex_trace = Arc::clone(&stream_mutex);
                    let trace_thread = std::thread::spawn(move || {
                        let mut batch: Vec<String> = Vec::new();
                        let mut batch_bytes: usize = 0;
                        let mut seq: u64 = 0;
                        let mut stream_ok = true;

                        for event in trace_rx {
                            if !stream_ok {
                                continue;
                            }
                            if let Ok(line) =
                                crate::trace::serialize_trace_event_to_json_line(&event)
                            {
                                let line_len = line.len() + 4;
                                if !batch.is_empty()
                                    && batch_bytes + line_len > STREAM_CHUNK_TARGET_BYTES
                                {
                                    let msg = Message::TraceChunk {
                                        work_unit_id,
                                        attempt_id,
                                        seq,
                                        lines: std::mem::take(&mut batch),
                                    };
                                    seq += 1;
                                    batch_bytes = 0;
                                    if send_message(&stream_mutex_trace, &msg).is_err() {
                                        stream_ok = false;
                                        continue;
                                    }
                                }
                                batch_bytes += line_len;
                                batch.push(line);
                            }
                        }
                        if stream_ok && !batch.is_empty() {
                            let msg = Message::TraceChunk {
                                work_unit_id,
                                attempt_id,
                                seq,
                                lines: batch,
                            };
                            let _ = send_message(&stream_mutex_trace, &msg);
                        }
                    });
                    (Some(trace_tx), Some(trace_thread))
                } else {
                    (None, None)
                };

                let heartbeat_interval =
                    effective_worker_heartbeat_interval_secs(config.heartbeat_interval_sec);

                let (hb_tx, hb_rx) = crossbeam_channel::unbounded::<()>();
                let stream_mutex_hb = Arc::clone(&stream_mutex);
                let hb_thread = std::thread::spawn(move || {
                    let interval = std::time::Duration::from_secs(heartbeat_interval);
                    loop {
                        match hb_rx.recv_timeout(interval) {
                            Ok(_) | Err(crossbeam_channel::RecvTimeoutError::Disconnected) => break,
                            Err(crossbeam_channel::RecvTimeoutError::Timeout) => {
                                let rep = Message::Heartbeat;
                                if send_message(&stream_mutex_hb, &rep).is_err() {
                                    break;
                                }
                            }
                        }
                    }
                });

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

                let sidecar_guard =
                    crate::sidecar_resolver::ScopedUnresolvedCandidateGuard::begin();
                let trace_sink = trace_tx
                    .as_ref()
                    .cloned()
                    .map(crate::trace::TraceSink::from_sender);

                crate::dfs_tree::explore_prefix_with_shutdown(
                    start_bound,
                    end_bound,
                    &mut prefix,
                    part_ctx.components,
                    stop_threshold,
                    target_min,
                    target_bound,
                    illegal_valuations,
                    part_ctx.suffix_abundance,
                    &count,
                    &pruned_count,
                    &abundance_pruned,
                    &boundary_pruned,
                    &completed_weight_scaled,
                    &math_interruptions,
                    part_ctx.total_weight_scaled,
                    &active_primes,
                    0,
                    part_ctx.sigma_cache,
                    Some(&tx),
                    part_ctx.max_idx_3,
                    part_ctx.max_idx_5,
                    lazy_cache,
                    backbone,
                    trace_sink.as_ref(),
                    work_unit_id,
                    partition,
                    Some(shutdown_flag),
                );
                let unit_sidecar_candidates = sidecar_guard.take();
                drop(trace_sink);
                drop(trace_tx);
                if let Some(trace_thread) = trace_thread {
                    let _ = trace_thread.join();
                }

                drop(tx);
                let _ = reporter_thread.join();

                drop(hb_tx);
                let _ = hb_thread.join();

                if shutdown_flag.load(Ordering::Acquire) {
                    clear_local_witness_stores();
                    total_branches += count.load(Ordering::Relaxed);
                    total_abundance_pruned += abundance_pruned.load(Ordering::Relaxed);
                    total_raycast_pruned += pruned_count.load(Ordering::Relaxed);
                    total_boundary_pruned += boundary_pruned.load(Ordering::Relaxed);
                    let _ = send_message(
                        &stream_mutex,
                        &Message::ReleaseWork {
                            work_unit_id,
                            attempt_id,
                        },
                    );
                    let _ = reader.shutdown(std::net::Shutdown::Both);
                    drop(reader);
                    drop(stream_mutex);
                    return Ok(WorkerRunOutput {
                        telemetry: make_telemetry(
                            total_branches,
                            total_abundance_pruned,
                            total_raycast_pruned,
                            total_math_interruptions,
                            total_boundary_pruned,
                        ),
                        explored_ranges,
                        interrupted_by_signal: true,
                    });
                }

                // Collect witnesses generated during this work unit
                #[cfg(feature = "lattice")]
                let unit_lattice_witnesses: Vec<serde_json::Value> =
                    crate::lattice::get_lattice_witnesses()
                        .into_iter()
                        .filter_map(|w| serde_json::to_value(w).ok())
                        .collect();
                #[cfg(not(feature = "lattice"))]
                let unit_lattice_witnesses: Vec<serde_json::Value> = Vec::new();

                let unit_compositeness_witnesses = crate::math_utils::get_compositeness_witnesses();

                clear_local_witness_stores();

                // Report back
                total_branches += count.load(Ordering::Relaxed);
                total_abundance_pruned += abundance_pruned.load(Ordering::Relaxed);
                total_raycast_pruned += pruned_count.load(Ordering::Relaxed);
                let unit_math_interruptions = math_interruptions.load(Ordering::Relaxed);
                total_math_interruptions += unit_math_interruptions;
                total_boundary_pruned += boundary_pruned.load(Ordering::Relaxed);

                if unit_math_interruptions == 0 {
                    if let Err(e) = stream_witnesses_in_batches(
                        &stream_mutex,
                        work_unit_id,
                        attempt_id,
                        unit_lattice_witnesses,
                        unit_compositeness_witnesses,
                    ) {
                        let _ = reader.shutdown(std::net::Shutdown::Both);
                        match reconnect_after_transport_error(
                            addr,
                            cluster_token,
                            handshake_config,
                            &policy,
                            &mut consecutive_failures,
                            "Failed to send witness batch to controller",
                            e,
                            shutdown_flag,
                        ) {
                            ConnectOutcome::Connected(new_reader, new_stream_mutex) => {
                                reader = new_reader;
                                stream_mutex = new_stream_mutex;
                                continue;
                            }
                            ConnectOutcome::ControllerDraining => {
                                return Ok(WorkerRunOutput {
                                    telemetry: make_telemetry(
                                        total_branches,
                                        total_abundance_pruned,
                                        total_raycast_pruned,
                                        total_math_interruptions,
                                        total_boundary_pruned,
                                    ),
                                    explored_ranges,
                                    interrupted_by_signal: false,
                                });
                            }
                            ConnectOutcome::Interrupted => {
                                return Ok(WorkerRunOutput {
                                    telemetry: make_telemetry(
                                        total_branches,
                                        total_abundance_pruned,
                                        total_raycast_pruned,
                                        total_math_interruptions,
                                        total_boundary_pruned,
                                    ),
                                    explored_ranges,
                                    interrupted_by_signal: true,
                                });
                            }
                            ConnectOutcome::Failed(error) => {
                                return Err(WorkerFailure {
                                    error,
                                    telemetry: make_telemetry(
                                        total_branches,
                                        total_abundance_pruned,
                                        total_raycast_pruned,
                                        total_math_interruptions,
                                        total_boundary_pruned,
                                    ),
                                    explored_ranges,
                                });
                            }
                        }
                    }
                    if let Err(e) = stream_sidecar_candidates_in_batches(
                        &stream_mutex,
                        work_unit_id,
                        attempt_id,
                        unit_sidecar_candidates,
                    ) {
                        let _ = reader.shutdown(std::net::Shutdown::Both);
                        match reconnect_after_transport_error(
                            addr,
                            cluster_token,
                            handshake_config,
                            &policy,
                            &mut consecutive_failures,
                            "Failed to send sidecar batch to controller",
                            e,
                            shutdown_flag,
                        ) {
                            ConnectOutcome::Connected(new_reader, new_stream_mutex) => {
                                reader = new_reader;
                                stream_mutex = new_stream_mutex;
                                continue;
                            }
                            ConnectOutcome::ControllerDraining => {
                                return Ok(WorkerRunOutput {
                                    telemetry: make_telemetry(
                                        total_branches,
                                        total_abundance_pruned,
                                        total_raycast_pruned,
                                        total_math_interruptions,
                                        total_boundary_pruned,
                                    ),
                                    explored_ranges,
                                    interrupted_by_signal: false,
                                });
                            }
                            ConnectOutcome::Interrupted => {
                                return Ok(WorkerRunOutput {
                                    telemetry: make_telemetry(
                                        total_branches,
                                        total_abundance_pruned,
                                        total_raycast_pruned,
                                        total_math_interruptions,
                                        total_boundary_pruned,
                                    ),
                                    explored_ranges,
                                    interrupted_by_signal: true,
                                });
                            }
                            ConnectOutcome::Failed(error) => {
                                return Err(WorkerFailure {
                                    error,
                                    telemetry: make_telemetry(
                                        total_branches,
                                        total_abundance_pruned,
                                        total_raycast_pruned,
                                        total_math_interruptions,
                                        total_boundary_pruned,
                                    ),
                                    explored_ranges,
                                });
                            }
                        }
                    }
                }

                let rep = if unit_math_interruptions == 0 {
                    Message::Event(crate::events::SearchEvent::DFSComplete {
                        total_branches: count.into_inner(),
                        ap: abundance_pruned.into_inner(),
                        rp: pruned_count.into_inner(),
                        bp: boundary_pruned.into_inner(),
                        math_interruptions: 0,
                        range: range_bound.clone(),
                    })
                } else {
                    eprintln!(
                        "Work unit interrupted due to {} mathematical evaluation error(s); range completion aborted.",
                        unit_math_interruptions
                    );
                    Message::Event(crate::events::SearchEvent::DFSInterrupted {
                        total_branches: count.into_inner(),
                        ap: abundance_pruned.into_inner(),
                        rp: pruned_count.into_inner(),
                        bp: boundary_pruned.into_inner(),
                        math_interruptions: unit_math_interruptions,
                        error_metadata: format!(
                            "Work unit interrupted due to {} mathematical evaluation error(s)",
                            unit_math_interruptions
                        ),
                        range: range_bound.clone(),
                    })
                };
                if let Err(e) = send_message(&stream_mutex, &rep) {
                    let _ = reader.shutdown(std::net::Shutdown::Both);
                    match reconnect_after_transport_error(
                        addr,
                        cluster_token,
                        handshake_config,
                        &policy,
                        &mut consecutive_failures,
                        "Failed to send event to controller",
                        e,
                        shutdown_flag,
                    ) {
                        ConnectOutcome::Connected(new_reader, new_stream_mutex) => {
                            reader = new_reader;
                            stream_mutex = new_stream_mutex;
                            continue;
                        }
                        ConnectOutcome::ControllerDraining => {
                            return Ok(WorkerRunOutput {
                                telemetry: make_telemetry(
                                    total_branches,
                                    total_abundance_pruned,
                                    total_raycast_pruned,
                                    total_math_interruptions,
                                    total_boundary_pruned,
                                ),
                                explored_ranges,
                                interrupted_by_signal: false,
                            });
                        }
                        ConnectOutcome::Interrupted => {
                            return Ok(WorkerRunOutput {
                                telemetry: make_telemetry(
                                    total_branches,
                                    total_abundance_pruned,
                                    total_raycast_pruned,
                                    total_math_interruptions,
                                    total_boundary_pruned,
                                ),
                                explored_ranges,
                                interrupted_by_signal: true,
                            });
                        }
                        ConnectOutcome::Failed(error) => {
                            return Err(WorkerFailure {
                                error,
                                telemetry: make_telemetry(
                                    total_branches,
                                    total_abundance_pruned,
                                    total_raycast_pruned,
                                    total_math_interruptions,
                                    total_boundary_pruned,
                                ),
                                explored_ranges,
                            });
                        }
                    }
                }

                if unit_math_interruptions == 0 {
                    explored_ranges.push(range_bound);
                }
                consecutive_failures = 0;
            }
            Message::WorkUnit(None) => {
                println!("No more work. Worker exiting.");
                return Ok(WorkerRunOutput {
                    telemetry: make_telemetry(
                        total_branches,
                        total_abundance_pruned,
                        total_raycast_pruned,
                        total_math_interruptions,
                        total_boundary_pruned,
                    ),
                    explored_ranges,
                    interrupted_by_signal: false,
                });
            }
            _ => {}
        }
    }
}
