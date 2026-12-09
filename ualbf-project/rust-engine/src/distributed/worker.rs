use crate::math::factorization::CompositenessWitness;
use crate::math_utils::SigmaCache;
use crate::schema_generated::Prefix;
use crate::types::{Int, PrimePower, Uint, UintExt};
use std::cell::RefCell;
use std::net::TcpStream;
use std::rc::Rc;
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

pub(super) struct InlineTraceBuffer {
    lines: Vec<String>,
    batch_bytes: usize,
    seq: u64,
    stream_ok: bool,
    last_error: Option<std::io::Error>,
    work_unit_id: usize,
    attempt_id: u64,
    stream_mutex: Option<Arc<Mutex<TcpStream>>>,
}

impl InlineTraceBuffer {
    pub(super) fn new() -> Self {
        Self {
            lines: Vec::new(),
            batch_bytes: 0,
            seq: 0,
            stream_ok: true,
            last_error: None,
            work_unit_id: 0,
            attempt_id: 0,
            stream_mutex: None,
        }
    }

    pub(super) fn begin_unit(
        &mut self,
        work_unit_id: usize,
        attempt_id: u64,
        stream_mutex: Arc<Mutex<TcpStream>>,
    ) {
        self.lines.clear();
        self.batch_bytes = 0;
        self.seq = 0;
        self.stream_ok = true;
        self.last_error = None;
        self.work_unit_id = work_unit_id;
        self.attempt_id = attempt_id;
        self.stream_mutex = Some(stream_mutex);
    }

    fn send_current_batch(&mut self) -> bool {
        if !self.stream_ok || self.lines.is_empty() {
            self.lines.clear();
            self.batch_bytes = 0;
            return self.stream_ok;
        }
        let Some(stream_mutex) = self.stream_mutex.as_ref() else {
            self.lines.clear();
            self.batch_bytes = 0;
            self.stream_ok = false;
            if self.last_error.is_none() {
                self.last_error = Some(std::io::Error::new(
                    std::io::ErrorKind::NotConnected,
                    "Trace stream not initialized for work unit",
                ));
            }
            return false;
        };
        let msg = Message::TraceChunk {
            work_unit_id: self.work_unit_id,
            attempt_id: self.attempt_id,
            seq: self.seq,
            lines: std::mem::take(&mut self.lines),
        };
        let send_res = send_message(stream_mutex, &msg);
        if let Message::TraceChunk { mut lines, .. } = msg {
            lines.clear();
            self.lines = lines;
        }
        self.seq += 1;
        self.batch_bytes = 0;
        if let Err(e) = send_res {
            self.stream_ok = false;
            if self.last_error.is_none() {
                self.last_error = Some(e);
            }
            return false;
        }
        true
    }

    pub(super) fn push_line(&mut self, line: String) {
        if !self.stream_ok {
            return;
        }
        let line_len = line.len() + 4;
        if !self.lines.is_empty()
            && self.batch_bytes + line_len > STREAM_CHUNK_TARGET_BYTES
            && !self.send_current_batch()
        {
            return;
        }
        self.batch_bytes += line_len;
        self.lines.push(line);
    }

    pub(super) fn finish_unit(&mut self, flush_to_controller: bool) -> std::io::Result<()> {
        if flush_to_controller && self.stream_ok {
            let _ = self.send_current_batch();
        }
        self.lines.clear();
        self.batch_bytes = 0;
        self.stream_mutex = None;
        if flush_to_controller && !self.stream_ok {
            let err = self.last_error.take().unwrap_or_else(|| {
                std::io::Error::new(
                    std::io::ErrorKind::BrokenPipe,
                    "Trace stream transport failed during work unit",
                )
            });
            return Err(err);
        }
        self.last_error = None;
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn capacity(&self) -> usize {
        self.lines.capacity()
    }

    #[cfg(test)]
    pub(super) fn is_stream_ok(&self) -> bool {
        self.stream_ok
    }
}

enum WorkerIoCommand {
    UnitStart,
    FlushUnit(crossbeam_channel::Sender<()>),
    Shutdown,
}

pub(super) struct WorkerConnectionSession {
    event_tx: Option<crossbeam_channel::Sender<crate::events::SearchEvent>>,
    cmd_tx: Option<crossbeam_channel::Sender<WorkerIoCommand>>,
    handle: Option<thread::JoinHandle<()>>,
}

impl WorkerConnectionSession {
    pub(super) fn spawn(stream_mutex: Arc<Mutex<TcpStream>>, heartbeat_interval: Duration) -> Self {
        let (event_tx, event_rx) = crossbeam_channel::unbounded::<crate::events::SearchEvent>();
        let (cmd_tx, cmd_rx) = crossbeam_channel::unbounded::<WorkerIoCommand>();

        let handle = thread::spawn(move || {
            let mut unit_active = false;
            let mut stream_ok = true;
            let mut next_heartbeat = Instant::now() + heartbeat_interval;

            let forward_event = |ev: crate::events::SearchEvent, stream_ok: &mut bool| {
                if *stream_ok {
                    let rep = Message::Event(ev);
                    if send_message(&stream_mutex, &rep).is_err() {
                        *stream_ok = false;
                    }
                }
            };

            loop {
                if unit_active && stream_ok {
                    let remaining = next_heartbeat.saturating_duration_since(Instant::now());
                    crossbeam_channel::select! {
                        recv(event_rx) -> res => {
                            match res {
                                Ok(ev) => {
                                    forward_event(ev, &mut stream_ok);
                                    if stream_ok && Instant::now() >= next_heartbeat {
                                        if send_message(&stream_mutex, &Message::Heartbeat).is_err() {
                                            stream_ok = false;
                                        }
                                        next_heartbeat = Instant::now() + heartbeat_interval;
                                    }
                                }
                                Err(_) => break,
                            }
                        }
                        recv(cmd_rx) -> res => {
                            match res {
                                Ok(WorkerIoCommand::UnitStart) => {
                                    unit_active = true;
                                    next_heartbeat = Instant::now() + heartbeat_interval;
                                }
                                Ok(WorkerIoCommand::FlushUnit(ack_tx)) => {
                                    while let Ok(ev) = event_rx.try_recv() {
                                        forward_event(ev, &mut stream_ok);
                                    }
                                    unit_active = false;
                                    let _ = ack_tx.send(());
                                }
                                Ok(WorkerIoCommand::Shutdown) | Err(_) => {
                                    while let Ok(ev) = event_rx.try_recv() {
                                        forward_event(ev, &mut stream_ok);
                                    }
                                    break;
                                }
                            }
                        }
                        default(remaining) => {
                            if send_message(&stream_mutex, &Message::Heartbeat).is_err() {
                                stream_ok = false;
                            }
                            next_heartbeat = Instant::now() + heartbeat_interval;
                        }
                    }
                } else {
                    crossbeam_channel::select! {
                        recv(event_rx) -> res => {
                            match res {
                                Ok(ev) => forward_event(ev, &mut stream_ok),
                                Err(_) => break,
                            }
                        }
                        recv(cmd_rx) -> res => {
                            match res {
                                Ok(WorkerIoCommand::UnitStart) => {
                                    unit_active = true;
                                    next_heartbeat = Instant::now() + heartbeat_interval;
                                }
                                Ok(WorkerIoCommand::FlushUnit(ack_tx)) => {
                                    while let Ok(ev) = event_rx.try_recv() {
                                        forward_event(ev, &mut stream_ok);
                                    }
                                    unit_active = false;
                                    let _ = ack_tx.send(());
                                }
                                Ok(WorkerIoCommand::Shutdown) | Err(_) => {
                                    while let Ok(ev) = event_rx.try_recv() {
                                        forward_event(ev, &mut stream_ok);
                                    }
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        });

        Self {
            event_tx: Some(event_tx),
            cmd_tx: Some(cmd_tx),
            handle: Some(handle),
        }
    }

    pub(super) fn event_sender(&self) -> &crossbeam_channel::Sender<crate::events::SearchEvent> {
        self.event_tx
            .as_ref()
            .expect("WorkerConnectionSession event_tx must remain active until drop")
    }

    pub(super) fn begin_unit(&self) {
        if let Some(cmd_tx) = &self.cmd_tx {
            let _ = cmd_tx.send(WorkerIoCommand::UnitStart);
        }
    }

    pub(super) fn flush_unit(&self) {
        if let Some(cmd_tx) = &self.cmd_tx {
            let (ack_tx, ack_rx) = crossbeam_channel::bounded::<()>(1);
            if cmd_tx.send(WorkerIoCommand::FlushUnit(ack_tx)).is_ok() {
                let _ = ack_rx.recv();
            }
        }
    }

    pub(super) fn stop_and_join(&mut self) {
        if let Some(cmd_tx) = self.cmd_tx.take() {
            let _ = cmd_tx.send(WorkerIoCommand::Shutdown);
        }
        self.event_tx.take();
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}

impl Drop for WorkerConnectionSession {
    fn drop(&mut self) {
        self.stop_and_join();
    }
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

    let config = crate::policy::get_safe_config();
    let heartbeat_interval = Duration::from_secs(effective_worker_heartbeat_interval_secs(
        config.heartbeat_interval_sec,
    ));
    let trace_buffer = Rc::new(RefCell::new(InlineTraceBuffer::new()));
    let trace_sink = if should_worker_enable_trace(config.enable_trace) {
        let trace_buf_cb = Rc::clone(&trace_buffer);
        Some(crate::trace::TraceSink::from_line_callback(move |line| {
            trace_buf_cb.borrow_mut().push_line(line);
            Ok(())
        }))
    } else {
        None
    };

    let mut session = Some(WorkerConnectionSession::spawn(
        Arc::clone(&stream_mutex),
        heartbeat_interval,
    ));

    loop {
        if shutdown_flag.load(Ordering::Acquire) {
            let _ = reader.shutdown(std::net::Shutdown::Both);
            session.take();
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
            session.take();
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
                    session = Some(WorkerConnectionSession::spawn(
                        Arc::clone(&stream_mutex),
                        heartbeat_interval,
                    ));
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
                session.take();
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
                        session = Some(WorkerConnectionSession::spawn(
                            Arc::clone(&stream_mutex),
                            heartbeat_interval,
                        ));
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
                    let _ = reader.shutdown(std::net::Shutdown::Both);
                    session.take();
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
                if trace_sink.is_some() {
                    trace_buffer.borrow_mut().begin_unit(
                        work_unit_id,
                        attempt_id,
                        Arc::clone(&stream_mutex),
                    );
                }
                if let Some(s) = session.as_ref() {
                    s.begin_unit();
                }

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
                    session.as_ref().map(|s| s.event_sender()),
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
                let interrupted = shutdown_flag.load(Ordering::Acquire);
                let trace_flush_result = if trace_sink.is_some() {
                    trace_buffer.borrow_mut().finish_unit(!interrupted)
                } else {
                    Ok(())
                };
                if let Some(s) = session.as_ref() {
                    s.flush_unit();
                }

                if interrupted {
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
                    session.take();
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

                if let Err(e) = trace_flush_result {
                    let _ = reader.shutdown(std::net::Shutdown::Both);
                    session.take();
                    match reconnect_after_transport_error(
                        addr,
                        cluster_token,
                        handshake_config,
                        &policy,
                        &mut consecutive_failures,
                        "Failed to stream trace chunks to controller",
                        e,
                        shutdown_flag,
                    ) {
                        ConnectOutcome::Connected(new_reader, new_stream_mutex) => {
                            reader = new_reader;
                            stream_mutex = new_stream_mutex;
                            session = Some(WorkerConnectionSession::spawn(
                                Arc::clone(&stream_mutex),
                                heartbeat_interval,
                            ));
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
                        session.take();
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
                                session = Some(WorkerConnectionSession::spawn(
                                    Arc::clone(&stream_mutex),
                                    heartbeat_interval,
                                ));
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
                        session.take();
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
                                session = Some(WorkerConnectionSession::spawn(
                                    Arc::clone(&stream_mutex),
                                    heartbeat_interval,
                                ));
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
                    session.take();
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
                            session = Some(WorkerConnectionSession::spawn(
                                Arc::clone(&stream_mutex),
                                heartbeat_interval,
                            ));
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
                session.take();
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
