use crate::math::factorization::CompositenessWitness;
use crate::math_utils::SigmaCache;
use crate::schema_generated::Prefix;
use crate::types::{Int, PrimePower, Uint};
use std::cell::RefCell;
use std::net::TcpStream;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use std::thread;
use std::time::{Duration, Instant};

use super::batching::{encode_sidecar_batches_with, encode_witness_batches_with};
use super::protocol::{
    perform_worker_handshake, recv_message, send_framed_payload, send_message, HandshakeConfig,
    Message, ReconnectPolicy, ShardChildTask, ShardWorkAssignment, WorkerError, WorkerFailure,
    WorkerRunOutput, WorkerRunResult, SHARD_JSON_CHUNK_BYTES, STREAM_CHUNK_TARGET_BYTES,
};
use super::RangeWorkUnit;

pub(super) fn stream_witnesses_in_batches(
    stream_mutex: &Arc<Mutex<TcpStream>>,
    work_unit_id: usize,
    attempt_id: u64,
    lattice_witnesses: Vec<serde_json::Value>,
    compositeness_witnesses: Vec<CompositenessWitness>,
) -> std::io::Result<()> {
    encode_witness_batches_with(
        work_unit_id,
        attempt_id,
        &lattice_witnesses,
        &compositeness_witnesses,
        STREAM_CHUNK_TARGET_BYTES,
        |payload| send_framed_payload(stream_mutex, payload),
    )
}

pub(super) fn stream_sidecar_candidates_in_batches(
    stream_mutex: &Arc<Mutex<TcpStream>>,
    work_unit_id: usize,
    attempt_id: u64,
    candidates: Vec<crate::sidecar_resolver::UnresolvedCandidateRecord>,
) -> std::io::Result<()> {
    encode_sidecar_batches_with(
        work_unit_id,
        attempt_id,
        &candidates,
        STREAM_CHUNK_TARGET_BYTES,
        |payload| send_framed_payload(stream_mutex, payload),
    )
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

fn sleep_interruptible_or_done(
    duration: Duration,
    shutdown_flag: &AtomicBool,
    no_more_work: Option<&AtomicBool>,
) -> bool {
    let deadline = Instant::now() + duration;
    while !shutdown_flag.load(Ordering::Acquire) {
        if no_more_work.is_some_and(|flag| flag.load(Ordering::Acquire)) {
            return true;
        }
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

fn connect_and_handshake_with_backoff_and_done(
    addr: &str,
    cluster_token: &str,
    handshake_config: &HandshakeConfig,
    policy: &ReconnectPolicy,
    consecutive_failures: &mut u32,
    shutdown_flag: &AtomicBool,
    no_more_work: Option<&AtomicBool>,
) -> ConnectOutcome {
    let max_attempts = policy.max_consecutive_failures.max(1);
    loop {
        if shutdown_flag.load(Ordering::Acquire) {
            return ConnectOutcome::Interrupted;
        }
        if no_more_work.is_some_and(|flag| flag.load(Ordering::Acquire)) {
            return ConnectOutcome::ControllerDraining;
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
                            if let Some(flag) = no_more_work {
                                flag.store(true, Ordering::Release);
                            }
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
        if no_more_work.is_some_and(|flag| flag.load(Ordering::Acquire)) {
            return ConnectOutcome::ControllerDraining;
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
        if sleep_interruptible_or_done(delay, shutdown_flag, no_more_work) {
            if shutdown_flag.load(Ordering::Acquire) {
                return ConnectOutcome::Interrupted;
            }
            return ConnectOutcome::ControllerDraining;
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
    no_more_work: Option<&AtomicBool>,
) -> ConnectOutcome {
    clear_local_witness_stores();
    if shutdown_flag.load(Ordering::Acquire) {
        return ConnectOutcome::Interrupted;
    }
    if no_more_work.is_some_and(|flag| flag.load(Ordering::Acquire)) {
        return ConnectOutcome::ControllerDraining;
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
    if sleep_interruptible_or_done(delay, shutdown_flag, no_more_work) {
        if shutdown_flag.load(Ordering::Acquire) {
            return ConnectOutcome::Interrupted;
        }
        return ConnectOutcome::ControllerDraining;
    }
    let outcome = connect_and_handshake_with_backoff_and_done(
        addr,
        cluster_token,
        handshake_config,
        policy,
        consecutive_failures,
        shutdown_flag,
        no_more_work,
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

struct WorkerTotals {
    total_branches: usize,
    total_abundance_pruned: usize,
    total_raycast_pruned: usize,
    total_math_interruptions: usize,
    total_boundary_pruned: usize,
    explored_ranges: Vec<RangeWorkUnit>,
}

impl WorkerTotals {
    fn new() -> Self {
        Self {
            total_branches: 0,
            total_abundance_pruned: 0,
            total_raycast_pruned: 0,
            total_math_interruptions: 0,
            total_boundary_pruned: 0,
            explored_ranges: Vec::new(),
        }
    }

    fn into_ok(self, interrupted_by_signal: bool) -> WorkerRunResult {
        Ok(WorkerRunOutput {
            telemetry: crate::dfs_tree::DfsTelemetry {
                total_branches: self.total_branches,
                abundance_pruned: self.total_abundance_pruned,
                raycast_pruned: self.total_raycast_pruned,
                search_space_density: 0.0,
                math_interruptions: self.total_math_interruptions,
                boundary_pruned: self.total_boundary_pruned,
            },
            explored_ranges: self.explored_ranges,
            interrupted_by_signal,
        })
    }

    fn into_err(self, error: WorkerError) -> WorkerRunResult {
        Err(WorkerFailure {
            error,
            telemetry: crate::dfs_tree::DfsTelemetry {
                total_branches: self.total_branches,
                abundance_pruned: self.total_abundance_pruned,
                raycast_pruned: self.total_raycast_pruned,
                search_space_density: 0.0,
                math_interruptions: self.total_math_interruptions,
                boundary_pruned: self.total_boundary_pruned,
            },
            explored_ranges: self.explored_ranges,
        })
    }
}

enum ReconnectStep {
    Reconnected(TcpStream, Arc<Mutex<TcpStream>>),
    Exit(WorkerRunResult),
}

fn resolve_connect_outcome(outcome: ConnectOutcome, totals: WorkerTotals) -> ReconnectStep {
    match outcome {
        ConnectOutcome::Connected(reader, stream_mutex) => {
            ReconnectStep::Reconnected(reader, stream_mutex)
        }
        ConnectOutcome::ControllerDraining => ReconnectStep::Exit(totals.into_ok(false)),
        ConnectOutcome::Interrupted => ReconnectStep::Exit(totals.into_ok(true)),
        ConnectOutcome::Failed(error) => ReconnectStep::Exit(totals.into_err(error)),
    }
}

struct ExecutedUnitResult {
    branches: usize,
    abundance_pruned: usize,
    raycast_pruned: usize,
    boundary_pruned: usize,
    math_interruptions: usize,
    interrupted_by_signal: bool,
    trace_flush_result: std::io::Result<()>,
    lattice_witnesses: Vec<serde_json::Value>,
    compositeness_witnesses: Vec<crate::math::factorization::CompositenessWitness>,
    sidecar_candidates: Vec<crate::sidecar_resolver::UnresolvedCandidateRecord>,
}

pub(super) struct ActivePartitionBackbone {
    pub(super) partition: crate::obstruction::Mod3Partition,
    pub(super) lazy_cache: crate::backbone::LazyFactorCache,
    pub(super) backbone: Arc<crate::backbone::SearchBackbone>,
    pub(super) mask_len: usize,
}

/// Returns the cached `SearchBackbone` for `partition`, or drops the prior partition's
/// backbone before allocating the next so at most one partition resides in RAM at a time.
pub(super) fn get_or_load_partition_backbone(
    active_backbone: &RwLock<Option<ActivePartitionBackbone>>,
    partition: crate::obstruction::Mod3Partition,
    components: &[PrimePower],
) -> (
    crate::backbone::LazyFactorCache,
    Arc<crate::backbone::SearchBackbone>,
    usize,
) {
    let fast_hit = {
        let guard = active_backbone.read().unwrap_or_else(|e| e.into_inner());
        guard
            .as_ref()
            .filter(|slot| slot.partition == partition)
            .map(|slot| {
                (
                    Arc::clone(&slot.lazy_cache),
                    Arc::clone(&slot.backbone),
                    slot.mask_len,
                )
            })
    };
    if let Some(hit) = fast_hit {
        return hit;
    }

    let mut guard = active_backbone.write().unwrap_or_else(|e| e.into_inner());
    let needs_build = guard
        .as_ref()
        .is_none_or(|slot| slot.partition != partition);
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
            partition,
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

#[allow(clippy::too_many_arguments)]
fn execute_worker_assignment(
    work_unit_id: usize,
    attempt_id: u64,
    range_bound: &RangeWorkUnit,
    part_ctx: &PartitionWorkerContext<'_>,
    lazy_cache: &crate::backbone::LazyFactorCache,
    backbone: &Arc<crate::backbone::SearchBackbone>,
    mask_len: usize,
    active_primes: &Arc<[std::sync::atomic::AtomicU64]>,
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    stream_mutex: &Arc<Mutex<TcpStream>>,
    trace_buffer: &Rc<RefCell<InlineTraceBuffer>>,
    trace_sink: Option<&crate::trace::TraceSink>,
    session: Option<&WorkerConnectionSession>,
    shutdown_flag: &AtomicBool,
) -> ExecutedUnitResult {
    let mut prefix = Prefix::root(mask_len);

    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let boundary_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);

    let start_bound =
        (!range_bound.start_bound.is_empty()).then_some(range_bound.start_bound.as_slice());
    let end_bound = (!range_bound.end_bound.is_empty()).then_some(range_bound.end_bound.as_slice());

    let comp_guard = crate::math::factorization::ScopedCompositenessWitnessGuard::begin();
    let sidecar_guard = crate::sidecar_resolver::ScopedUnresolvedCandidateGuard::begin();
    #[cfg(feature = "lattice")]
    let lattice_guard = crate::lattice::ScopedLatticeWitnessGuard::begin();

    if trace_sink.is_some() {
        trace_buffer
            .borrow_mut()
            .begin_unit(work_unit_id, attempt_id, Arc::clone(stream_mutex));
    }
    if let Some(s) = session {
        s.begin_unit();
    }

    crate::dfs_tree::explore_prefix_with_shutdown(crate::dfs_tree::ExploreParams {
        start_bound,
        end_bound,
        curr: &mut prefix,
        components: part_ctx.components,
        stop_threshold,
        target_min,
        target_bound,
        illegal_valuations,
        suffix_abundance: part_ctx.suffix_abundance,
        count: &count,
        pruned_count: &pruned_count,
        abundance_pruned: &abundance_pruned,
        boundary_pruned: &boundary_pruned,
        completed_weight_scaled: &completed_weight_scaled,
        math_interruptions: &math_interruptions,
        total_weight_scaled: part_ctx.total_weight_scaled,
        active_primes,
        sigma_cache: part_ctx.sigma_cache,
        reporter: session.map(|s| s.event_sender()),
        max_idx_3: part_ctx.max_idx_3,
        max_idx_5: part_ctx.max_idx_5,
        lazy_cache,
        backbone,
        trace_sink,
        work_unit_id,
        partition: range_bound.partition,
        shutdown_flag: Some(shutdown_flag),
    });
    let sidecar_candidates = sidecar_guard.take();
    let compositeness_witnesses = comp_guard.take();
    #[cfg(feature = "lattice")]
    let lattice_witnesses: Vec<serde_json::Value> = lattice_guard
        .take()
        .into_iter()
        .filter_map(|w| serde_json::to_value(w).ok())
        .collect();
    #[cfg(not(feature = "lattice"))]
    let lattice_witnesses: Vec<serde_json::Value> = Vec::new();

    let interrupted_by_signal = shutdown_flag.load(Ordering::Acquire);
    let trace_flush_result = if trace_sink.is_some() {
        trace_buffer
            .borrow_mut()
            .finish_unit(!interrupted_by_signal)
    } else {
        Ok(())
    };
    if let Some(s) = session {
        s.flush_unit();
    }

    if interrupted_by_signal {
        return ExecutedUnitResult {
            branches: count.into_inner(),
            abundance_pruned: abundance_pruned.into_inner(),
            raycast_pruned: pruned_count.into_inner(),
            boundary_pruned: boundary_pruned.into_inner(),
            math_interruptions: 0,
            interrupted_by_signal: true,
            trace_flush_result: Ok(()),
            lattice_witnesses: Vec::new(),
            compositeness_witnesses: Vec::new(),
            sidecar_candidates: Vec::new(),
        };
    }

    ExecutedUnitResult {
        branches: count.into_inner(),
        abundance_pruned: abundance_pruned.into_inner(),
        raycast_pruned: pruned_count.into_inner(),
        boundary_pruned: boundary_pruned.into_inner(),
        math_interruptions: math_interruptions.into_inner(),
        interrupted_by_signal: false,
        trace_flush_result,
        lattice_witnesses,
        compositeness_witnesses,
        sidecar_candidates,
    }
}

fn send_worker_unit_completion(
    stream_mutex: &Arc<Mutex<TcpStream>>,
    work_unit_id: usize,
    attempt_id: u64,
    range_bound: &RangeWorkUnit,
    unit_res: ExecutedUnitResult,
) -> Result<(), (&'static str, std::io::Error)> {
    if unit_res.math_interruptions == 0 {
        stream_witnesses_in_batches(
            stream_mutex,
            work_unit_id,
            attempt_id,
            unit_res.lattice_witnesses,
            unit_res.compositeness_witnesses,
        )
        .map_err(|e| ("Failed to send witness batch to controller", e))?;

        stream_sidecar_candidates_in_batches(
            stream_mutex,
            work_unit_id,
            attempt_id,
            unit_res.sidecar_candidates,
        )
        .map_err(|e| ("Failed to send sidecar batch to controller", e))?;
    }

    let rep = if unit_res.math_interruptions == 0 {
        Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: unit_res.branches,
            ap: unit_res.abundance_pruned,
            rp: unit_res.raycast_pruned,
            bp: unit_res.boundary_pruned,
            math_interruptions: 0,
            range: range_bound.clone(),
        })
    } else {
        eprintln!(
            "Work unit interrupted due to {} mathematical evaluation error(s); range completion aborted.",
            unit_res.math_interruptions
        );
        Message::Event(crate::events::SearchEvent::DFSInterrupted {
            total_branches: unit_res.branches,
            ap: unit_res.abundance_pruned,
            rp: unit_res.raycast_pruned,
            bp: unit_res.boundary_pruned,
            math_interruptions: unit_res.math_interruptions,
            error_metadata: format!(
                "Work unit interrupted due to {} mathematical evaluation error(s)",
                unit_res.math_interruptions
            ),
            range: range_bound.clone(),
        })
    };

    send_message(stream_mutex, &rep).map_err(|e| ("Failed to send event to controller", e))
}

#[allow(clippy::too_many_arguments)]
fn stream_shard_json_and_complete(
    stream_mutex: &Arc<Mutex<TcpStream>>,
    assignment: &ShardWorkAssignment,
    json_bytes: Vec<u8>,
    sha256: String,
    children: Vec<ShardChildTask>,
    nodes_visited: u64,
    leaves_pruned: u64,
    eliminated_branches: u64,
) -> std::io::Result<()> {
    let total_bytes = json_bytes.len() as u64;
    let json_str = String::from_utf8(json_bytes).map_err(|e| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            format!("Shard JSON is not valid UTF-8: {}", e),
        )
    })?;
    let mut chunks: Vec<&str> = Vec::new();
    let mut offset = 0usize;
    while offset < json_str.len() {
        let mut end = (offset + SHARD_JSON_CHUNK_BYTES).min(json_str.len());
        while end < json_str.len() && !json_str.is_char_boundary(end) {
            end -= 1;
        }
        chunks.push(&json_str[offset..end]);
        offset = end;
    }
    let total_chunks = chunks.len() as u64;
    for (seq, chunk) in chunks.into_iter().enumerate() {
        send_message(
            stream_mutex,
            &Message::ShardJsonChunk {
                work_unit_id: assignment.work_unit_id,
                attempt_id: assignment.attempt_id,
                shard_id: assignment.shard_id.clone(),
                seq: seq as u64,
                total_chunks,
                data: chunk.to_string(),
            },
        )?;
    }
    send_message(
        stream_mutex,
        &Message::ShardCompleted {
            work_unit_id: assignment.work_unit_id,
            attempt_id: assignment.attempt_id,
            shard_id: assignment.shard_id.clone(),
            sha256,
            total_bytes,
            children,
            nodes_visited,
            leaves_pruned,
            eliminated_branches,
        },
    )
}

#[allow(clippy::too_many_arguments)]
fn reconnect_worker_session(
    reader: &mut TcpStream,
    stream_mutex: &mut Arc<Mutex<TcpStream>>,
    session: &mut Option<WorkerConnectionSession>,
    heartbeat_interval: Duration,
    addr: &str,
    cluster_token: &str,
    handshake_config: &HandshakeConfig,
    policy: &ReconnectPolicy,
    consecutive_failures: &mut u32,
    context: &str,
    err: std::io::Error,
    shutdown_flag: &AtomicBool,
    no_more_work: &AtomicBool,
    totals: WorkerTotals,
) -> Result<WorkerTotals, WorkerRunResult> {
    let _ = reader.shutdown(std::net::Shutdown::Both);
    session.take();
    let outcome = reconnect_after_transport_error(
        addr,
        cluster_token,
        handshake_config,
        policy,
        consecutive_failures,
        context,
        err,
        shutdown_flag,
        Some(no_more_work),
    );
    match outcome {
        ConnectOutcome::Connected(new_reader, new_stream_mutex) => {
            *reader = new_reader;
            *stream_mutex = new_stream_mutex;
            *session = Some(WorkerConnectionSession::spawn(
                Arc::clone(stream_mutex),
                heartbeat_interval,
            ));
            Ok(totals)
        }
        other => Err(match resolve_connect_outcome(other, totals) {
            ReconnectStep::Exit(res) => res,
            ReconnectStep::Reconnected(_, _) => unreachable!(),
        }),
    }
}

#[allow(clippy::too_many_arguments)]
fn run_worker_slot(
    addr: &str,
    div3_ctx: &PartitionWorkerContext<'_>,
    coprime3_ctx: &PartitionWorkerContext<'_>,
    active_backbone: &RwLock<Option<ActivePartitionBackbone>>,
    active_primes: &Arc<[std::sync::atomic::AtomicU64]>,
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    handshake_config: &HandshakeConfig,
    cluster_token: &str,
    policy: ReconnectPolicy,
    heartbeat_interval: Duration,
    enable_trace: bool,
    shutdown_flag: &AtomicBool,
    no_more_work: &AtomicBool,
) -> WorkerRunResult {
    let mut totals = WorkerTotals::new();
    let mut consecutive_failures: u32 = 0;

    let initial_connect = connect_and_handshake_with_backoff_and_done(
        addr,
        cluster_token,
        handshake_config,
        &policy,
        &mut consecutive_failures,
        shutdown_flag,
        Some(no_more_work),
    );
    let (mut reader, mut stream_mutex) = match resolve_connect_outcome(initial_connect, totals) {
        ReconnectStep::Reconnected(r, m) => {
            totals = WorkerTotals::new();
            (r, m)
        }
        ReconnectStep::Exit(res) => return res,
    };

    let trace_buffer = Rc::new(RefCell::new(InlineTraceBuffer::new()));
    let trace_sink = if enable_trace {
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
            return totals.into_ok(true);
        }
        if no_more_work.load(Ordering::Acquire) {
            let _ = reader.shutdown(std::net::Shutdown::Both);
            session.take();
            return totals.into_ok(false);
        }

        if let Err(e) = send_message(&stream_mutex, &Message::RequestWork) {
            match reconnect_worker_session(
                &mut reader,
                &mut stream_mutex,
                &mut session,
                heartbeat_interval,
                addr,
                cluster_token,
                handshake_config,
                &policy,
                &mut consecutive_failures,
                "Failed to send RequestWork to controller",
                e,
                shutdown_flag,
                no_more_work,
                totals,
            ) {
                Ok(t) => {
                    totals = t;
                    continue;
                }
                Err(res) => return res,
            }
        }

        let msg: Message = match recv_message(&mut reader) {
            Ok(m) => m,
            Err(e) => {
                match reconnect_worker_session(
                    &mut reader,
                    &mut stream_mutex,
                    &mut session,
                    heartbeat_interval,
                    addr,
                    cluster_token,
                    handshake_config,
                    &policy,
                    &mut consecutive_failures,
                    "Worker stream error or disconnect",
                    e,
                    shutdown_flag,
                    no_more_work,
                    totals,
                ) {
                    Ok(t) => {
                        totals = t;
                        continue;
                    }
                    Err(res) => return res,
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
                    return totals.into_ok(true);
                }

                let part_ctx = match range_bound.partition {
                    crate::obstruction::Mod3Partition::DivisibleBy3 => div3_ctx,
                    crate::obstruction::Mod3Partition::CoprimeTo3 => coprime3_ctx,
                };
                let (lazy_cache, backbone, mask_len) = get_or_load_partition_backbone(
                    active_backbone,
                    range_bound.partition,
                    part_ctx.components,
                );

                let unit_res = execute_worker_assignment(
                    work_unit_id,
                    attempt_id,
                    &range_bound,
                    part_ctx,
                    &lazy_cache,
                    &backbone,
                    mask_len,
                    active_primes,
                    stop_threshold,
                    target_min,
                    target_bound,
                    illegal_valuations,
                    &stream_mutex,
                    &trace_buffer,
                    trace_sink.as_ref(),
                    session.as_ref(),
                    shutdown_flag,
                );

                totals.total_branches += unit_res.branches;
                totals.total_abundance_pruned += unit_res.abundance_pruned;
                totals.total_raycast_pruned += unit_res.raycast_pruned;
                totals.total_boundary_pruned += unit_res.boundary_pruned;

                if unit_res.interrupted_by_signal {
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
                    return totals.into_ok(true);
                }

                if let Err(e) = unit_res.trace_flush_result {
                    match reconnect_worker_session(
                        &mut reader,
                        &mut stream_mutex,
                        &mut session,
                        heartbeat_interval,
                        addr,
                        cluster_token,
                        handshake_config,
                        &policy,
                        &mut consecutive_failures,
                        "Failed to stream trace chunks to controller",
                        e,
                        shutdown_flag,
                        no_more_work,
                        totals,
                    ) {
                        Ok(t) => {
                            totals = t;
                            continue;
                        }
                        Err(res) => return res,
                    }
                }

                let unit_math_interruptions = unit_res.math_interruptions;
                totals.total_math_interruptions += unit_math_interruptions;

                if let Err((context, err)) = send_worker_unit_completion(
                    &stream_mutex,
                    work_unit_id,
                    attempt_id,
                    &range_bound,
                    unit_res,
                ) {
                    match reconnect_worker_session(
                        &mut reader,
                        &mut stream_mutex,
                        &mut session,
                        heartbeat_interval,
                        addr,
                        cluster_token,
                        handshake_config,
                        &policy,
                        &mut consecutive_failures,
                        context,
                        err,
                        shutdown_flag,
                        no_more_work,
                        totals,
                    ) {
                        Ok(t) => {
                            totals = t;
                            continue;
                        }
                        Err(res) => return res,
                    }
                }

                if unit_math_interruptions == 0 {
                    totals.explored_ranges.push(range_bound);
                }
                consecutive_failures = 0;
            }
            Message::ShardWorkUnit(assignment) => {
                let work_unit_id = assignment.work_unit_id;
                let attempt_id = assignment.attempt_id;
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
                    return totals.into_ok(true);
                }

                if let Some(sess) = session.as_ref() {
                    sess.begin_unit();
                }
                let build_res = (|| -> Result<crate::dfs_tree::AdaptiveShardOutcome, crate::dfs_tree::ProofTreeError> {
                    let bound = assignment.bound.parse::<Uint>().map_err(|_| {
                        crate::dfs_tree::ProofTreeError::IoError {
                            message: format!("invalid shard bound '{}'", assignment.bound),
                        }
                    })?;
                    let state =
                        crate::dfs_tree::CertBranchState::from_cert_branch_ctx(&assignment.expected_ctx)?;
                    let adaptive_cfg = crate::dfs_tree::AdaptiveShardConfig {
                        initial_shard_depth: crate::dfs_tree::DEFAULT_SHARD_DEPTH,
                        max_shard_nodes: assignment.max_shard_nodes,
                        max_shard_bytes: assignment.max_shard_bytes,
                        split_depth_step: assignment.split_depth_step,
                    };
                    crate::dfs_tree::build_adaptive_shard_unit(
                        &assignment.shard_id,
                        &state,
                        bound,
                        adaptive_cfg,
                        Some(shutdown_flag),
                    )
                })();
                if let Some(sess) = session.as_ref() {
                    sess.flush_unit();
                }

                let send_res = match build_res {
                    Err(crate::dfs_tree::ProofTreeError::Interrupted { .. }) => {
                        let _ = send_message(
                            &stream_mutex,
                            &Message::ReleaseWork {
                                work_unit_id,
                                attempt_id,
                            },
                        );
                        let _ = reader.shutdown(std::net::Shutdown::Both);
                        session.take();
                        return totals.into_ok(true);
                    }
                    Err(err) => send_message(
                        &stream_mutex,
                        &Message::ShardFailed {
                            work_unit_id,
                            attempt_id,
                            shard_id: assignment.shard_id.clone(),
                            error: err.to_string(),
                        },
                    ),
                    Ok(crate::dfs_tree::AdaptiveShardOutcome::LeafShard {
                        json_bytes,
                        sha256,
                        nodes_visited,
                        leaves_pruned,
                        eliminated_branches,
                    }) => {
                        totals.total_branches = totals
                            .total_branches
                            .saturating_add(eliminated_branches as usize);
                        stream_shard_json_and_complete(
                            &stream_mutex,
                            &assignment,
                            json_bytes,
                            sha256,
                            Vec::new(),
                            nodes_visited,
                            leaves_pruned,
                            eliminated_branches,
                        )
                    }
                    Ok(crate::dfs_tree::AdaptiveShardOutcome::SubSkeleton {
                        json_bytes,
                        sha256,
                        children,
                        nodes_visited,
                        leaves_pruned,
                        eliminated_branches,
                    }) => {
                        totals.total_branches = totals
                            .total_branches
                            .saturating_add(eliminated_branches as usize);
                        let child_tasks: Vec<ShardChildTask> = children
                            .into_iter()
                            .map(|c| ShardChildTask {
                                shard_id: c.shard_id.clone(),
                                rel_file: format!("shards/{}.json", c.shard_id),
                                expected_ctx: c.state.to_cert_branch_ctx(),
                            })
                            .collect();
                        stream_shard_json_and_complete(
                            &stream_mutex,
                            &assignment,
                            json_bytes,
                            sha256,
                            child_tasks,
                            nodes_visited,
                            leaves_pruned,
                            eliminated_branches,
                        )
                    }
                };

                if let Err(e) = send_res {
                    match reconnect_worker_session(
                        &mut reader,
                        &mut stream_mutex,
                        &mut session,
                        heartbeat_interval,
                        addr,
                        cluster_token,
                        handshake_config,
                        &policy,
                        &mut consecutive_failures,
                        "Failed to send shard completion to controller",
                        e,
                        shutdown_flag,
                        no_more_work,
                        totals,
                    ) {
                        Ok(t) => {
                            totals = t;
                            continue;
                        }
                        Err(res) => return res,
                    }
                }
                consecutive_failures = 0;
            }
            Message::WaitForWork { retry_after_ms } => {
                consecutive_failures = 0;
                let wait_dur = Duration::from_millis(retry_after_ms.max(1));
                if sleep_interruptible_or_done(wait_dur, shutdown_flag, Some(no_more_work)) {
                    let _ = reader.shutdown(std::net::Shutdown::Both);
                    session.take();
                    return totals.into_ok(shutdown_flag.load(Ordering::Acquire));
                }
            }
            Message::WorkUnit(None) => {
                no_more_work.store(true, Ordering::Release);
                println!("No more work. Worker exiting.");
                session.take();
                return totals.into_ok(false);
            }
            _ => {}
        }
    }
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
    let config = crate::policy::get_safe_config();
    let heartbeat_interval = Duration::from_secs(effective_worker_heartbeat_interval_secs(
        config.heartbeat_interval_sec,
    ));
    let enable_trace = should_worker_enable_trace(config.enable_trace);
    run_worker_with_policy_and_trace(
        addr,
        div3_ctx,
        coprime3_ctx,
        stop_threshold,
        target_min,
        target_bound,
        illegal_valuations,
        handshake_config,
        cluster_token,
        policy,
        heartbeat_interval,
        enable_trace,
        shutdown_flag,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run_worker_with_policy_and_trace(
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
    heartbeat_interval: Duration,
    enable_trace: bool,
    shutdown_flag: &AtomicBool,
) -> WorkerRunResult {
    use std::sync::atomic::AtomicU64;

    let active_primes: Arc<[AtomicU64]> = std::iter::repeat_with(|| AtomicU64::new(0))
        .take(crate::profile::get_profile().active_prime_slots)
        .collect();
    let active_backbone: RwLock<Option<ActivePartitionBackbone>> = RwLock::new(None);
    let no_more_work = AtomicBool::new(false);

    let num_slots = rayon::current_num_threads().max(1);
    let slot_results: Mutex<Vec<WorkerRunResult>> = Mutex::new(Vec::with_capacity(num_slots));

    rayon::scope(|s| {
        for _ in 0..num_slots {
            let active_primes_ref = &active_primes;
            let active_backbone_ref = &active_backbone;
            let slot_results_ref = &slot_results;
            let no_more_work_ref = &no_more_work;
            s.spawn(move |_| {
                let res = run_worker_slot(
                    addr,
                    div3_ctx,
                    coprime3_ctx,
                    active_backbone_ref,
                    active_primes_ref,
                    stop_threshold,
                    target_min,
                    target_bound,
                    illegal_valuations,
                    handshake_config,
                    cluster_token,
                    policy,
                    heartbeat_interval,
                    enable_trace,
                    shutdown_flag,
                    no_more_work_ref,
                );
                slot_results_ref
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .push(res);
            });
        }
    });

    let mut merged = WorkerTotals::new();
    let mut any_interrupted = shutdown_flag.load(Ordering::Acquire);
    let mut fatal_error: Option<WorkerError> = None;

    for res in slot_results.into_inner().unwrap_or_else(|e| e.into_inner()) {
        match res {
            Ok(out) => {
                merged.total_branches += out.telemetry.total_branches;
                merged.total_abundance_pruned += out.telemetry.abundance_pruned;
                merged.total_raycast_pruned += out.telemetry.raycast_pruned;
                merged.total_boundary_pruned += out.telemetry.boundary_pruned;
                merged.total_math_interruptions += out.telemetry.math_interruptions;
                merged.explored_ranges.extend(out.explored_ranges);
                any_interrupted |= out.interrupted_by_signal;
            }
            Err(fail) => {
                merged.total_branches += fail.telemetry.total_branches;
                merged.total_abundance_pruned += fail.telemetry.abundance_pruned;
                merged.total_raycast_pruned += fail.telemetry.raycast_pruned;
                merged.total_boundary_pruned += fail.telemetry.boundary_pruned;
                merged.total_math_interruptions += fail.telemetry.math_interruptions;
                merged.explored_ranges.extend(fail.explored_ranges);
                match (&fatal_error, &fail.error) {
                    (None, _) => fatal_error = Some(fail.error),
                    (
                        Some(WorkerError::ConnectionExhausted { .. }),
                        WorkerError::HandshakeRejected { .. },
                    ) => fatal_error = Some(fail.error),
                    _ => {}
                }
            }
        }
    }

    if let Some(err) = fatal_error {
        merged.into_err(err)
    } else {
        merged.into_ok(any_interrupted)
    }
}
