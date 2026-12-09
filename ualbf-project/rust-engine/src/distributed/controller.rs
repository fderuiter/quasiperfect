use crate::distributed_sidecar::{committed_sidecar_path, write_sidecar_records_atomic};
use crate::math::factorization::CompositenessWitness;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::io::{BufWriter, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use super::checkpoint::{
    assign_canonical_work_unit_ids, capture_raw_checkpoint_snapshot, committed_trace_path,
    committed_witnesses_path, discard_staged_attempt, staged_trace_path, write_checkpoint_schema,
    write_witnesses_atomic, ActiveWorkerState, CheckpointNotifier, CommittedUnitArtifact,
    CommittedUnitTelemetry, ControllerCheckpointConfig, PromotedUnitPaths, StagedAttemptWitnesses,
    StagedSidecarMap, StagedTraceMap, StagedTraceState, DEFAULT_MAX_RETRIES,
};
use super::protocol::{
    compute_handshake_hmac, constant_time_eq, generate_controller_nonce, recv_message,
    send_message, ControllerError, HandshakeConfig, Message, RangeWorkUnit, WorkAssignment,
};

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq)]
pub struct ActiveWorkerStatus {
    pub worker_id: usize,
    pub work_unit_id: usize,
    pub attempt_id: u64,
    pub heartbeat_age_sec: f64,
}

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq)]
pub struct ControllerStatusSnapshot {
    pub total_units: usize,
    pub completed: usize,
    pub pending: usize,
    pub active_workers: usize,
    pub retries: usize,
    pub elapsed_sec: f64,
    pub units_per_sec: f64,
    pub eta_sec: Option<f64>,
    pub workers: Vec<ActiveWorkerStatus>,
}

impl ControllerStatusSnapshot {
    pub fn to_search_event(&self) -> crate::events::SearchEvent {
        crate::events::SearchEvent::ControllerStatus {
            total_units: self.total_units,
            completed: self.completed,
            pending: self.pending,
            active_workers: self.active_workers,
            retries: self.retries,
            elapsed_sec: self.elapsed_sec,
            units_per_sec: self.units_per_sec,
            eta_sec: self.eta_sec,
        }
    }
}

pub(super) struct ControllerStatusState {
    pub(super) work_queue: Arc<Mutex<Vec<RangeWorkUnit>>>,
    pub(super) active_workers: Arc<Mutex<HashMap<usize, ActiveWorkerState>>>,
    pub(super) completed_set: Arc<Mutex<HashSet<RangeWorkUnit>>>,
    pub(super) retry_counts: Arc<Mutex<HashMap<RangeWorkUnit, usize>>>,
    pub(super) worker_heartbeats: Arc<Mutex<HashMap<usize, Instant>>>,
    pub(super) total_units: usize,
    pub(super) initial_completed: usize,
    pub(super) started_at: Instant,
}

impl ControllerStatusState {
    /// Captures a consistent controller status snapshot using the exact lock acquisition order
    /// (`work_queue`, `active_workers`, `completed_set`, `retry_counts`, `worker_heartbeats`)
    /// and releases all locks before computing rates/ETA or performing any formatting/I/O.
    pub(super) fn snapshot(&self) -> ControllerStatusSnapshot {
        let (pending, completed, retries, raw_workers) = {
            let queue = self.work_queue.lock().unwrap_or_else(|e| e.into_inner());
            let workers = self
                .active_workers
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let completed_guard = self.completed_set.lock().unwrap_or_else(|e| e.into_inner());
            let retry_guard = self.retry_counts.lock().unwrap_or_else(|e| e.into_inner());
            let heartbeats = self
                .worker_heartbeats
                .lock()
                .unwrap_or_else(|e| e.into_inner());

            let pending = queue.len();
            let completed = completed_guard.len();
            let retries: usize = retry_guard.values().sum();
            let raw_workers: Vec<(usize, usize, u64, Instant)> = workers
                .iter()
                .map(|(&worker_id, state)| {
                    let last_hb = heartbeats
                        .get(&worker_id)
                        .copied()
                        .unwrap_or(state.last_heartbeat);
                    (worker_id, state.work_unit_id, state.attempt_id, last_hb)
                })
                .collect();
            (pending, completed, retries, raw_workers)
        };

        let now = Instant::now();
        let elapsed_sec = now.saturating_duration_since(self.started_at).as_secs_f64();
        let completed_in_session = completed.saturating_sub(self.initial_completed);
        let remaining = self.total_units.saturating_sub(completed);
        let units_per_sec = if completed_in_session > 0 && elapsed_sec > 0.0 {
            completed_in_session as f64 / elapsed_sec
        } else {
            0.0
        };
        let eta_sec = if remaining == 0 {
            Some(0.0)
        } else if units_per_sec > 0.0 {
            Some(remaining as f64 / units_per_sec)
        } else {
            None
        };

        let mut workers: Vec<ActiveWorkerStatus> = raw_workers
            .into_iter()
            .map(
                |(worker_id, work_unit_id, attempt_id, last_hb)| ActiveWorkerStatus {
                    worker_id,
                    work_unit_id,
                    attempt_id,
                    heartbeat_age_sec: now.saturating_duration_since(last_hb).as_secs_f64(),
                },
            )
            .collect();
        workers.sort_by_key(|w| w.worker_id);

        ControllerStatusSnapshot {
            total_units: self.total_units,
            completed,
            pending,
            active_workers: workers.len(),
            retries,
            elapsed_sec,
            units_per_sec,
            eta_sec,
            workers,
        }
    }
}

const STATUS_HTTP_IO_TIMEOUT: Duration = Duration::from_secs(2);
const STATUS_HTTP_MAX_HEADER_BYTES: usize = 4096;

pub(super) fn write_status_http_response(
    stream: &mut TcpStream,
    status_line: &str,
    content_type: &str,
    extra_headers: &str,
    body: &[u8],
) {
    let header = format!(
        "HTTP/1.1 {}\r\nContent-Type: {}\r\nContent-Length: {}\r\nConnection: close\r\n{}\r\n",
        status_line,
        content_type,
        body.len(),
        extra_headers
    );
    let _ = stream.write_all(header.as_bytes());
    let _ = stream.write_all(body);
    let _ = stream.flush();
}

pub(super) fn find_http_header_end(buf: &[u8]) -> Option<usize> {
    if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
        return Some(pos + 4);
    }
    if let Some(pos) = buf.windows(2).position(|w| w == b"\n\n") {
        return Some(pos + 2);
    }
    None
}

pub(super) fn extract_bearer_token(headers: &str) -> Option<&str> {
    for line in headers.lines().skip(1) {
        if let Some((name, value)) = line.split_once(':') {
            if name.trim().eq_ignore_ascii_case("authorization") {
                let trimmed = value.trim();
                if let Some((scheme, token)) = trimmed.split_once(' ') {
                    if scheme.eq_ignore_ascii_case("bearer") {
                        return Some(token.trim());
                    }
                }
            }
        }
    }
    None
}

pub(super) fn handle_status_http_connection(
    mut stream: TcpStream,
    status_state: &ControllerStatusState,
    cluster_token: &str,
) {
    let _ = stream.set_nonblocking(false);
    let _ = stream.set_read_timeout(Some(STATUS_HTTP_IO_TIMEOUT));
    let _ = stream.set_write_timeout(Some(STATUS_HTTP_IO_TIMEOUT));

    let mut buf = Vec::with_capacity(512);
    let mut chunk = [0u8; 512];
    let header_end = loop {
        match stream.read(&mut chunk) {
            Ok(0) => break find_http_header_end(&buf),
            Ok(n) => {
                buf.extend_from_slice(&chunk[..n]);
                if let Some(end) = find_http_header_end(&buf) {
                    break Some(end);
                }
                if buf.len() > STATUS_HTTP_MAX_HEADER_BYTES {
                    write_status_http_response(
                        &mut stream,
                        "431 Request Header Fields Too Large",
                        "application/json",
                        "",
                        b"{\"error\":\"headers_too_large\"}\n",
                    );
                    return;
                }
            }
            Err(_) => return,
        }
    };

    if buf.is_empty() {
        return;
    }

    let header_slice = match header_end {
        Some(end) if end <= STATUS_HTTP_MAX_HEADER_BYTES => &buf[..end],
        Some(_) => {
            write_status_http_response(
                &mut stream,
                "431 Request Header Fields Too Large",
                "application/json",
                "",
                b"{\"error\":\"headers_too_large\"}\n",
            );
            return;
        }
        None => &buf[..],
    };

    let Ok(header_text) = std::str::from_utf8(header_slice) else {
        write_status_http_response(
            &mut stream,
            "400 Bad Request",
            "application/json",
            "",
            b"{\"error\":\"invalid_utf8\"}\n",
        );
        return;
    };

    let Some(request_line) = header_text.lines().next() else {
        write_status_http_response(
            &mut stream,
            "400 Bad Request",
            "application/json",
            "",
            b"{\"error\":\"empty_request\"}\n",
        );
        return;
    };

    let mut parts = request_line.split_whitespace();
    let (Some(method), Some(target)) = (parts.next(), parts.next()) else {
        write_status_http_response(
            &mut stream,
            "400 Bad Request",
            "application/json",
            "",
            b"{\"error\":\"malformed_request_line\"}\n",
        );
        return;
    };

    if method != "GET" {
        write_status_http_response(
            &mut stream,
            "405 Method Not Allowed",
            "application/json",
            "Allow: GET\r\n",
            b"{\"error\":\"method_not_allowed\"}\n",
        );
        return;
    }

    let path = target.split('?').next().unwrap_or(target);
    match path {
        "/healthz" => {
            write_status_http_response(&mut stream, "200 OK", "text/plain", "", b"ok\n");
        }
        "/status" => {
            if !cluster_token.is_empty() {
                let authorized = extract_bearer_token(header_text)
                    .map(|tok| constant_time_eq(tok.as_bytes(), cluster_token.as_bytes()))
                    .unwrap_or(false);
                if !authorized {
                    write_status_http_response(
                        &mut stream,
                        "401 Unauthorized",
                        "application/json",
                        "WWW-Authenticate: Bearer\r\n",
                        b"{\"error\":\"unauthorized\"}\n",
                    );
                    return;
                }
            }
            let snapshot = status_state.snapshot();
            match serde_json::to_vec(&snapshot) {
                Ok(body) => {
                    write_status_http_response(
                        &mut stream,
                        "200 OK",
                        "application/json",
                        "",
                        &body,
                    );
                }
                Err(_) => {
                    write_status_http_response(
                        &mut stream,
                        "500 Internal Server Error",
                        "application/json",
                        "",
                        b"{\"error\":\"serialization_failed\"}\n",
                    );
                }
            }
        }
        _ => {
            write_status_http_response(
                &mut stream,
                "404 Not Found",
                "application/json",
                "",
                b"{\"error\":\"not_found\"}\n",
            );
        }
    }
}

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

#[allow(dead_code)]
pub fn run_controller(
    addr: &str,
    units: Vec<RangeWorkUnit>,
) -> Result<(crate::dfs_tree::DfsTelemetry, Vec<RangeWorkUnit>, bool), ControllerError> {
    run_controller_with_checkpoint(addr, units, "checkpoint.json")
}

#[allow(dead_code)]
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
        }
    }
}

#[allow(dead_code)]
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

#[allow(clippy::too_many_arguments)]
#[allow(dead_code)]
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

#[allow(clippy::too_many_arguments)]
#[allow(dead_code)]
pub fn run_controller_with_status_config(
    addr: &str,
    units: Vec<RangeWorkUnit>,
    checkpoint_cfg: &ControllerCheckpointConfig,
    handshake_config: &HandshakeConfig,
    cluster_token: &str,
    shutdown_flag: &AtomicBool,
    status_addr: Option<&str>,
    status_interval_sec: u64,
) -> Result<ControllerRunOutput, ControllerError> {
    run_controller_with_options(
        addr,
        units,
        checkpoint_cfg,
        handshake_config,
        cluster_token,
        ControllerRunOptions {
            shutdown_flag: Some(shutdown_flag),
            status_addr,
            status_interval_sec,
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

pub(super) fn promote_unit_artifacts(
    staging_dir: &std::path::Path,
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
            .unwrap_or_else(|e| e.into_inner())
            .remove(&(work_unit_id, attempt_id));

        let mut has_staged_trace = false;
        if let Some(state_mutex) = trace_state {
            let mut st = state_mutex.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(reason) = st.failure.clone() {
                st.writer.take();
                return Err(std::io::Error::other(reason));
            }
            if let Some(mut writer) = st.writer.take() {
                writer.flush()?;
                writer.get_ref().sync_all()?;
                drop(writer);
            }
            has_staged_trace = st.has_written;
        } else if staged_trace.exists() {
            let file = std::fs::File::open(&staged_trace)?;
            file.sync_all()?;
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
            .unwrap_or_else(|e| e.into_inner())
            .remove(&(work_unit_id, attempt_id));
        let wp = if let Some(w) = staged_w {
            if !w.lattice_witnesses.is_empty() || !w.compositeness_witnesses.is_empty() {
                std::fs::create_dir_all(staging_dir)?;
                let dst = committed_witnesses_path(staging_dir, work_unit_id);
                write_witnesses_atomic(&dst, attempt_id, &w)?;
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
            .unwrap_or_else(|e| e.into_inner())
            .remove(&(work_unit_id, attempt_id));
        let sp = if let Some(recs) = staged_s {
            if !recs.is_empty() {
                std::fs::create_dir_all(staging_dir)?;
                let dst = committed_sidecar_path(staging_dir, work_unit_id);
                write_sidecar_records_atomic(&dst, attempt_id, &recs)?;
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
    let mut committed_list: Vec<CommittedUnitArtifact> =
        committed_units.values().cloned().collect();
    committed_list.sort_by_key(|a| a.work_unit_id);

    let mut total_branches = 0usize;
    let mut abundance_pruned = 0usize;
    let mut raycast_pruned = 0usize;
    let mut boundary_pruned = 0usize;
    let mut ranges = Vec::with_capacity(committed_list.len());
    let mut committed_trace_paths = Vec::new();
    let mut committed_sidecar_paths = Vec::new();
    let mut all_lattice_witnesses = Vec::new();
    let mut all_compositeness_witnesses = Vec::new();

    for art in &committed_list {
        total_branches += art.telemetry.total_branches;
        abundance_pruned += art.telemetry.abundance_pruned;
        raycast_pruned += art.telemetry.raycast_pruned;
        boundary_pruned += art.telemetry.boundary_pruned;
        ranges.push(art.range.clone());
        if let Some(ref tp) = art.trace_path {
            committed_trace_paths.push((art.work_unit_id, tp.clone()));
        }
        if let Some(ref sp) = art.sidecar_path {
            committed_sidecar_paths.push((art.work_unit_id, sp.clone()));
        }
        if let Some(ref wp) = art.witnesses_path {
            let bytes = std::fs::read(wp).map_err(|e| {
                ControllerError::ArtifactAggregationError(format!(
                    "Failed to read committed witness artifact '{}' for work unit {}: {}",
                    wp, art.work_unit_id, e
                ))
            })?;
            let w = serde_json::from_slice::<StagedAttemptWitnesses>(&bytes).map_err(|e| {
                ControllerError::ArtifactAggregationError(format!(
                    "Failed to parse committed witness artifact '{}' for work unit {}: {}",
                    wp, art.work_unit_id, e
                ))
            })?;
            all_lattice_witnesses.extend(w.lattice_witnesses);
            all_compositeness_witnesses.extend(w.compositeness_witnesses);
        }
    }

    // If any units were present in completed_set from a legacy checkpoint without committed_units entries, include them in ranges
    if ranges.len() < completed_count {
        let existing: HashSet<RangeWorkUnit> = ranges.iter().cloned().collect();
        for r in completed_set.iter() {
            if !existing.contains(r) {
                ranges.push(r.clone());
            }
        }
    }

    let tel = crate::dfs_tree::DfsTelemetry {
        total_branches,
        abundance_pruned,
        raycast_pruned,
        search_space_density: 0.0,
        math_interruptions: unrecovered_math_interruptions,
        boundary_pruned,
    };

    Ok(ControllerRunOutput {
        telemetry: tel,
        completed_ranges: ranges,
        is_complete,
        interrupted_by_signal,
        committed_trace_paths,
        committed_sidecar_paths,
        lattice_witnesses: all_lattice_witnesses,
        compositeness_witnesses: all_compositeness_witnesses,
        interruption_diagnostics,
        staging_dir,
        total_work_units,
        completed_work_units: completed_count,
    })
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

    let pending_count = work_queue.lock().unwrap_or_else(|e| e.into_inner()).len();
    let completed_count = completed_set
        .lock()
        .unwrap_or_else(|e| e.into_inner())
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

    let heartbeat_timeout = crate::policy::get_safe_config().heartbeat_timeout_sec;

    let active_workers: Arc<Mutex<HashMap<usize, ActiveWorkerState>>> =
        Arc::new(Mutex::new(HashMap::new()));
    let worker_heartbeats: Arc<Mutex<HashMap<usize, Instant>>> =
        Arc::new(Mutex::new(HashMap::new()));
    let worker_id_counter = Arc::new(AtomicUsize::new(1));
    let staged_traces: Arc<Mutex<StagedTraceMap>> = Arc::new(Mutex::new(HashMap::new()));
    let staged_witnesses: Arc<Mutex<HashMap<(usize, u64), StagedAttemptWitnesses>>> =
        Arc::new(Mutex::new(HashMap::new()));
    let staged_sidecars: Arc<Mutex<StagedSidecarMap>> = Arc::new(Mutex::new(HashMap::new()));
    let unit_commit_locks: Arc<Mutex<HashMap<usize, Arc<Mutex<()>>>>> =
        Arc::new(Mutex::new(HashMap::new()));
    let interruption_diagnostics: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
    let unit_interruption_counts: Arc<Mutex<HashMap<RangeWorkUnit, usize>>> =
        Arc::new(Mutex::new(HashMap::new()));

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
        let committed_map = committed_units.lock().unwrap_or_else(|e| e.into_inner());
        let completed_guard = completed_set.lock().unwrap_or_else(|e| e.into_inner());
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

    // Dedicated coalescing background checkpoint writer thread.
    // If loaded from disk, mark dirty version 1 so the normalized schema is persisted asynchronously.
    let flush_interval = Duration::from_secs(checkpoint_interval_sec);
    let checkpoint_notifier = CheckpointNotifier::new(prepared.loaded_from_disk);
    let checkpoint_writer_handle = {
        let notifier = checkpoint_notifier.clone();
        let work_queue_writer = Arc::clone(&work_queue);
        let active_workers_writer = Arc::clone(&active_workers);
        let completed_set_writer = Arc::clone(&completed_set);
        let retry_counts_writer = Arc::clone(&retry_counts);
        let committed_units_writer = Arc::clone(&committed_units);
        let attempt_id_writer = Arc::clone(&attempt_id_counter);
        let checkpoint_path_writer = checkpoint_path.to_string();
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
                    let queue = work_queue_writer.lock().unwrap_or_else(|e| e.into_inner());
                    let workers = active_workers_writer
                        .lock()
                        .unwrap_or_else(|e| e.into_inner());
                    let completed = completed_set_writer
                        .lock()
                        .unwrap_or_else(|e| e.into_inner());
                    let retries = retry_counts_writer
                        .lock()
                        .unwrap_or_else(|e| e.into_inner());
                    let committed = committed_units_writer
                        .lock()
                        .unwrap_or_else(|e| e.into_inner());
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

                let schema =
                    raw_snapshot.into_checkpoint_schema(Some(handshake_config_writer.clone()));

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
    };

    let is_finished = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let expected_config = Arc::new(handshake_config.clone());
    let shared_token = Arc::new(cluster_token.to_string());

    let status_state = Arc::new(ControllerStatusState {
        work_queue: Arc::clone(&work_queue),
        active_workers: Arc::clone(&active_workers),
        completed_set: Arc::clone(&completed_set),
        retry_counts: Arc::clone(&retry_counts),
        worker_heartbeats: Arc::clone(&worker_heartbeats),
        total_units,
        initial_completed,
        started_at: Instant::now(),
    });

    // Optional read-only HTTP/1.1 status server thread
    let status_http_handle = if let Some(s_addr) = status_addr {
        let status_listener = match TcpListener::bind(s_addr) {
            Ok(l) => l,
            Err(e) => {
                eprintln!(
                    "Failed to bind controller status HTTP server to {}: {}",
                    s_addr, e
                );
                checkpoint_notifier.shutdown();
                let _ = checkpoint_writer_handle.join();
                return Err(ControllerError::BindError {
                    addr: s_addr.to_string(),
                    source: e,
                });
            }
        };
        let _ = status_listener.set_nonblocking(true);
        println!("Controller HTTP status server listening on {}", s_addr);

        let status_state_http = Arc::clone(&status_state);
        let is_finished_http = Arc::clone(&is_finished);
        let token_http = Arc::clone(&shared_token);

        Some(thread::spawn(move || {
            while !is_finished_http.load(Ordering::Relaxed) {
                match status_listener.accept() {
                    Ok((stream, _)) => {
                        handle_status_http_connection(stream, &status_state_http, &token_http);
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        std::thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        }))
    } else {
        None
    };

    // Periodic ControllerStatus JSON summary emitter
    let status_log_handle = {
        let status_state_log = Arc::clone(&status_state);
        let is_finished_log = Arc::clone(&is_finished);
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
                    if let Ok(json) = serde_json::to_string(&event) {
                        println!("{}", json);
                    }
                    #[cfg(test)]
                    if let Some(ref hook) = on_emit_hook {
                        hook(&event);
                    }
                    last_emit = Instant::now();
                }
            }
        })
    };

    // Heartbeat timeout monitor (scans worker_heartbeats without touching work_queue/snapshot locks)
    let active_workers_monitor = Arc::clone(&active_workers);
    let worker_heartbeats_monitor = Arc::clone(&worker_heartbeats);
    let work_queue_monitor = Arc::clone(&work_queue);
    let staged_traces_monitor = Arc::clone(&staged_traces);
    let staged_witnesses_monitor = Arc::clone(&staged_witnesses);
    let staged_sidecars_monitor = Arc::clone(&staged_sidecars);
    let diagnostics_monitor = Arc::clone(&interruption_diagnostics);
    let staging_dir_monitor = staging_dir.clone();
    let checkpoint_notifier_monitor = checkpoint_notifier.clone();
    let is_finished_monitor = Arc::clone(&is_finished);

    std::thread::spawn(move || {
        let timeout = Duration::from_secs(heartbeat_timeout);
        while !is_finished_monitor.load(Ordering::Relaxed) {
            std::thread::sleep(Duration::from_secs(1));
            let now = Instant::now();
            let mut to_remove = Vec::new();
            {
                let heartbeats = worker_heartbeats_monitor
                    .lock()
                    .unwrap_or_else(|e| e.into_inner());
                for (&id, &last_hb) in heartbeats.iter() {
                    if now.duration_since(last_hb) > timeout {
                        to_remove.push(id);
                    }
                }
            }
            if !to_remove.is_empty() {
                let mut timed_out_states = Vec::new();
                {
                    let mut queue = work_queue_monitor.lock().unwrap_or_else(|e| e.into_inner());
                    let mut workers = active_workers_monitor
                        .lock()
                        .unwrap_or_else(|e| e.into_inner());
                    for id in &to_remove {
                        if let Some(state) = workers.remove(id) {
                            queue.push(state.active_task.clone());
                            timed_out_states.push((*id, state));
                        }
                    }
                }
                {
                    let mut heartbeats = worker_heartbeats_monitor
                        .lock()
                        .unwrap_or_else(|e| e.into_inner());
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
                            &staging_dir_monitor,
                            &staged_traces_monitor,
                            &staged_witnesses_monitor,
                            &staged_sidecars_monitor,
                            state.work_unit_id,
                            state.attempt_id,
                        );
                        diagnostics_monitor
                            .lock()
                            .unwrap_or_else(|e| e.into_inner())
                            .push(format!(
                                "Worker {} heartbeat timeout on unit {} attempt {}",
                                id, state.work_unit_id, state.attempt_id
                            ));
                    }
                    checkpoint_notifier_monitor.mark_dirty();
                }
            }
        }
    });

    listener.set_nonblocking(true).ok();

    let is_draining = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let mut draining = false;
    let mut drain_started_at: Option<Instant> = None;
    let mut interrupted_by_signal = false;

    while !is_finished.load(Ordering::Relaxed) {
        if !draining {
            if shutdown_flag.swap(false, Ordering::SeqCst) {
                draining = true;
                is_draining.store(true, Ordering::SeqCst);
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
            if active_workers
                .lock()
                .unwrap_or_else(|e| e.into_inner())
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
                let work_queue = Arc::clone(&work_queue);
                let completed_set = Arc::clone(&completed_set);
                let committed_units = Arc::clone(&committed_units);
                let active_workers = Arc::clone(&active_workers);
                let worker_heartbeats = Arc::clone(&worker_heartbeats);
                let retry_counts = Arc::clone(&retry_counts);
                let unit_id_map = Arc::clone(&unit_id_map);
                let attempt_id_counter = Arc::clone(&attempt_id_counter);
                let staged_traces = Arc::clone(&staged_traces);
                let staged_witnesses = Arc::clone(&staged_witnesses);
                let staged_sidecars = Arc::clone(&staged_sidecars);
                let unit_commit_locks = Arc::clone(&unit_commit_locks);
                let interruption_diagnostics = Arc::clone(&interruption_diagnostics);
                let unit_interruption_counts = Arc::clone(&unit_interruption_counts);
                let is_failed_worker = Arc::clone(&is_failed);
                let worker_id = worker_id_counter.fetch_add(1, Ordering::Relaxed);
                let checkpoint_notifier = checkpoint_notifier.clone();
                let staging_dir_clone = staging_dir.clone();
                let is_finished_worker = Arc::clone(&is_finished);
                let is_draining = Arc::clone(&is_draining);
                let expected_config = Arc::clone(&expected_config);
                let shared_token = Arc::clone(&shared_token);

                thread::spawn(move || {
                    let mut reader = match stream.try_clone() {
                        Ok(r) => r,
                        Err(_) => return,
                    };
                    let stream_mutex = Arc::new(Mutex::new(stream));

                    // Step 1: Authenticated configuration handshake
                    let expected_nonce = generate_controller_nonce(worker_id);
                    if send_message(
                        &stream_mutex,
                        &Message::HelloChallenge {
                            nonce: expected_nonce.clone(),
                        },
                    )
                    .is_err()
                    {
                        return;
                    }

                    let hello_msg: Message = match recv_message(&mut reader) {
                        Ok(m) => m,
                        Err(_) => return,
                    };

                    if is_draining.load(Ordering::SeqCst) {
                        let err_msg =
                            "Controller is draining; not accepting new connections".to_string();
                        eprintln!("Worker {} rejected: {}", worker_id, err_msg);
                        let _ = send_message(
                            &stream_mutex,
                            &Message::HelloAck {
                                accepted: false,
                                error: Some(err_msg),
                            },
                        );
                        return;
                    }

                    match hello_msg {
                        Message::Hello {
                            nonce,
                            auth_tag,
                            config,
                        } => {
                            let expected_tag =
                                compute_handshake_hmac(&shared_token, &expected_nonce, &config);
                            if nonce != expected_nonce
                                || !constant_time_eq(auth_tag.as_bytes(), expected_tag.as_bytes())
                            {
                                let err_msg =
                                    "Authentication failed: invalid cluster token or HMAC"
                                        .to_string();
                                eprintln!("Worker {} rejected: {}", worker_id, err_msg);
                                let _ = send_message(
                                    &stream_mutex,
                                    &Message::HelloAck {
                                        accepted: false,
                                        error: Some(err_msg),
                                    },
                                );
                                return;
                            }
                            if let Err(mismatch) = expected_config.verify_parity(&config) {
                                eprintln!("Worker {} rejected: {}", worker_id, mismatch);
                                let _ = send_message(
                                    &stream_mutex,
                                    &Message::HelloAck {
                                        accepted: false,
                                        error: Some(mismatch),
                                    },
                                );
                                return;
                            }
                            if send_message(
                                &stream_mutex,
                                &Message::HelloAck {
                                    accepted: true,
                                    error: None,
                                },
                            )
                            .is_err()
                            {
                                return;
                            }
                        }
                        _ => {
                            let err_msg = "Handshake required before RequestWork or other messages"
                                .to_string();
                            eprintln!("Worker {} rejected: {}", worker_id, err_msg);
                            let _ = send_message(
                                &stream_mutex,
                                &Message::HelloAck {
                                    accepted: false,
                                    error: Some(err_msg),
                                },
                            );
                            return;
                        }
                    }

                    // Step 2: Authenticated work loop
                    while let Ok(msg) = recv_message::<_, Message>(&mut reader) {
                        match msg {
                            Message::HelloChallenge { .. }
                            | Message::Hello { .. }
                            | Message::HelloAck { .. } => {}
                            Message::RequestWork => {
                                let draining_now = is_draining.load(Ordering::SeqCst);
                                let (old_state, assignment) = {
                                    let mut queue =
                                        work_queue.lock().unwrap_or_else(|e| e.into_inner());
                                    let mut workers =
                                        active_workers.lock().unwrap_or_else(|e| e.into_inner());
                                    let old_state = workers.remove(&worker_id);
                                    if let Some(ref old) = old_state {
                                        queue.push(old.active_task.clone());
                                    }
                                    let work = if draining_now { None } else { queue.pop() };
                                    let assignment = work.map(|w| {
                                        let work_unit_id = *unit_id_map.get(&w).unwrap_or(&0);
                                        let attempt_id =
                                            attempt_id_counter.fetch_add(1, Ordering::Relaxed);
                                        workers.insert(
                                            worker_id,
                                            ActiveWorkerState {
                                                work_unit_id,
                                                attempt_id,
                                                active_task: w.clone(),
                                                last_heartbeat: Instant::now(),
                                            },
                                        );
                                        WorkAssignment {
                                            work_unit_id,
                                            attempt_id,
                                            range: w,
                                        }
                                    });
                                    (old_state, assignment)
                                };

                                if let Some(ref old) = old_state {
                                    println!(
                                        "Duplicate work request from worker {}. Discarding staged attempt and re-queueing active task.",
                                        worker_id
                                    );
                                    discard_staged_attempt(
                                        &staging_dir_clone,
                                        &staged_traces,
                                        &staged_witnesses,
                                        &staged_sidecars,
                                        old.work_unit_id,
                                        old.attempt_id,
                                    );
                                }

                                {
                                    let mut heartbeats =
                                        worker_heartbeats.lock().unwrap_or_else(|e| e.into_inner());
                                    if assignment.is_some() {
                                        heartbeats.insert(worker_id, Instant::now());
                                    } else {
                                        heartbeats.remove(&worker_id);
                                    }
                                }

                                if old_state.is_some() || assignment.is_some() {
                                    checkpoint_notifier.mark_dirty();
                                }

                                let reply = Message::WorkUnit(assignment);
                                if send_message(&stream_mutex, &reply).is_err() {
                                    break;
                                }
                            }
                            Message::Heartbeat => {
                                let mut heartbeats =
                                    worker_heartbeats.lock().unwrap_or_else(|e| e.into_inner());
                                if let Some(ts) = heartbeats.get_mut(&worker_id) {
                                    *ts = Instant::now();
                                }
                            }
                            Message::ReleaseWork {
                                work_unit_id,
                                attempt_id,
                            } => {
                                let released_state = {
                                    let mut queue =
                                        work_queue.lock().unwrap_or_else(|e| e.into_inner());
                                    let mut workers =
                                        active_workers.lock().unwrap_or_else(|e| e.into_inner());
                                    let matches_active = workers
                                        .get(&worker_id)
                                        .map(|state| {
                                            state.work_unit_id == work_unit_id
                                                && state.attempt_id == attempt_id
                                        })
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
                                    worker_heartbeats
                                        .lock()
                                        .unwrap_or_else(|e| e.into_inner())
                                        .remove(&worker_id);
                                    discard_staged_attempt(
                                        &staging_dir_clone,
                                        &staged_traces,
                                        &staged_witnesses,
                                        &staged_sidecars,
                                        state.work_unit_id,
                                        state.attempt_id,
                                    );
                                    println!(
                                        "Worker {} cleanly released unit {} (attempt {}). Discarded staged artifacts and re-queued task.",
                                        worker_id, state.work_unit_id, state.attempt_id
                                    );
                                    checkpoint_notifier.mark_dirty();
                                }
                            }
                            Message::WorkUnit(_) => {}
                            Message::TraceChunk {
                                work_unit_id,
                                attempt_id,
                                seq,
                                lines,
                            } => {
                                let matches_active = {
                                    let workers =
                                        active_workers.lock().unwrap_or_else(|e| e.into_inner());
                                    if let Some(state) = workers.get(&worker_id) {
                                        state.work_unit_id == work_unit_id
                                            && state.attempt_id == attempt_id
                                    } else {
                                        false
                                    }
                                };
                                if matches_active {
                                    {
                                        let mut heartbeats = worker_heartbeats
                                            .lock()
                                            .unwrap_or_else(|e| e.into_inner());
                                        if let Some(ts) = heartbeats.get_mut(&worker_id) {
                                            *ts = Instant::now();
                                        }
                                    }
                                    let trace_state = {
                                        let mut map =
                                            staged_traces.lock().unwrap_or_else(|e| e.into_inner());
                                        Arc::clone(
                                            map.entry((work_unit_id, attempt_id)).or_insert_with(
                                                || {
                                                    Arc::new(
                                                        Mutex::new(StagedTraceState::default()),
                                                    )
                                                },
                                            ),
                                        )
                                    };
                                    let mut st =
                                        trace_state.lock().unwrap_or_else(|e| e.into_inner());
                                    if st.failure.is_none() {
                                        let path = staged_trace_path(
                                            &staging_dir_clone,
                                            work_unit_id,
                                            attempt_id,
                                        );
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
                                                        std::fs::create_dir_all(
                                                            &staging_dir_clone,
                                                        )?;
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
                                                    writer.flush()?;
                                                    Ok(())
                                                })(
                                                );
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
                            }
                            Message::WitnessBatch {
                                work_unit_id,
                                attempt_id,
                                lattice_witnesses,
                                compositeness_witnesses,
                            } => {
                                let matches_active = {
                                    let workers =
                                        active_workers.lock().unwrap_or_else(|e| e.into_inner());
                                    if let Some(state) = workers.get(&worker_id) {
                                        state.work_unit_id == work_unit_id
                                            && state.attempt_id == attempt_id
                                    } else {
                                        false
                                    }
                                };
                                if matches_active {
                                    {
                                        let mut heartbeats = worker_heartbeats
                                            .lock()
                                            .unwrap_or_else(|e| e.into_inner());
                                        if let Some(ts) = heartbeats.get_mut(&worker_id) {
                                            *ts = Instant::now();
                                        }
                                    }
                                    let mut map =
                                        staged_witnesses.lock().unwrap_or_else(|e| e.into_inner());
                                    let entry = map.entry((work_unit_id, attempt_id)).or_default();
                                    entry.lattice_witnesses.extend(lattice_witnesses);
                                    entry
                                        .compositeness_witnesses
                                        .extend(compositeness_witnesses);
                                }
                            }
                            Message::SidecarBatch {
                                work_unit_id,
                                attempt_id,
                                candidates,
                            } => {
                                let matches_active = {
                                    let workers =
                                        active_workers.lock().unwrap_or_else(|e| e.into_inner());
                                    if let Some(state) = workers.get(&worker_id) {
                                        state.work_unit_id == work_unit_id
                                            && state.attempt_id == attempt_id
                                    } else {
                                        false
                                    }
                                };
                                if matches_active {
                                    {
                                        let mut heartbeats = worker_heartbeats
                                            .lock()
                                            .unwrap_or_else(|e| e.into_inner());
                                        if let Some(ts) = heartbeats.get_mut(&worker_id) {
                                            *ts = Instant::now();
                                        }
                                    }
                                    if !candidates.is_empty() {
                                        let mut map = staged_sidecars
                                            .lock()
                                            .unwrap_or_else(|e| e.into_inner());
                                        map.entry((work_unit_id, attempt_id))
                                            .or_default()
                                            .extend(candidates);
                                    }
                                }
                            }
                            Message::Event(event) => {
                                if let Ok(event_json) = serde_json::to_string(&event) {
                                    println!("{}", event_json);
                                }
                                match event {
                                    crate::events::SearchEvent::DFSComplete {
                                        total_branches,
                                        ap,
                                        rp,
                                        bp,
                                        math_interruptions: 0,
                                        range,
                                    } => {
                                        let active_info = {
                                            let workers = active_workers
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner());
                                            workers.get(&worker_id).and_then(|state| {
                                                if state.active_task == range {
                                                    Some((state.work_unit_id, state.attempt_id))
                                                } else {
                                                    None
                                                }
                                            })
                                        };

                                        if let Some((work_unit_id, attempt_id)) = active_info {
                                            let unit_lock = {
                                                let mut locks = unit_commit_locks
                                                    .lock()
                                                    .unwrap_or_else(|e| e.into_inner());
                                                Arc::clone(
                                                    locks.entry(work_unit_id).or_insert_with(
                                                        || Arc::new(Mutex::new(())),
                                                    ),
                                                )
                                            };
                                            let _unit_commit_guard =
                                                unit_lock.lock().unwrap_or_else(|e| e.into_inner());

                                            let already_completed = completed_set
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner())
                                                .contains(&range);

                                            // Promote staged trace, witnesses, and sidecar records outside all global state locks,
                                            // serialized per work_unit_id by _unit_commit_guard.
                                            let promotion_result: Result<
                                                PromotedUnitPaths,
                                                std::io::Error,
                                            > = if !already_completed {
                                                promote_unit_artifacts(
                                                    &staging_dir_clone,
                                                    work_unit_id,
                                                    attempt_id,
                                                    &staged_traces,
                                                    &staged_witnesses,
                                                    &staged_sidecars,
                                                )
                                            } else {
                                                Ok((None, None, None))
                                            };

                                            let (trace_path, witnesses_path, sidecar_path) =
                                                match promotion_result {
                                                    Ok(paths) => paths,
                                                    Err(e) => {
                                                        eprintln!(
                                                            "ERROR: Failed to promote artifacts for unit {} attempt {}: {}. Re-queueing unit.",
                                                            work_unit_id, attempt_id, e
                                                        );
                                                        {
                                                            let mut queue = work_queue
                                                                .lock()
                                                                .unwrap_or_else(|e| e.into_inner());
                                                            let mut workers = active_workers
                                                                .lock()
                                                                .unwrap_or_else(|e| e.into_inner());
                                                            if workers
                                                                .get(&worker_id)
                                                                .map(|s| {
                                                                    s.active_task == range
                                                                        && s.attempt_id
                                                                            == attempt_id
                                                                })
                                                                .unwrap_or(false)
                                                            {
                                                                workers.remove(&worker_id);
                                                                queue.push(range.clone());
                                                            }
                                                        }
                                                        worker_heartbeats
                                                            .lock()
                                                            .unwrap_or_else(|e| e.into_inner())
                                                            .remove(&worker_id);
                                                        discard_staged_attempt(
                                                            &staging_dir_clone,
                                                            &staged_traces,
                                                            &staged_witnesses,
                                                            &staged_sidecars,
                                                            work_unit_id,
                                                            attempt_id,
                                                        );
                                                        checkpoint_notifier.mark_dirty();
                                                        continue;
                                                    }
                                                };

                                            let commit_result = {
                                                let mut workers = active_workers
                                                    .lock()
                                                    .unwrap_or_else(|e| e.into_inner());
                                                let mut completed = completed_set
                                                    .lock()
                                                    .unwrap_or_else(|e| e.into_inner());
                                                let mut retries = retry_counts
                                                    .lock()
                                                    .unwrap_or_else(|e| e.into_inner());
                                                let mut committed = committed_units
                                                    .lock()
                                                    .unwrap_or_else(|e| e.into_inner());

                                                let still_matches = workers
                                                    .get(&worker_id)
                                                    .map(|s| {
                                                        s.active_task == range
                                                            && s.attempt_id == attempt_id
                                                    })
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
                                                                witnesses_path: witnesses_path
                                                                    .clone(),
                                                                sidecar_path: sidecar_path.clone(),
                                                            },
                                                        );
                                                    }
                                                    let all_done = completed.len() >= total_units;
                                                    Some((is_new, all_done))
                                                } else {
                                                    None
                                                }
                                            };

                                            if let Some((is_new, all_done)) = commit_result {
                                                worker_heartbeats
                                                    .lock()
                                                    .unwrap_or_else(|e| e.into_inner())
                                                    .remove(&worker_id);
                                                unit_interruption_counts
                                                    .lock()
                                                    .unwrap_or_else(|e| e.into_inner())
                                                    .remove(&range);
                                                if !is_new {
                                                    discard_staged_attempt(
                                                        &staging_dir_clone,
                                                        &staged_traces,
                                                        &staged_witnesses,
                                                        &staged_sidecars,
                                                        work_unit_id,
                                                        attempt_id,
                                                    );
                                                }
                                                checkpoint_notifier.mark_dirty();
                                                if all_done {
                                                    if let Ok(p4_json) = serde_json::to_string(
                                                        &crate::events::SearchEvent::Phase {
                                                            phase: 4,
                                                            name: "All work units completed"
                                                                .to_string(),
                                                        },
                                                    ) {
                                                        println!("{}", p4_json);
                                                    }
                                                    is_finished_worker
                                                        .store(true, Ordering::SeqCst);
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
                                                    &staging_dir_clone,
                                                    &staged_traces,
                                                    &staged_witnesses,
                                                    &staged_sidecars,
                                                    work_unit_id,
                                                    attempt_id,
                                                );
                                            }
                                        } else {
                                            println!(
                                                "Worker {} completion event dropped: range {:?} does not match active worker task.",
                                                worker_id, range
                                            );
                                        }
                                    }
                                    crate::events::SearchEvent::DFSInterrupted {
                                        total_branches: _,
                                        ap: _,
                                        rp: _,
                                        bp: _,
                                        math_interruptions,
                                        error_metadata,
                                        range,
                                    } => {
                                        let interrupted_state = {
                                            let mut queue = work_queue
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner());
                                            let mut workers = active_workers
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner());
                                            let mut retries = retry_counts
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner());

                                            let matches_active = workers
                                                .get(&worker_id)
                                                .map(|state| state.active_task == range)
                                                .unwrap_or(false);

                                            if matches_active {
                                                let active_state =
                                                    workers.remove(&worker_id).unwrap();
                                                let current_retries =
                                                    retries.entry(range.clone()).or_insert(0);
                                                *current_retries += 1;
                                                let attempt_count = *current_retries;
                                                queue.push(range.clone());
                                                Some((active_state, attempt_count))
                                            } else {
                                                None
                                            }
                                        };

                                        if let Some((active_state, attempt_count)) =
                                            interrupted_state
                                        {
                                            worker_heartbeats
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner())
                                                .remove(&worker_id);
                                            discard_staged_attempt(
                                                &staging_dir_clone,
                                                &staged_traces,
                                                &staged_witnesses,
                                                &staged_sidecars,
                                                active_state.work_unit_id,
                                                active_state.attempt_id,
                                            );

                                            *unit_interruption_counts
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner())
                                                .entry(range.clone())
                                                .or_insert(0) += math_interruptions;

                                            interruption_diagnostics
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner())
                                                .push(format!(
                                                    "unit {} attempt {} interrupted ({}): {}",
                                                    active_state.work_unit_id,
                                                    active_state.attempt_id,
                                                    math_interruptions,
                                                    error_metadata
                                                ));

                                            checkpoint_notifier.mark_dirty();

                                            if attempt_count <= DEFAULT_MAX_RETRIES {
                                                eprintln!(
                                                    "Work unit interrupted due to math error ({}); attempt {}/{} for range {:?}. Discarded staged artifacts and re-queueing task.",
                                                    error_metadata,
                                                    attempt_count,
                                                    DEFAULT_MAX_RETRIES,
                                                    range
                                                );
                                            } else {
                                                eprintln!(
                                                    "FATAL: Work unit {:?} exceeded maximum retry limit ({}/{}). Stopping search execution.",
                                                    range, attempt_count, DEFAULT_MAX_RETRIES
                                                );
                                                is_failed_worker.store(true, Ordering::SeqCst);
                                                is_finished_worker.store(true, Ordering::SeqCst);
                                            }
                                        } else {
                                            println!(
                                                "Worker {} interruption event dropped: range {:?} does not match active worker task.",
                                                worker_id, range
                                            );
                                        }
                                    }
                                    crate::events::SearchEvent::DFSComplete {
                                        total_branches: _,
                                        ap: _,
                                        rp: _,
                                        bp: _,
                                        math_interruptions,
                                        range,
                                    } => {
                                        let interrupted_state = {
                                            let mut queue = work_queue
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner());
                                            let mut workers = active_workers
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner());
                                            let mut retries = retry_counts
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner());

                                            let matches_active = workers
                                                .get(&worker_id)
                                                .map(|state| state.active_task == range)
                                                .unwrap_or(false);

                                            if matches_active {
                                                let active_state =
                                                    workers.remove(&worker_id).unwrap();
                                                let current_retries =
                                                    retries.entry(range.clone()).or_insert(0);
                                                *current_retries += 1;
                                                let attempt_count = *current_retries;
                                                queue.push(range.clone());
                                                Some((active_state, attempt_count))
                                            } else {
                                                None
                                            }
                                        };

                                        if let Some((active_state, attempt_count)) =
                                            interrupted_state
                                        {
                                            worker_heartbeats
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner())
                                                .remove(&worker_id);
                                            discard_staged_attempt(
                                                &staging_dir_clone,
                                                &staged_traces,
                                                &staged_witnesses,
                                                &staged_sidecars,
                                                active_state.work_unit_id,
                                                active_state.attempt_id,
                                            );

                                            *unit_interruption_counts
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner())
                                                .entry(range.clone())
                                                .or_insert(0) += math_interruptions;

                                            let metadata = format!(
                                                "Work unit interrupted with {} math error(s)",
                                                math_interruptions
                                            );

                                            interruption_diagnostics
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner())
                                                .push(format!(
                                                    "unit {} attempt {} reported nonzero math_interruptions ({})",
                                                    active_state.work_unit_id,
                                                    active_state.attempt_id,
                                                    math_interruptions
                                                ));

                                            checkpoint_notifier.mark_dirty();

                                            if attempt_count <= DEFAULT_MAX_RETRIES {
                                                eprintln!(
                                                    "Work unit interrupted due to math error ({}); attempt {}/{} for range {:?}. Discarded staged artifacts and re-queueing task.",
                                                    metadata,
                                                    attempt_count,
                                                    DEFAULT_MAX_RETRIES,
                                                    range
                                                );
                                            } else {
                                                eprintln!(
                                                    "FATAL: Work unit {:?} exceeded maximum retry limit ({}/{}). Stopping search execution.",
                                                    range, attempt_count, DEFAULT_MAX_RETRIES
                                                );
                                                is_failed_worker.store(true, Ordering::SeqCst);
                                                is_finished_worker.store(true, Ordering::SeqCst);
                                            }
                                        } else {
                                            println!(
                                                "Worker {} interruption event dropped: range {:?} does not match active worker task.",
                                                worker_id, range
                                            );
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }

                    // Connection closed unexpectedly
                    let disconnected_state = {
                        let mut queue = work_queue.lock().unwrap_or_else(|e| e.into_inner());
                        let mut workers = active_workers.lock().unwrap_or_else(|e| e.into_inner());
                        let removed = workers.remove(&worker_id);
                        if let Some(ref state) = removed {
                            queue.push(state.active_task.clone());
                        }
                        removed
                    };
                    worker_heartbeats
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .remove(&worker_id);
                    if let Some(state) = disconnected_state {
                        println!(
                            "Worker {} disconnected unexpectedly (unit {}, attempt {}). Discarding staged artifacts and recovering task.",
                            worker_id, state.work_unit_id, state.attempt_id
                        );
                        discard_staged_attempt(
                            &staging_dir_clone,
                            &staged_traces,
                            &staged_witnesses,
                            &staged_sidecars,
                            state.work_unit_id,
                            state.attempt_id,
                        );
                        interruption_diagnostics
                            .lock()
                            .unwrap_or_else(|e| e.into_inner())
                            .push(format!(
                                "Worker {} unexpected disconnect on unit {} attempt {}",
                                worker_id, state.work_unit_id, state.attempt_id
                            ));
                        checkpoint_notifier.mark_dirty();
                    }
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

    // Re-queue any remaining active units and discard their staged attempts before final flush.
    let remaining_active: Vec<(usize, ActiveWorkerState)> = {
        let mut queue = work_queue.lock().unwrap_or_else(|e| e.into_inner());
        let mut workers = active_workers.lock().unwrap_or_else(|e| e.into_inner());
        let drained: Vec<(usize, ActiveWorkerState)> = workers.drain().collect();
        for (_, state) in &drained {
            queue.push(state.active_task.clone());
        }
        drained
    };
    if !remaining_active.is_empty() {
        {
            let mut heartbeats = worker_heartbeats.lock().unwrap_or_else(|e| e.into_inner());
            for (id, _) in &remaining_active {
                heartbeats.remove(id);
            }
        }
        for (_, state) in &remaining_active {
            discard_staged_attempt(
                &staging_dir,
                &staged_traces,
                &staged_witnesses,
                &staged_sidecars,
                state.work_unit_id,
                state.attempt_id,
            );
        }
    }

    // Signal shutdown to monitor, status threads, and flush final checkpoint state durably before returning.
    let interrupted_by_signal = interrupted_by_signal || shutdown_flag.load(Ordering::Acquire);
    is_finished.store(true, Ordering::SeqCst);
    if interrupted_by_signal || !remaining_active.is_empty() {
        checkpoint_notifier.mark_dirty();
    }
    let _ = status_log_handle.join();
    if let Some(handle) = status_http_handle {
        let _ = handle.join();
    }
    checkpoint_notifier.shutdown();
    let _ = checkpoint_writer_handle.join();

    let completed_count = completed_set
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .len();
    let is_complete = total_units > 0
        && completed_count >= total_units
        && !is_failed.load(Ordering::SeqCst)
        && !interrupted_by_signal;

    if !is_complete {
        println!(
            "Warning: Partial controller run ended. Completed {} of {} work units.",
            completed_count, total_units
        );
        println!("Preserving {} for task recovery.", checkpoint_path);
    }

    // Only report unrecovered math_interruptions for units that failed to complete
    let unrecovered_math_interruptions: usize = if is_complete {
        0
    } else {
        unit_interruption_counts
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .values()
            .sum()
    };

    let diagnostics = interruption_diagnostics
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone();

    let committed_map = committed_units.lock().unwrap_or_else(|e| e.into_inner());
    let completed_guard = completed_set.lock().unwrap_or_else(|e| e.into_inner());
    aggregate_controller_output(
        &committed_map,
        &completed_guard,
        is_complete,
        interrupted_by_signal,
        unrecovered_math_interruptions,
        diagnostics,
        staging_dir,
        total_units,
    )
}
