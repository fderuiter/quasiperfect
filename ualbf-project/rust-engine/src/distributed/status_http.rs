use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use super::checkpoint::ActiveWorkerState;
use super::protocol::{constant_time_eq, ControllerError, RangeWorkUnit};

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
            let queue = self
                .work_queue
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            let workers = self
                .active_workers
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            let completed_guard = self
                .completed_set
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            let retry_guard = self
                .retry_counts
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            let heartbeats = self
                .worker_heartbeats
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);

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

pub(super) const STATUS_HTTP_IO_TIMEOUT: Duration = Duration::from_secs(2);
pub(super) const STATUS_HTTP_MAX_HEADER_BYTES: usize = 4096;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct StatusHttpResponse {
    pub(super) status_line: &'static str,
    pub(super) content_type: &'static str,
    pub(super) extra_headers: &'static str,
    pub(super) body: Vec<u8>,
}

pub(super) fn write_status_http_response<W: Write>(
    stream: &mut W,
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

/// Pure HTTP/1.1 status request parser, authenticator, and router decoupled from socket I/O.
pub(super) fn route_status_request(
    header_slice: &[u8],
    status_state: &ControllerStatusState,
    cluster_token: &str,
) -> StatusHttpResponse {
    if header_slice.len() > STATUS_HTTP_MAX_HEADER_BYTES {
        return StatusHttpResponse {
            status_line: "431 Request Header Fields Too Large",
            content_type: "application/json",
            extra_headers: "",
            body: b"{\"error\":\"headers_too_large\"}\n".to_vec(),
        };
    }

    let Ok(header_text) = std::str::from_utf8(header_slice) else {
        return StatusHttpResponse {
            status_line: "400 Bad Request",
            content_type: "application/json",
            extra_headers: "",
            body: b"{\"error\":\"invalid_utf8\"}\n".to_vec(),
        };
    };

    let Some(request_line) = header_text.lines().next() else {
        return StatusHttpResponse {
            status_line: "400 Bad Request",
            content_type: "application/json",
            extra_headers: "",
            body: b"{\"error\":\"empty_request\"}\n".to_vec(),
        };
    };

    let mut parts = request_line.split_whitespace();
    let (Some(method), Some(target)) = (parts.next(), parts.next()) else {
        return StatusHttpResponse {
            status_line: "400 Bad Request",
            content_type: "application/json",
            extra_headers: "",
            body: b"{\"error\":\"malformed_request_line\"}\n".to_vec(),
        };
    };

    if method != "GET" {
        return StatusHttpResponse {
            status_line: "405 Method Not Allowed",
            content_type: "application/json",
            extra_headers: "Allow: GET\r\n",
            body: b"{\"error\":\"method_not_allowed\"}\n".to_vec(),
        };
    }

    let path = target.split('?').next().unwrap_or(target);
    match path {
        "/healthz" => StatusHttpResponse {
            status_line: "200 OK",
            content_type: "text/plain",
            extra_headers: "",
            body: b"ok\n".to_vec(),
        },
        "/status" => {
            if !cluster_token.is_empty() {
                let authorized = extract_bearer_token(header_text)
                    .map(|tok| constant_time_eq(tok.as_bytes(), cluster_token.as_bytes()))
                    .unwrap_or(false);
                if !authorized {
                    return StatusHttpResponse {
                        status_line: "401 Unauthorized",
                        content_type: "application/json",
                        extra_headers: "WWW-Authenticate: Bearer\r\n",
                        body: b"{\"error\":\"unauthorized\"}\n".to_vec(),
                    };
                }
            }
            let snapshot = status_state.snapshot();
            match serde_json::to_vec(&snapshot) {
                Ok(body) => StatusHttpResponse {
                    status_line: "200 OK",
                    content_type: "application/json",
                    extra_headers: "",
                    body,
                },
                Err(_) => StatusHttpResponse {
                    status_line: "500 Internal Server Error",
                    content_type: "application/json",
                    extra_headers: "",
                    body: b"{\"error\":\"serialization_failed\"}\n".to_vec(),
                },
            }
        }
        _ => StatusHttpResponse {
            status_line: "404 Not Found",
            content_type: "application/json",
            extra_headers: "",
            body: b"{\"error\":\"not_found\"}\n".to_vec(),
        },
    }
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
        Some(end) => &buf[..end],
        None => &buf[..],
    };

    let response = route_status_request(header_slice, status_state, cluster_token);
    write_status_http_response(
        &mut stream,
        response.status_line,
        response.content_type,
        response.extra_headers,
        &response.body,
    );
}

pub(super) fn spawn_controller_status_http_server(
    status_addr: Option<&str>,
    status_state: &Arc<ControllerStatusState>,
    is_finished: &Arc<AtomicBool>,
    shared_token: &Arc<String>,
) -> Result<Option<thread::JoinHandle<()>>, ControllerError> {
    let Some(s_addr) = status_addr else {
        return Ok(None);
    };
    let status_listener = match TcpListener::bind(s_addr) {
        Ok(l) => l,
        Err(e) => {
            eprintln!(
                "Failed to bind controller status HTTP server to {}: {}",
                s_addr, e
            );
            return Err(ControllerError::BindError {
                addr: s_addr.to_string(),
                source: e,
            });
        }
    };
    let _ = status_listener.set_nonblocking(true);
    println!("Controller HTTP status server listening on {}", s_addr);

    let status_state_http = Arc::clone(status_state);
    let is_finished_http = Arc::clone(is_finished);
    let token_http = Arc::clone(shared_token);

    Ok(Some(thread::spawn(move || {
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
    })))
}
