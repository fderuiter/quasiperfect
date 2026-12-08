use crate::math::factorization::CompositenessWitness;
use crate::math_utils::SigmaCache;
use crate::schema_generated::Prefix;
use crate::types::UintExt;
use crate::types::{Int, PrimePower, Uint};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::io::{BufRead, BufReader, BufWriter, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex};
use std::thread;

fn default_mod3_partition() -> crate::obstruction::Mod3Partition {
    crate::obstruction::Mod3Partition::DivisibleBy3
}

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq, Hash)]
pub struct RangeWorkUnit {
    #[serde(default = "default_mod3_partition")]
    pub partition: crate::obstruction::Mod3Partition,
    pub start_bound: Vec<u64>,
    pub end_bound: Vec<u64>,
}

/// Verifies that both disjoint Mod-3 partitions (`DivisibleBy3` and `CoprimeTo3`)
/// are present and each forms a complete, continuous path cover (`[] -> []`).
#[allow(dead_code)]
pub fn verify_both_partitions_complete(ranges: &[RangeWorkUnit]) -> Result<(), String> {
    let has_div3 = ranges
        .iter()
        .any(|r| r.partition == crate::obstruction::Mod3Partition::DivisibleBy3);
    let has_cop3 = ranges
        .iter()
        .any(|r| r.partition == crate::obstruction::Mod3Partition::CoprimeTo3);
    if !has_div3 || !has_cop3 {
        return Err(format!(
            "Incomplete mod-3 partition coverage: divisible_by_3={}, coprime_to_3={}. Both disjoint partitions must complete before signing.",
            has_div3, has_cop3
        ));
    }
    let json = serde_json::to_string(ranges)
        .map_err(|e| format!("Failed to serialize explored ranges: {}", e))?;
    let res_json = verification_lib::compute_path_continuity(&json)?;
    let res: verification_lib::ContinuityResult = serde_json::from_str(&res_json)
        .map_err(|e| format!("Failed to parse continuity result: {}", e))?;
    if !res.is_continuous || !res.gaps.is_empty() {
        return Err(format!(
            "Partition path continuity check failed: is_continuous={}, gaps={:?}",
            res.is_continuous, res.gaps
        ));
    }
    Ok(())
}

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct HandshakeConfig {
    pub target_min_log10: u32,
    pub target_max_log10: u32,
    pub sieve_limit: usize,
    pub max_exponent: u32,
    pub prefix_stop: u64,
    pub proof_mode: String,
    pub manifest_hash: String,
    pub verified_logic_hash: String,
}

impl HandshakeConfig {
    #[allow(dead_code)]
    pub fn default_from_policy() -> Self {
        let cfg = crate::policy::get_safe_config();
        Self {
            target_min_log10: cfg.target_min_log10,
            target_max_log10: cfg.target_max_log10,
            sieve_limit: cfg.sieve_limit,
            max_exponent: cfg.max_exponent,
            prefix_stop: cfg.prefix_stop,
            proof_mode: cfg.proof_mode.clone(),
            manifest_hash: String::new(),
            verified_logic_hash: String::new(),
        }
    }

    pub fn verify_parity(&self, other: &HandshakeConfig) -> Result<(), String> {
        let mut mismatches = Vec::new();
        if self.target_min_log10 != other.target_min_log10 {
            mismatches.push(format!(
                "target_min_log10 (controller={}, worker={})",
                self.target_min_log10, other.target_min_log10
            ));
        }
        if self.target_max_log10 != other.target_max_log10 {
            mismatches.push(format!(
                "target_max_log10 (controller={}, worker={})",
                self.target_max_log10, other.target_max_log10
            ));
        }
        if self.sieve_limit != other.sieve_limit {
            mismatches.push(format!(
                "sieve_limit (controller={}, worker={})",
                self.sieve_limit, other.sieve_limit
            ));
        }
        if self.max_exponent != other.max_exponent {
            mismatches.push(format!(
                "max_exponent (controller={}, worker={})",
                self.max_exponent, other.max_exponent
            ));
        }
        if self.prefix_stop != other.prefix_stop {
            mismatches.push(format!(
                "prefix_stop (controller={}, worker={})",
                self.prefix_stop, other.prefix_stop
            ));
        }
        if self.proof_mode != other.proof_mode {
            mismatches.push(format!(
                "proof_mode (controller={}, worker={})",
                self.proof_mode, other.proof_mode
            ));
        }
        if self.manifest_hash != other.manifest_hash {
            mismatches.push(format!(
                "manifest_hash (controller={}, worker={})",
                self.manifest_hash, other.manifest_hash
            ));
        }
        if self.verified_logic_hash != other.verified_logic_hash {
            mismatches.push(format!(
                "verified_logic_hash (controller={}, worker={})",
                self.verified_logic_hash, other.verified_logic_hash
            ));
        }
        if mismatches.is_empty() {
            Ok(())
        } else {
            Err(format!("Configuration mismatch: {}", mismatches.join(", ")))
        }
    }
}

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct WorkAssignment {
    pub work_unit_id: usize,
    pub attempt_id: u64,
    pub range: RangeWorkUnit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ControllerExecutionState {
    Uninitialized,
    Listening,
    Draining,
    Completed,
    Failed,
}

#[derive(Debug)]
pub enum ControllerError {
    BindError {
        addr: String,
        source: std::io::Error,
    },
    CheckpointValidationError(String),
    #[allow(dead_code)] // Reserved controller state error variant.
    InvalidState(ControllerExecutionState),
    #[allow(dead_code)] // Reserved controller execution error variant.
    ExecutionFailed,
}

impl std::fmt::Display for ControllerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ControllerError::BindError { addr, source } => {
                write!(
                    f,
                    "Failed to bind controller socket to {}: {}",
                    addr, source
                )
            }
            ControllerError::CheckpointValidationError(msg) => {
                write!(f, "{}", msg)
            }
            ControllerError::InvalidState(state) => {
                write!(f, "Controller in invalid state for operation: {:?}", state)
            }
            ControllerError::ExecutionFailed => {
                write!(f, "Controller execution failed")
            }
        }
    }
}

impl std::error::Error for ControllerError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            ControllerError::BindError { source, .. } => Some(source),
            _ => None,
        }
    }
}

#[derive(Debug)]
pub enum WorkerError {
    HandshakeRejected {
        reason: String,
    },
    ConnectionExhausted {
        addr: String,
        attempts: u32,
        last_error: std::io::Error,
    },
}

impl std::fmt::Display for WorkerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            WorkerError::HandshakeRejected { reason } => {
                write!(f, "Worker handshake rejected by controller: {}", reason)
            }
            WorkerError::ConnectionExhausted {
                addr,
                attempts,
                last_error,
            } => {
                write!(
                    f,
                    "Worker exhausted {} consecutive connection attempts to {}: {}",
                    attempts, addr, last_error
                )
            }
        }
    }
}

impl std::error::Error for WorkerError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            WorkerError::HandshakeRejected { .. } => None,
            WorkerError::ConnectionExhausted { last_error, .. } => Some(last_error),
        }
    }
}

pub struct WorkerRunOutput {
    pub telemetry: crate::dfs_tree::DfsTelemetry,
    pub explored_ranges: Vec<RangeWorkUnit>,
    pub interrupted_by_signal: bool,
}

impl std::fmt::Debug for WorkerRunOutput {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WorkerRunOutput")
            .field("total_branches", &self.telemetry.total_branches)
            .field("math_interruptions", &self.telemetry.math_interruptions)
            .field("explored_ranges", &self.explored_ranges)
            .field("interrupted_by_signal", &self.interrupted_by_signal)
            .finish()
    }
}

pub struct WorkerFailure {
    pub error: WorkerError,
    pub telemetry: crate::dfs_tree::DfsTelemetry,
    pub explored_ranges: Vec<RangeWorkUnit>,
}

impl std::fmt::Debug for WorkerFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WorkerFailure")
            .field("error", &self.error)
            .field("total_branches", &self.telemetry.total_branches)
            .field("math_interruptions", &self.telemetry.math_interruptions)
            .field("explored_ranges", &self.explored_ranges)
            .finish()
    }
}

impl std::fmt::Display for WorkerFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.error)
    }
}

impl std::error::Error for WorkerFailure {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

pub type WorkerRunResult = Result<WorkerRunOutput, WorkerFailure>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReconnectPolicy {
    pub initial_backoff: std::time::Duration,
    pub max_backoff: std::time::Duration,
    pub max_consecutive_failures: u32,
}

impl Default for ReconnectPolicy {
    fn default() -> Self {
        Self {
            initial_backoff: std::time::Duration::from_secs(1),
            max_backoff: std::time::Duration::from_secs(30),
            max_consecutive_failures: 10,
        }
    }
}

impl ReconnectPolicy {
    pub fn backoff_for_failure(&self, failure_count: u32) -> std::time::Duration {
        let shift = failure_count.saturating_sub(1).min(30);
        let multiplier = 1u32 << shift;
        self.initial_backoff
            .saturating_mul(multiplier)
            .min(self.max_backoff)
    }
}

impl RangeWorkUnit {
    pub fn task_id(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.hash(&mut hasher);
        hasher.finish()
    }
}

#[derive(Serialize, Deserialize, Debug)]
pub enum Message {
    HelloChallenge {
        nonce: String,
    },
    Hello {
        nonce: String,
        auth_tag: String,
        config: HandshakeConfig,
    },
    HelloAck {
        accepted: bool,
        error: Option<String>,
    },
    RequestWork,
    WorkUnit(Option<WorkAssignment>),
    TraceChunk {
        work_unit_id: usize,
        attempt_id: u64,
        seq: u64,
        lines: Vec<String>,
    },
    WitnessBatch {
        work_unit_id: usize,
        attempt_id: u64,
        lattice_witnesses: Vec<serde_json::Value>,
        compositeness_witnesses: Vec<CompositenessWitness>,
    },
    SidecarBatch {
        work_unit_id: usize,
        attempt_id: u64,
        candidates: Vec<crate::sidecar_resolver::UnresolvedCandidateRecord>,
    },
    Event(crate::events::SearchEvent),
    Heartbeat,
    ReleaseWork {
        work_unit_id: usize,
        attempt_id: u64,
    },
}

pub const MAX_FRAME_SIZE: usize = 16 * 1024 * 1024; // 16 MB limit
const STREAM_CHUNK_TARGET_BYTES: usize = 1024 * 1024; // 1 MiB target chunk size (< MAX_FRAME_SIZE)

/// Computes RFC 2104 HMAC-SHA256 using the existing `sha2` crate.
pub fn hmac_sha256(key: &[u8], message: &[u8]) -> [u8; 32] {
    const BLOCK_SIZE: usize = 64;
    let mut key_block = [0u8; BLOCK_SIZE];
    if key.len() > BLOCK_SIZE {
        let digest = Sha256::digest(key);
        key_block[..32].copy_from_slice(&digest);
    } else {
        key_block[..key.len()].copy_from_slice(key);
    }

    let mut ipad = [0x36u8; BLOCK_SIZE];
    let mut opad = [0x5cu8; BLOCK_SIZE];
    for i in 0..BLOCK_SIZE {
        ipad[i] ^= key_block[i];
        opad[i] ^= key_block[i];
    }

    let mut inner = Sha256::new();
    inner.update(ipad);
    inner.update(message);
    let inner_hash = inner.finalize();

    let mut outer = Sha256::new();
    outer.update(opad);
    outer.update(inner_hash);
    let outer_hash = outer.finalize();

    let mut out = [0u8; 32];
    out.copy_from_slice(&outer_hash);
    out
}

pub fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

pub fn compute_handshake_hmac(token: &str, nonce: &str, config: &HandshakeConfig) -> String {
    let payload = format!(
        "{}|{}|{}|{}|{}|{}|{}|{}|{}",
        nonce,
        config.target_min_log10,
        config.target_max_log10,
        config.sieve_limit,
        config.max_exponent,
        config.prefix_stop,
        config.proof_mode,
        config.manifest_hash,
        config.verified_logic_hash
    );
    hex::encode(hmac_sha256(token.as_bytes(), payload.as_bytes()))
}

fn generate_controller_nonce(worker_id: usize) -> String {
    let mut entropy = [0u8; 32];
    if let Ok(mut urandom) = std::fs::File::open("/dev/urandom") {
        if urandom.read_exact(&mut entropy).is_ok() {
            return hex::encode(entropy);
        }
    }
    static NONCE_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    let seq = NONCE_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let now_nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let mut hasher = Sha256::new();
    hasher.update(now_nanos.to_le_bytes());
    hasher.update(std::process::id().to_le_bytes());
    hasher.update(worker_id.to_le_bytes());
    hasher.update(seq.to_le_bytes());
    hex::encode(hasher.finalize())
}

pub fn perform_worker_handshake(
    reader: &mut TcpStream,
    stream_mutex: &Arc<Mutex<TcpStream>>,
    cluster_token: &str,
    config: &HandshakeConfig,
) -> std::io::Result<()> {
    let challenge: Message = recv_message(reader)?;
    let nonce = match challenge {
        Message::HelloChallenge { nonce } => nonce,
        other => {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("Expected HelloChallenge from controller, got {:?}", other),
            ));
        }
    };

    let auth_tag = compute_handshake_hmac(cluster_token, &nonce, config);
    send_message(
        stream_mutex,
        &Message::Hello {
            nonce,
            auth_tag,
            config: config.clone(),
        },
    )?;

    let ack: Message = recv_message(reader)?;
    match ack {
        Message::HelloAck {
            accepted: true,
            error: _,
        } => Ok(()),
        Message::HelloAck {
            accepted: false,
            error,
        } => Err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            error.unwrap_or_else(|| "Controller rejected handshake".to_string()),
        )),
        other => Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            format!("Expected HelloAck from controller, got {:?}", other),
        )),
    }
}

pub fn write_framed_msg<W: Write, T: Serialize>(writer: &mut W, msg: &T) -> std::io::Result<()> {
    let payload = serde_json::to_vec(msg)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e.to_string()))?;
    if payload.len() > MAX_FRAME_SIZE {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!(
                "Payload size {} exceeds max frame limit {}",
                payload.len(),
                MAX_FRAME_SIZE
            ),
        ));
    }
    let header = (payload.len() as u32).to_be_bytes();
    writer.write_all(&header)?;
    writer.write_all(&payload)?;
    writer.flush()?;
    Ok(())
}

pub fn send_message<T: Serialize>(
    stream_mutex: &Arc<Mutex<TcpStream>>,
    msg: &T,
) -> std::io::Result<()> {
    let mut stream = stream_mutex.lock().unwrap_or_else(|e| e.into_inner());
    write_framed_msg(&mut *stream, msg)
}

pub fn read_framed_payload<R: Read>(reader: &mut R) -> std::io::Result<Vec<u8>> {
    let mut header_buf = [0u8; 4];
    reader.read_exact(&mut header_buf)?;
    let length = u32::from_be_bytes(header_buf) as usize;
    if length > MAX_FRAME_SIZE {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            format!(
                "Frame size {} exceeds max frame limit {}",
                length, MAX_FRAME_SIZE
            ),
        ));
    }
    let mut payload = vec![0u8; length];
    reader.read_exact(&mut payload)?;
    Ok(payload)
}

pub fn recv_message<R: Read, T: for<'a> Deserialize<'a>>(reader: &mut R) -> std::io::Result<T> {
    let payload = read_framed_payload(reader)?;
    serde_json::from_slice(&payload)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e.to_string()))
}

pub fn generate_work_units(
    components: &[PrimePower],
    target_bound: &Uint,
    depth_limit: usize,
    partition: crate::obstruction::Mod3Partition,
) -> Vec<RangeWorkUnit> {
    let lazy_cache: crate::backbone::LazyFactorCache = std::sync::Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(components.len())
            .collect(),
    );
    let backbone = crate::backbone::SearchBackbone::new(components, &lazy_cache);

    let mut units = Vec::new();
    for i in 0..components.len() {
        let comp = &components[i];
        if partition == crate::obstruction::Mod3Partition::DivisibleBy3 && comp.p != 3 {
            continue;
        }
        if partition == crate::obstruction::Mod3Partition::CoprimeTo3 && comp.p == 3 {
            continue;
        }
        let mut curr = Prefix {
            n_l: comp.val,
            s_l: comp.sigma,
            last_idx: i + 1,
            factors: vec![comp.p],
            sigma_factors_u64: {
                let mut su = Vec::new();
                for sf in &comp.sigma_factors {
                    if *sf <= Uint::from_u128((u64::MAX) as u128) {
                        su.push(sf.as_u64());
                    }
                }
                su
            },
            sigma_factors: comp.sigma_factors.clone(),
            active_mask: backbone.compatibility_matrix[i].clone().into(),
            sigma_mod24: (comp.sigma % Uint::from_u64(24)).as_u32(),
        };
        expand_work_units(
            &mut curr,
            components,
            target_bound,
            depth_limit,
            0,
            &mut units,
            &backbone,
        );
    }

    let mut paths: Vec<Vec<u64>> = units.into_iter().map(|u| u.factors).collect();
    // Sort paths lexicographically and deduplicate
    paths.sort();
    paths.dedup();

    let mut ranges = Vec::new();
    if paths.is_empty() {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: vec![],
        });
    } else {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: paths[0].clone(),
        });
        for i in 0..paths.len() - 1 {
            ranges.push(RangeWorkUnit {
                partition,
                start_bound: paths[i].clone(),
                end_bound: paths[i + 1].clone(),
            });
        }
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: paths.last().unwrap().clone(),
            end_bound: vec![],
        });
    }
    ranges
}

fn expand_work_units(
    curr: &mut Prefix,
    components: &[PrimePower],
    target_bound: &Uint,
    depth_limit: usize,
    depth: usize,
    units: &mut Vec<Prefix>,
    backbone: &crate::backbone::SearchBackbone,
) {
    if curr.n_l > *target_bound {
        return;
    }
    if depth >= depth_limit {
        units.push(curr.clone());
        return;
    }

    for i in curr.last_idx..components.len() {
        let comp = &components[i];
        if !curr.factors.contains(&comp.p) {
            let row = &backbone.compatibility_matrix[i];
            let saved_state = curr.capture_state_and_intersect(row);
            if let Some(next_n_l) = saved_state.n_l.checked_mul(comp.val) {
                if next_n_l <= *target_bound {
                    if let Some(next_s_l) = saved_state.s_l.checked_mul(comp.sigma) {
                        curr.n_l = next_n_l;
                        curr.s_l = next_s_l;
                        curr.last_idx = i + 1;
                        curr.factors.push(comp.p);
                        curr.sigma_factors.extend_from_slice(&comp.sigma_factors);
                        for sf in &comp.sigma_factors {
                            if *sf <= Uint::from_u128(u64::MAX as u128) {
                                curr.sigma_factors_u64.push(sf.as_u64());
                            }
                        }

                        expand_work_units(
                            curr,
                            components,
                            target_bound,
                            depth_limit,
                            depth + 1,
                            units,
                            backbone,
                        );
                    }
                }
            }
            curr.restore_state(&saved_state);
        }
    }
}

use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

use std::collections::{HashMap, HashSet};
use std::time::{Duration, Instant};

pub const DEFAULT_MAX_RETRIES: usize = 3;

struct ActiveWorkerState {
    work_unit_id: usize,
    attempt_id: u64,
    active_task: RangeWorkUnit,
    #[allow(dead_code)]
    last_heartbeat: Instant,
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

struct ControllerStatusState {
    work_queue: Arc<Mutex<Vec<RangeWorkUnit>>>,
    active_workers: Arc<Mutex<HashMap<usize, ActiveWorkerState>>>,
    completed_set: Arc<Mutex<HashSet<RangeWorkUnit>>>,
    retry_counts: Arc<Mutex<HashMap<RangeWorkUnit, usize>>>,
    worker_heartbeats: Arc<Mutex<HashMap<usize, Instant>>>,
    total_units: usize,
    initial_completed: usize,
    started_at: Instant,
}

impl ControllerStatusState {
    /// Captures a consistent controller status snapshot using the exact lock acquisition order
    /// (`work_queue`, `active_workers`, `completed_set`, `retry_counts`, `worker_heartbeats`)
    /// and releases all locks before computing rates/ETA or performing any formatting/I/O.
    fn snapshot(&self) -> ControllerStatusSnapshot {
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

fn write_status_http_response(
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

fn find_http_header_end(buf: &[u8]) -> Option<usize> {
    if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
        return Some(pos + 4);
    }
    if let Some(pos) = buf.windows(2).position(|w| w == b"\n\n") {
        return Some(pos + 2);
    }
    None
}

fn extract_bearer_token(headers: &str) -> Option<&str> {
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

fn handle_status_http_connection(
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

type StagedSidecarMap =
    HashMap<(usize, u64), Vec<crate::sidecar_resolver::UnresolvedCandidateRecord>>;
type PromotedUnitPaths = (Option<String>, Option<String>, Option<String>);

fn discard_staged_attempt(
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

fn build_checkpoint_schema(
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
fn save_checkpoint(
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
/// drain controls and periodic/HTTP status reporting into a single extensible struct.
pub struct ControllerRunOptions<'a> {
    pub shutdown_flag: Option<&'a AtomicBool>,
    pub drain_timeout: Duration,
    pub status_addr: Option<&'a str>,
    pub status_interval_sec: u64,
}

impl Default for ControllerRunOptions<'_> {
    fn default() -> Self {
        Self {
            shutdown_flag: None,
            drain_timeout: Duration::from_secs(crate::policy::get_safe_config().drain_timeout_sec),
            status_addr: None,
            status_interval_sec: 30,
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
type StatusEmitHook = Arc<dyn Fn(&crate::events::SearchEvent) + Send + Sync>;

#[allow(clippy::too_many_arguments)]
fn aggregate_controller_output(
    committed_units: &HashMap<RangeWorkUnit, CommittedUnitArtifact>,
    completed_set: &HashSet<RangeWorkUnit>,
    is_complete: bool,
    interrupted_by_signal: bool,
    unrecovered_math_interruptions: usize,
    interruption_diagnostics: Vec<String>,
    staging_dir: PathBuf,
    total_work_units: usize,
) -> ControllerRunOutput {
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
            if let Ok(bytes) = std::fs::read(wp) {
                if let Ok(w) = serde_json::from_slice::<StagedAttemptWitnesses>(&bytes) {
                    all_lattice_witnesses.extend(w.lattice_witnesses);
                    all_compositeness_witnesses.extend(w.compositeness_witnesses);
                }
            }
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

    ControllerRunOutput {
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
    }
}

#[allow(clippy::too_many_arguments)]
fn run_controller_with_config_impl(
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
    let staged_witnesses: Arc<Mutex<HashMap<(usize, u64), StagedAttemptWitnesses>>> =
        Arc::new(Mutex::new(HashMap::new()));
    let staged_sidecars: Arc<Mutex<StagedSidecarMap>> = Arc::new(Mutex::new(HashMap::new()));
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
        return Ok(aggregate_controller_output(
            &committed_map,
            &completed_guard,
            true,
            false,
            0,
            Vec::new(),
            staging_dir,
            total_units,
        ));
    }

    let _ = std::fs::create_dir_all(&staging_dir);

    // Dedicated coalescing background checkpoint writer thread.
    // If loaded from disk, mark dirty version 1 so the normalized schema is persisted asynchronously.
    let checkpoint_notifier = CheckpointNotifier::new(prepared.loaded_from_disk);
    let checkpoint_writer_handle = {
        let writer_state = Arc::clone(&checkpoint_notifier.state);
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
            loop {
                let target_version = {
                    let (lock, cvar) = &*writer_state;
                    let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                    while st.dirty_version == written_version && !st.shutdown {
                        st = cvar.wait(st).unwrap_or_else(|e| e.into_inner());
                    }
                    if st.dirty_version == written_version && st.shutdown {
                        break;
                    }
                    st.dirty_version
                };

                // Acquire all state locks in exact lock order, snapshot in memory, and drop
                // all locks before JSON serialization and disk I/O.
                let schema = {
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
                    build_checkpoint_schema(
                        &queue,
                        &workers,
                        &completed,
                        &retries,
                        &committed,
                        next_attempt_id,
                        Some(handshake_config_writer.clone()),
                    )
                };

                write_checkpoint_schema(
                    &checkpoint_path_writer,
                    &schema,
                    #[cfg(test)]
                    on_write_hook.as_deref(),
                );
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
                let staged_witnesses = Arc::clone(&staged_witnesses);
                let staged_sidecars = Arc::clone(&staged_sidecars);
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
                                seq: _,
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
                                    if !lines.is_empty() {
                                        let _ = std::fs::create_dir_all(&staging_dir_clone);
                                        let path = staged_trace_path(
                                            &staging_dir_clone,
                                            work_unit_id,
                                            attempt_id,
                                        );
                                        if let Ok(file) = std::fs::OpenOptions::new()
                                            .create(true)
                                            .append(true)
                                            .open(&path)
                                        {
                                            let mut writer = BufWriter::new(file);
                                            for line in lines {
                                                let _ = writer.write_all(line.as_bytes());
                                                let _ = writer.write_all(b"\n");
                                            }
                                            let _ = writer.flush();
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
                                            let already_completed = completed_set
                                                .lock()
                                                .unwrap_or_else(|e| e.into_inner())
                                                .contains(&range);

                                            // Promote staged trace, witnesses, and sidecar records outside all state locks.
                                            let promotion_result: Result<
                                                PromotedUnitPaths,
                                                std::io::Error,
                                            > = if !already_completed {
                                                let staged_trace = staged_trace_path(
                                                    &staging_dir_clone,
                                                    work_unit_id,
                                                    attempt_id,
                                                );
                                                let tp = if staged_trace.exists() {
                                                    let dst = committed_trace_path(
                                                        &staging_dir_clone,
                                                        work_unit_id,
                                                    );
                                                    if std::fs::rename(&staged_trace, &dst).is_ok()
                                                    {
                                                        Some(dst.to_string_lossy().to_string())
                                                    } else {
                                                        None
                                                    }
                                                } else {
                                                    None
                                                };

                                                let staged_w = staged_witnesses
                                                    .lock()
                                                    .unwrap_or_else(|e| e.into_inner())
                                                    .remove(&(work_unit_id, attempt_id));
                                                let wp = if let Some(w) = staged_w {
                                                    if !w.lattice_witnesses.is_empty()
                                                        || !w.compositeness_witnesses.is_empty()
                                                    {
                                                        let _ = std::fs::create_dir_all(
                                                            &staging_dir_clone,
                                                        );
                                                        let dst = committed_witnesses_path(
                                                            &staging_dir_clone,
                                                            work_unit_id,
                                                        );
                                                        if let Ok(json) = serde_json::to_vec(&w) {
                                                            if std::fs::write(&dst, json).is_ok() {
                                                                Some(
                                                                    dst.to_string_lossy()
                                                                        .to_string(),
                                                                )
                                                            } else {
                                                                None
                                                            }
                                                        } else {
                                                            None
                                                        }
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
                                                        std::fs::create_dir_all(&staging_dir_clone)
                                                            .and_then(|_| {
                                                                let dst = committed_sidecar_path(
                                                                    &staging_dir_clone,
                                                                    work_unit_id,
                                                                );
                                                                write_sidecar_records_atomic(
                                                                    &dst, &recs,
                                                                )
                                                                .map(|_| {
                                                                    Some(
                                                                        dst.to_string_lossy()
                                                                            .to_string(),
                                                                    )
                                                                })
                                                            })
                                                    } else {
                                                        Ok(None)
                                                    }
                                                } else {
                                                    Ok(None)
                                                };

                                                sp.map(|sidecar_path| (tp, wp, sidecar_path))
                                            } else {
                                                Ok((None, None, None))
                                            };

                                            let (trace_path, witnesses_path, sidecar_path) =
                                                match promotion_result {
                                                    Ok(paths) => paths,
                                                    Err(e) => {
                                                        eprintln!(
                                                            "ERROR: Failed to commit sidecar artifact for unit {} attempt {}: {}. Re-queueing unit.",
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
                                                                trace_path,
                                                                witnesses_path,
                                                                sidecar_path,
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
    Ok(aggregate_controller_output(
        &committed_map,
        &completed_guard,
        is_complete,
        interrupted_by_signal,
        unrecovered_math_interruptions,
        diagnostics,
        staging_dir,
        total_units,
    ))
}

fn stream_witnesses_in_batches(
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

fn stream_sidecar_candidates_in_batches(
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

fn clear_local_witness_stores() {
    #[cfg(feature = "lattice")]
    crate::lattice::clear_lattice_witnesses();
    crate::math_utils::clear_compositeness_witnesses();
}

fn is_fatal_handshake_error(err: &std::io::Error) -> bool {
    matches!(
        err.kind(),
        std::io::ErrorKind::PermissionDenied | std::io::ErrorKind::InvalidData
    )
}

fn is_draining_handshake_error(err: &std::io::Error) -> bool {
    err.kind() == std::io::ErrorKind::PermissionDenied
        && err.to_string().to_lowercase().contains("draining")
}

fn sleep_interruptible(duration: Duration, shutdown_flag: &AtomicBool) -> bool {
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

enum ConnectOutcome {
    Connected(TcpStream, Arc<Mutex<TcpStream>>),
    ControllerDraining,
    Interrupted,
    Failed(WorkerError),
}

fn connect_and_handshake_with_backoff(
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

fn should_worker_enable_trace(enable_trace_flag: bool) -> bool {
    cfg!(feature = "signing") || enable_trace_flag
}

fn effective_worker_heartbeat_interval_secs(configured: u64) -> u64 {
    configured.max(1)
}

#[allow(clippy::too_many_arguments)]
fn reconnect_after_transport_error(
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    /// Panic-safe RAII temporary directory for distributed tests.
    /// Automatically removes the directory and all nested checkpoint/trace/staging artifacts on Drop.
    struct TempTestDir {
        path: PathBuf,
    }

    impl TempTestDir {
        fn new(prefix: &str) -> Self {
            static COUNTER: AtomicU64 = AtomicU64::new(0);
            let id = COUNTER.fetch_add(1, Ordering::Relaxed);
            let pid = std::process::id();
            let path =
                std::env::temp_dir().join(format!("ualbf_distributed_{}_{}_{}", prefix, pid, id));
            fs::create_dir_all(&path).expect("failed to create temporary test directory");
            Self { path }
        }

        fn path(&self) -> &Path {
            &self.path
        }

        fn path_str(&self, name: &str) -> String {
            self.path.join(name).to_string_lossy().into_owned()
        }
    }

    impl Drop for TempTestDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.path);
        }
    }

    #[test]
    fn test_temp_test_dir_cleans_up_on_panic() {
        let created_path = Arc::new(Mutex::new(None::<PathBuf>));
        let path_slot = Arc::clone(&created_path);
        let result = std::panic::catch_unwind(move || {
            let tmp = TempTestDir::new("panic_cleanup");
            let file_path = tmp.path_str("checkpoint.json");
            fs::write(&file_path, "{}").unwrap();
            assert!(Path::new(&file_path).exists());
            *path_slot.lock().unwrap() = Some(tmp.path.clone());
            panic!("simulated test failure");
        });
        assert!(result.is_err());
        let dir_path = created_path.lock().unwrap().clone().unwrap();
        assert!(
            !dir_path.exists(),
            "TempTestDir must remove its directory even when a test panics"
        );
    }

    fn test_handshake_config() -> HandshakeConfig {
        HandshakeConfig::default_from_policy()
    }

    fn connect_and_handshake(
        addr: &str,
        token: &str,
        cfg: &HandshakeConfig,
    ) -> (TcpStream, Arc<Mutex<TcpStream>>) {
        let client = TcpStream::connect(addr).unwrap();
        let mut reader = client.try_clone().unwrap();
        let stream_mutex = Arc::new(Mutex::new(client));
        perform_worker_handshake(&mut reader, &stream_mutex, token, cfg).unwrap();
        (reader, stream_mutex)
    }

    #[test]
    fn test_save_and_load_checkpoint_unified() {
        let tmp = TempTestDir::new("unified");
        let temp_path = tmp.path_str("test_checkpoint_unified.json");

        let p1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![1, 2],
            end_bound: vec![3, 4],
        };
        let p2 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![5, 6],
            end_bound: vec![7, 8],
        };
        let a1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![9, 10],
            end_bound: vec![11, 12],
        };

        // Create a dummy active_workers mapping and test parsing
        let schema = CheckpointSchema {
            active: vec![a1.clone()],
            pending: vec![p1.clone(), p2.clone()],
            completed: vec![],
            retries: vec![],
            committed_units: vec![],
            next_attempt_id: 1,
            handshake_config: None,
        };

        let json = serde_json::to_string(&schema).unwrap();
        fs::write(&temp_path, json).unwrap();

        // Load it back
        let default_units = vec![];
        let (loaded, completed, _retries, ok) =
            load_checkpoint_or_fallback(&temp_path, default_units);
        assert!(ok);
        assert!(completed.is_empty());
        // It should have: pending + active.
        // Since active is put at the end of the queue (pop priority): [p1, p2, a1]
        assert_eq!(loaded.len(), 3);
        assert_eq!(loaded[0].start_bound, vec![1, 2]);
        assert_eq!(loaded[1].start_bound, vec![5, 6]);
        assert_eq!(loaded[2].start_bound, vec![9, 10]); // Recovered active task priority!
    }

    #[test]
    fn test_load_checkpoint_legacy_fallback() {
        let tmp = TempTestDir::new("legacy");
        let temp_path = tmp.path_str("test_checkpoint_legacy.json");

        let p1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![1, 2],
            end_bound: vec![3, 4],
        };
        let p2 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![5, 6],
            end_bound: vec![7, 8],
        };

        let legacy_data = vec![p1, p2];
        let json = serde_json::to_string(&legacy_data).unwrap();
        fs::write(&temp_path, json).unwrap();

        // Load it back
        let default_units = vec![];
        let (loaded, completed, _retries, ok) =
            load_checkpoint_or_fallback(&temp_path, default_units);
        assert!(ok);
        assert!(completed.is_empty());
        assert_eq!(loaded.len(), 2);
        assert_eq!(loaded[0].start_bound, vec![1, 2]);
        assert_eq!(loaded[1].start_bound, vec![5, 6]);
    }

    #[test]
    fn test_load_checkpoint_corrupt_fallback() {
        let tmp = TempTestDir::new("corrupt");
        let temp_path = tmp.path_str("test_checkpoint_corrupt.json");

        fs::write(&temp_path, "{invalid_json: true").unwrap();

        let p_default = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![99],
            end_bound: vec![100],
        };
        let default_units = vec![p_default.clone()];

        let (loaded, completed, _retries, ok) =
            load_checkpoint_or_fallback(&temp_path, default_units);
        assert!(!ok); // Rejected corrupt JSON
        assert!(completed.is_empty());
        assert_eq!(loaded.len(), 1);
        assert_eq!(loaded[0].start_bound, vec![99]);
    }

    #[test]
    fn test_save_checkpoint_atomic() {
        let tmp = TempTestDir::new("atomic");
        let temp_path = tmp.path_str("test_checkpoint_atomic.json");

        let p1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![1, 2],
            end_bound: vec![3, 4],
        };
        let a1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![5, 6],
            end_bound: vec![7, 8],
        };
        let c1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![9, 10],
            end_bound: vec![11, 12],
        };

        let queue = vec![p1];
        let mut active_workers = HashMap::new();
        active_workers.insert(
            42,
            ActiveWorkerState {
                work_unit_id: 1,
                attempt_id: 1,
                active_task: a1,
                last_heartbeat: Instant::now(),
            },
        );

        let mut completed_set = HashSet::new();
        completed_set.insert(c1.clone());

        let mut retries = HashMap::new();
        retries.insert(c1, 1);

        save_checkpoint(
            &temp_path,
            &queue,
            &active_workers,
            &completed_set,
            &retries,
            &HashMap::new(),
            1,
        );

        // Verify test_checkpoint_atomic.json exists and contains correct content
        assert!(std::path::Path::new(&temp_path).exists());
        let content = fs::read_to_string(&temp_path).unwrap();
        let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
        assert_eq!(schema.pending.len(), 1);
        assert_eq!(schema.active.len(), 1);
        assert_eq!(schema.completed.len(), 1);
        assert_eq!(schema.pending[0].start_bound, vec![1, 2]);
        assert_eq!(schema.active[0].start_bound, vec![5, 6]);
        assert_eq!(schema.completed[0].start_bound, vec![9, 10]);
    }

    #[test]
    fn test_framing_length_prefix_roundtrip() {
        let msg = Message::RequestWork;
        let mut buf = Vec::new();
        write_framed_msg(&mut buf, &msg).unwrap();

        // Verify length prefix
        assert!(buf.len() > 4);
        let len_bytes: [u8; 4] = buf[..4].try_into().unwrap();
        let payload_len = u32::from_be_bytes(len_bytes) as usize;
        assert_eq!(payload_len, buf.len() - 4);

        // Read framed payload
        let mut cursor = std::io::Cursor::new(buf);
        let recv: Message = recv_message(&mut cursor).unwrap();
        match recv {
            Message::RequestWork => {}
            _ => panic!("Unexpected message type"),
        }
    }

    #[test]
    fn test_coalesced_and_fragmented_frames() {
        let msg1 = Message::RequestWork;
        let msg2 = Message::Heartbeat;
        let msg3 = Message::WorkUnit(Some(WorkAssignment {
            work_unit_id: 7,
            attempt_id: 2,
            range: RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![1, 2, 3],
                end_bound: vec![4, 5, 6],
            },
        }));

        let mut buf = Vec::new();
        write_framed_msg(&mut buf, &msg1).unwrap();
        write_framed_msg(&mut buf, &msg2).unwrap();
        write_framed_msg(&mut buf, &msg3).unwrap();

        let mut cursor = std::io::Cursor::new(buf);

        let r1: Message = recv_message(&mut cursor).unwrap();
        match r1 {
            Message::RequestWork => {}
            _ => panic!("Expected RequestWork"),
        }

        let r2: Message = recv_message(&mut cursor).unwrap();
        match r2 {
            Message::Heartbeat => {}
            _ => panic!("Expected Heartbeat"),
        }

        let r3: Message = recv_message(&mut cursor).unwrap();
        match r3 {
            Message::WorkUnit(Some(assignment)) => {
                assert_eq!(assignment.work_unit_id, 7);
                assert_eq!(assignment.attempt_id, 2);
                assert_eq!(assignment.range.start_bound, vec![1, 2, 3]);
                assert_eq!(assignment.range.end_bound, vec![4, 5, 6]);
            }
            _ => panic!("Expected WorkUnit"),
        }
    }

    #[test]
    fn test_max_frame_bound_exceeded() {
        let mut buf = Vec::new();
        // Claim length = 17 MB (exceeds 16 MB limit)
        let huge_len: u32 = 17 * 1024 * 1024;
        buf.extend_from_slice(&huge_len.to_be_bytes());
        buf.extend_from_slice(&[0u8; 100]); // Dummy bytes

        let mut cursor = std::io::Cursor::new(buf);
        let res = read_framed_payload(&mut cursor);
        assert!(res.is_err());
        let err = res.unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
        assert!(err.to_string().contains("exceeds max frame limit"));
    }

    #[test]
    fn test_corrupt_payload_graceful_error() {
        let mut buf = Vec::new();
        let payload = b"invalid json content {";
        let len_bytes = (payload.len() as u32).to_be_bytes();
        buf.extend_from_slice(&len_bytes);
        buf.extend_from_slice(payload);

        let mut cursor = std::io::Cursor::new(buf);
        let res: std::io::Result<Message> = recv_message(&mut cursor);
        assert!(res.is_err());
        assert_eq!(res.unwrap_err().kind(), std::io::ErrorKind::InvalidData);
    }

    #[test]
    fn test_tcp_controller_worker_end_to_end() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let local_addr = listener.local_addr().unwrap();

        let server_thread = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let mut reader = stream.try_clone().unwrap();
            let stream_mutex = Arc::new(Mutex::new(stream));

            // Receive RequestWork
            let msg: Message = recv_message(&mut reader).unwrap();
            match msg {
                Message::RequestWork => {}
                _ => panic!("Expected RequestWork"),
            }

            // Send WorkUnit
            let unit = WorkAssignment {
                work_unit_id: 0,
                attempt_id: 1,
                range: RangeWorkUnit {
                    partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                    start_bound: vec![10],
                    end_bound: vec![20],
                },
            };
            send_message(&stream_mutex, &Message::WorkUnit(Some(unit))).unwrap();

            // Receive Event
            let msg2: Message = recv_message(&mut reader).unwrap();
            match msg2 {
                Message::Event(_) | Message::Heartbeat => {}
                _ => panic!("Expected Event or Heartbeat"),
            }
        });

        let client_stream = TcpStream::connect(local_addr).unwrap();
        let mut client_reader = client_stream.try_clone().unwrap();
        let client_mutex = Arc::new(Mutex::new(client_stream));

        // Send RequestWork
        send_message(&client_mutex, &Message::RequestWork).unwrap();

        // Recv WorkUnit
        let resp: Message = recv_message(&mut client_reader).unwrap();
        match resp {
            Message::WorkUnit(Some(assignment)) => {
                assert_eq!(assignment.range.start_bound, vec![10]);
                assert_eq!(assignment.range.end_bound, vec![20]);
            }
            _ => panic!("Expected WorkUnit"),
        }

        // Send Event
        send_message(
            &client_mutex,
            &Message::Event(crate::events::SearchEvent::Phase {
                phase: 1,
                name: "Test".to_string(),
            }),
        )
        .unwrap();

        server_thread.join().unwrap();
    }

    #[test]
    fn test_concurrent_mutex_writes() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let local_addr = listener.local_addr().unwrap();

        let num_threads = 10;
        let msgs_per_thread = 50;

        let server_thread = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let mut reader = stream.try_clone().unwrap();

            let total_expected = num_threads * msgs_per_thread;
            let mut received = 0;
            while received < total_expected {
                let msg: Message = recv_message(&mut reader).unwrap();
                match msg {
                    Message::Heartbeat => received += 1,
                    _ => panic!("Expected Heartbeat message"),
                }
            }
            assert_eq!(received, total_expected);
        });

        let client_stream = TcpStream::connect(local_addr).unwrap();
        let client_mutex = Arc::new(Mutex::new(client_stream));

        let mut handles = Vec::new();
        for _ in 0..num_threads {
            let mutex_clone = Arc::clone(&client_mutex);
            handles.push(thread::spawn(move || {
                for _ in 0..msgs_per_thread {
                    send_message(&mutex_clone, &Message::Heartbeat).unwrap();
                }
            }));
        }

        for h in handles {
            h.join().unwrap();
        }

        server_thread.join().unwrap();
    }

    #[test]
    fn test_run_controller_telemetry_and_ranges() {
        let _tmp = TempTestDir::new("telemetry");
        let checkpoint = _tmp.path_str("checkpoint_test_telemetry.json");
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let unit1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![1],
            end_bound: vec![2],
        };
        let unit2 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![2],
            end_bound: vec![3],
        };

        let addr_clone = addr.clone();
        let checkpoint_clone = checkpoint.clone();
        let controller_handle = thread::spawn(move || {
            run_controller_with_checkpoint(&addr_clone, vec![unit1, unit2], &checkpoint_clone)
        });

        thread::sleep(Duration::from_millis(50));

        let (mut client_reader, client_mutex) =
            connect_and_handshake(&addr, "", &test_handshake_config());

        send_message(&client_mutex, &Message::RequestWork).unwrap();
        let msg1: Message = recv_message(&mut client_reader).unwrap();
        let work1 = match msg1 {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit"),
        };

        send_message(
            &client_mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 50,
                ap: 5,
                rp: 2,
                bp: 1,
                math_interruptions: 1,
                range: work1.clone(),
            }),
        )
        .unwrap();

        // Task was re-queued due to math_interruptions > 0; request it again and complete it
        send_message(&client_mutex, &Message::RequestWork).unwrap();
        let msg1_retry: Message = recv_message(&mut client_reader).unwrap();
        let work1_retry = match msg1_retry {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit"),
        };

        send_message(
            &client_mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 50,
                ap: 5,
                rp: 3,
                bp: 1,
                math_interruptions: 0,
                range: work1_retry,
            }),
        )
        .unwrap();

        send_message(&client_mutex, &Message::RequestWork).unwrap();
        let msg2: Message = recv_message(&mut client_reader).unwrap();
        let work2 = match msg2 {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit"),
        };

        send_message(
            &client_mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 100,
                ap: 10,
                rp: 5,
                bp: 2,
                math_interruptions: 3,
                range: work2.clone(),
            }),
        )
        .unwrap();

        // Task was re-queued due to math_interruptions > 0; request it again and complete it
        send_message(&client_mutex, &Message::RequestWork).unwrap();
        let msg2_retry: Message = recv_message(&mut client_reader).unwrap();
        let work2_retry = match msg2_retry {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit"),
        };

        send_message(
            &client_mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 100,
                ap: 10,
                rp: 5,
                bp: 2,
                math_interruptions: 0,
                range: work2_retry,
            }),
        )
        .unwrap();

        let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
        assert!(is_complete);
        assert_eq!(telemetry.total_branches, 150);
        assert_eq!(telemetry.abundance_pruned, 15);
        assert_eq!(telemetry.raycast_pruned, 8);
        assert_eq!(telemetry.boundary_pruned, 3);
        assert_eq!(telemetry.math_interruptions, 0);
        assert_eq!(ranges.len(), 2);
    }

    #[test]
    fn test_duplicate_work_request_requeues_task() {
        let _tmp = TempTestDir::new("duplicate");
        let checkpoint = _tmp.path_str("checkpoint_test_duplicate.json");
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let unit1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![10],
            end_bound: vec![20],
        };
        let unit2 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![20],
            end_bound: vec![30],
        };

        let addr_clone = addr.clone();
        let checkpoint_clone = checkpoint.clone();
        let controller_handle = thread::spawn(move || {
            run_controller_with_checkpoint(&addr_clone, vec![unit1, unit2], &checkpoint_clone)
        });

        thread::sleep(Duration::from_millis(50));

        let (mut client_reader, client_mutex) =
            connect_and_handshake(&addr, "", &test_handshake_config());

        // First RequestWork
        send_message(&client_mutex, &Message::RequestWork).unwrap();
        let msg1: Message = recv_message(&mut client_reader).unwrap();
        let _first_work = match msg1 {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit on first request"),
        };

        // Send duplicate RequestWork before completing first_work
        send_message(&client_mutex, &Message::RequestWork).unwrap();
        let msg2: Message = recv_message(&mut client_reader).unwrap();
        let replacement_work = match msg2 {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit on duplicate request"),
        };

        // Complete the replacement work unit
        send_message(
            &client_mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 50,
                ap: 0,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: replacement_work,
            }),
        )
        .unwrap();

        // Request and complete the remaining work unit
        send_message(&client_mutex, &Message::RequestWork).unwrap();
        let msg3: Message = recv_message(&mut client_reader).unwrap();
        let final_work = match msg3 {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit on final request"),
        };

        send_message(
            &client_mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 50,
                ap: 0,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: final_work,
            }),
        )
        .unwrap();

        let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
        assert!(is_complete);
        assert_eq!(telemetry.total_branches, 100);
        assert_eq!(ranges.len(), 2);
    }

    #[test]
    fn test_lagging_worker_event_rejection() {
        let _tmp = TempTestDir::new("lagging");
        let checkpoint = _tmp.path_str("checkpoint_test_lagging.json");
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let unit1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![10],
            end_bound: vec![20],
        };

        let addr_clone = addr.clone();
        let unit1_clone = unit1.clone();
        let checkpoint_clone = checkpoint.clone();
        let controller_handle = thread::spawn(move || {
            run_controller_with_checkpoint(&addr_clone, vec![unit1_clone], &checkpoint_clone)
        });

        thread::sleep(Duration::from_millis(50));

        let (mut client_reader, client_mutex) =
            connect_and_handshake(&addr, "", &test_handshake_config());

        send_message(&client_mutex, &Message::RequestWork).unwrap();
        let msg1: Message = recv_message(&mut client_reader).unwrap();
        let real_work = match msg1 {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit"),
        };

        // Client attempts to report completion for an invalid / non-matching range [99, 100]
        let invalid_work = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![99],
            end_bound: vec![100],
        };

        send_message(
            &client_mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 50,
                ap: 0,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: invalid_work,
            }),
        )
        .unwrap();

        thread::sleep(Duration::from_millis(50));

        // Now report completion with the valid matching range so controller can finish
        send_message(
            &client_mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 100,
                ap: 5,
                rp: 2,
                bp: 1,
                math_interruptions: 0,
                range: real_work,
            }),
        )
        .unwrap();

        let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
        assert!(is_complete);
        assert_eq!(telemetry.total_branches, 100);
        assert_eq!(ranges.len(), 1);
        assert_eq!(ranges[0], unit1);
    }

    #[test]
    fn test_requeued_task_completion_deduplication() {
        let _tmp = TempTestDir::new("dedup");
        let checkpoint = _tmp.path_str("checkpoint_test_dedup.json");
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let unit1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![100],
            end_bound: vec![200],
        };
        let unit2 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![200],
            end_bound: vec![300],
        };

        let addr_clone = addr.clone();
        let checkpoint_clone = checkpoint.clone();
        let controller_handle = thread::spawn(move || {
            run_controller_with_checkpoint(
                &addr_clone,
                vec![unit1.clone(), unit2.clone()],
                &checkpoint_clone,
            )
        });

        thread::sleep(Duration::from_millis(50));

        // Client 1 connects and requests work
        let (mut client1_reader, client1_mutex) =
            connect_and_handshake(&addr, "", &test_handshake_config());

        send_message(&client1_mutex, &Message::RequestWork).unwrap();
        let msg1: Message = recv_message(&mut client1_reader).unwrap();
        let work_assigned_to_c1 = match msg1 {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit"),
        };

        // Client 1 closes connection without completing (task is recovered by controller)
        drop(client1_reader);
        drop(client1_mutex);

        thread::sleep(Duration::from_millis(50));

        // Client 2 connects and requests work (gets recovered task)
        let (mut client2_reader, client2_mutex) =
            connect_and_handshake(&addr, "", &test_handshake_config());

        send_message(&client2_mutex, &Message::RequestWork).unwrap();
        let msg2: Message = recv_message(&mut client2_reader).unwrap();
        let work_assigned_to_c2_first = match msg2 {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit"),
        };
        assert_eq!(work_assigned_to_c1, work_assigned_to_c2_first);

        // Client 2 completes first task
        send_message(
            &client2_mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 150,
                ap: 10,
                rp: 5,
                bp: 2,
                math_interruptions: 0,
                range: work_assigned_to_c2_first.clone(),
            }),
        )
        .unwrap();

        // Client 2 requests second task
        send_message(&client2_mutex, &Message::RequestWork).unwrap();
        let msg3: Message = recv_message(&mut client2_reader).unwrap();
        let work_assigned_to_c2_second = match msg3 {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit"),
        };

        // Client 2 completes second task
        send_message(
            &client2_mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 250,
                ap: 20,
                rp: 10,
                bp: 4,
                math_interruptions: 0,
                range: work_assigned_to_c2_second,
            }),
        )
        .unwrap();

        let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
        assert!(is_complete);
        assert_eq!(telemetry.total_branches, 400);
        assert_eq!(ranges.len(), 2);
    }

    #[test]
    fn test_bounded_task_requeue_on_dfs_interrupted() {
        let _tmp = TempTestDir::new("interrupted");
        let checkpoint = _tmp.path_str("checkpoint_test_interrupted.json");
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let u1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![10, 20],
            end_bound: vec![30, 40],
        };
        let work_units = vec![u1.clone()];

        let addr_clone = addr.clone();
        let checkpoint_clone = checkpoint.clone();
        let controller_handle = thread::spawn(move || {
            run_controller_with_checkpoint(&addr_clone, work_units, &checkpoint_clone)
        });
        thread::sleep(Duration::from_millis(50));

        let (mut client_reader, client_mutex) =
            connect_and_handshake(&addr, "", &test_handshake_config());

        // 1st request -> work unit assigned
        send_message(&client_mutex, &Message::RequestWork).unwrap();
        let msg: Message = recv_message(&mut client_reader).unwrap();
        let task1 = match msg {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit"),
        };
        assert_eq!(task1, u1);

        // 1st result -> DFSInterrupted
        send_message(
            &client_mutex,
            &Message::Event(crate::events::SearchEvent::DFSInterrupted {
                total_branches: 10,
                ap: 1,
                rp: 0,
                bp: 0,
                math_interruptions: 1,
                error_metadata: "Evaluation interruption".to_string(),
                range: task1.clone(),
            }),
        )
        .unwrap();

        thread::sleep(Duration::from_millis(50));

        // 2nd request -> task re-queued and reassigned
        send_message(&client_mutex, &Message::RequestWork).unwrap();
        let msg2: Message = recv_message(&mut client_reader).unwrap();
        let task2 = match msg2 {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit"),
        };
        assert_eq!(task2, u1);

        // 2nd result -> DFSComplete
        send_message(
            &client_mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 20,
                ap: 2,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: task2,
            }),
        )
        .unwrap();

        let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
        assert!(is_complete);
        assert_eq!(telemetry.total_branches, 20);
        assert_eq!(telemetry.abundance_pruned, 2);
        assert_eq!(telemetry.math_interruptions, 0);
        assert_eq!(ranges.len(), 1);
    }

    #[test]
    fn test_bounded_task_requeue_exceed_max_retries() {
        let _tmp = TempTestDir::new("exceed");
        let checkpoint = _tmp.path_str("checkpoint_test_exceed.json");
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let u1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![100, 200],
            end_bound: vec![300, 400],
        };
        let work_units = vec![u1.clone()];

        let addr_clone = addr.clone();
        let checkpoint_clone = checkpoint.clone();
        let controller_handle = thread::spawn(move || {
            run_controller_with_checkpoint(&addr_clone, work_units, &checkpoint_clone)
        });
        thread::sleep(Duration::from_millis(50));

        let (mut client_reader, client_mutex) =
            connect_and_handshake(&addr, "", &test_handshake_config());

        // Attempt 1..=4 interruptions (exceeding DEFAULT_MAX_RETRIES = 3)
        for i in 1..=4 {
            send_message(&client_mutex, &Message::RequestWork).unwrap();
            let msg: Message = recv_message(&mut client_reader).unwrap();
            let task = match msg {
                Message::WorkUnit(Some(u)) => u.range,
                _ => panic!("Expected WorkUnit on attempt {}", i),
            };
            assert_eq!(task, u1);

            send_message(
                &client_mutex,
                &Message::Event(crate::events::SearchEvent::DFSInterrupted {
                    total_branches: 5,
                    ap: 0,
                    rp: 0,
                    bp: 0,
                    math_interruptions: 1,
                    error_metadata: "Persistent evaluation error".to_string(),
                    range: task,
                }),
            )
            .unwrap();

            thread::sleep(Duration::from_millis(50));
        }

        let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
        assert!(!is_complete);
        assert_eq!(telemetry.math_interruptions, 4);
        assert!(ranges.is_empty()); // Range was NOT completed
    }

    #[test]
    fn test_run_controller_incomplete_run_returns_false() {
        let tmp = TempTestDir::new("incomplete");
        let checkpoint = tmp.path_str("checkpoint.json");

        // 1. Test total_units == 0 returns is_complete == false
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let (_, _, is_complete_empty) =
            run_controller_with_checkpoint(&addr, vec![], &checkpoint).unwrap();
        assert!(!is_complete_empty);

        // 2. Test invalid bind address returns error
        let unit1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![1],
            end_bound: vec![2],
        };
        let bind_res =
            run_controller_with_checkpoint("invalid_address:99999", vec![unit1], &checkpoint);
        assert!(bind_res.is_err());

        // 3. Test partial checkpoint resumption returns error on invalid address
        let unit_done = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![10],
            end_bound: vec![20],
        };
        let unit_pending = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![20],
            end_bound: vec![30],
        };
        save_checkpoint(
            &checkpoint,
            std::slice::from_ref(&unit_pending),
            &HashMap::new(),
            &HashSet::from([unit_done.clone()]),
            &HashMap::new(),
            &HashMap::new(),
            1,
        );

        let res_partial =
            run_controller_with_checkpoint("invalid_address:99999", vec![], &checkpoint);
        assert!(res_partial.is_err());
        assert!(fs::metadata(&checkpoint).is_ok());
    }

    #[test]
    fn test_run_controller_socket_bind_error() {
        let tmp = TempTestDir::new("bind_error");
        let checkpoint = tmp.path_str("checkpoint.json");
        let bound_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = bound_listener.local_addr().unwrap().to_string();

        let res = run_controller_with_checkpoint(&addr, vec![], &checkpoint);
        assert!(res.is_err());
        match res {
            Err(ControllerError::BindError { addr: err_addr, .. }) => {
                assert_eq!(err_addr, addr);
            }
            _ => panic!("Expected ControllerError::BindError"),
        }
    }

    #[test]
    fn test_hmac_sha256_rfc4231_vectors() {
        // RFC 4231 Test Case 1
        let key1 = [0x0bu8; 20];
        let data1 = b"Hi There";
        let expected1 = "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7";
        assert_eq!(hex::encode(hmac_sha256(&key1, data1)), expected1);

        // RFC 4231 Test Case 2
        let key2 = b"Jefe";
        let data2 = b"what do ya want for nothing?";
        let expected2 = "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843";
        assert_eq!(hex::encode(hmac_sha256(key2, data2)), expected2);
    }

    #[test]
    fn test_handshake_rejection_invalid_token_and_config_mismatch() {
        let _tmp = TempTestDir::new("handshake_reject");
        let checkpoint = _tmp.path_str("checkpoint_test_handshake_reject.json");

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let base_cfg = HandshakeConfig {
            target_min_log10: 37,
            target_max_log10: 43,
            sieve_limit: 200,
            max_exponent: 4,
            prefix_stop: 100_000_000_000,
            proof_mode: "axiomatic".to_string(),
            manifest_hash: "manifest_abc".to_string(),
            verified_logic_hash: "logic_xyz".to_string(),
        };
        let token = "super-secret-cluster-token";

        let unit = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![],
            end_bound: vec![],
        };

        let addr_clone = addr.clone();
        let ctrl_cfg = base_cfg.clone();
        let checkpoint_clone = checkpoint.clone();
        let controller_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: checkpoint_clone,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config(
                &addr_clone,
                vec![unit],
                &ckpt_cfg,
                &ctrl_cfg,
                token,
                &shutdown,
            )
        });
        thread::sleep(Duration::from_millis(50));

        // 1. Invalid token
        {
            let client = TcpStream::connect(&addr).unwrap();
            let mut reader = client.try_clone().unwrap();
            let mutex = Arc::new(Mutex::new(client));
            let err = perform_worker_handshake(&mut reader, &mutex, "wrong-token", &base_cfg)
                .unwrap_err();
            assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
            assert!(err.to_string().contains("Authentication failed"));
        }

        // 2. Mismatched sieve_limit
        {
            let mut bad_cfg = base_cfg.clone();
            bad_cfg.sieve_limit = 999;
            let client = TcpStream::connect(&addr).unwrap();
            let mut reader = client.try_clone().unwrap();
            let mutex = Arc::new(Mutex::new(client));
            let err = perform_worker_handshake(&mut reader, &mutex, token, &bad_cfg).unwrap_err();
            assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
            assert!(err.to_string().contains("sieve_limit"));
        }

        // 3. Mismatched proof_mode
        {
            let mut bad_cfg = base_cfg.clone();
            bad_cfg.proof_mode = "pure".to_string();
            let client = TcpStream::connect(&addr).unwrap();
            let mut reader = client.try_clone().unwrap();
            let mutex = Arc::new(Mutex::new(client));
            let err = perform_worker_handshake(&mut reader, &mutex, token, &bad_cfg).unwrap_err();
            assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
            assert!(err.to_string().contains("proof_mode"));
        }

        // 4. Mismatched verified_logic_hash
        {
            let mut bad_cfg = base_cfg.clone();
            bad_cfg.verified_logic_hash = "tampered_hash".to_string();
            let client = TcpStream::connect(&addr).unwrap();
            let mut reader = client.try_clone().unwrap();
            let mutex = Arc::new(Mutex::new(client));
            let err = perform_worker_handshake(&mut reader, &mutex, token, &bad_cfg).unwrap_err();
            assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
            assert!(err.to_string().contains("verified_logic_hash"));
        }

        // 5. Unauthenticated RequestWork (skipping Hello)
        {
            let client = TcpStream::connect(&addr).unwrap();
            let mut reader = client.try_clone().unwrap();
            let mutex = Arc::new(Mutex::new(client));
            let challenge: Message = recv_message(&mut reader).unwrap();
            assert!(matches!(challenge, Message::HelloChallenge { .. }));
            send_message(&mutex, &Message::RequestWork).unwrap();
            let ack: Message = recv_message(&mut reader).unwrap();
            match ack {
                Message::HelloAck {
                    accepted: false,
                    error: Some(msg),
                } => assert!(msg.contains("Handshake required")),
                other => panic!("Expected rejected HelloAck, got {:?}", other),
            }
        }

        // 6. Valid worker connects and finishes cleanly
        let (mut reader, mutex) = connect_and_handshake(&addr, token, &base_cfg);
        send_message(&mutex, &Message::RequestWork).unwrap();
        let assignment = match recv_message(&mut reader).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
            &mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 42,
                ap: 4,
                rp: 2,
                bp: 1,
                math_interruptions: 0,
                range: assignment.range,
            }),
        )
        .unwrap();

        let out = controller_handle.join().unwrap().unwrap();
        assert!(out.is_complete);
        assert_eq!(out.telemetry.total_branches, 42);
        assert_eq!(out.telemetry.math_interruptions, 0);
        cleanup_staging_dir(&out.staging_dir);
    }

    #[test]
    fn test_trace_assembly_and_witness_transactional_commits_across_retries() {
        let tmp = TempTestDir::new("trace_witness");
        let checkpoint = tmp.path_str("checkpoint_test_trace_witness.json");
        let merged_trace = tmp.path_str("test_merged_distributed_trace.jsonl");

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let cfg = test_handshake_config();
        let token = "trace-witness-token";
        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![],
            end_bound: vec![5],
        };
        let u1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![5],
            end_bound: vec![],
        };

        let addr_clone = addr.clone();
        let ctrl_cfg = cfg.clone();
        let checkpoint_clone = checkpoint.clone();
        let controller_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: checkpoint_clone,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config(
                &addr_clone,
                vec![u0.clone(), u1.clone()],
                &ckpt_cfg,
                &ctrl_cfg,
                token,
                &shutdown,
            )
        });
        thread::sleep(Duration::from_millis(50));

        // Worker 1 takes first unit, streams staged trace + witnesses, then fails with DFSInterrupted
        let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
        send_message(&m1, &Message::RequestWork).unwrap();
        let a1 = match recv_message(&mut r1).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
            &m1,
            &Message::TraceChunk {
                work_unit_id: a1.work_unit_id,
                attempt_id: a1.attempt_id,
                seq: 0,
                lines: vec![format!(
                    r#"{{"work_unit_id":{},"step_index":0,"factors":[3],"n_l":"9","s_l":"13","reason":"target_bound","verification_status":"lean: stale_attempt"}}"#,
                    a1.work_unit_id
                )],
            },
        )
        .unwrap();
        send_message(
            &m1,
            &Message::WitnessBatch {
                work_unit_id: a1.work_unit_id,
                attempt_id: a1.attempt_id,
                lattice_witnesses: vec![serde_json::json!({"dimension": 3, "t": "stale"})],
                compositeness_witnesses: vec![CompositenessWitness {
                    candidate: 999,
                    witness_type: "factor".to_string(),
                    witness: 3,
                }],
            },
        )
        .unwrap();
        send_message(
            &m1,
            &Message::Event(crate::events::SearchEvent::DFSInterrupted {
                total_branches: 77,
                ap: 7,
                rp: 3,
                bp: 1,
                math_interruptions: 2,
                error_metadata: "Transient worker failure".to_string(),
                range: a1.range.clone(),
            }),
        )
        .unwrap();

        thread::sleep(Duration::from_millis(50));

        // Worker 2 retries the unit cleanly and also completes the remaining unit
        let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);
        for step_base in [0u64, 10u64] {
            send_message(&m2, &Message::RequestWork).unwrap();
            let a = match recv_message(&mut r2).unwrap() {
                Message::WorkUnit(Some(a)) => a,
                other => panic!("Expected WorkUnit, got {:?}", other),
            };
            send_message(
                &m2,
                &Message::TraceChunk {
                    work_unit_id: a.work_unit_id,
                    attempt_id: a.attempt_id,
                    seq: 0,
                    lines: vec![format!(
                        r#"{{"work_unit_id":{},"step_index":{},"factors":[3,5],"n_l":"225","s_l":"403","reason":"target_bound","verification_status":"lean: clean_attempt"}}"#,
                        a.work_unit_id, step_base
                    )],
                },
            )
            .unwrap();
            send_message(
                &m2,
                &Message::WitnessBatch {
                    work_unit_id: a.work_unit_id,
                    attempt_id: a.attempt_id,
                    lattice_witnesses: vec![serde_json::json!({
                        "dimension": 3,
                        "t": format!("clean_unit_{}", a.work_unit_id)
                    })],
                    compositeness_witnesses: vec![CompositenessWitness {
                        candidate: 15 + a.work_unit_id as u64,
                        witness_type: "factor".to_string(),
                        witness: 3,
                    }],
                },
            )
            .unwrap();
            send_message(
                &m2,
                &Message::Event(crate::events::SearchEvent::DFSComplete {
                    total_branches: 25,
                    ap: 2,
                    rp: 1,
                    bp: 1,
                    math_interruptions: 0,
                    range: a.range,
                }),
            )
            .unwrap();
        }

        let out = controller_handle.join().unwrap().unwrap();
        assert!(out.is_complete);
        assert_eq!(out.telemetry.total_branches, 50);
        assert_eq!(out.telemetry.abundance_pruned, 4);
        assert_eq!(out.telemetry.raycast_pruned, 2);
        assert_eq!(out.telemetry.boundary_pruned, 2);
        assert_eq!(out.telemetry.math_interruptions, 0);
        assert_eq!(out.interruption_diagnostics.len(), 1);

        // Verify witnesses: only the 2 clean units, zero stale or duplicate witnesses
        assert_eq!(out.lattice_witnesses.len(), 2);
        assert_eq!(out.lattice_witnesses[0]["t"], "clean_unit_0");
        assert_eq!(out.lattice_witnesses[1]["t"], "clean_unit_1");
        assert_eq!(out.compositeness_witnesses.len(), 2);
        assert_eq!(out.compositeness_witnesses[0].candidate, 15);
        assert_eq!(out.compositeness_witnesses[1].candidate, 16);

        // Merge traces and verify canonical order and absence of stale lines
        merge_committed_traces(&out.committed_trace_paths, &merged_trace).unwrap();
        let merged_content = fs::read_to_string(&merged_trace).unwrap();
        let lines: Vec<&str> = merged_content.lines().collect();
        assert_eq!(lines.len(), 2);
        assert!(!merged_content.contains("stale_attempt"));
        assert!(lines[0].contains(r#""work_unit_id":0"#));
        assert!(lines[1].contains(r#""work_unit_id":1"#));

        cleanup_staging_dir(&out.staging_dir);
    }

    #[test]
    fn test_checkpoint_restart_preserves_committed_telemetry_and_artifacts() {
        let tmp = TempTestDir::new("restart_accounting");
        let checkpoint = tmp.path_str("checkpoint_test_restart_accounting.json");
        let merged_trace = tmp.path_str("test_restart_merged_trace.jsonl");

        let staging_dir = staging_dir_for_checkpoint(&checkpoint);
        fs::create_dir_all(&staging_dir).unwrap();

        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![],
            end_bound: vec![5],
        };
        let u1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![5],
            end_bound: vec![],
        };

        // Pre-populate a checkpoint where u0 was already committed prior to controller restart
        let u0_trace_path = committed_trace_path(&staging_dir, 0);
        fs::write(
            &u0_trace_path,
            r#"{"work_unit_id":0,"step_index":0,"factors":[3],"n_l":"9","s_l":"13","reason":"target_bound","verification_status":"lean: pre_restart"}"#.to_string()
                + "\n",
        )
        .unwrap();
        let u0_witness_path = committed_witnesses_path(&staging_dir, 0);
        let u0_witnesses = StagedAttemptWitnesses {
            lattice_witnesses: vec![serde_json::json!({"dimension": 3, "t": "pre_restart"})],
            compositeness_witnesses: vec![CompositenessWitness {
                candidate: 21,
                witness_type: "factor".to_string(),
                witness: 3,
            }],
        };
        fs::write(&u0_witness_path, serde_json::to_vec(&u0_witnesses).unwrap()).unwrap();

        let schema = CheckpointSchema {
            active: vec![],
            pending: vec![u1.clone()],
            completed: vec![u0.clone()],
            retries: vec![],
            committed_units: vec![CommittedUnitArtifact {
                work_unit_id: 0,
                range: u0.clone(),
                telemetry: CommittedUnitTelemetry {
                    total_branches: 120,
                    abundance_pruned: 12,
                    raycast_pruned: 6,
                    boundary_pruned: 3,
                },
                trace_path: Some(u0_trace_path.to_string_lossy().to_string()),
                witnesses_path: Some(u0_witness_path.to_string_lossy().to_string()),
                sidecar_path: None,
            }],
            next_attempt_id: 5,
            handshake_config: None,
        };
        fs::write(&checkpoint, serde_json::to_string(&schema).unwrap()).unwrap();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let cfg = test_handshake_config();
        let token = "restart-token";
        let addr_clone = addr.clone();
        let ctrl_cfg = cfg.clone();
        let checkpoint_clone = checkpoint.clone();
        let controller_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: checkpoint_clone,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config(
                &addr_clone,
                vec![u0, u1],
                &ckpt_cfg,
                &ctrl_cfg,
                token,
                &shutdown,
            )
        });
        thread::sleep(Duration::from_millis(50));

        // Worker finishes remaining u1 after restart
        let (mut r, m) = connect_and_handshake(&addr, token, &cfg);
        send_message(&m, &Message::RequestWork).unwrap();
        let a = match recv_message(&mut r).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        assert_eq!(a.work_unit_id, 1);
        assert!(a.attempt_id >= 5);
        send_message(
            &m,
            &Message::TraceChunk {
                work_unit_id: a.work_unit_id,
                attempt_id: a.attempt_id,
                seq: 0,
                lines: vec![
                    r#"{"work_unit_id":1,"step_index":0,"factors":[5],"n_l":"25","s_l":"31","reason":"target_bound","verification_status":"lean: post_restart"}"#.to_string(),
                ],
            },
        )
        .unwrap();
        send_message(
            &m,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 80,
                ap: 8,
                rp: 4,
                bp: 2,
                math_interruptions: 0,
                range: a.range,
            }),
        )
        .unwrap();

        let out = controller_handle.join().unwrap().unwrap();
        assert!(out.is_complete);
        assert_eq!(out.telemetry.total_branches, 200);
        assert_eq!(out.telemetry.abundance_pruned, 20);
        assert_eq!(out.telemetry.raycast_pruned, 10);
        assert_eq!(out.telemetry.boundary_pruned, 5);
        assert_eq!(out.telemetry.math_interruptions, 0);
        assert_eq!(out.lattice_witnesses.len(), 1);
        assert_eq!(out.compositeness_witnesses.len(), 1);

        merge_committed_traces(&out.committed_trace_paths, &merged_trace).unwrap();
        let merged = fs::read_to_string(&merged_trace).unwrap();
        assert!(merged.contains("pre_restart"));
        assert!(merged.contains("post_restart"));

        cleanup_staging_dir(&out.staging_dir);
    }

    #[test]
    fn test_end_to_end_controller_two_workers_real_dfs_and_trace_assembly() {
        crate::lean_ffi::initialize_lean_runtime();
        let sieve_limit = 50usize;
        let max_exponent = 4u32;
        let target_min = crate::types::Uint::from_u32(10).pow(37);
        let target_bound = crate::types::Uint::from_u32(10).pow(43);
        let threshold = crate::types::Uint::from_u128(10_000);
        let illegal_z_valuations =
            crate::raycast::generate_illegal_z_valuations(sieve_limit as u64, max_exponent);

        let build_partition_data = |partition: crate::obstruction::Mod3Partition| {
            let sieve_result = crate::sieve::phase1_global_annihilation_sieve(
                sieve_limit,
                max_exponent,
                target_bound,
                partition,
            );
            let valid_components = sieve_result.components;
            let sigma_cache = sieve_result.sigma_cache;
            let mut suffix_abundance = vec![0u128; valid_components.len() + 1];
            for (k, slot) in suffix_abundance.iter_mut().enumerate() {
                *slot = crate::lean_ffi::get_static_suffix_bound(k as u32);
            }
            let total_weight_scaled: usize = valid_components
                .iter()
                .map(|c| (10_000_000.0 / ((c.p as f64) * (c.p as f64))) as usize)
                .sum();
            let max_idx_3 = valid_components.iter().rposition(|c| c.p == 3).unwrap_or(0);
            let max_idx_5 = valid_components.iter().rposition(|c| c.p == 5).unwrap_or(0);
            let units = generate_work_units(&valid_components, &target_bound, 1, partition);
            (
                valid_components,
                sigma_cache,
                suffix_abundance,
                total_weight_scaled,
                max_idx_3,
                max_idx_5,
                units,
            )
        };

        let (div3_vc, div3_sigma, div3_suffix, div3_weight, div3_max3, div3_max5, mut units) =
            build_partition_data(crate::obstruction::Mod3Partition::DivisibleBy3);
        let (cop3_vc, cop3_sigma, cop3_suffix, cop3_weight, cop3_max3, cop3_max5, cop3_units) =
            build_partition_data(crate::obstruction::Mod3Partition::CoprimeTo3);
        units.extend(cop3_units);
        assert!(units.len() >= 2);

        let cfg = HandshakeConfig {
            target_min_log10: 37,
            target_max_log10: 43,
            sieve_limit,
            max_exponent,
            prefix_stop: 10_000,
            proof_mode: "verified".to_string(),
            manifest_hash: "e2e_manifest".to_string(),
            verified_logic_hash: "e2e_logic".to_string(),
        };
        let token = "e2e-two-worker-secret";

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        drop(listener);
        let addr = format!("127.0.0.1:{}", port);

        let tmp = TempTestDir::new("e2e_two_workers");
        let checkpoint = tmp.path_str("test_e2e_two_workers_checkpoint.json");
        let merged_trace = tmp.path_str("test_e2e_two_workers_trace.jsonl");

        let ctrl_addr = addr.clone();
        let ctrl_cfg = cfg.clone();
        let ctrl_units = units.clone();
        let checkpoint_clone = checkpoint.clone();
        let ctrl_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: checkpoint_clone,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config(
                &ctrl_addr, ctrl_units, &ckpt_cfg, &ctrl_cfg, token, &shutdown,
            )
        });
        thread::sleep(Duration::from_millis(50));

        let mut worker_handles = Vec::new();
        for _ in 0..2 {
            let w_addr = addr.clone();
            let w_div3_vc = div3_vc.clone();
            let w_div3_sigma = div3_sigma.clone();
            let w_div3_suffix = div3_suffix.clone();
            let w_cop3_vc = cop3_vc.clone();
            let w_cop3_sigma = cop3_sigma.clone();
            let w_cop3_suffix = cop3_suffix.clone();
            let w_thresh = threshold;
            let w_tmin = target_min;
            let w_tbound = target_bound;
            let w_illegal = illegal_z_valuations.clone();
            let w_cfg = cfg.clone();
            worker_handles.push(thread::spawn(move || {
                let div3_ctx = PartitionWorkerContext {
                    components: &w_div3_vc,
                    suffix_abundance: &w_div3_suffix,
                    total_weight_scaled: div3_weight,
                    sigma_cache: &w_div3_sigma,
                    max_idx_3: div3_max3,
                    max_idx_5: div3_max5,
                };
                let cop3_ctx = PartitionWorkerContext {
                    components: &w_cop3_vc,
                    suffix_abundance: &w_cop3_suffix,
                    total_weight_scaled: cop3_weight,
                    sigma_cache: &w_cop3_sigma,
                    max_idx_3: cop3_max3,
                    max_idx_5: cop3_max5,
                };
                let shutdown = AtomicBool::new(false);
                run_worker(
                    &w_addr, &div3_ctx, &cop3_ctx, &w_thresh, &w_tmin, &w_tbound, &w_illegal,
                    &w_cfg, token, &shutdown,
                )
            }));
        }

        for h in worker_handles {
            let worker_out = h.join().unwrap().expect("worker should complete cleanly");
            assert_eq!(worker_out.telemetry.math_interruptions, 0);
        }

        let ctrl_out = ctrl_handle.join().unwrap().unwrap();
        assert!(ctrl_out.is_complete);
        assert_eq!(ctrl_out.telemetry.math_interruptions, 0);
        assert_eq!(ctrl_out.completed_ranges.len(), units.len());
        if !cfg!(feature = "allow-unverified-stub-fallback") {
            assert!(ctrl_out.telemetry.total_branches > 0);
        }

        // Verify dual-partition completeness and path continuity via verification_lib
        verify_both_partitions_complete(&ctrl_out.completed_ranges)
            .expect("both divisible_by_3 and coprime_to_3 partitions must be complete");
        let ranges_json = serde_json::to_string(&ctrl_out.completed_ranges).unwrap();
        verification_lib::compute_path_continuity(&ranges_json).expect("path continuity must hold");

        // Merge committed traces into canonical trace.jsonl and verify JSONL validity
        merge_committed_traces(&ctrl_out.committed_trace_paths, &merged_trace).unwrap();
        let merged = fs::read_to_string(&merged_trace).unwrap();
        let lines: Vec<&str> = merged.lines().filter(|l| !l.trim().is_empty()).collect();
        if !cfg!(feature = "allow-unverified-stub-fallback") {
            assert!(!lines.is_empty(), "merged trace.jsonl must be non-empty");
        }
        for line in &lines {
            let v: serde_json::Value =
                serde_json::from_str(line).expect("each trace line must be valid JSON");
            let uid = v
                .get("work_unit_id")
                .and_then(|x| x.as_u64())
                .expect("work_unit_id must be present");
            assert!((uid as usize) < units.len());
        }

        cleanup_staging_dir(&ctrl_out.staging_dir);
        assert!(!ctrl_out.staging_dir.exists());
    }

    #[test]
    fn test_verify_both_partitions_complete_rejects_single_partition() {
        let div3_only = vec![RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![],
            end_bound: vec![],
        }];
        let err = verify_both_partitions_complete(&div3_only)
            .expect_err("single partition must be rejected");
        assert!(err.contains("coprime_to_3"), "unexpected error: {}", err);

        let cop3_only = vec![RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::CoprimeTo3,
            start_bound: vec![],
            end_bound: vec![],
        }];
        let err = verify_both_partitions_complete(&cop3_only)
            .expect_err("single partition must be rejected");
        assert!(err.contains("divisible_by_3"), "unexpected error: {}", err);

        let both = vec![
            RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![],
                end_bound: vec![],
            },
            RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::CoprimeTo3,
                start_bound: vec![],
                end_bound: vec![],
            },
        ];
        assert!(verify_both_partitions_complete(&both).is_ok());
    }

    #[test]
    fn test_expand_work_units_skips_sigma_overflow_and_restores_state() {
        let comp_overflow = PrimePower {
            p: 5,
            two_e: 2,
            val: Uint::from_u64(25),
            sigma: Uint::from_u64(31),
            sigma_factors: vec![Uint::from_u64(31)],
            needs_rho: vec![],
            abundance_fp: 0,
        };
        let comp_safe = PrimePower {
            p: 7,
            two_e: 2,
            val: Uint::from_u64(49),
            sigma: Uint::from_u64(1),
            sigma_factors: vec![],
            needs_rho: vec![],
            abundance_fp: 0,
        };
        let components = vec![comp_overflow, comp_safe];
        let lazy_cache: crate::backbone::LazyFactorCache =
            Arc::new(vec![std::sync::OnceLock::new(), std::sync::OnceLock::new()]);
        let backbone = crate::backbone::SearchBackbone::new(&components, &lazy_cache);

        let initial_s_l = Uint::MAX;
        let mut curr = Prefix {
            n_l: Uint::from_u64(9),
            s_l: initial_s_l,
            last_idx: 0,
            factors: vec![3],
            sigma_factors_u64: vec![13],
            sigma_factors: vec![Uint::from_u64(13)],
            active_mask: vec![!0u64].into(),
            sigma_mod24: 13,
        };
        let target_bound = Uint::from_u128(u128::MAX);
        let mut units = Vec::new();

        expand_work_units(
            &mut curr,
            &components,
            &target_bound,
            1,
            0,
            &mut units,
            &backbone,
        );

        // Overflowing branch (p=5, sigma=31) must be skipped; safe branch (p=7, sigma=1) succeeds.
        assert_eq!(units.len(), 1);
        assert_eq!(units[0].factors, vec![3, 7]);
        assert_eq!(units[0].n_l, Uint::from_u64(9 * 49));
        assert_eq!(units[0].s_l, initial_s_l);

        // Parent Prefix state must be restored cleanly after expand_work_units returns.
        assert_eq!(curr.n_l, Uint::from_u64(9));
        assert_eq!(curr.s_l, initial_s_l);
        assert_eq!(curr.last_idx, 0);
        assert_eq!(curr.factors, vec![3]);
        assert_eq!(curr.sigma_factors, vec![Uint::from_u64(13)]);
        assert_eq!(curr.sigma_factors_u64, vec![13]);
    }

    #[test]
    fn test_heartbeat_and_request_work_nonblocking_during_checkpoint_io() {
        let tmp = TempTestDir::new("nonblocking_io");
        let checkpoint = tmp.path_str("test_checkpoint_nonblocking_io.json");

        let num_units = 16usize;
        let units: Vec<RangeWorkUnit> = (0..num_units)
            .map(|i| RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![i as u64],
                end_bound: vec![(i + 1) as u64],
            })
            .collect();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let cfg = test_handshake_config();
        let token = "nonblocking-io-token";

        // Channel barrier: pause the background writer on its very first checkpoint write
        // to simulate slow sync_all() disk I/O. If any state mutex were held during disk I/O,
        // concurrent RequestWork or Heartbeat RPCs below would block until the 1s read timeout.
        let (write_started_tx, write_started_rx) = crossbeam_channel::bounded::<()>(1);
        let (allow_finish_tx, allow_finish_rx) = crossbeam_channel::bounded::<()>(1);
        let sync_count = Arc::new(AtomicUsize::new(0));
        let sync_count_hook = Arc::clone(&sync_count);

        let hook: Arc<dyn Fn() + Send + Sync> = Arc::new(move || {
            let n = sync_count_hook.fetch_add(1, Ordering::SeqCst);
            if n == 0 {
                let _ = write_started_tx.send(());
                let _ = allow_finish_rx.recv_timeout(Duration::from_secs(5));
            }
        });

        let addr_clone = addr.clone();
        let ctrl_cfg = cfg.clone();
        let ctrl_units = units.clone();
        let checkpoint_clone = checkpoint.clone();
        let ctrl_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: checkpoint_clone,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config_impl(
                &addr_clone,
                ctrl_units,
                &ckpt_cfg,
                &ctrl_cfg,
                token,
                ControllerRunOptions {
                    shutdown_flag: Some(&shutdown),
                    ..ControllerRunOptions::default()
                },
                Some(hook),
                None,
            )
        });
        thread::sleep(Duration::from_millis(50));

        // Worker 1 requests the first unit, triggering the first background checkpoint write.
        let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
        r1.set_read_timeout(Some(Duration::from_secs(1))).unwrap();
        send_message(&m1, &Message::RequestWork).unwrap();
        let a1 = match recv_message(&mut r1).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit for worker 1, got {:?}", other),
        };

        // Wait until the background writer is actively blocked inside write_checkpoint_schema.
        write_started_rx
            .recv_timeout(Duration::from_secs(5))
            .expect("Background checkpoint writer should have started writing");

        // While checkpoint I/O is blocked, Worker 1 sends a burst of Heartbeats and Worker 2
        // performs multiple RequestWork + Heartbeat + DFSComplete cycles.
        let burst_start = Instant::now();
        for _ in 0..10 {
            send_message(&m1, &Message::Heartbeat).unwrap();
        }

        let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);
        r2.set_read_timeout(Some(Duration::from_secs(1))).unwrap();
        let mut completed_during_io = 0usize;
        for _ in 0..5 {
            send_message(&m2, &Message::RequestWork).unwrap();
            let a = match recv_message(&mut r2).unwrap() {
                Message::WorkUnit(Some(a)) => a,
                other => panic!(
                    "RequestWork stalled or failed during checkpoint I/O: {:?}",
                    other
                ),
            };
            send_message(&m2, &Message::Heartbeat).unwrap();
            send_message(
                &m2,
                &Message::Event(crate::events::SearchEvent::DFSComplete {
                    total_branches: 10,
                    ap: 1,
                    rp: 0,
                    bp: 0,
                    math_interruptions: 0,
                    range: a.range,
                }),
            )
            .unwrap();
            completed_during_io += 1;
        }
        assert_eq!(completed_during_io, 5);
        assert!(
            burst_start.elapsed() < Duration::from_secs(1),
            "Concurrent Heartbeat and RequestWork burst should complete promptly while checkpoint I/O is in flight"
        );

        // Release the blocked checkpoint writer and complete all remaining work units.
        allow_finish_tx.send(()).unwrap();

        send_message(
            &m1,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 10,
                ap: 1,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: a1.range,
            }),
        )
        .unwrap();

        loop {
            send_message(&m2, &Message::RequestWork).unwrap();
            match recv_message(&mut r2).unwrap() {
                Message::WorkUnit(Some(a)) => {
                    send_message(
                        &m2,
                        &Message::Event(crate::events::SearchEvent::DFSComplete {
                            total_branches: 10,
                            ap: 1,
                            rp: 0,
                            bp: 0,
                            math_interruptions: 0,
                            range: a.range,
                        }),
                    )
                    .unwrap();
                }
                Message::WorkUnit(None) => break,
                other => panic!("Unexpected reply: {:?}", other),
            }
        }

        let ctrl_out = ctrl_handle.join().unwrap().unwrap();
        assert!(ctrl_out.is_complete);
        assert_eq!(ctrl_out.completed_ranges.len(), num_units);

        // Verify clean-exit flush wrote the complete final state to disk.
        let content = fs::read_to_string(&checkpoint).unwrap();
        let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
        assert_eq!(schema.completed.len(), num_units);
        assert!(schema.pending.is_empty());
        assert!(schema.active.is_empty());

        // Verify coalescing: 16 units * 2 state mutations = 32 mutations, but significantly fewer sync_all calls.
        let total_syncs = sync_count.load(Ordering::SeqCst);
        assert!(
            total_syncs > 0 && total_syncs < num_units * 2,
            "Expected coalesced checkpoint writes (< {}), got {}",
            num_units * 2,
            total_syncs
        );

        cleanup_staging_dir(&ctrl_out.staging_dir);
    }

    #[test]
    fn test_clean_exit_flushes_final_checkpoint_on_retry_exhaustion() {
        let tmp = TempTestDir::new("flush_retry_exhaustion");
        let checkpoint = tmp.path_str("test_checkpoint_flush_retry_exhaustion.json");

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let u1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![7],
            end_bound: vec![11],
        };
        let addr_clone = addr.clone();
        let u1_clone = u1.clone();
        let checkpoint_clone = checkpoint.clone();
        let controller_handle = thread::spawn(move || {
            run_controller_with_checkpoint(&addr_clone, vec![u1_clone], &checkpoint_clone)
        });
        thread::sleep(Duration::from_millis(50));

        let (mut reader, mutex) = connect_and_handshake(&addr, "", &test_handshake_config());
        for _ in 0..=DEFAULT_MAX_RETRIES {
            send_message(&mutex, &Message::RequestWork).unwrap();
            let a = match recv_message(&mut reader).unwrap() {
                Message::WorkUnit(Some(a)) => a,
                other => panic!("Expected WorkUnit, got {:?}", other),
            };
            send_message(
                &mutex,
                &Message::Event(crate::events::SearchEvent::DFSInterrupted {
                    total_branches: 5,
                    ap: 0,
                    rp: 0,
                    bp: 0,
                    math_interruptions: 1,
                    error_metadata: "Persistent error".to_string(),
                    range: a.range,
                }),
            )
            .unwrap();
        }

        let (_tel, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
        assert!(!is_complete);
        assert!(ranges.is_empty());

        // Immediately inspect checkpoint on disk with no extra sleep: clean exit must have flushed it.
        let content = fs::read_to_string(&checkpoint).unwrap();
        let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
        assert_eq!(schema.pending, vec![u1.clone()]);
        assert!(schema.active.is_empty());
        assert!(schema.completed.is_empty());
        assert_eq!(schema.retries, vec![(u1, DEFAULT_MAX_RETRIES + 1)]);
    }

    #[test]
    fn test_concurrent_multi_worker_checkpoint_coalescing() {
        let tmp = TempTestDir::new("checkpoint_coalescing");
        let checkpoint = tmp.path_str("bench_checkpoint_throughput.json");

        let num_units = 400usize;
        let num_workers = 8usize;
        let units: Vec<RangeWorkUnit> = (0..num_units)
            .map(|i| RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![i as u64, (i * 2) as u64],
                end_bound: vec![(i + 1) as u64, ((i + 1) * 2) as u64],
            })
            .collect();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let cfg = test_handshake_config();
        let token = "bench-token";
        let sync_count = Arc::new(AtomicU64::new(0));
        let sync_count_hook = Arc::clone(&sync_count);
        let hook: Arc<dyn Fn() + Send + Sync> = Arc::new(move || {
            sync_count_hook.fetch_add(1, Ordering::Relaxed);
        });

        let addr_clone = addr.clone();
        let ctrl_cfg = cfg.clone();
        let ctrl_units = units.clone();
        let checkpoint_clone = checkpoint.clone();
        let ctrl_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: checkpoint_clone,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config_impl(
                &addr_clone,
                ctrl_units,
                &ckpt_cfg,
                &ctrl_cfg,
                token,
                ControllerRunOptions {
                    shutdown_flag: Some(&shutdown),
                    ..ControllerRunOptions::default()
                },
                Some(hook),
                None,
            )
        });
        thread::sleep(Duration::from_millis(50));

        let wall_start = Instant::now();
        let mut worker_handles = Vec::new();
        for _ in 0..num_workers {
            let w_addr = addr.clone();
            let w_cfg = cfg.clone();
            worker_handles.push(thread::spawn(move || {
                let (mut reader, mutex) = connect_and_handshake(&w_addr, token, &w_cfg);
                let mut rpc_latencies_us = Vec::new();
                loop {
                    let t0 = Instant::now();
                    if send_message(&mutex, &Message::RequestWork).is_err() {
                        break;
                    }
                    let msg: Message = match recv_message(&mut reader) {
                        Ok(m) => m,
                        Err(_) => break,
                    };
                    rpc_latencies_us.push(t0.elapsed().as_micros() as u64);
                    match msg {
                        Message::WorkUnit(Some(assignment)) => {
                            let _ = send_message(&mutex, &Message::Heartbeat);
                            let _ = send_message(
                                &mutex,
                                &Message::Event(crate::events::SearchEvent::DFSComplete {
                                    total_branches: 10,
                                    ap: 1,
                                    rp: 1,
                                    bp: 0,
                                    math_interruptions: 0,
                                    range: assignment.range,
                                }),
                            );
                        }
                        Message::WorkUnit(None) => break,
                        _ => {}
                    }
                }
                rpc_latencies_us
            }));
        }

        let mut all_latencies_us = Vec::new();
        for h in worker_handles {
            all_latencies_us.extend(h.join().unwrap());
        }
        let ctrl_out = ctrl_handle.join().unwrap().unwrap();
        let wall_ms = wall_start.elapsed().as_secs_f64() * 1000.0;
        let sync_calls = sync_count.load(Ordering::SeqCst);

        assert!(ctrl_out.is_complete);
        assert_eq!(ctrl_out.completed_ranges.len(), num_units);
        assert!(
            sync_calls > 0 && sync_calls <= (num_units * 2 + num_workers) as u64,
            "Unexpected sync_all call count: {}",
            sync_calls
        );

        let content = fs::read_to_string(&checkpoint).unwrap();
        let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
        assert_eq!(schema.completed.len(), num_units);
        assert!(schema.pending.is_empty());
        assert!(schema.active.is_empty());

        all_latencies_us.sort_unstable();
        let n = all_latencies_us.len();
        let p50 = all_latencies_us[n / 2] as f64 / 1000.0;
        let p95 = all_latencies_us[(n * 95) / 100] as f64 / 1000.0;
        let p99 = all_latencies_us[(n * 99) / 100] as f64 / 1000.0;
        let max_ms = *all_latencies_us.last().unwrap() as f64 / 1000.0;

        println!(
            "BENCH_RESULT units={} workers={} rpcs={} wall_ms={:.2} p50_ms={:.3} p95_ms={:.3} p99_ms={:.3} max_ms={:.3} sync_all_calls={}",
            num_units, num_workers, n, wall_ms, p50, p95, p99, max_ms, sync_calls
        );

        cleanup_staging_dir(&ctrl_out.staging_dir);
    }

    struct MinimalWorkerFixture {
        components: Vec<PrimePower>,
        threshold: Uint,
        target_min: Uint,
        target_bound: Uint,
        illegal_valuations: Vec<(Int, Int)>,
        suffix_abundance: Vec<u128>,
        sigma_cache: SigmaCache,
    }

    impl MinimalWorkerFixture {
        fn partition_ctx(&self) -> PartitionWorkerContext<'_> {
            PartitionWorkerContext {
                components: &self.components,
                suffix_abundance: &self.suffix_abundance,
                total_weight_scaled: 100,
                sigma_cache: &self.sigma_cache,
                max_idx_3: 0,
                max_idx_5: 0,
            }
        }
    }

    fn minimal_worker_fixture() -> MinimalWorkerFixture {
        let components = vec![PrimePower {
            p: 3,
            two_e: 2,
            val: Uint::from_u64(9),
            sigma: Uint::from_u64(13),
            sigma_factors: vec![Uint::from_u64(13)],
            abundance_fp: 0,
            needs_rho: vec![],
        }];
        MinimalWorkerFixture {
            components,
            threshold: Uint::from_u64(10),
            target_min: Uint::from_u64(10),
            target_bound: Uint::from_u64(100),
            illegal_valuations: Vec::new(),
            suffix_abundance: vec![1u128 << 64, (1u128 << 64) * 3 / 2],
            sigma_cache: SigmaCache::new(),
        }
    }

    fn mock_controller_handshake(
        stream: &mut TcpStream,
        expected_token: &str,
        expected_cfg: &HandshakeConfig,
    ) -> Result<(), String> {
        let nonce = "test-nonce-1234";
        write_framed_msg(
            stream,
            &Message::HelloChallenge {
                nonce: nonce.to_string(),
            },
        )
        .map_err(|e| e.to_string())?;
        let hello: Message = recv_message(stream).map_err(|e| e.to_string())?;
        match hello {
            Message::Hello {
                nonce: got_nonce,
                auth_tag,
                config,
            } => {
                let expected_tag = compute_handshake_hmac(expected_token, nonce, &config);
                if got_nonce != nonce
                    || !constant_time_eq(auth_tag.as_bytes(), expected_tag.as_bytes())
                {
                    let _ = write_framed_msg(
                        stream,
                        &Message::HelloAck {
                            accepted: false,
                            error: Some("Invalid authentication token".to_string()),
                        },
                    );
                    return Err("bad token".to_string());
                }
                if let Err(mismatch) = expected_cfg.verify_parity(&config) {
                    let _ = write_framed_msg(
                        stream,
                        &Message::HelloAck {
                            accepted: false,
                            error: Some(format!("HandshakeConfig mismatch: {}", mismatch)),
                        },
                    );
                    return Err(mismatch);
                }
                write_framed_msg(
                    stream,
                    &Message::HelloAck {
                        accepted: true,
                        error: None,
                    },
                )
                .map_err(|e| e.to_string())?;
                Ok(())
            }
            other => Err(format!("Unexpected handshake message: {:?}", other)),
        }
    }

    #[test]
    fn test_reconnect_policy_default_backoff_timing() {
        let policy = ReconnectPolicy::default();
        assert_eq!(policy.initial_backoff, std::time::Duration::from_secs(1));
        assert_eq!(policy.max_backoff, std::time::Duration::from_secs(30));
        assert_eq!(policy.max_consecutive_failures, 10);

        let expected_secs = [1, 2, 4, 8, 16, 30, 30, 30, 30];
        for (idx, expected) in expected_secs.iter().enumerate() {
            let failure_count = (idx + 1) as u32;
            assert_eq!(
                policy.backoff_for_failure(failure_count),
                std::time::Duration::from_secs(*expected),
                "unexpected backoff for failure {}",
                failure_count
            );
        }
    }

    #[test]
    fn test_worker_connects_when_controller_starts_late() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let cfg = test_handshake_config();
        let token = "late-start-token";
        let expected_range = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![0],
            end_bound: vec![1],
        };

        let server_addr = addr.clone();
        let server_cfg = cfg.clone();
        let server_range = expected_range.clone();
        let server_handle = thread::spawn(move || {
            // Simulate controller starting after the worker begins retrying.
            thread::sleep(std::time::Duration::from_millis(75));
            let listener = TcpListener::bind(&server_addr).unwrap();
            let (mut stream, _) = listener.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            write_framed_msg(
                &mut stream,
                &Message::WorkUnit(Some(WorkAssignment {
                    work_unit_id: 0,
                    attempt_id: 1,
                    range: server_range,
                })),
            )
            .unwrap();

            // Drain events until DFSComplete
            loop {
                let msg: Message = recv_message(&mut stream).unwrap();
                if matches!(
                    msg,
                    Message::Event(crate::events::SearchEvent::DFSComplete { .. })
                ) {
                    break;
                }
            }

            let req2: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req2, Message::RequestWork));
            write_framed_msg(&mut stream, &Message::WorkUnit(None)).unwrap();
        });

        let fixture = minimal_worker_fixture();
        let ctx = fixture.partition_ctx();
        let policy = ReconnectPolicy {
            initial_backoff: std::time::Duration::from_millis(15),
            max_backoff: std::time::Duration::from_millis(60),
            max_consecutive_failures: 10,
        };
        let shutdown = AtomicBool::new(false);
        let result = run_worker_with_policy(
            &addr,
            &ctx,
            &ctx,
            &fixture.threshold,
            &fixture.target_min,
            &fixture.target_bound,
            &fixture.illegal_valuations,
            &cfg,
            token,
            policy,
            &shutdown,
        );
        server_handle.join().unwrap();

        let out = result.expect("worker should attach to late-starting controller and complete");
        assert_eq!(out.explored_ranges, vec![expected_range]);
        assert_eq!(out.telemetry.math_interruptions, 0);
    }

    #[test]
    fn test_worker_exhausts_retries_against_unreachable_controller() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let fixture = minimal_worker_fixture();
        let ctx = fixture.partition_ctx();
        let cfg = test_handshake_config();
        let policy = ReconnectPolicy {
            initial_backoff: std::time::Duration::from_millis(15),
            max_backoff: std::time::Duration::from_millis(60),
            max_consecutive_failures: 3,
        };

        let start = std::time::Instant::now();
        let shutdown = AtomicBool::new(false);
        let result = run_worker_with_policy(
            &addr,
            &ctx,
            &ctx,
            &fixture.threshold,
            &fixture.target_min,
            &fixture.target_bound,
            &fixture.illegal_valuations,
            &cfg,
            "token",
            policy,
            &shutdown,
        );
        let elapsed = start.elapsed();

        let fail = result.expect_err("worker must fail when controller is unreachable");
        match &fail.error {
            WorkerError::ConnectionExhausted { attempts, .. } => {
                assert_eq!(*attempts, 3);
            }
            other => panic!("Expected ConnectionExhausted, got {:?}", other),
        }
        assert!(
            elapsed >= std::time::Duration::from_millis(40),
            "expected backoff sleeps (15ms + 30ms = 45ms), elapsed {:?}",
            elapsed
        );
        assert!(fail.explored_ranges.is_empty());
        assert!(std::error::Error::source(&fail.error).is_some());
    }

    #[test]
    fn test_worker_fast_fails_on_bad_token_and_config_mismatch() {
        let fixture = minimal_worker_fixture();
        let ctx = fixture.partition_ctx();
        // Large initial backoff proves no retry sleep occurred.
        let policy = ReconnectPolicy {
            initial_backoff: std::time::Duration::from_secs(5),
            max_backoff: std::time::Duration::from_secs(30),
            max_consecutive_failures: 10,
        };

        // Case 1: Bad UALBF_CLUSTER_TOKEN
        {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap().to_string();
            let server_cfg = test_handshake_config();
            let server_handle = thread::spawn(move || {
                let (mut stream, _) = listener.accept().unwrap();
                let res = mock_controller_handshake(&mut stream, "expected-token", &server_cfg);
                assert!(res.is_err());
            });

            let start = std::time::Instant::now();
            let shutdown = AtomicBool::new(false);
            let result = run_worker_with_policy(
                &addr,
                &ctx,
                &ctx,
                &fixture.threshold,
                &fixture.target_min,
                &fixture.target_bound,
                &fixture.illegal_valuations,
                &test_handshake_config(),
                "wrong-token",
                policy,
                &shutdown,
            );
            let elapsed = start.elapsed();
            server_handle.join().unwrap();

            let fail = result.expect_err("bad token must fail fast");
            assert!(
                matches!(fail.error, WorkerError::HandshakeRejected { .. }),
                "expected HandshakeRejected, got {:?}",
                fail.error
            );
            assert!(
                elapsed < std::time::Duration::from_secs(2),
                "bad token must fail fast without sleeping for backoff, elapsed {:?}",
                elapsed
            );
        }

        // Case 2: Mismatched HandshakeConfig
        {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap().to_string();
            let server_cfg = test_handshake_config();
            let mut worker_cfg = server_cfg.clone();
            worker_cfg.target_max_log10 += 1;

            let server_handle = thread::spawn(move || {
                let (mut stream, _) = listener.accept().unwrap();
                let res = mock_controller_handshake(&mut stream, "shared-token", &server_cfg);
                assert!(res.is_err());
            });

            let start = std::time::Instant::now();
            let shutdown = AtomicBool::new(false);
            let result = run_worker_with_policy(
                &addr,
                &ctx,
                &ctx,
                &fixture.threshold,
                &fixture.target_min,
                &fixture.target_bound,
                &fixture.illegal_valuations,
                &worker_cfg,
                "shared-token",
                policy,
                &shutdown,
            );
            let elapsed = start.elapsed();
            server_handle.join().unwrap();

            let fail = result.expect_err("config mismatch must fail fast");
            assert!(
                matches!(fail.error, WorkerError::HandshakeRejected { .. }),
                "expected HandshakeRejected, got {:?}",
                fail.error
            );
            assert!(
                elapsed < std::time::Duration::from_secs(2),
                "config mismatch must fail fast without sleeping for backoff, elapsed {:?}",
                elapsed
            );
        }

        // Case 3: Protocol mismatch (InvalidData from perform_worker_handshake)
        {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap().to_string();
            let server_handle = thread::spawn(move || {
                let (mut stream, _) = listener.accept().unwrap();
                // Send an unexpected message instead of HelloChallenge
                write_framed_msg(&mut stream, &Message::Heartbeat).unwrap();
            });

            let start = std::time::Instant::now();
            let shutdown = AtomicBool::new(false);
            let result = run_worker_with_policy(
                &addr,
                &ctx,
                &ctx,
                &fixture.threshold,
                &fixture.target_min,
                &fixture.target_bound,
                &fixture.illegal_valuations,
                &test_handshake_config(),
                "shared-token",
                policy,
                &shutdown,
            );
            let elapsed = start.elapsed();
            server_handle.join().unwrap();

            let fail = result.expect_err("protocol mismatch must fail fast");
            assert!(
                matches!(fail.error, WorkerError::HandshakeRejected { .. }),
                "expected HandshakeRejected, got {:?}",
                fail.error
            );
            assert!(
                elapsed < std::time::Duration::from_secs(2),
                "protocol mismatch must fail fast without sleeping for backoff, elapsed {:?}",
                elapsed
            );
        }
    }

    #[test]
    fn test_worker_mid_run_disconnect_reconnects_clears_witnesses_and_resets_budget() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();

        let cfg = test_handshake_config();
        let token = "reconnect-token";
        let range_0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![0],
            end_bound: vec![1],
        };
        let range_1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![1],
            end_bound: vec![2],
        };

        let server_addr = addr.clone();
        let server_cfg = cfg.clone();
        let server_r0 = range_0.clone();
        let server_r1 = range_1.clone();
        let server_handle = thread::spawn(move || {
            // Generation 1: complete range_0, then drop connection on next RequestWork
            {
                let (mut stream, _) = listener.accept().unwrap();
                mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

                let req: Message = recv_message(&mut stream).unwrap();
                assert!(matches!(req, Message::RequestWork));
                write_framed_msg(
                    &mut stream,
                    &Message::WorkUnit(Some(WorkAssignment {
                        work_unit_id: 0,
                        attempt_id: 1,
                        range: server_r0,
                    })),
                )
                .unwrap();

                loop {
                    let msg: Message = recv_message(&mut stream).unwrap();
                    if matches!(
                        msg,
                        Message::Event(crate::events::SearchEvent::DFSComplete { .. })
                    ) {
                        break;
                    }
                }

                // Inject a stale witness to verify worker clears local witness store on reconnect.
                crate::math::factorization::add_compositeness_witness(CompositenessWitness {
                    candidate: 15,
                    witness_type: "stale_test".to_string(),
                    witness: 3,
                });

                let req2: Message = recv_message(&mut stream).unwrap();
                assert!(matches!(req2, Message::RequestWork));
                // Drop both stream and listener to simulate controller restart.
                drop(stream);
                drop(listener);
            }

            thread::sleep(std::time::Duration::from_millis(50));

            // Generation 2: re-bind on the same address, assign range_1, then drop again
            // (verifying failure budget was reset after range_0 and range_1!)
            let listener2 = TcpListener::bind(&server_addr).unwrap();
            {
                let (mut stream, _) = listener2.accept().unwrap();
                mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

                let req: Message = recv_message(&mut stream).unwrap();
                assert!(matches!(req, Message::RequestWork));
                // Confirm stale witness was cleared before requesting new work.
                // Check specifically for our injected sentinel witness rather than
                // global store emptiness, because parallel unit tests in the same
                // process may concurrently record compositeness witnesses.
                assert!(
                    !crate::math_utils::get_compositeness_witnesses()
                        .iter()
                        .any(|w| {
                            w.witness_type == "stale_test" && w.candidate == 15 && w.witness == 3
                        }),
                    "stale compositeness witnesses must be cleared before requesting new work"
                );

                write_framed_msg(
                    &mut stream,
                    &Message::WorkUnit(Some(WorkAssignment {
                        work_unit_id: 1,
                        attempt_id: 1,
                        range: server_r1,
                    })),
                )
                .unwrap();

                loop {
                    let msg: Message = recv_message(&mut stream).unwrap();
                    if matches!(
                        msg,
                        Message::Event(crate::events::SearchEvent::DFSComplete { .. })
                    ) {
                        break;
                    }
                }

                let req2: Message = recv_message(&mut stream).unwrap();
                assert!(matches!(req2, Message::RequestWork));
                drop(stream);
            }

            // Generation 3: accept reconnect and cleanly finish with WorkUnit(None)
            {
                let (mut stream, _) = listener2.accept().unwrap();
                mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();
                let req: Message = recv_message(&mut stream).unwrap();
                assert!(matches!(req, Message::RequestWork));
                write_framed_msg(&mut stream, &Message::WorkUnit(None)).unwrap();
            }
        });

        let fixture = minimal_worker_fixture();
        let ctx = fixture.partition_ctx();
        // max_consecutive_failures = 2 per outage: if the failure counter were NOT reset
        // after range_0 and range_1, the second outage would exhaust retries.
        let policy = ReconnectPolicy {
            initial_backoff: std::time::Duration::from_millis(20),
            max_backoff: std::time::Duration::from_millis(40),
            max_consecutive_failures: 4,
        };
        let shutdown = AtomicBool::new(false);
        let result = run_worker_with_policy(
            &addr,
            &ctx,
            &ctx,
            &fixture.threshold,
            &fixture.target_min,
            &fixture.target_bound,
            &fixture.illegal_valuations,
            &cfg,
            token,
            policy,
            &shutdown,
        );
        server_handle.join().unwrap();

        let out = result.expect("worker should recover from mid-run controller restarts");
        assert_eq!(out.explored_ranges, vec![range_0, range_1]);
        assert_eq!(out.telemetry.math_interruptions, 0);
    }

    #[test]
    fn test_worker_trace_and_heartbeat_guards() {
        assert_eq!(effective_worker_heartbeat_interval_secs(0), 1);
        assert_eq!(effective_worker_heartbeat_interval_secs(1), 1);
        assert_eq!(effective_worker_heartbeat_interval_secs(5), 5);

        assert!(should_worker_enable_trace(true));
        if cfg!(feature = "signing") {
            assert!(should_worker_enable_trace(false));
        } else {
            assert!(!should_worker_enable_trace(false));
        }
    }

    #[test]
    fn test_legacy_checkpoint_without_sidecar_path_deserializes_cleanly() {
        let tmp_dir = TempTestDir::new("legacy_ckpt");
        let ckpt_path = tmp_dir.path().join("legacy_checkpoint.json");

        // Build a real CheckpointSchema JSON and explicitly strip `sidecar_path` from
        // `committed_units[0]` to simulate a legacy checkpoint file written before this field existed.
        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![3],
            end_bound: vec![5],
        };
        let schema = CheckpointSchema {
            active: vec![],
            pending: vec![],
            completed: vec![u0.clone()],
            retries: vec![],
            committed_units: vec![CommittedUnitArtifact {
                work_unit_id: 0,
                range: u0,
                telemetry: CommittedUnitTelemetry {
                    total_branches: 42,
                    abundance_pruned: 5,
                    raycast_pruned: 2,
                    boundary_pruned: 1,
                },
                trace_path: Some("/tmp/old_trace.jsonl".to_string()),
                witnesses_path: None,
                sidecar_path: None,
            }],
            next_attempt_id: 2,
            handshake_config: None,
        };
        let mut legacy_json = serde_json::to_value(&schema).unwrap();
        legacy_json["committed_units"][0]
            .as_object_mut()
            .unwrap()
            .remove("sidecar_path");
        assert!(legacy_json["committed_units"][0]
            .get("sidecar_path")
            .is_none());
        fs::write(&ckpt_path, serde_json::to_string(&legacy_json).unwrap()).unwrap();

        let loaded = load_checkpoint_state(&ckpt_path.to_string_lossy(), vec![]);
        assert!(loaded.loaded_from_disk);
        assert!(!loaded.was_corrupt);
        assert_eq!(loaded.committed_units.len(), 1);
        let art = loaded.committed_units.values().next().unwrap();
        assert_eq!(art.work_unit_id, 0);
        assert_eq!(art.sidecar_path, None);
        assert_eq!(art.telemetry.total_branches, 42);
    }

    #[test]
    fn test_distributed_matching_unresolved_candidate_emits_candidate_and_hashes_sidecar() {
        use crate::biguint_verify::sigma_square_from_sorted_factors_biguint;
        use crate::sidecar_resolver::{
            run_sidecar_post_pass, SidecarResolutionBudget, UnresolvedCandidateRecord,
        };
        use num_bigint::BigUint;
        use num_traits::One;

        let tmp_dir = TempTestDir::new("dist_match");
        let ckpt_path = tmp_dir.path().join("dist_match_ckpt.json");
        let sidecar_path = tmp_dir.path().join("dist_match_sidecar.log");

        // Seed a Phase 1 overflow entry in the controller's sidecar log.
        let overflow_line = serde_json::to_string(&crate::events::SearchEvent::Overflow {
            p: "1000003".to_string(),
            pow: 120,
        })
        .unwrap();
        fs::write(&sidecar_path, format!("{}\n", overflow_line)).unwrap();

        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![3],
            end_bound: vec![5],
        };
        let u1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::CoprimeTo3,
            start_bound: vec![5],
            end_bound: vec![7],
        };

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let cfg = test_handshake_config();
        let token = "sidecar-match-token";

        let ctrl_addr = addr.clone();
        let ctrl_ckpt = ckpt_path.to_string_lossy().to_string();
        let ctrl_cfg = cfg.clone();
        let ctrl_units = vec![u0.clone(), u1.clone()];
        let ctrl_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: ctrl_ckpt,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config(
                &ctrl_addr, ctrl_units, &ckpt_cfg, &ctrl_cfg, token, &shutdown,
            )
        });

        thread::sleep(std::time::Duration::from_millis(40));

        // Construct a matching >256-bit unresolved candidate.
        let p1 = BigUint::from(100_003u64);
        let p2 = (BigUint::one() << 127usize) - BigUint::one();
        let z = &p1 * &p2 * &p2;
        let exact_s_r =
            sigma_square_from_sorted_factors_biguint(&[p1.clone(), p2.clone(), p2.clone()]);
        let matching_rec = UnresolvedCandidateRecord {
            n_l: "9".to_string(),
            z: z.to_string(),
            required_s_r: exact_s_r.to_string(),
            reason: "partial_factorization".to_string(),
        };

        // First worker sends a SidecarBatch then disconnects without DFSComplete:
        // its uncommitted records must be discarded and never pollute sidecar_hash.
        {
            let (mut reader, stream_mutex) = connect_and_handshake(&addr, token, &cfg);
            send_message(&stream_mutex, &Message::RequestWork).unwrap();
            let assignment = match recv_message::<_, Message>(&mut reader).unwrap() {
                Message::WorkUnit(Some(a)) => a,
                other => panic!("Expected WorkUnit, got {:?}", other),
            };
            send_message(
                &stream_mutex,
                &Message::SidecarBatch {
                    work_unit_id: assignment.work_unit_id,
                    attempt_id: assignment.attempt_id,
                    candidates: vec![UnresolvedCandidateRecord {
                        n_l: "777".to_string(),
                        z: "15".to_string(),
                        required_s_r: "1".to_string(),
                        reason: "abandoned_worker_must_be_discarded".to_string(),
                    }],
                },
            )
            .unwrap();
            // Drop connection without sending DFSComplete.
        }

        thread::sleep(std::time::Duration::from_millis(40));

        // Healthy worker completes both units, injecting the matching candidate on unit 0.
        let (mut reader, stream_mutex) = connect_and_handshake(&addr, token, &cfg);
        loop {
            send_message(&stream_mutex, &Message::RequestWork).unwrap();
            match recv_message::<_, Message>(&mut reader) {
                Ok(Message::WorkUnit(Some(assignment))) => {
                    if assignment.work_unit_id == 0 {
                        stream_sidecar_candidates_in_batches(
                            &stream_mutex,
                            assignment.work_unit_id,
                            assignment.attempt_id,
                            vec![matching_rec.clone()],
                        )
                        .unwrap();
                    }
                    send_message(
                        &stream_mutex,
                        &Message::Event(crate::events::SearchEvent::DFSComplete {
                            total_branches: 10,
                            ap: 1,
                            rp: 1,
                            bp: 0,
                            math_interruptions: 0,
                            range: assignment.range,
                        }),
                    )
                    .unwrap();
                }
                Ok(Message::WorkUnit(None)) | Err(_) => break,
                other => panic!("Unexpected message: {:?}", other),
            }
        }

        let ctrl_out = ctrl_handle.join().unwrap().unwrap();
        assert!(ctrl_out.is_complete);
        assert_eq!(ctrl_out.committed_sidecar_paths.len(), 1);

        merge_committed_sidecars(
            &ctrl_out.committed_sidecar_paths,
            &sidecar_path.to_string_lossy(),
        )
        .unwrap();
        let merged_content = fs::read_to_string(&sidecar_path).unwrap();
        assert!(merged_content.contains("1000003"));
        assert!(merged_content.contains(&z.to_string()));
        assert!(!merged_content.contains("abandoned_worker_must_be_discarded"));

        crate::sidecar_resolver::clear_pending_unresolved_candidates();
        let (tx, rx) = crossbeam_channel::unbounded();
        let summary = run_sidecar_post_pass(
            &sidecar_path.to_string_lossy(),
            SidecarResolutionBudget::default(),
            Some(&tx),
        )
        .unwrap();
        assert_eq!(summary.total_candidates, 1);
        assert_eq!(summary.matches_found, 1);
        assert_eq!(summary.unresolved_count, 0);
        let emitted = rx
            .try_recv()
            .expect("Controller post-pass must emit SearchEvent::Candidate");
        assert!(matches!(
            emitted,
            crate::events::SearchEvent::Candidate { .. }
        ));

        let sidecar_bytes = fs::read(&sidecar_path).unwrap();
        let expected_hash = hex::encode(Sha256::digest(&sidecar_bytes));
        assert_eq!(
            crate::compute_sidecar_hash(&sidecar_path.to_string_lossy()),
            expected_hash
        );
    }

    #[test]
    fn test_distributed_unresolvable_candidate_blocks_certificate_signing() {
        use crate::sidecar_resolver::{SidecarResolutionBudget, UnresolvedCandidateRecord};
        use num_bigint::BigUint;
        use num_traits::One;

        let tmp_dir = TempTestDir::new("dist_unresolvable");
        let ckpt_path = tmp_dir.path().join("dist_unresolvable_ckpt.json");
        let sidecar_path = tmp_dir.path().join("dist_unresolvable_sidecar.log");

        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![3],
            end_bound: vec![5],
        };

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let cfg = test_handshake_config();
        let token = "sidecar-unresolvable-token";

        let ctrl_addr = addr.clone();
        let ctrl_ckpt = ckpt_path.to_string_lossy().to_string();
        let ctrl_cfg = cfg.clone();
        let ctrl_units = vec![u0];
        let ctrl_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: ctrl_ckpt,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config(
                &ctrl_addr, ctrl_units, &ckpt_cfg, &ctrl_cfg, token, &shutdown,
            )
        });

        thread::sleep(std::time::Duration::from_millis(40));

        // 196-bit hard semiprime that cannot factor under a tiny rho budget.
        let p1 = (BigUint::one() << 89usize) - BigUint::one();
        let p2 = (BigUint::one() << 107usize) - BigUint::one();
        let hard_z = (&p1 * &p2).to_string();

        let (mut reader, stream_mutex) = connect_and_handshake(&addr, token, &cfg);
        send_message(&stream_mutex, &Message::RequestWork).unwrap();
        let assignment = match recv_message::<_, Message>(&mut reader).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        stream_sidecar_candidates_in_batches(
            &stream_mutex,
            assignment.work_unit_id,
            assignment.attempt_id,
            vec![UnresolvedCandidateRecord {
                n_l: "9".to_string(),
                z: hard_z,
                required_s_r: "123456789".to_string(),
                reason: "rho_exhausted".to_string(),
            }],
        )
        .unwrap();
        send_message(
            &stream_mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 15,
                ap: 2,
                rp: 1,
                bp: 0,
                math_interruptions: 0,
                range: assignment.range,
            }),
        )
        .unwrap();

        let mut ctrl_out = ctrl_handle.join().unwrap().unwrap();
        assert!(ctrl_out.is_complete);
        assert_eq!(ctrl_out.telemetry.math_interruptions, 0);

        merge_committed_sidecars(
            &ctrl_out.committed_sidecar_paths,
            &sidecar_path.to_string_lossy(),
        )
        .unwrap();

        let tiny_budget = SidecarResolutionBudget {
            trial_division_limit: 100,
            pollard_rho_max_iterations: 5,
            pollard_rho_restarts: 1,
            pocklington_max_bases: 5,
        };
        crate::sidecar_resolver::clear_pending_unresolved_candidates();
        let (summary_opt, sidecar_hash) = crate::resolve_merged_sidecar_and_hash(
            &sidecar_path.to_string_lossy(),
            tiny_budget,
            None,
            &mut ctrl_out.telemetry,
        );
        let summary = summary_opt.expect("post-pass must return summary");
        assert_eq!(summary.unresolved_count, 1);
        assert_eq!(ctrl_out.telemetry.math_interruptions, 1);
        assert!(!sidecar_hash.is_empty());
        assert!(
            crate::validate_certificate_readiness(
                ctrl_out.telemetry.math_interruptions,
                ctrl_out.telemetry.math_interruptions > 0,
            )
            .is_err(),
            "Controller must refuse to sign formal_certificate.json when unresolved candidates remain"
        );
    }

    #[test]
    fn test_sidecar_batch_chunking_stays_below_max_frame_size_and_controller_recovers_missing_sidecar(
    ) {
        use crate::sidecar_resolver::UnresolvedCandidateRecord;

        // 1. Verify stream_sidecar_candidates_in_batches splits >1 MiB into multiple frames
        //    each strictly below MAX_FRAME_SIZE.
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let receiver = thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            let mut frames = 0usize;
            let mut total_recs = 0usize;
            while let Ok(msg) = recv_message::<_, Message>(&mut stream) {
                if let Message::SidecarBatch { candidates, .. } = msg {
                    let wire = serde_json::to_vec(&candidates).unwrap();
                    assert!(wire.len() < MAX_FRAME_SIZE);
                    frames += 1;
                    total_recs += candidates.len();
                }
            }
            (frames, total_recs)
        });

        let client = TcpStream::connect(addr).unwrap();
        let stream_mutex = Arc::new(Mutex::new(client));
        let big_pad = "9".repeat(200_000);
        let recs: Vec<UnresolvedCandidateRecord> = (0..8)
            .map(|i| UnresolvedCandidateRecord {
                n_l: format!("{}", i),
                z: big_pad.clone(),
                required_s_r: "1".to_string(),
                reason: "oversized_test".to_string(),
            })
            .collect();
        stream_sidecar_candidates_in_batches(&stream_mutex, 0, 1, recs).unwrap();
        drop(stream_mutex);

        let (frames, total_recs) = receiver.join().unwrap();
        assert!(
            frames >= 2,
            "Expected chunked SidecarBatch frames, got {}",
            frames
        );
        assert_eq!(total_recs, 8);

        // 2. Verify controller checkpoint resume re-queues a committed unit whose sidecar file is missing.
        let tmp_dir = TempTestDir::new("ctrl_missing_sidecar");
        let ckpt_path = tmp_dir.path().join("ctrl_missing_sidecar_ckpt.json");
        let missing_path = tmp_dir.path().join("deleted_unit_0_sidecar.jsonl");

        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![3],
            end_bound: vec![5],
        };
        let schema = CheckpointSchema {
            active: vec![],
            pending: vec![],
            completed: vec![u0.clone()],
            retries: vec![],
            committed_units: vec![CommittedUnitArtifact {
                work_unit_id: 0,
                range: u0.clone(),
                telemetry: CommittedUnitTelemetry::default(),
                trace_path: None,
                witnesses_path: None,
                sidecar_path: Some(missing_path.to_string_lossy().to_string()),
            }],
            next_attempt_id: 3,
            handshake_config: None,
        };
        fs::write(&ckpt_path, serde_json::to_string(&schema).unwrap()).unwrap();

        let ctrl_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let ctrl_addr = ctrl_listener.local_addr().unwrap().to_string();
        drop(ctrl_listener);

        let cfg = test_handshake_config();
        let token = "ctrl-recover-token";
        let ctrl_addr_clone = ctrl_addr.clone();
        let ctrl_ckpt = ckpt_path.to_string_lossy().to_string();
        let ctrl_cfg = cfg.clone();
        let ctrl_units = vec![u0.clone()];
        let ctrl_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: ctrl_ckpt,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config(
                &ctrl_addr_clone,
                ctrl_units,
                &ckpt_cfg,
                &ctrl_cfg,
                token,
                &shutdown,
            )
        });

        thread::sleep(std::time::Duration::from_millis(40));

        let (mut reader, w_stream) = connect_and_handshake(&ctrl_addr, token, &cfg);
        send_message(&w_stream, &Message::RequestWork).unwrap();
        let assignment = match recv_message::<_, Message>(&mut reader).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected re-queued WorkUnit(Some), got {:?}", other),
        };
        assert_eq!(assignment.range, u0);
        stream_sidecar_candidates_in_batches(
            &w_stream,
            assignment.work_unit_id,
            assignment.attempt_id,
            vec![UnresolvedCandidateRecord {
                n_l: "9".to_string(),
                z: "15".to_string(),
                required_s_r: "1".to_string(),
                reason: "recomputed_after_missing_sidecar".to_string(),
            }],
        )
        .unwrap();
        send_message(
            &w_stream,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 10,
                ap: 1,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: assignment.range,
            }),
        )
        .unwrap();

        let ctrl_out = ctrl_handle.join().unwrap().unwrap();
        assert!(ctrl_out.is_complete);
        assert_eq!(ctrl_out.committed_sidecar_paths.len(), 1);
        assert!(Path::new(&ctrl_out.committed_sidecar_paths[0].1).exists());
    }

    #[test]
    fn test_controller_drain_allows_active_worker_to_finish_and_idle_worker_exits_cleanly() {
        let tmp = TempTestDir::new("ctrl_drain_complete");
        let checkpoint = tmp.path_str("test_ctrl_drain_complete.json");

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![0],
            end_bound: vec![1],
        };
        let u1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![1],
            end_bound: vec![2],
        };

        let cfg = test_handshake_config();
        let token = "drain-complete-token";
        let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let ctrl_shutdown = Arc::clone(&shutdown_flag);
        let addr_clone = addr.clone();
        let ctrl_cfg = cfg.clone();
        let ctrl_units = vec![u0.clone(), u1.clone()];
        let checkpoint_clone = checkpoint.clone();

        let ctrl_handle = thread::spawn(move || {
            run_controller_with_shutdown(
                &addr_clone,
                ctrl_units,
                &checkpoint_clone,
                &ctrl_cfg,
                token,
                ctrl_shutdown,
                Duration::from_secs(5),
            )
        });
        thread::sleep(Duration::from_millis(50));

        // Worker 1 takes one unit and stays active; Worker 2 connects and stays idle.
        let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
        let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);

        send_message(&m1, &Message::RequestWork).unwrap();
        let a1 = match recv_message(&mut r1).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit for worker 1, got {:?}", other),
        };
        send_message(
            &m1,
            &Message::TraceChunk {
                work_unit_id: a1.work_unit_id,
                attempt_id: a1.attempt_id,
                seq: 0,
                lines: vec![r#"{"step":1}"#.to_string()],
            },
        )
        .unwrap();

        // Trigger first stop signal -> controller enters Draining mode.
        shutdown_flag.store(true, Ordering::SeqCst);
        let wait_start = Instant::now();
        while shutdown_flag.load(Ordering::SeqCst) {
            assert!(
                wait_start.elapsed() < Duration::from_secs(2),
                "Controller did not consume stop signal in time"
            );
            thread::sleep(Duration::from_millis(5));
        }

        // Idle Worker 2 requests work while draining -> must receive WorkUnit(None) cleanly.
        send_message(&m2, &Message::RequestWork).unwrap();
        match recv_message(&mut r2).unwrap() {
            Message::WorkUnit(None) => {}
            other => panic!("Expected WorkUnit(None) while draining, got {:?}", other),
        }

        // Active Worker 1 finishes its unit within drain timeout.
        send_message(
            &m1,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 42,
                ap: 3,
                rp: 1,
                bp: 0,
                math_interruptions: 0,
                range: a1.range.clone(),
            }),
        )
        .unwrap();

        let ctrl_out = ctrl_handle.join().unwrap().unwrap();
        assert!(ctrl_out.interrupted_by_signal);
        assert!(!ctrl_out.is_complete);
        assert_eq!(ctrl_out.completed_ranges, vec![a1.range.clone()]);
        assert_eq!(ctrl_out.telemetry.total_branches, 42);

        // Verify atomic checkpoint flushed cleanly with 1 completed, 1 pending, 0 active.
        let content = fs::read_to_string(&checkpoint).unwrap();
        let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
        assert!(schema.active.is_empty());
        assert_eq!(schema.completed, vec![a1.range.clone()]);
        assert_eq!(schema.pending.len(), 1);
        assert_ne!(schema.pending[0], a1.range);
        assert_eq!(schema.committed_units.len(), 1);
        assert!(
            Path::new(schema.committed_units[0].trace_path.as_ref().unwrap()).exists(),
            "Committed trace file must be preserved for resume"
        );

        cleanup_staging_dir(&ctrl_out.staging_dir);
    }

    #[test]
    fn test_controller_drain_timeout_requeues_active_unit_discards_staged_and_resumes() {
        let tmp = TempTestDir::new("ctrl_drain_timeout");
        let checkpoint = tmp.path_str("test_ctrl_drain_timeout.json");

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![0],
            end_bound: vec![1],
        };
        let u1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![1],
            end_bound: vec![2],
        };

        let cfg = test_handshake_config();
        let token = "drain-timeout-token";
        let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let ctrl_shutdown = Arc::clone(&shutdown_flag);
        let addr_clone = addr.clone();
        let ctrl_cfg = cfg.clone();
        let ctrl_units = vec![u0.clone(), u1.clone()];
        let checkpoint_clone = checkpoint.clone();

        let ctrl_handle = thread::spawn(move || {
            run_controller_with_shutdown(
                &addr_clone,
                ctrl_units,
                &checkpoint_clone,
                &ctrl_cfg,
                token,
                ctrl_shutdown,
                Duration::from_millis(150),
            )
        });
        thread::sleep(Duration::from_millis(50));

        let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
        // Complete first unit cleanly with a trace chunk.
        send_message(&m1, &Message::RequestWork).unwrap();
        let a1 = match recv_message(&mut r1).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected first WorkUnit, got {:?}", other),
        };
        send_message(
            &m1,
            &Message::TraceChunk {
                work_unit_id: a1.work_unit_id,
                attempt_id: a1.attempt_id,
                seq: 0,
                lines: vec![r#"{"committed":true}"#.to_string()],
            },
        )
        .unwrap();
        send_message(
            &m1,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 10,
                ap: 1,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: a1.range.clone(),
            }),
        )
        .unwrap();

        // Take second unit, write a staged trace chunk, then stall past drain timeout.
        send_message(&m1, &Message::RequestWork).unwrap();
        let a2 = match recv_message(&mut r1).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected second WorkUnit, got {:?}", other),
        };
        send_message(
            &m1,
            &Message::TraceChunk {
                work_unit_id: a2.work_unit_id,
                attempt_id: a2.attempt_id,
                seq: 0,
                lines: vec![r#"{"uncommitted":true}"#.to_string()],
            },
        )
        .unwrap();

        let staged_u2 = staged_trace_path(
            &staging_dir_for_checkpoint(&checkpoint),
            a2.work_unit_id,
            a2.attempt_id,
        );
        let wait_trace = Instant::now();
        while !staged_u2.exists() {
            assert!(
                wait_trace.elapsed() < Duration::from_secs(2),
                "Staged trace file for active attempt should be created"
            );
            thread::sleep(Duration::from_millis(5));
        }

        // Trigger stop signal; worker stalls so drain timeout expires.
        shutdown_flag.store(true, Ordering::SeqCst);
        let ctrl_out = ctrl_handle.join().unwrap().unwrap();
        drop(r1);
        drop(m1);

        assert!(ctrl_out.interrupted_by_signal);
        assert!(!ctrl_out.is_complete);
        assert_eq!(ctrl_out.completed_ranges, vec![a1.range.clone()]);
        assert!(
            !staged_u2.exists(),
            "Unfinished staged trace file must be removed on drain timeout"
        );

        // Verify checkpoint has unfinished unit re-queued into pending and active empty.
        let schema: CheckpointSchema =
            serde_json::from_str(&fs::read_to_string(&checkpoint).unwrap()).unwrap();
        assert!(schema.active.is_empty());
        assert_eq!(schema.pending, vec![a2.range.clone()]);
        assert_eq!(schema.completed, vec![a1.range.clone()]);

        // Resume controller from checkpoint and verify only the unfinished unit is assigned.
        let listener2 = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr2 = listener2.local_addr().unwrap().to_string();
        drop(listener2);
        let addr2_clone = addr2.clone();
        let cfg2 = cfg.clone();
        let checkpoint_clone2 = checkpoint.clone();
        let ctrl_handle2 = thread::spawn(move || {
            run_controller_with_shutdown(
                &addr2_clone,
                vec![u0, u1],
                &checkpoint_clone2,
                &cfg2,
                token,
                Arc::new(std::sync::atomic::AtomicBool::new(false)),
                Duration::from_secs(5),
            )
        });
        thread::sleep(Duration::from_millis(50));

        let (mut r2, m2) = connect_and_handshake(&addr2, token, &cfg);
        send_message(&m2, &Message::RequestWork).unwrap();
        let resumed = match recv_message(&mut r2).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected resumed WorkUnit, got {:?}", other),
        };
        assert_eq!(resumed.range, a2.range);
        send_message(
            &m2,
            &Message::TraceChunk {
                work_unit_id: resumed.work_unit_id,
                attempt_id: resumed.attempt_id,
                seq: 0,
                lines: vec![r#"{"resumed":true}"#.to_string()],
            },
        )
        .unwrap();
        send_message(
            &m2,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 20,
                ap: 2,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: resumed.range,
            }),
        )
        .unwrap();

        let ctrl_out2 = ctrl_handle2.join().unwrap().unwrap();
        assert!(ctrl_out2.is_complete);
        assert!(!ctrl_out2.interrupted_by_signal);
        assert_eq!(ctrl_out2.completed_ranges.len(), 2);
        assert_eq!(ctrl_out2.telemetry.total_branches, 30);
        assert_eq!(ctrl_out2.committed_trace_paths.len(), 2);

        cleanup_staging_dir(&ctrl_out2.staging_dir);
    }

    #[test]
    fn test_controller_second_signal_aborts_drain_immediately() {
        let tmp = TempTestDir::new("ctrl_second_signal");
        let checkpoint = tmp.path_str("test_ctrl_second_signal.json");

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![0],
            end_bound: vec![1],
        };
        let cfg = test_handshake_config();
        let token = "second-signal-token";
        let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let ctrl_shutdown = Arc::clone(&shutdown_flag);
        let addr_clone = addr.clone();
        let ctrl_cfg = cfg.clone();
        let u0_clone = u0.clone();
        let checkpoint_clone = checkpoint.clone();

        // Long drain timeout (30s) proves the second signal aborted drain immediately.
        let ctrl_handle = thread::spawn(move || {
            run_controller_with_shutdown(
                &addr_clone,
                vec![u0_clone],
                &checkpoint_clone,
                &ctrl_cfg,
                token,
                ctrl_shutdown,
                Duration::from_secs(30),
            )
        });
        thread::sleep(Duration::from_millis(50));

        let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
        send_message(&m1, &Message::RequestWork).unwrap();
        let a1 = match recv_message(&mut r1).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
            &m1,
            &Message::TraceChunk {
                work_unit_id: a1.work_unit_id,
                attempt_id: a1.attempt_id,
                seq: 0,
                lines: vec![r#"{"partial":true}"#.to_string()],
            },
        )
        .unwrap();

        let staged = staged_trace_path(
            &staging_dir_for_checkpoint(&checkpoint),
            a1.work_unit_id,
            a1.attempt_id,
        );
        let wait_trace = Instant::now();
        while !staged.exists() {
            assert!(wait_trace.elapsed() < Duration::from_secs(2));
            thread::sleep(Duration::from_millis(5));
        }

        // First signal enters drain mode.
        shutdown_flag.store(true, Ordering::SeqCst);
        let wait_drain = Instant::now();
        while shutdown_flag.load(Ordering::SeqCst) {
            assert!(wait_drain.elapsed() < Duration::from_secs(2));
            thread::sleep(Duration::from_millis(5));
        }

        // Second signal aborts drain wait immediately.
        let abort_start = Instant::now();
        shutdown_flag.store(true, Ordering::SeqCst);
        let ctrl_out = ctrl_handle.join().unwrap().unwrap();
        let abort_elapsed = abort_start.elapsed();
        drop(r1);
        drop(m1);

        assert!(
            abort_elapsed < Duration::from_secs(2),
            "Second signal must abort drain immediately (elapsed {:?})",
            abort_elapsed
        );
        assert!(ctrl_out.interrupted_by_signal);
        assert!(!ctrl_out.is_complete);
        assert!(!staged.exists());

        let schema: CheckpointSchema =
            serde_json::from_str(&fs::read_to_string(&checkpoint).unwrap()).unwrap();
        assert!(schema.active.is_empty());
        assert_eq!(schema.pending, vec![u0]);
        assert!(schema.completed.is_empty());

        cleanup_staging_dir(&ctrl_out.staging_dir);
    }

    #[test]
    fn test_controller_draining_rejects_new_connection_and_reconnecting_worker_exits_cleanly() {
        let tmp = TempTestDir::new("ctrl_drain_reject_new");
        let checkpoint = tmp.path_str("test_ctrl_drain_reject_new.json");

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![0],
            end_bound: vec![1],
        };
        let cfg = test_handshake_config();
        let token = "drain-reject-token";
        let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let ctrl_shutdown = Arc::clone(&shutdown_flag);
        let addr_clone = addr.clone();
        let ctrl_cfg = cfg.clone();
        let checkpoint_clone = checkpoint.clone();

        let ctrl_handle = thread::spawn(move || {
            run_controller_with_shutdown(
                &addr_clone,
                vec![u0],
                &checkpoint_clone,
                &ctrl_cfg,
                token,
                ctrl_shutdown,
                Duration::from_secs(5),
            )
        });
        thread::sleep(Duration::from_millis(50));

        // Active worker holds u0 so controller stays in Draining state.
        let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
        send_message(&m1, &Message::RequestWork).unwrap();
        let a1 = match recv_message(&mut r1).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };

        shutdown_flag.store(true, Ordering::SeqCst);
        let wait_drain = Instant::now();
        while shutdown_flag.load(Ordering::SeqCst) {
            assert!(wait_drain.elapsed() < Duration::from_secs(2));
            thread::sleep(Duration::from_millis(5));
        }

        // 1. Raw unauthenticated connection gets HelloAck with drain reason.
        {
            let client = TcpStream::connect(&addr).unwrap();
            let mut reader = client.try_clone().unwrap();
            let stream_mutex = Arc::new(Mutex::new(client));
            let err = perform_worker_handshake(&mut reader, &stream_mutex, "any-token", &cfg)
                .expect_err("Draining controller must reject new handshake");
            assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
            assert!(
                err.to_string().to_lowercase().contains("draining"),
                "Expected drain reason in HelloAck, got: {}",
                err
            );
        }

        // 2. Reconnecting worker exits cleanly (Ok, interrupted_by_signal=false) without ReconnectPolicy retries.
        {
            let fixture = minimal_worker_fixture();
            let ctx = fixture.partition_ctx();
            let policy = ReconnectPolicy {
                initial_backoff: Duration::from_secs(5),
                max_backoff: Duration::from_secs(30),
                max_consecutive_failures: 10,
            };
            let worker_shutdown = std::sync::atomic::AtomicBool::new(false);
            let start = Instant::now();
            let res = run_worker_with_policy(
                &addr,
                &ctx,
                &ctx,
                &fixture.threshold,
                &fixture.target_min,
                &fixture.target_bound,
                &fixture.illegal_valuations,
                &cfg,
                token,
                policy,
                &worker_shutdown,
            );
            let elapsed = start.elapsed();
            let out = res.expect("Worker connecting to draining controller should exit cleanly");
            assert!(!out.interrupted_by_signal);
            assert!(
                elapsed < Duration::from_secs(2),
                "Worker must not sleep in ReconnectPolicy retries on drain, elapsed {:?}",
                elapsed
            );
        }

        // Finish active unit so controller exits cleanly.
        send_message(
            &m1,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 5,
                ap: 0,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: a1.range,
            }),
        )
        .unwrap();

        let ctrl_out = ctrl_handle.join().unwrap().unwrap();
        assert!(ctrl_out.interrupted_by_signal);

        cleanup_staging_dir(&ctrl_out.staging_dir);
    }

    #[test]
    fn test_worker_signal_sends_release_work_without_retry_penalty() {
        // Part A: Controller handles Message::ReleaseWork by re-queueing immediately without retry_counts increment.
        let tmp = TempTestDir::new("ctrl_release_work");
        let checkpoint = tmp.path_str("test_ctrl_release_work.json");

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![0],
            end_bound: vec![1],
        };
        let cfg = test_handshake_config();
        let token = "release-token";
        let addr_clone = addr.clone();
        let ctrl_cfg = cfg.clone();
        let u0_clone = u0.clone();
        let checkpoint_clone = checkpoint.clone();

        let ctrl_handle = thread::spawn(move || {
            run_controller_with_shutdown(
                &addr_clone,
                vec![u0_clone],
                &checkpoint_clone,
                &ctrl_cfg,
                token,
                Arc::new(std::sync::atomic::AtomicBool::new(false)),
                Duration::from_secs(5),
            )
        });
        thread::sleep(Duration::from_millis(50));

        // Worker 1 takes u0, stages a trace chunk, then cleanly releases it.
        let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
        send_message(&m1, &Message::RequestWork).unwrap();
        let a1 = match recv_message(&mut r1).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
            &m1,
            &Message::TraceChunk {
                work_unit_id: a1.work_unit_id,
                attempt_id: a1.attempt_id,
                seq: 0,
                lines: vec![r#"{"aborted":true}"#.to_string()],
            },
        )
        .unwrap();
        let staged_attempt1 = staged_trace_path(
            &staging_dir_for_checkpoint(&checkpoint),
            a1.work_unit_id,
            a1.attempt_id,
        );
        let wait_trace = Instant::now();
        while !staged_attempt1.exists() {
            assert!(wait_trace.elapsed() < Duration::from_secs(2));
            thread::sleep(Duration::from_millis(5));
        }

        send_message(
            &m1,
            &Message::ReleaseWork {
                work_unit_id: a1.work_unit_id,
                attempt_id: a1.attempt_id,
            },
        )
        .unwrap();
        drop(r1);
        drop(m1);

        // Worker 2 immediately receives the released unit without waiting for heartbeat timeout.
        let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);
        let mut a2 = None;
        let wait_requeue = Instant::now();
        while wait_requeue.elapsed() < Duration::from_secs(2) {
            send_message(&m2, &Message::RequestWork).unwrap();
            match recv_message(&mut r2).unwrap() {
                Message::WorkUnit(Some(a)) => {
                    a2 = Some(a);
                    break;
                }
                Message::WorkUnit(None) => {
                    thread::sleep(Duration::from_millis(10));
                }
                other => panic!("Unexpected reply: {:?}", other),
            }
        }
        let a2 = a2.expect("Released unit must be immediately re-queued");
        assert_eq!(a2.range, u0);
        assert!(
            !staged_attempt1.exists(),
            "Staged trace from released attempt must be discarded"
        );

        send_message(
            &m2,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 12,
                ap: 1,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: a2.range,
            }),
        )
        .unwrap();

        let ctrl_out = ctrl_handle.join().unwrap().unwrap();
        assert!(ctrl_out.is_complete);
        assert!(
            ctrl_out.interruption_diagnostics.is_empty(),
            "Clean ReleaseWork must not record unexpected disconnect diagnostics"
        );
        let schema: CheckpointSchema =
            serde_json::from_str(&fs::read_to_string(&checkpoint).unwrap()).unwrap();
        assert!(
            schema.retries.is_empty(),
            "Clean ReleaseWork must not increment retry_counts"
        );

        cleanup_staging_dir(&ctrl_out.staging_dir);

        // Part B: run_worker_with_policy sends Message::ReleaseWork when signaled during unit execution.
        let mock_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mock_addr = mock_listener.local_addr().unwrap().to_string();
        let worker_shutdown = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let trigger_shutdown = Arc::clone(&worker_shutdown);
        let mock_cfg = cfg.clone();

        let server_handle = thread::spawn(move || {
            let (mut stream, _) = mock_listener.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &mock_cfg).unwrap();
            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            // Arm shutdown right before sending the assignment so the worker aborts and releases it.
            trigger_shutdown.store(true, Ordering::SeqCst);
            write_framed_msg(
                &mut stream,
                &Message::WorkUnit(Some(WorkAssignment {
                    work_unit_id: 7,
                    attempt_id: 99,
                    range: u0,
                })),
            )
            .unwrap();

            let msg: Message = recv_message(&mut stream).unwrap();
            match msg {
                Message::ReleaseWork {
                    work_unit_id,
                    attempt_id,
                } => {
                    assert_eq!(work_unit_id, 7);
                    assert_eq!(attempt_id, 99);
                }
                other => panic!("Expected Message::ReleaseWork, got {:?}", other),
            }
        });

        let fixture = minimal_worker_fixture();
        let ctx = fixture.partition_ctx();
        let res = run_worker_with_policy(
            &mock_addr,
            &ctx,
            &ctx,
            &fixture.threshold,
            &fixture.target_min,
            &fixture.target_bound,
            &fixture.illegal_valuations,
            &cfg,
            token,
            ReconnectPolicy::default(),
            &worker_shutdown,
        );
        server_handle.join().unwrap();

        let out = res.expect("Signaled worker should return Ok with interrupted_by_signal=true");
        assert!(out.interrupted_by_signal);
        assert!(out.explored_ranges.is_empty());
    }

    #[test]
    fn test_worker_signal_aborts_reconnect_backoff_sleep() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let fixture = minimal_worker_fixture();
        let ctx = fixture.partition_ctx();
        let cfg = test_handshake_config();
        let policy = ReconnectPolicy {
            initial_backoff: Duration::from_secs(10),
            max_backoff: Duration::from_secs(30),
            max_consecutive_failures: 5,
        };
        let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let trigger = Arc::clone(&shutdown_flag);
        thread::spawn(move || {
            thread::sleep(Duration::from_millis(60));
            trigger.store(true, Ordering::SeqCst);
        });

        let start = Instant::now();
        let res = run_worker_with_policy(
            &addr,
            &ctx,
            &ctx,
            &fixture.threshold,
            &fixture.target_min,
            &fixture.target_bound,
            &fixture.illegal_valuations,
            &cfg,
            "token",
            policy,
            &shutdown_flag,
        );
        let elapsed = start.elapsed();

        let out = res.expect("Signaled worker during backoff should exit cleanly as interrupted");
        assert!(out.interrupted_by_signal);
        assert!(
            elapsed < Duration::from_secs(2),
            "Signal must abort reconnect backoff sleep promptly, elapsed {:?}",
            elapsed
        );
    }

    #[test]
    fn test_controller_repeat_run_removes_checkpoint_and_completes_cleanly() {
        let checkpoint =
            std::env::temp_dir().join(format!("ualbf_ctrl_repeat_{}.json", std::process::id()));
        let checkpoint_str = checkpoint.to_string_lossy().to_string();
        let staging = staging_dir_for_checkpoint(&checkpoint_str);
        crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

        let unit = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![1],
            end_bound: vec![2],
        };
        let cfg = test_handshake_config();
        let token = crate::policy::get_safe_config().cluster_token.clone();

        for run_idx in 0..2 {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap().to_string();
            drop(listener);

            let addr_clone = addr.clone();
            let ckpt_clone = checkpoint_str.clone();
            let unit_clone = unit.clone();
            let ctrl_handle = thread::spawn(move || {
                run_controller_with_checkpoint(&addr_clone, vec![unit_clone], &ckpt_clone)
            });
            thread::sleep(Duration::from_millis(50));

            let (mut reader, mutex) = connect_and_handshake(&addr, &token, &cfg);
            send_message(&mutex, &Message::RequestWork).unwrap();
            let a = match recv_message(&mut reader).unwrap() {
                Message::WorkUnit(Some(a)) => a,
                other => panic!("Run {}: expected WorkUnit, got {:?}", run_idx, other),
            };
            send_message(
                &mutex,
                &Message::Event(crate::events::SearchEvent::DFSComplete {
                    total_branches: 10 + run_idx,
                    ap: 1,
                    rp: 0,
                    bp: 0,
                    math_interruptions: 0,
                    range: a.range,
                }),
            )
            .unwrap();

            let (tel, ranges, is_complete) = ctrl_handle.join().unwrap().unwrap();
            assert!(is_complete, "Run {} must complete", run_idx);
            assert_eq!(ranges.len(), 1);
            assert_eq!(tel.total_branches, 10 + run_idx);
            assert!(
                !checkpoint.exists(),
                "Run {}: completed controller run must remove checkpoint file",
                run_idx
            );
            assert!(
                !staging.exists(),
                "Run {}: completed controller run must remove staging dir",
                run_idx
            );
        }
    }

    #[test]
    fn test_controller_preexisting_completed_checkpoint_short_circuits_immediately() {
        let checkpoint = std::env::temp_dir().join(format!(
            "ualbf_ctrl_precompleted_{}.json",
            std::process::id()
        ));
        let checkpoint_str = checkpoint.to_string_lossy().to_string();
        let staging = staging_dir_for_checkpoint(&checkpoint_str);
        crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![],
            end_bound: vec![5],
        };
        let u1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![5],
            end_bound: vec![],
        };
        let cfg = test_handshake_config();
        let schema = CheckpointSchema {
            active: vec![],
            pending: vec![],
            completed: vec![u0.clone(), u1.clone()],
            retries: vec![],
            committed_units: vec![
                CommittedUnitArtifact {
                    work_unit_id: 0,
                    range: u0.clone(),
                    telemetry: CommittedUnitTelemetry {
                        total_branches: 30,
                        abundance_pruned: 3,
                        raycast_pruned: 2,
                        boundary_pruned: 1,
                    },
                    trace_path: None,
                    witnesses_path: None,
                    sidecar_path: None,
                },
                CommittedUnitArtifact {
                    work_unit_id: 1,
                    range: u1.clone(),
                    telemetry: CommittedUnitTelemetry {
                        total_branches: 40,
                        abundance_pruned: 4,
                        raycast_pruned: 1,
                        boundary_pruned: 2,
                    },
                    trace_path: None,
                    witnesses_path: None,
                    sidecar_path: None,
                },
            ],
            next_attempt_id: 3,
            handshake_config: Some(cfg.clone()),
        };
        write_checkpoint_atomic(&checkpoint_str, &schema).unwrap();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_str.clone(),
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        let start = Instant::now();
        let out =
            run_controller_with_config(&addr, vec![u0, u1], &ckpt_cfg, &cfg, "tok", &shutdown)
                .unwrap();
        assert!(
            start.elapsed() < Duration::from_secs(2),
            "completed checkpoint must short-circuit without waiting for workers"
        );
        assert!(out.is_complete);
        assert!(!out.interrupted_by_signal);
        assert_eq!(out.total_work_units, 2);
        assert_eq!(out.completed_work_units, 2);
        assert_eq!(out.completed_ranges.len(), 2);
        assert_eq!(out.telemetry.total_branches, 70);

        crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);
    }

    #[test]
    fn test_controller_no_resume_discards_corrupt_checkpoint_and_runs_fresh() {
        let checkpoint =
            std::env::temp_dir().join(format!("ualbf_ctrl_no_resume_{}.json", std::process::id()));
        let checkpoint_str = checkpoint.to_string_lossy().to_string();
        let staging = staging_dir_for_checkpoint(&checkpoint_str);
        crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

        fs::create_dir_all(&staging).unwrap();
        fs::write(staging.join("staged_unit_0_attempt_1.jsonl"), "stale\n").unwrap();
        fs::write(&checkpoint, "{corrupt json").unwrap();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let cfg = test_handshake_config();
        let token = "no-resume-token";
        let unit = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![3],
            end_bound: vec![5],
        };

        let addr_clone = addr.clone();
        let ckpt_clone = checkpoint_str.clone();
        let ctrl_cfg = cfg.clone();
        let ctrl_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: ckpt_clone,
                no_resume: true,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config(
                &addr_clone,
                vec![unit],
                &ckpt_cfg,
                &ctrl_cfg,
                token,
                &shutdown,
            )
        });
        thread::sleep(Duration::from_millis(50));

        let (mut reader, mutex) = connect_and_handshake(&addr, token, &cfg);
        send_message(&mutex, &Message::RequestWork).unwrap();
        let a = match recv_message(&mut reader).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
            &mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 15,
                ap: 1,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: a.range,
            }),
        )
        .unwrap();

        let out = ctrl_handle.join().unwrap().unwrap();
        assert!(out.is_complete);
        assert_eq!(out.telemetry.total_branches, 15);
        assert!(
            !staging.join("staged_unit_0_attempt_1.jsonl").exists(),
            "stale staged trace must have been cleared by --no-resume"
        );
        crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);
    }

    #[test]
    fn test_controller_rejects_corrupt_checkpoint_and_mismatched_handshake_config() {
        let checkpoint =
            std::env::temp_dir().join(format!("ualbf_ctrl_reject_{}.json", std::process::id()));
        let checkpoint_str = checkpoint.to_string_lossy().to_string();
        let staging = staging_dir_for_checkpoint(&checkpoint_str);
        crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

        let unit = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![1],
            end_bound: vec![2],
        };
        let cfg = test_handshake_config();
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_str.clone(),
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);

        // Case 1: Corrupt checkpoint
        let corrupt_payload = "{invalid checkpoint json";
        fs::write(&checkpoint, corrupt_payload).unwrap();
        let err = match run_controller_with_config(
            "127.0.0.1:0",
            vec![unit.clone()],
            &ckpt_cfg,
            &cfg,
            "tok",
            &shutdown,
        ) {
            Ok(_) => panic!("corrupt checkpoint must return CheckpointValidationError"),
            Err(e) => e,
        };
        match &err {
            ControllerError::CheckpointValidationError(msg) => {
                assert!(msg.contains("corrupt") && msg.contains("--no-resume"));
            }
            other => panic!("Expected CheckpointValidationError, got {:?}", other),
        }
        assert_eq!(
            fs::read_to_string(&checkpoint).unwrap(),
            corrupt_payload,
            "corrupt checkpoint must not be overwritten"
        );

        // Case 2: Mismatched HandshakeConfig
        let mut other_cfg = cfg.clone();
        other_cfg.sieve_limit = cfg.sieve_limit + 100;
        let schema = CheckpointSchema {
            active: vec![],
            pending: vec![unit.clone()],
            completed: vec![],
            retries: vec![],
            committed_units: vec![],
            next_attempt_id: 1,
            handshake_config: Some(cfg.clone()),
        };
        write_checkpoint_atomic(&checkpoint_str, &schema).unwrap();
        let before = fs::read_to_string(&checkpoint).unwrap();

        let err2 = match run_controller_with_config(
            "127.0.0.1:0",
            vec![unit],
            &ckpt_cfg,
            &other_cfg,
            "tok",
            &shutdown,
        ) {
            Ok(_) => panic!("mismatched HandshakeConfig must return CheckpointValidationError"),
            Err(e) => e,
        };
        match &err2 {
            ControllerError::CheckpointValidationError(msg) => {
                assert!(msg.contains("Refusing to resume") && msg.contains("sieve_limit"));
            }
            other => panic!("Expected CheckpointValidationError, got {:?}", other),
        }
        assert_eq!(
            fs::read_to_string(&checkpoint).unwrap(),
            before,
            "mismatched checkpoint must not be overwritten"
        );

        crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);
    }

    #[test]
    fn test_controller_signal_shutdown_flushes_checkpoint_and_preserves_staging() {
        let checkpoint =
            std::env::temp_dir().join(format!("ualbf_ctrl_sigint_{}.json", std::process::id()));
        let checkpoint_str = checkpoint.to_string_lossy().to_string();
        let staging = staging_dir_for_checkpoint(&checkpoint_str);
        crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let cfg = test_handshake_config();
        let token = "sig-ctrl-token";
        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![],
            end_bound: vec![5],
        };
        let u1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![5],
            end_bound: vec![],
        };

        let shutdown = Arc::new(AtomicBool::new(false));
        let ctrl_shutdown = Arc::clone(&shutdown);
        let addr_clone = addr.clone();
        let ckpt_clone = checkpoint_str.clone();
        let ctrl_cfg = cfg.clone();
        let ctrl_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: ckpt_clone,
                no_resume: false,
            };
            run_controller_with_config(
                &addr_clone,
                vec![u0, u1],
                &ckpt_cfg,
                &ctrl_cfg,
                token,
                &ctrl_shutdown,
            )
        });
        thread::sleep(Duration::from_millis(50));

        // Worker completes 1 of 2 units, then controller receives shutdown signal
        let (mut reader, mutex) = connect_and_handshake(&addr, token, &cfg);
        send_message(&mutex, &Message::RequestWork).unwrap();
        let a = match recv_message(&mut reader).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
            &mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 22,
                ap: 2,
                rp: 1,
                bp: 0,
                math_interruptions: 0,
                range: a.range,
            }),
        )
        .unwrap();
        thread::sleep(Duration::from_millis(50));

        shutdown.store(true, Ordering::Release);

        let out = ctrl_handle.join().unwrap().unwrap();
        assert!(out.interrupted_by_signal);
        assert!(!out.is_complete);
        assert_eq!(out.completed_work_units, 1);
        assert_eq!(out.total_work_units, 2);
        assert!(
            checkpoint.exists(),
            "checkpoint file must be flushed and preserved on signal"
        );
        assert!(
            staging.exists(),
            "staging directory must be preserved on signal"
        );

        let saved: CheckpointSchema =
            serde_json::from_str(&fs::read_to_string(&checkpoint).unwrap()).unwrap();
        assert_eq!(saved.completed.len(), 1);
        assert_eq!(saved.pending.len(), 1);

        crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);
    }

    #[test]
    fn test_worker_signal_shutdown_during_backoff_and_mid_unit() {
        let fixture = minimal_worker_fixture();
        let ctx = fixture.partition_ctx();
        let cfg = test_handshake_config();

        // Case 1: Signaled during reconnect backoff against unreachable controller
        {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap().to_string();
            drop(listener);

            let shutdown = Arc::new(AtomicBool::new(false));
            let trigger = Arc::clone(&shutdown);
            let setter = thread::spawn(move || {
                thread::sleep(Duration::from_millis(60));
                trigger.store(true, Ordering::Release);
            });

            let policy = ReconnectPolicy {
                initial_backoff: Duration::from_secs(5),
                max_backoff: Duration::from_secs(30),
                max_consecutive_failures: 10,
            };
            let start = Instant::now();
            let res = run_worker_with_policy(
                &addr,
                &ctx,
                &ctx,
                &fixture.threshold,
                &fixture.target_min,
                &fixture.target_bound,
                &fixture.illegal_valuations,
                &cfg,
                "tok",
                policy,
                &shutdown,
            );
            setter.join().unwrap();

            let out = res.expect("signal during backoff should exit cleanly with interrupted flag");
            assert!(out.interrupted_by_signal);
            assert!(
                start.elapsed() < Duration::from_secs(2),
                "worker must wake promptly from backoff sleep on signal"
            );
        }

        // Case 2: Signaled while holding a work unit — must skip DFSComplete and close socket cleanly
        {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap().to_string();
            let token = "worker-sig-token";
            let range_0 = RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![0],
                end_bound: vec![1],
            };
            let shutdown = Arc::new(AtomicBool::new(false));
            let server_shutdown = Arc::clone(&shutdown);
            let server_cfg = cfg.clone();
            let server_handle = thread::spawn(move || {
                let (mut stream, _) = listener.accept().unwrap();
                mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

                let req: Message = recv_message(&mut stream).unwrap();
                assert!(matches!(req, Message::RequestWork));

                // Set shutdown flag right as the unit is dispatched so explore_prefix_with_shutdown
                // halts immediately and worker skips DFSComplete.
                server_shutdown.store(true, Ordering::Release);
                write_framed_msg(
                    &mut stream,
                    &Message::WorkUnit(Some(WorkAssignment {
                        work_unit_id: 0,
                        attempt_id: 1,
                        range: range_0,
                    })),
                )
                .unwrap();

                // Verify worker disconnects cleanly without sending DFSComplete.
                loop {
                    match recv_message::<_, Message>(&mut stream) {
                        Ok(Message::Event(crate::events::SearchEvent::DFSComplete { .. })) => {
                            panic!("interrupted worker must NOT send DFSComplete");
                        }
                        Ok(_) => continue,
                        Err(_) => break,
                    }
                }
            });

            let policy = ReconnectPolicy {
                initial_backoff: Duration::from_millis(15),
                max_backoff: Duration::from_millis(60),
                max_consecutive_failures: 3,
            };
            let out = run_worker_with_policy(
                &addr,
                &ctx,
                &ctx,
                &fixture.threshold,
                &fixture.target_min,
                &fixture.target_bound,
                &fixture.illegal_valuations,
                &cfg,
                token,
                policy,
                &shutdown,
            )
            .expect("signaled worker should return Ok with interrupted_by_signal=true");
            server_handle.join().unwrap();

            assert!(out.interrupted_by_signal);
            assert!(
                out.explored_ranges.is_empty(),
                "interrupted work unit must not be recorded as explored"
            );
        }
    }

    fn send_http_request(addr: &str, request: &str) -> (u16, String) {
        let mut stream = TcpStream::connect(addr).expect("connect to status HTTP server");
        stream
            .set_read_timeout(Some(Duration::from_secs(3)))
            .unwrap();
        stream.write_all(request.as_bytes()).unwrap();
        stream.flush().unwrap();
        let mut response = String::new();
        stream.read_to_string(&mut response).unwrap();
        let status_code = response
            .lines()
            .next()
            .and_then(|line| line.split_whitespace().nth(1))
            .and_then(|code| code.parse::<u16>().ok())
            .expect("valid HTTP status line");
        let body = response
            .split_once("\r\n\r\n")
            .map(|(_, b)| b.to_string())
            .unwrap_or_default();
        (status_code, body)
    }

    #[test]
    fn test_controller_status_snapshot_and_http_endpoints() {
        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![3],
            end_bound: vec![5],
        };
        let u1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![5],
            end_bound: vec![7],
        };
        let u2 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::CoprimeTo3,
            start_bound: vec![7],
            end_bound: vec![11],
        };

        let work_queue = Arc::new(Mutex::new(vec![u2.clone()]));
        let mut active_map = HashMap::new();
        active_map.insert(
            7,
            ActiveWorkerState {
                work_unit_id: 1,
                attempt_id: 4,
                active_task: u1.clone(),
                last_heartbeat: Instant::now() - Duration::from_secs(2),
            },
        );
        let active_workers = Arc::new(Mutex::new(active_map));
        let mut completed_map = HashSet::new();
        completed_map.insert(u0.clone());
        let completed_set = Arc::new(Mutex::new(completed_map));
        let mut retry_map = HashMap::new();
        retry_map.insert(u1.clone(), 2);
        let retry_counts = Arc::new(Mutex::new(retry_map));
        let mut hb_map = HashMap::new();
        hb_map.insert(7, Instant::now() - Duration::from_secs(2));
        let worker_heartbeats = Arc::new(Mutex::new(hb_map));

        let state = Arc::new(ControllerStatusState {
            work_queue,
            active_workers,
            completed_set,
            retry_counts,
            worker_heartbeats,
            total_units: 3,
            initial_completed: 0,
            started_at: Instant::now() - Duration::from_secs(4),
        });

        let snap = state.snapshot();
        assert_eq!(snap.total_units, 3);
        assert_eq!(snap.completed, 1);
        assert_eq!(snap.pending, 1);
        assert_eq!(snap.active_workers, 1);
        assert_eq!(snap.retries, 2);
        assert!(snap.elapsed_sec >= 3.5);
        assert!(snap.units_per_sec > 0.0);
        assert!(snap.eta_sec.unwrap() > 0.0);
        assert_eq!(snap.workers.len(), 1);
        assert_eq!(snap.workers[0].worker_id, 7);
        assert_eq!(snap.workers[0].work_unit_id, 1);
        assert_eq!(snap.workers[0].attempt_id, 4);
        assert!(snap.workers[0].heartbeat_age_sec >= 1.5);

        // Bind an ephemeral HTTP listener and exercise all status routes & auth
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let state_srv = Arc::clone(&state);
        let srv_handle = thread::spawn(move || {
            for _ in 0..6 {
                let (stream, _) = listener.accept().unwrap();
                handle_status_http_connection(stream, &state_srv, "secret-token");
            }
        });

        // 1. /healthz returns 200 without auth
        let (code, body) =
            send_http_request(&addr, "GET /healthz HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert_eq!(code, 200);
        assert_eq!(body.trim(), "ok");

        // 2. /status without token returns 401
        let (code, _) = send_http_request(&addr, "GET /status HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert_eq!(code, 401);

        // 3. /status with wrong token returns 401
        let (code, _) = send_http_request(
            &addr,
            "GET /status HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer wrong\r\n\r\n",
        );
        assert_eq!(code, 401);

        // 4. /status with valid bearer token returns 200 and valid ControllerStatusSnapshot JSON
        let (code, body) = send_http_request(
            &addr,
            "GET /status HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer secret-token\r\n\r\n",
        );
        assert_eq!(code, 200);
        let parsed: ControllerStatusSnapshot =
            serde_json::from_str(&body).expect("valid ControllerStatusSnapshot JSON");
        assert_eq!(parsed.total_units, 3);
        assert_eq!(parsed.completed, 1);
        assert_eq!(parsed.pending, 1);
        assert_eq!(parsed.active_workers, 1);
        assert_eq!(parsed.retries, 2);
        assert!(!body.contains("secret-token"));

        // 5. POST /status returns 405 Method Not Allowed
        let (code, _) =
            send_http_request(&addr, "POST /status HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert_eq!(code, 405);

        // 6. GET /unknown returns 404 Not Found
        let (code, _) =
            send_http_request(&addr, "GET /unknown HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert_eq!(code, 404);

        srv_handle.join().unwrap();
    }

    #[test]
    fn test_controller_live_periodic_status_and_http_shutdown() {
        let ctrl_probe = TcpListener::bind("127.0.0.1:0").unwrap();
        let ctrl_addr = ctrl_probe.local_addr().unwrap().to_string();
        drop(ctrl_probe);

        let status_probe = TcpListener::bind("127.0.0.1:0").unwrap();
        let status_addr = status_probe.local_addr().unwrap().to_string();
        drop(status_probe);

        let tmp_dir = TempTestDir::new("ctrl_status");
        let ckpt_str = tmp_dir.path_str("ctrl_status_test.json");

        let unit = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![3],
            end_bound: vec![5],
        };
        let cfg = HandshakeConfig::default_from_policy();
        let token = "live-status-token";

        let emitted_events: Arc<Mutex<Vec<crate::events::SearchEvent>>> =
            Arc::new(Mutex::new(Vec::new()));
        let emitted_hook_ref = Arc::clone(&emitted_events);
        let status_hook: Arc<dyn Fn(&crate::events::SearchEvent) + Send + Sync> =
            Arc::new(move |ev| {
                emitted_hook_ref.lock().unwrap().push(ev.clone());
            });

        let ctrl_addr_clone = ctrl_addr.clone();
        let status_addr_clone = status_addr.clone();
        let ctrl_cfg = cfg.clone();
        let ctrl_unit = unit.clone();
        let ctrl_handle = thread::spawn(move || {
            let ckpt_cfg = ControllerCheckpointConfig {
                checkpoint_path: ckpt_str,
                no_resume: false,
            };
            let shutdown = AtomicBool::new(false);
            run_controller_with_config_impl(
                &ctrl_addr_clone,
                vec![ctrl_unit],
                &ckpt_cfg,
                &ctrl_cfg,
                token,
                ControllerRunOptions {
                    shutdown_flag: Some(&shutdown),
                    status_addr: Some(&status_addr_clone),
                    status_interval_sec: 1,
                    ..ControllerRunOptions::default()
                },
                None,
                Some(status_hook),
            )
        });
        thread::sleep(Duration::from_millis(80));

        // Check /healthz and /status while controller is running
        let (code, body) = send_http_request(
            &status_addr,
            "GET /healthz HTTP/1.1\r\nHost: localhost\r\n\r\n",
        );
        assert_eq!(code, 200);
        assert_eq!(body.trim(), "ok");

        // Connect a worker and request the single unit so active_workers == 1
        let (mut r1, m1) = connect_and_handshake(&ctrl_addr, token, &cfg);
        send_message(&m1, &Message::RequestWork).unwrap();
        let assignment = match recv_message(&mut r1).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };

        // Wait slightly over 1s so at least one periodic ControllerStatus event fires
        thread::sleep(Duration::from_millis(1150));

        let (code, body) = send_http_request(
            &status_addr,
            "GET /status HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer live-status-token\r\n\r\n",
        );
        assert_eq!(code, 200);
        let live_snap: ControllerStatusSnapshot = serde_json::from_str(&body).unwrap();
        assert_eq!(live_snap.total_units, 1);
        assert_eq!(live_snap.completed, 0);
        assert_eq!(live_snap.pending, 0);
        assert_eq!(live_snap.active_workers, 1);
        assert_eq!(live_snap.workers.len(), 1);
        assert_eq!(live_snap.workers[0].work_unit_id, assignment.work_unit_id);
        assert_eq!(live_snap.workers[0].attempt_id, assignment.attempt_id);

        // Complete the work unit so controller shuts down cleanly
        send_message(
            &m1,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 10,
                ap: 2,
                rp: 1,
                bp: 0,
                math_interruptions: 0,
                range: unit.clone(),
            }),
        )
        .unwrap();

        let ctrl_out = ctrl_handle
            .join()
            .unwrap()
            .expect("controller should finish cleanly");
        assert!(ctrl_out.is_complete);

        // Verify periodic ControllerStatus event was emitted
        let events = emitted_events.lock().unwrap();
        assert!(
            !events.is_empty(),
            "Expected at least one periodic ControllerStatus event"
        );
        match &events[0] {
            crate::events::SearchEvent::ControllerStatus {
                total_units,
                active_workers,
                elapsed_sec,
                ..
            } => {
                assert_eq!(*total_units, 1);
                assert_eq!(*active_workers, 1);
                assert!(*elapsed_sec >= 0.9);
            }
            other => panic!("Expected ControllerStatus event, got {:?}", other),
        }

        // Verify HTTP status listener shut down cleanly (port can no longer be connected to)
        assert!(
            TcpStream::connect(&status_addr).is_err(),
            "Expected HTTP status listener to close cleanly on controller shutdown"
        );
    }

    #[test]
    fn test_inspect_checkpoint_controller_standalone_and_errors() {
        let tmp_dir = TempTestDir::new("inspect_ckpt");
        let dir = tmp_dir.path();

        // 1. Controller checkpoint with active, pending, completed, retries, and committed telemetry
        let ctrl_ckpt = dir.join("controller_ckpt.json");
        let u0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![3],
            end_bound: vec![5],
        };
        let u1 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![5],
            end_bound: vec![7],
        };
        let u2 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::CoprimeTo3,
            start_bound: vec![7],
            end_bound: vec![11],
        };
        let ctrl_schema = CheckpointSchema {
            active: vec![u1.clone()],
            pending: vec![u2.clone()],
            completed: vec![u0.clone()],
            retries: vec![(u1.clone(), 2)],
            committed_units: vec![CommittedUnitArtifact {
                work_unit_id: 0,
                range: u0.clone(),
                telemetry: CommittedUnitTelemetry {
                    total_branches: 1234,
                    abundance_pruned: 100,
                    raycast_pruned: 50,
                    boundary_pruned: 12,
                },
                trace_path: None,
                witnesses_path: None,
                sidecar_path: None,
            }],
            next_attempt_id: 5,
            handshake_config: Some(HandshakeConfig::default_from_policy()),
        };
        write_checkpoint_atomic(ctrl_ckpt.to_str().unwrap(), &ctrl_schema).unwrap();

        let summary = inspect_checkpoint(ctrl_ckpt.to_str().unwrap()).unwrap();
        assert_eq!(summary.total_units, 3);
        assert_eq!(summary.completed_units, 1);
        assert_eq!(summary.active_units, 1);
        assert_eq!(summary.pending_units, 1);
        assert_eq!(summary.committed_units, 1);
        assert_eq!(summary.retried_units, 1);
        assert_eq!(summary.total_retries, 2);
        assert_eq!(summary.next_attempt_id, 5);
        assert_eq!(summary.committed_telemetry.total_branches, 1234);
        assert_eq!(summary.committed_telemetry.abundance_pruned, 100);
        assert_eq!(summary.committed_telemetry.raycast_pruned, 50);
        assert_eq!(summary.committed_telemetry.boundary_pruned, 12);

        let formatted = format_checkpoint_inspection(&summary);
        assert!(formatted.contains("total=3, completed=1, active=1, pending=1, committed=1"));
        assert!(formatted.contains("total_retries=2"));
        assert!(formatted.contains("total_branches=1234"));
        assert!(formatted.contains("Active Work Unit Bounds:"));

        // 2. Standalone checkpoint (empty retries, active=[] when cleanly paused)
        let standalone_ckpt = dir.join("standalone_ckpt.json");
        let standalone_schema = CheckpointSchema {
            active: vec![],
            pending: vec![u2.clone()],
            completed: vec![u0.clone(), u1.clone()],
            retries: vec![],
            committed_units: vec![
                CommittedUnitArtifact {
                    work_unit_id: 0,
                    range: u0,
                    telemetry: CommittedUnitTelemetry {
                        total_branches: 500,
                        abundance_pruned: 20,
                        raycast_pruned: 10,
                        boundary_pruned: 1,
                    },
                    trace_path: None,
                    witnesses_path: None,
                    sidecar_path: None,
                },
                CommittedUnitArtifact {
                    work_unit_id: 1,
                    range: u1,
                    telemetry: CommittedUnitTelemetry {
                        total_branches: 700,
                        abundance_pruned: 30,
                        raycast_pruned: 15,
                        boundary_pruned: 2,
                    },
                    trace_path: None,
                    witnesses_path: None,
                    sidecar_path: None,
                },
            ],
            next_attempt_id: 3,
            handshake_config: None,
        };
        write_checkpoint_atomic(standalone_ckpt.to_str().unwrap(), &standalone_schema).unwrap();
        let standalone_summary = inspect_checkpoint(standalone_ckpt.to_str().unwrap()).unwrap();
        assert_eq!(standalone_summary.total_units, 3);
        assert_eq!(standalone_summary.completed_units, 2);
        assert_eq!(standalone_summary.active_units, 0);
        assert_eq!(standalone_summary.pending_units, 1);
        assert_eq!(standalone_summary.committed_telemetry.total_branches, 1200);
        assert!(run_inspect_checkpoint(standalone_ckpt.to_str().unwrap()).is_ok());

        // 3. Missing file error
        let missing = dir.join("does_not_exist.json");
        assert!(inspect_checkpoint(missing.to_str().unwrap()).is_err());

        // 4. Corrupt JSON error
        let corrupt = dir.join("corrupt.json");
        std::fs::write(&corrupt, "{ not valid json").unwrap();
        assert!(inspect_checkpoint(corrupt.to_str().unwrap()).is_err());
    }
}
