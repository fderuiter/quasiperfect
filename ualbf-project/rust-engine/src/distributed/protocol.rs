use crate::math::factorization::CompositenessWitness;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::io::{Read, Write};
use std::net::TcpStream;
use std::sync::{Arc, Mutex};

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
#[cfg_attr(not(feature = "signing"), allow(dead_code))]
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
    #[cfg(test)]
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

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct ShardWorkAssignment {
    pub work_unit_id: usize,
    pub attempt_id: u64,
    pub shard_id: String,
    pub rel_file: String,
    pub bound: String,
    pub expected_ctx: crate::proof_tree_io::CertBranchCtx,
    pub max_shard_nodes: u64,
    pub max_shard_bytes: u64,
    pub split_depth_step: usize,
}

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct ShardChildTask {
    pub shard_id: String,
    pub rel_file: String,
    pub expected_ctx: crate::proof_tree_io::CertBranchCtx,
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
    ArtifactAggregationError(String),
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
            ControllerError::ArtifactAggregationError(msg) => {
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
    WaitForWork {
        retry_after_ms: u64,
    },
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
    ShardWorkUnit(ShardWorkAssignment),
    ShardJsonChunk {
        work_unit_id: usize,
        attempt_id: u64,
        shard_id: String,
        seq: u64,
        total_chunks: u64,
        data: String,
    },
    ShardCompleted {
        work_unit_id: usize,
        attempt_id: u64,
        shard_id: String,
        sha256: String,
        total_bytes: u64,
        children: Vec<ShardChildTask>,
        nodes_visited: u64,
        leaves_pruned: u64,
        eliminated_branches: u64,
    },
    ShardFailed {
        work_unit_id: usize,
        attempt_id: u64,
        shard_id: String,
        error: String,
    },
}

pub const MAX_FRAME_SIZE: usize = 16 * 1024 * 1024; // 16 MB limit
pub(super) const STREAM_CHUNK_TARGET_BYTES: usize = 1024 * 1024; // 1 MiB target chunk size (< MAX_FRAME_SIZE)
pub(super) const SHARD_JSON_CHUNK_BYTES: usize = 512 * 1024; // 512 KiB JSON chunk (< STREAM_CHUNK_TARGET_BYTES)
pub(super) const DEFAULT_WAIT_FOR_WORK_RETRY_MS: u64 = 100;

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

pub(super) fn generate_controller_nonce(worker_id: usize) -> String {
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

pub fn write_framed_payload<W: Write>(writer: &mut W, payload: &[u8]) -> std::io::Result<()> {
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
    writer.write_all(payload)?;
    writer.flush()?;
    Ok(())
}

pub fn write_framed_msg<W: Write, T: Serialize>(writer: &mut W, msg: &T) -> std::io::Result<()> {
    let payload = serde_json::to_vec(msg)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e.to_string()))?;
    write_framed_payload(writer, &payload)
}

pub fn send_framed_payload(
    stream_mutex: &Arc<Mutex<TcpStream>>,
    payload: &[u8],
) -> std::io::Result<()> {
    let mut stream = stream_mutex.lock().unwrap_or_else(|e| e.into_inner());
    write_framed_payload(&mut *stream, payload)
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
