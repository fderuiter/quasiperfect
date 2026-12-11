use crate::dfs_tree::{
    build_initial_skeleton_shards, compute_shard_levels, AdaptiveShardConfig, ShardedBundleSummary,
    DEFAULT_SHARD_DEPTH,
};
use crate::proof_tree_io::{
    write_json_atomic_with_sha256, write_raw_shard_bytes_atomic, ProofTreeBundleManifest,
    ProofTreeShardSpec,
};
use crate::types::Uint;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use super::checkpoint::DEFAULT_MAX_RETRIES;
use super::protocol::{
    compute_handshake_hmac, constant_time_eq, generate_controller_nonce, recv_message,
    send_message, write_framed_msg, ControllerError, HandshakeConfig, Message, ShardChildTask,
    ShardWorkAssignment, DEFAULT_WAIT_FOR_WORK_RETRY_MS,
};

pub const DISTRIBUTED_BUNDLE_CHECKPOINT_FILE: &str = ".bundle_checkpoint.json";
const HANDSHAKE_IO_TIMEOUT: Duration = Duration::from_secs(2);
const HANDSHAKE_POLL_SLICE: Duration = Duration::from_millis(25);
const SHUTDOWN_DRAIN_IDLE_GRACE: Duration = Duration::from_millis(50);
const SHUTDOWN_DRAIN_MAX_WINDOW: Duration = Duration::from_millis(250);
const SHUTDOWN_ACTIVE_JOIN_GRACE: Duration = Duration::from_millis(500);
const SHUTDOWN_REJECT_MAX_CONCURRENCY: usize = 8;

pub struct BundleControllerOptions<'a> {
    pub shutdown_flag: Option<&'a AtomicBool>,
    pub drain_timeout: Duration,
    pub initial_shard_depth: usize,
    pub adaptive_config: AdaptiveShardConfig,
    pub no_resume: bool,
    #[cfg(test)]
    pub heartbeat_timeout_override: Option<u64>,
}

impl Default for BundleControllerOptions<'_> {
    fn default() -> Self {
        let safe_cfg = crate::policy::get_safe_config();
        Self {
            shutdown_flag: None,
            drain_timeout: Duration::from_secs(safe_cfg.drain_timeout_sec),
            initial_shard_depth: DEFAULT_SHARD_DEPTH,
            adaptive_config: AdaptiveShardConfig::default(),
            no_resume: false,
            #[cfg(test)]
            heartbeat_timeout_override: None,
        }
    }
}

pub struct BundleControllerRunOutput {
    pub summary: Option<ShardedBundleSummary>,
    pub is_complete: bool,
    pub interrupted_by_signal: bool,
    pub total_shards_completed: usize,
    pub pending_shards: usize,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
struct DistributedCompletedShard {
    shard_id: String,
    rel_file: String,
    sha256: String,
    expected_ctx: crate::proof_tree_io::CertBranchCtx,
    children: Vec<String>,
    nodes_visited: u64,
    leaves_pruned: u64,
    eliminated_branches: u64,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
struct DistributedBundleCheckpoint {
    bound: String,
    root_sha256: String,
    root_nodes: u64,
    root_leaves: u64,
    root_eliminated: u64,
    pending: Vec<ShardChildTask>,
    completed: Vec<DistributedCompletedShard>,
}

struct InFlightShard {
    work_unit_id: usize,
    attempt_id: u64,
    task: ShardChildTask,
    chunks: BTreeMap<u64, String>,
    total_chunks: Option<u64>,
}

struct BundleControllerState {
    bound: String,
    root_sha256: String,
    root_nodes: u64,
    root_leaves: u64,
    root_eliminated: u64,
    pending: VecDeque<ShardChildTask>,
    in_flight: HashMap<usize, InFlightShard>, // worker_id -> InFlightShard
    completing_shards: usize,
    completed: HashMap<String, DistributedCompletedShard>,
    retry_counts: HashMap<String, usize>,
    next_work_unit_id: usize,
    next_attempt_id: u64,
    failed_error: Option<String>,
}

impl BundleControllerState {
    fn save_checkpoint(&self, checkpoint_path: &Path) -> Result<(), String> {
        let mut all_pending: Vec<ShardChildTask> = self.pending.iter().cloned().collect();
        for inflight in self.in_flight.values() {
            if !self.completed.contains_key(&inflight.task.shard_id) {
                all_pending.push(inflight.task.clone());
            }
        }
        all_pending.sort_by(|a, b| a.shard_id.cmp(&b.shard_id));
        all_pending.dedup_by(|a, b| a.shard_id == b.shard_id);

        let mut completed_vec: Vec<DistributedCompletedShard> =
            self.completed.values().cloned().collect();
        completed_vec.sort_by(|a, b| a.shard_id.cmp(&b.shard_id));

        let ckpt = DistributedBundleCheckpoint {
            bound: self.bound.clone(),
            root_sha256: self.root_sha256.clone(),
            root_nodes: self.root_nodes,
            root_leaves: self.root_leaves,
            root_eliminated: self.root_eliminated,
            pending: all_pending,
            completed: completed_vec,
        };
        let bytes = serde_json::to_vec_pretty(&ckpt)
            .map_err(|e| format!("Failed to serialize bundle checkpoint: {}", e))?;
        let tmp = checkpoint_path.with_extension("json.tmp");
        std::fs::write(&tmp, &bytes)
            .map_err(|e| format!("Failed to write bundle checkpoint temp file: {}", e))?;
        std::fs::rename(&tmp, checkpoint_path)
            .map_err(|e| format!("Failed to atomically replace bundle checkpoint: {}", e))?;
        Ok(())
    }

    fn is_all_done(&self) -> bool {
        self.pending.is_empty() && self.in_flight.is_empty() && self.completing_shards == 0
    }
}

fn initialize_bundle_state(
    bound: Uint,
    out_dir: &Path,
    initial_shard_depth: usize,
    no_resume: bool,
) -> Result<BundleControllerState, ControllerError> {
    std::fs::create_dir_all(out_dir).map_err(|e| {
        ControllerError::ArtifactAggregationError(format!(
            "Failed to create bundle output directory '{}': {}",
            out_dir.display(),
            e
        ))
    })?;
    std::fs::create_dir_all(out_dir.join("shards")).map_err(|e| {
        ControllerError::ArtifactAggregationError(format!(
            "Failed to create bundle shards directory: {}",
            e
        ))
    })?;

    let bound_str = bound.to_string();
    let checkpoint_path = out_dir.join(DISTRIBUTED_BUNDLE_CHECKPOINT_FILE);

    if !no_resume && checkpoint_path.exists() && out_dir.join("root.json").exists() {
        let raw = std::fs::read(&checkpoint_path).map_err(|e| {
            ControllerError::CheckpointValidationError(format!(
                "Failed to read bundle checkpoint '{}': {}",
                checkpoint_path.display(),
                e
            ))
        })?;
        let ckpt: DistributedBundleCheckpoint = serde_json::from_slice(&raw).map_err(|e| {
            ControllerError::CheckpointValidationError(format!(
                "Failed to parse bundle checkpoint '{}': {}",
                checkpoint_path.display(),
                e
            ))
        })?;
        if ckpt.bound != bound_str {
            return Err(ControllerError::CheckpointValidationError(format!(
                "Bundle checkpoint bound mismatch: checkpoint has '{}', current run has '{}'. Pass --no-resume or use a fresh output directory.",
                ckpt.bound, bound_str
            )));
        }

        let mut completed = HashMap::new();
        let mut pending: VecDeque<ShardChildTask> = VecDeque::new();
        for entry in ckpt.completed {
            let shard_path = out_dir.join(&entry.rel_file);
            if shard_path.exists() {
                completed.insert(entry.shard_id.clone(), entry);
            } else {
                pending.push_back(ShardChildTask {
                    shard_id: entry.shard_id,
                    rel_file: entry.rel_file,
                    expected_ctx: entry.expected_ctx,
                });
            }
        }
        for task in ckpt.pending {
            if !completed.contains_key(&task.shard_id) {
                pending.push_back(task);
            }
        }

        return Ok(BundleControllerState {
            bound: ckpt.bound,
            root_sha256: ckpt.root_sha256,
            root_nodes: ckpt.root_nodes,
            root_leaves: ckpt.root_leaves,
            root_eliminated: ckpt.root_eliminated,
            pending,
            in_flight: HashMap::new(),
            completing_shards: 0,
            completed,
            retry_counts: HashMap::new(),
            next_work_unit_id: 1,
            next_attempt_id: 1,
            failed_error: None,
        });
    }

    let init = build_initial_skeleton_shards(bound, out_dir, initial_shard_depth, None, false)
        .map_err(|e| {
            ControllerError::ArtifactAggregationError(format!(
                "Failed to build initial proof-tree skeleton: {}",
                e
            ))
        })?;

    let pending: VecDeque<ShardChildTask> = init
        .pending_shards
        .into_iter()
        .map(|s| ShardChildTask {
            shard_id: s.shard_id.clone(),
            rel_file: format!("shards/{}.json", s.shard_id),
            expected_ctx: s.state.to_cert_branch_ctx(),
        })
        .collect();

    let state = BundleControllerState {
        bound: bound_str,
        root_sha256: init.root_sha256,
        root_nodes: init.nodes_visited,
        root_leaves: init.leaves_pruned,
        root_eliminated: init.eliminated_branches,
        pending,
        in_flight: HashMap::new(),
        completing_shards: 0,
        completed: HashMap::new(),
        retry_counts: HashMap::new(),
        next_work_unit_id: 1,
        next_attempt_id: 1,
        failed_error: None,
    };
    state
        .save_checkpoint(&checkpoint_path)
        .map_err(ControllerError::CheckpointValidationError)?;
    Ok(state)
}

fn requeue_worker_inflight(
    state: &mut BundleControllerState,
    worker_id: usize,
    count_as_failure: bool,
    error_msg: Option<&str>,
) {
    if let Some(inflight) = state.in_flight.remove(&worker_id) {
        if state.completed.contains_key(&inflight.task.shard_id) {
            return;
        }
        if count_as_failure {
            let retries = state
                .retry_counts
                .entry(inflight.task.shard_id.clone())
                .or_insert(0);
            *retries += 1;
            if *retries > DEFAULT_MAX_RETRIES {
                state.failed_error = Some(format!(
                    "Shard '{}' exceeded maximum retries ({}): {}",
                    inflight.task.shard_id,
                    DEFAULT_MAX_RETRIES,
                    error_msg.unwrap_or("unknown worker error")
                ));
                return;
            }
        }
        state.pending.push_front(inflight.task);
    }
}

fn reject_draining_connection(mut stream: TcpStream, worker_id: usize, deadline: Instant) {
    let remaining = deadline.saturating_duration_since(Instant::now());
    if remaining.is_zero() {
        return;
    }
    if stream.set_nonblocking(false).is_err()
        || stream.set_read_timeout(Some(remaining)).is_err()
        || stream.set_write_timeout(Some(remaining)).is_err()
    {
        return;
    }

    let nonce = generate_controller_nonce(worker_id);
    if write_framed_msg(&mut stream, &Message::HelloChallenge { nonce }).is_err() {
        return;
    }

    let remaining = deadline.saturating_duration_since(Instant::now());
    if remaining.is_zero()
        || stream.set_read_timeout(Some(remaining)).is_err()
        || stream.set_write_timeout(Some(remaining)).is_err()
    {
        return;
    }

    match recv_message::<_, Message>(&mut stream) {
        Ok(Message::Hello { .. }) => {}
        _ => return,
    }

    let remaining = deadline.saturating_duration_since(Instant::now());
    if remaining.is_zero() || stream.set_write_timeout(Some(remaining)).is_err() {
        return;
    }

    let _ = write_framed_msg(
        &mut stream,
        &Message::HelloAck {
            accepted: false,
            error: Some("Controller is draining; no new workers accepted".to_string()),
        },
    );
}

#[allow(clippy::too_many_arguments)]
fn handle_bundle_worker_connection(
    stream: TcpStream,
    worker_id: usize,
    state: Arc<Mutex<BundleControllerState>>,
    worker_heartbeats: Arc<Mutex<HashMap<usize, Instant>>>,
    is_finished: Arc<AtomicBool>,
    is_draining: Arc<AtomicBool>,
    expected_config: Arc<HandshakeConfig>,
    shared_token: Arc<String>,
    adaptive_config: AdaptiveShardConfig,
    out_dir: Arc<std::path::PathBuf>,
    checkpoint_path: Arc<std::path::PathBuf>,
) {
    if stream.set_read_timeout(Some(HANDSHAKE_IO_TIMEOUT)).is_err()
        || stream
            .set_write_timeout(Some(HANDSHAKE_IO_TIMEOUT))
            .is_err()
    {
        return;
    }
    let Ok(mut reader) = stream.try_clone() else {
        return;
    };
    let stream_mutex = Arc::new(Mutex::new(stream));

    let nonce = generate_controller_nonce(worker_id);
    if send_message(
        &stream_mutex,
        &Message::HelloChallenge {
            nonce: nonce.clone(),
        },
    )
    .is_err()
    {
        return;
    }

    let mut handshake_deadline = Instant::now() + HANDSHAKE_IO_TIMEOUT;
    let mut shutdown_deadline_tightened = false;
    let mut peek_buf = [0u8; 1];
    loop {
        if !shutdown_deadline_tightened
            && (is_draining.load(Ordering::Acquire) || is_finished.load(Ordering::Acquire))
        {
            handshake_deadline = handshake_deadline.min(Instant::now() + SHUTDOWN_DRAIN_MAX_WINDOW);
            shutdown_deadline_tightened = true;
        }
        let remaining = handshake_deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return;
        }
        let slice = remaining.min(HANDSHAKE_POLL_SLICE);
        if reader.set_read_timeout(Some(slice)).is_err() {
            return;
        }
        match reader.peek(&mut peek_buf) {
            Ok(0) => return,
            Ok(_) => break,
            Err(e)
                if e.kind() == std::io::ErrorKind::WouldBlock
                    || e.kind() == std::io::ErrorKind::TimedOut =>
            {
                continue;
            }
            Err(_) => return,
        }
    }

    let remaining = handshake_deadline.saturating_duration_since(Instant::now());
    if remaining.is_zero() || reader.set_read_timeout(Some(remaining)).is_err() {
        return;
    }

    let hello = match recv_message::<_, Message>(&mut reader) {
        Ok(Message::Hello {
            nonce: client_nonce,
            auth_tag,
            config,
        }) => (client_nonce, auth_tag, config),
        _ => return,
    };

    if is_draining.load(Ordering::Acquire) || is_finished.load(Ordering::Acquire) {
        let _ = send_message(
            &stream_mutex,
            &Message::HelloAck {
                accepted: false,
                error: Some("Controller is draining; no new workers accepted".to_string()),
            },
        );
        return;
    }

    if hello.0 != nonce {
        let _ = send_message(
            &stream_mutex,
            &Message::HelloAck {
                accepted: false,
                error: Some("Handshake nonce mismatch".to_string()),
            },
        );
        return;
    }

    let expected_hmac = compute_handshake_hmac(&shared_token, &nonce, &hello.2);
    if !constant_time_eq(hello.1.as_bytes(), expected_hmac.as_bytes()) {
        let _ = send_message(
            &stream_mutex,
            &Message::HelloAck {
                accepted: false,
                error: Some("Invalid cluster authentication token".to_string()),
            },
        );
        return;
    }

    if let Err(mismatch) = expected_config.verify_parity(&hello.2) {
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

    {
        let mut hb = worker_heartbeats
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        hb.insert(worker_id, Instant::now());
    }

    let _ = reader.set_read_timeout(Some(Duration::from_millis(250)));
    let mut finished_since: Option<Instant> = None;
    let finished_grace = Duration::from_millis(DEFAULT_WAIT_FOR_WORK_RETRY_MS * 5);

    loop {
        match recv_message::<_, Message>(&mut reader) {
            Ok(Message::Heartbeat) => {
                let mut hb = worker_heartbeats
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                hb.insert(worker_id, Instant::now());
            }
            Ok(Message::RequestWork) => {
                {
                    let mut hb = worker_heartbeats
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    hb.insert(worker_id, Instant::now());
                }

                if is_draining.load(Ordering::Acquire) || is_finished.load(Ordering::Acquire) {
                    let _ = send_message(&stream_mutex, &Message::WorkUnit(None));
                    break;
                }

                let response = {
                    let mut st = state
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    if st.failed_error.is_some() {
                        is_finished.store(true, Ordering::Release);
                        Message::WorkUnit(None)
                    } else if let Some(task) = st.pending.pop_front() {
                        let work_unit_id = st.next_work_unit_id;
                        st.next_work_unit_id += 1;
                        let attempt_id = st.next_attempt_id;
                        st.next_attempt_id += 1;
                        let assignment = ShardWorkAssignment {
                            work_unit_id,
                            attempt_id,
                            shard_id: task.shard_id.clone(),
                            rel_file: task.rel_file.clone(),
                            bound: st.bound.clone(),
                            expected_ctx: task.expected_ctx.clone(),
                            max_shard_nodes: adaptive_config.max_shard_nodes,
                            max_shard_bytes: adaptive_config.max_shard_bytes,
                            split_depth_step: adaptive_config.split_depth_step,
                        };
                        st.in_flight.insert(
                            worker_id,
                            InFlightShard {
                                work_unit_id,
                                attempt_id,
                                task,
                                chunks: BTreeMap::new(),
                                total_chunks: None,
                            },
                        );
                        Message::ShardWorkUnit(assignment)
                    } else if !st.in_flight.is_empty() || st.completing_shards > 0 {
                        Message::WaitForWork {
                            retry_after_ms: DEFAULT_WAIT_FOR_WORK_RETRY_MS,
                        }
                    } else {
                        is_finished.store(true, Ordering::Release);
                        Message::WorkUnit(None)
                    }
                };

                let is_exit = matches!(response, Message::WorkUnit(None));
                if send_message(&stream_mutex, &response).is_err() || is_exit {
                    break;
                }
            }
            Ok(Message::ShardJsonChunk {
                work_unit_id,
                attempt_id,
                shard_id,
                seq,
                total_chunks,
                data,
            }) => {
                {
                    let mut hb = worker_heartbeats
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    hb.insert(worker_id, Instant::now());
                }
                let mut st = state
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                if let Some(inflight) = st.in_flight.get_mut(&worker_id) {
                    if inflight.work_unit_id == work_unit_id
                        && inflight.attempt_id == attempt_id
                        && inflight.task.shard_id == shard_id
                        && seq < total_chunks
                    {
                        inflight.total_chunks = Some(total_chunks);
                        inflight.chunks.insert(seq, data);
                    }
                }
            }
            Ok(Message::ShardCompleted {
                work_unit_id,
                attempt_id,
                shard_id,
                sha256,
                total_bytes,
                children,
                nodes_visited,
                leaves_pruned,
                eliminated_branches,
            }) => {
                {
                    let mut hb = worker_heartbeats
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    hb.insert(worker_id, Instant::now());
                }

                // Extract inflight state under lock, then verify & write disk outside lock.
                let inflight_opt = {
                    let mut st = state
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    match st.in_flight.get(&worker_id) {
                        Some(inf)
                            if inf.work_unit_id == work_unit_id
                                && inf.attempt_id == attempt_id
                                && inf.task.shard_id == shard_id =>
                        {
                            st.completing_shards += 1;
                            st.in_flight.remove(&worker_id)
                        }
                        _ => None,
                    }
                };

                let Some(inflight) = inflight_opt else {
                    continue;
                };

                let expected_chunks = inflight.total_chunks.unwrap_or(0);
                let mut assembled = Vec::with_capacity(total_bytes as usize);
                let mut chunks_ok = true;
                for seq in 0..expected_chunks {
                    match inflight.chunks.get(&seq) {
                        Some(chunk) => assembled.extend_from_slice(chunk.as_bytes()),
                        None => {
                            chunks_ok = false;
                            break;
                        }
                    }
                }

                let actual_sha = hex::encode(Sha256::digest(&assembled));
                let integrity_ok =
                    chunks_ok && (assembled.len() as u64) == total_bytes && actual_sha == sha256;

                if !integrity_ok {
                    let mut st = state
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    st.completing_shards = st.completing_shards.saturating_sub(1);
                    st.in_flight.insert(worker_id, inflight);
                    requeue_worker_inflight(
                        &mut st,
                        worker_id,
                        true,
                        Some("Shard chunk reassembly or SHA-256 verification failed"),
                    );
                    continue;
                }

                let shard_path = out_dir.join(&inflight.task.rel_file);
                if let Err(e) = write_raw_shard_bytes_atomic(&shard_path, &assembled) {
                    let mut st = state
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    st.completing_shards = st.completing_shards.saturating_sub(1);
                    st.failed_error = Some(format!(
                        "Failed to write shard '{}': {}",
                        shard_path.display(),
                        e
                    ));
                    is_finished.store(true, Ordering::Release);
                    break;
                }

                let mut st = state
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                let child_ids: Vec<String> = children.iter().map(|c| c.shard_id.clone()).collect();
                st.completed.insert(
                    shard_id.clone(),
                    DistributedCompletedShard {
                        shard_id,
                        rel_file: inflight.task.rel_file,
                        sha256,
                        expected_ctx: inflight.task.expected_ctx,
                        children: child_ids,
                        nodes_visited,
                        leaves_pruned,
                        eliminated_branches,
                    },
                );
                for child in children {
                    if !st.completed.contains_key(&child.shard_id) {
                        st.pending.push_back(child);
                    }
                }
                st.completing_shards = st.completing_shards.saturating_sub(1);
                if let Err(e) = st.save_checkpoint(&checkpoint_path) {
                    st.failed_error = Some(e);
                    is_finished.store(true, Ordering::Release);
                    break;
                }
                if st.is_all_done() {
                    is_finished.store(true, Ordering::Release);
                }
            }
            Ok(Message::ShardFailed {
                work_unit_id,
                attempt_id,
                shard_id,
                error,
            }) => {
                let mut st = state
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                let matches_inflight = st.in_flight.get(&worker_id).is_some_and(|inf| {
                    inf.work_unit_id == work_unit_id
                        && inf.attempt_id == attempt_id
                        && inf.task.shard_id == shard_id
                });
                if matches_inflight {
                    requeue_worker_inflight(&mut st, worker_id, true, Some(&error));
                    if st.failed_error.is_some() {
                        is_finished.store(true, Ordering::Release);
                    }
                }
            }
            Ok(Message::ReleaseWork {
                work_unit_id,
                attempt_id,
            }) => {
                let mut st = state
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                let matches_inflight = st.in_flight.get(&worker_id).is_some_and(|inf| {
                    inf.work_unit_id == work_unit_id && inf.attempt_id == attempt_id
                });
                if matches_inflight {
                    requeue_worker_inflight(&mut st, worker_id, false, None);
                }
                break;
            }
            Ok(_) => {}
            Err(e)
                if e.kind() == std::io::ErrorKind::WouldBlock
                    || e.kind() == std::io::ErrorKind::TimedOut =>
            {
                if is_finished.load(Ordering::Acquire) || is_draining.load(Ordering::Acquire) {
                    let started = *finished_since.get_or_insert_with(Instant::now);
                    if started.elapsed() >= finished_grace {
                        break;
                    }
                }
                continue;
            }
            Err(_) => {
                break;
            }
        }
    }

    {
        let mut st = state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        requeue_worker_inflight(&mut st, worker_id, false, None);
    }
    {
        let mut hb = worker_heartbeats
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        hb.remove(&worker_id);
    }
}

/// Runs a distributed adaptive proof-tree bundle controller.
///
/// Workers connect using the standard authenticated handshake (`HelloChallenge` / `Hello` / `HelloAck`),
/// request work via `Message::RequestWork`, receive `Message::ShardWorkUnit`, build either a leaf
/// shard or a sub-skeleton shard under the configured node/byte budget, stream the shard JSON back
/// in chunks, and send `Message::ShardCompleted`.
pub fn run_bundle_controller(
    addr: &str,
    bound: Uint,
    out_dir: &Path,
    handshake_config: &HandshakeConfig,
    cluster_token: &str,
    options: BundleControllerOptions<'_>,
) -> Result<BundleControllerRunOutput, ControllerError> {
    let initial_state = initialize_bundle_state(
        bound,
        out_dir,
        options.initial_shard_depth,
        options.no_resume,
    )?;

    let checkpoint_path = Arc::new(out_dir.join(DISTRIBUTED_BUNDLE_CHECKPOINT_FILE));
    let out_dir_arc = Arc::new(out_dir.to_path_buf());
    let state = Arc::new(Mutex::new(initial_state));
    let worker_heartbeats: Arc<Mutex<HashMap<usize, Instant>>> =
        Arc::new(Mutex::new(HashMap::new()));
    let is_finished = Arc::new(AtomicBool::new(false));
    let is_draining = Arc::new(AtomicBool::new(false));
    let expected_config = Arc::new(handshake_config.clone());
    let shared_token = Arc::new(cluster_token.to_string());

    // Fast path: if all shards are already done (e.g., bound small enough for 0 shards or fully resumed).
    let already_done = {
        let st = state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        st.is_all_done()
    };

    if !already_done {
        let listener = TcpListener::bind(addr).map_err(|source| ControllerError::BindError {
            addr: addr.to_string(),
            source,
        })?;
        listener
            .set_nonblocking(true)
            .map_err(|source| ControllerError::BindError {
                addr: addr.to_string(),
                source,
            })?;

        let worker_id_counter = AtomicUsize::new(1);
        let mut handles: Vec<thread::JoinHandle<()>> = Vec::new();
        let heartbeat_timeout_secs = {
            #[cfg(test)]
            {
                options
                    .heartbeat_timeout_override
                    .unwrap_or_else(|| crate::policy::get_safe_config().heartbeat_timeout_sec)
            }
            #[cfg(not(test))]
            {
                crate::policy::get_safe_config().heartbeat_timeout_sec
            }
        };
        let heartbeat_timeout = Duration::from_secs(heartbeat_timeout_secs.max(1));
        let mut drain_started: Option<Instant> = None;

        loop {
            if is_finished.load(Ordering::Acquire) {
                break;
            }

            if options
                .shutdown_flag
                .is_some_and(|flag| flag.load(Ordering::Acquire))
                && !is_draining.swap(true, Ordering::AcqRel)
            {
                drain_started = Some(Instant::now());
            }

            if let Some(started) = drain_started {
                let in_flight_empty = {
                    let st = state
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    st.in_flight.is_empty() && st.completing_shards == 0
                };
                if in_flight_empty || started.elapsed() >= options.drain_timeout {
                    break;
                }
            }

            // Reap timed-out workers.
            {
                let now = Instant::now();
                let timed_out: Vec<usize> = {
                    let hb = worker_heartbeats
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    hb.iter()
                        .filter(|(_, &last)| now.duration_since(last) > heartbeat_timeout)
                        .map(|(&wid, _)| wid)
                        .collect()
                };
                if !timed_out.is_empty() {
                    let mut st = state
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    let mut hb = worker_heartbeats
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    for wid in timed_out {
                        hb.remove(&wid);
                        requeue_worker_inflight(&mut st, wid, false, None);
                    }
                }
            }

            match listener.accept() {
                Ok((stream, _peer)) => {
                    let _ = stream.set_nonblocking(false);
                    let wid = worker_id_counter.fetch_add(1, Ordering::Relaxed);
                    let st_c = Arc::clone(&state);
                    let hb_c = Arc::clone(&worker_heartbeats);
                    let fin_c = Arc::clone(&is_finished);
                    let drain_c = Arc::clone(&is_draining);
                    let cfg_c = Arc::clone(&expected_config);
                    let tok_c = Arc::clone(&shared_token);
                    let out_c = Arc::clone(&out_dir_arc);
                    let ckpt_c = Arc::clone(&checkpoint_path);
                    let adaptive_cfg = options.adaptive_config;
                    handles.push(thread::spawn(move || {
                        handle_bundle_worker_connection(
                            stream,
                            wid,
                            st_c,
                            hb_c,
                            fin_c,
                            drain_c,
                            cfg_c,
                            tok_c,
                            adaptive_cfg,
                            out_c,
                            ckpt_c,
                        );
                    }));
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(20));
                }
                Err(_) => {
                    thread::sleep(Duration::from_millis(20));
                }
            }
        }

        // Keep accepting and cleanly rejecting queued/late worker connections through a
        // dedicated bounded reject path with socket timeouts from the start, bounded
        // concurrency, and a hard overall shutdown deadline covering both the drain
        // window and thread joins.
        is_draining.store(true, Ordering::Release);
        let shutdown_deadline =
            Instant::now() + SHUTDOWN_ACTIVE_JOIN_GRACE + SHUTDOWN_DRAIN_MAX_WINDOW;
        let mut reject_handles: Vec<thread::JoinHandle<()>> = Vec::new();
        let mut post_active_deadline: Option<Instant> = None;
        let mut idle_since: Option<Instant> = None;

        let reap_finished = |pool: &mut Vec<thread::JoinHandle<()>>| {
            let mut still_running = Vec::with_capacity(pool.len());
            for h in pool.drain(..) {
                if h.is_finished() {
                    let _ = h.join();
                } else {
                    still_running.push(h);
                }
            }
            *pool = still_running;
        };

        loop {
            reap_finished(&mut handles);
            reap_finished(&mut reject_handles);

            let mut accepted_any = false;
            while let Ok((stream, _peer)) = listener.accept() {
                accepted_any = true;
                if Instant::now() >= shutdown_deadline {
                    drop(stream);
                    break;
                }
                if reject_handles.len() >= SHUTDOWN_REJECT_MAX_CONCURRENCY {
                    reap_finished(&mut reject_handles);
                }
                if reject_handles.len() >= SHUTDOWN_REJECT_MAX_CONCURRENCY {
                    drop(stream);
                    continue;
                }
                let wid = worker_id_counter.fetch_add(1, Ordering::Relaxed);
                let reject_deadline = post_active_deadline
                    .unwrap_or(shutdown_deadline)
                    .min(shutdown_deadline);
                reject_handles.push(thread::spawn(move || {
                    reject_draining_connection(stream, wid, reject_deadline);
                }));
            }

            if Instant::now() >= shutdown_deadline {
                break;
            }

            if !handles.is_empty() {
                idle_since = None;
                thread::sleep(Duration::from_millis(10));
                continue;
            }

            let deadline = *post_active_deadline.get_or_insert_with(|| {
                (Instant::now() + SHUTDOWN_DRAIN_MAX_WINDOW).min(shutdown_deadline)
            });
            if accepted_any {
                idle_since = Some(Instant::now());
            } else {
                let idle_start = *idle_since.get_or_insert_with(Instant::now);
                if idle_start.elapsed() >= SHUTDOWN_DRAIN_IDLE_GRACE {
                    break;
                }
            }
            if Instant::now() >= deadline {
                break;
            }
            thread::sleep(Duration::from_millis(10));
        }

        // Stop accepting new connections before waiting for remaining handlers within
        // the overall shutdown deadline.
        drop(listener);

        let mut pending_joins: Vec<thread::JoinHandle<()>> =
            handles.into_iter().chain(reject_handles).collect();
        while !pending_joins.is_empty() {
            reap_finished(&mut pending_joins);
            if pending_joins.is_empty() || Instant::now() >= shutdown_deadline {
                break;
            }
            thread::sleep(Duration::from_millis(10));
        }
    }

    let st = state
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);

    if let Some(ref err) = st.failed_error {
        let _ = st.save_checkpoint(&checkpoint_path);
        return Err(ControllerError::ArtifactAggregationError(err.clone()));
    }

    if is_draining.load(Ordering::Acquire) && !st.is_all_done() {
        st.save_checkpoint(&checkpoint_path)
            .map_err(ControllerError::CheckpointValidationError)?;
        return Ok(BundleControllerRunOutput {
            summary: None,
            is_complete: false,
            interrupted_by_signal: true,
            total_shards_completed: st.completed.len(),
            pending_shards: st.pending.len() + st.in_flight.len(),
        });
    }

    // Finalize bundle_manifest.json with bottom-up shard levels.
    let children_map: HashMap<String, Vec<String>> = st
        .completed
        .iter()
        .map(|(k, v)| (k.clone(), v.children.clone()))
        .collect();
    let levels = compute_shard_levels(&children_map);

    let mut shard_specs: Vec<ProofTreeShardSpec> = Vec::with_capacity(st.completed.len());
    let mut total_nodes = st.root_nodes;
    let mut total_leaves = st.root_leaves;
    let mut eliminated_branches = st.root_eliminated;
    let mut sub_skeleton_shards: usize = 0;
    let mut max_level: u32 = 0;

    for entry in st.completed.values() {
        let level = *levels.get(&entry.shard_id).unwrap_or(&0);
        if level > max_level {
            max_level = level;
        }
        if !entry.children.is_empty() {
            sub_skeleton_shards += 1;
        }
        total_nodes = total_nodes.saturating_add(entry.nodes_visited);
        total_leaves = total_leaves.saturating_add(entry.leaves_pruned);
        eliminated_branches = eliminated_branches.saturating_add(entry.eliminated_branches);
        shard_specs.push(ProofTreeShardSpec {
            shard_id: entry.shard_id.clone(),
            file: entry.rel_file.clone(),
            sha256: entry.sha256.clone(),
            expected_ctx: entry.expected_ctx.clone(),
            level,
        });
    }
    shard_specs.sort_by(|a, b| a.shard_id.cmp(&b.shard_id));

    let manifest = ProofTreeBundleManifest {
        bound: st.bound.clone(),
        root_file: "root.json".to_string(),
        root_sha256: st.root_sha256.clone(),
        shards: shard_specs,
    };
    let manifest_path = out_dir.join("bundle_manifest.json");
    let manifest_sha256 =
        write_json_atomic_with_sha256(&manifest_path, &manifest).map_err(|e| {
            ControllerError::ArtifactAggregationError(format!(
                "Failed to write bundle_manifest.json: {}",
                e
            ))
        })?;
    let _ = std::fs::remove_file(&*checkpoint_path);

    let total_shards_completed = manifest.shards.len();
    let summary = ShardedBundleSummary {
        bound: st.bound.clone(),
        shard_count: total_shards_completed,
        sub_skeleton_shards,
        max_level,
        total_nodes,
        total_leaves,
        eliminated_branches,
        manifest_path,
        root_sha256: st.root_sha256.clone(),
        manifest_sha256,
    };

    Ok(BundleControllerRunOutput {
        summary: Some(summary),
        is_complete: true,
        interrupted_by_signal: false,
        total_shards_completed,
        pending_shards: 0,
    })
}

/// Helper counter exposed only for tests if needed.
#[allow(dead_code)]
static _BUNDLE_CTRL_DUMMY: AtomicU64 = AtomicU64::new(0);
