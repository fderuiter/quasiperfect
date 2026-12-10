use super::builder::{
    build_proof_tree_node, build_skeleton_node, build_skeleton_node_with_prefix, PendingShard,
};
use super::leaves::ProofTreeBuildCtx;
use super::state::CertBranchState;
use super::{AdaptiveShardConfig, ProofTreeError};
use crate::proof_tree_io::{
    CertBranchCtx, ProofTreeBundleManifest, ProofTreeCertificate, ProofTreeShardFile,
    ProofTreeShardSpec,
};
use crate::types::{Uint, UintExt};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

/// Summary of a successfully emitted sharded proof-tree bundle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardedBundleSummary {
    pub bound: String,
    pub shard_count: usize,
    pub max_level: u32,
    pub sub_skeleton_shards: usize,
    pub total_nodes: u64,
    pub total_leaves: u64,
    pub eliminated_branches: u64,
    pub manifest_path: PathBuf,
    pub root_sha256: String,
    pub manifest_sha256: String,
}

impl ShardedBundleSummary {
    /// Returns the ratio of eliminated candidate branches to total emitted proof-tree nodes.
    pub fn compression_ratio(&self) -> f64 {
        if self.total_nodes == 0 {
            0.0
        } else {
            self.eliminated_branches as f64 / self.total_nodes as f64
        }
    }
}

/// Output of `build_initial_skeleton_shards` used by both standalone and distributed
/// adaptive bundle orchestrators.
#[derive(Clone, Debug)]
pub struct InitialSkeletonResult {
    pub root_sha256: String,
    pub pending_shards: Vec<PendingShard>,
    pub nodes_visited: u64,
    pub leaves_pruned: u64,
    pub eliminated_branches: u64,
}

/// Result of building a single adaptive shard unit (either a self-contained leaf shard
/// or a sub-skeleton shard with deterministic child shard tasks).
#[derive(Clone, Debug)]
pub enum AdaptiveShardOutcome {
    LeafShard {
        json_bytes: Vec<u8>,
        sha256: String,
        nodes_visited: u64,
        leaves_pruned: u64,
        eliminated_branches: u64,
    },
    SubSkeleton {
        json_bytes: Vec<u8>,
        sha256: String,
        children: Vec<PendingShard>,
        nodes_visited: u64,
        leaves_pruned: u64,
        eliminated_branches: u64,
    },
}

/// Builds and atomically writes `root.json`, returning the initial frontier of pending shards.
pub fn build_initial_skeleton_shards(
    bound: Uint,
    out_dir: &Path,
    shard_depth: usize,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
    emit_progress: bool,
) -> Result<InitialSkeletonResult, ProofTreeError> {
    let dir = crate::proof_tree_io::preflight_proof_tree_bundle_dir(out_dir).map_err(|e| {
        ProofTreeError::IoError {
            message: format!(
                "failed to prepare bundle directory '{}': {}",
                out_dir.display(),
                e
            ),
        }
    })?;

    let mut skeleton_ctx = ProofTreeBuildCtx::new(shutdown_flag, emit_progress);
    let mut next_shard_idx = 0usize;
    let mut pending_shards = Vec::new();
    let skeleton_tree = build_skeleton_node(
        &CertBranchState::root(),
        bound,
        0,
        shard_depth,
        &mut next_shard_idx,
        &mut pending_shards,
        &mut skeleton_ctx,
    )?;

    let bound_str = bound.to_string();
    let root_cert = ProofTreeCertificate {
        bound: bound_str,
        tree: skeleton_tree,
    };
    let root_path = dir.join("root.json");
    let root_sha256 = crate::proof_tree_io::write_json_atomic_with_sha256(&root_path, &root_cert)
        .map_err(|e| ProofTreeError::IoError {
        message: format!("failed to write '{}': {}", root_path.display(), e),
    })?;

    Ok(InitialSkeletonResult {
        root_sha256,
        pending_shards,
        nodes_visited: skeleton_ctx.nodes_visited,
        leaves_pruned: skeleton_ctx.leaves_pruned,
        eliminated_branches: skeleton_ctx.eliminated_branches,
    })
}

fn serialize_shard_compact_with_sha256(
    shard_file: &ProofTreeShardFile,
) -> Result<(Vec<u8>, String), ProofTreeError> {
    let mut bytes = serde_json::to_vec(shard_file).map_err(|e| ProofTreeError::IoError {
        message: format!("failed to serialize shard '{}': {}", shard_file.shard_id, e),
    })?;
    bytes.push(b'\n');
    let sha256 = hex::encode(Sha256::digest(&bytes));
    Ok((bytes, sha256))
}

/// Builds a single adaptive shard unit for `(shard_id, state)` under `config`.
///
/// First attempts to solve the subtree within `(config.max_shard_nodes, config.max_shard_bytes)`.
/// If the node or serialized byte budget is exceeded, automatically splits the hot subtree
/// into a nested sub-skeleton shard whose child `ShardRef` IDs are deterministically prefixed
/// by `shard_id`.
pub fn build_adaptive_shard_unit(
    shard_id: &str,
    state: &CertBranchState,
    bound: Uint,
    config: AdaptiveShardConfig,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
) -> Result<AdaptiveShardOutcome, ProofTreeError> {
    let bound_str = bound.to_string();
    let expected_ctx = state.to_cert_branch_ctx();

    let node_budget = (config.max_shard_nodes > 0).then_some(config.max_shard_nodes);
    let byte_budget = (config.max_shard_bytes > 0).then_some(config.max_shard_bytes);
    let mut local_ctx =
        ProofTreeBuildCtx::with_budgets(shutdown_flag, false, node_budget, byte_budget);

    match build_proof_tree_node(state, bound, &mut local_ctx) {
        Ok(subtree) => {
            let shard_file = ProofTreeShardFile {
                shard_id: shard_id.to_string(),
                bound: bound_str.clone(),
                ctx: expected_ctx.clone(),
                tree: subtree,
            };
            let (json_bytes, sha256) = serialize_shard_compact_with_sha256(&shard_file)?;
            if config.max_shard_bytes == 0 || (json_bytes.len() as u64) <= config.max_shard_bytes {
                return Ok(AdaptiveShardOutcome::LeafShard {
                    json_bytes,
                    sha256,
                    nodes_visited: local_ctx.nodes_visited,
                    leaves_pruned: local_ctx.leaves_pruned,
                    eliminated_branches: local_ctx.eliminated_branches,
                });
            }
            // Serialized size exceeded byte ceiling; fall through to sub-skeleton split.
        }
        Err(ProofTreeError::ShardBudgetExceeded { .. }) => {
            // Node or estimated byte budget exceeded; fall through to sub-skeleton split.
        }
        Err(e) => return Err(e),
    }

    let step = config.split_depth_step.max(1);
    let mut sub_ctx = ProofTreeBuildCtx::new(shutdown_flag, false);
    let mut next_child_idx = 0usize;
    let mut children = Vec::new();
    let sub_skeleton = build_skeleton_node_with_prefix(
        state,
        bound,
        0,
        step,
        Some(shard_id),
        &mut next_child_idx,
        &mut children,
        &mut sub_ctx,
    )?;

    let shard_file = ProofTreeShardFile {
        shard_id: shard_id.to_string(),
        bound: bound_str,
        ctx: expected_ctx,
        tree: sub_skeleton,
    };
    let (json_bytes, sha256) = serialize_shard_compact_with_sha256(&shard_file)?;
    if children.is_empty() {
        Ok(AdaptiveShardOutcome::LeafShard {
            json_bytes,
            sha256,
            nodes_visited: sub_ctx.nodes_visited,
            leaves_pruned: sub_ctx.leaves_pruned,
            eliminated_branches: sub_ctx.eliminated_branches,
        })
    } else {
        Ok(AdaptiveShardOutcome::SubSkeleton {
            json_bytes,
            sha256,
            children,
            nodes_visited: sub_ctx.nodes_visited,
            leaves_pruned: sub_ctx.leaves_pruned,
            eliminated_branches: sub_ctx.eliminated_branches,
        })
    }
}

/// Computes bottom-up topological `level` values for every shard in an adaptive bundle:
/// leaf shards get `level = 0`, and sub-skeleton shards get `1 + max(child.level)`.
pub fn compute_shard_levels(children_map: &HashMap<String, Vec<String>>) -> HashMap<String, u32> {
    fn dfs(
        shard_id: &str,
        children_map: &HashMap<String, Vec<String>>,
        memo: &mut HashMap<String, u32>,
    ) -> u32 {
        if let Some(&lvl) = memo.get(shard_id) {
            return lvl;
        }
        let lvl = match children_map.get(shard_id) {
            Some(kids) if !kids.is_empty() => kids
                .iter()
                .map(|c| dfs(c, children_map, memo))
                .max()
                .unwrap_or(0)
                .saturating_add(1),
            _ => 0,
        };
        memo.insert(shard_id.to_string(), lvl);
        lvl
    }

    let mut memo = HashMap::with_capacity(children_map.len());
    for shard_id in children_map.keys() {
        dfs(shard_id, children_map, &mut memo);
    }
    memo
}

#[derive(Serialize, Deserialize, Clone, Debug)]
struct LocalBundlePendingEntry {
    shard_id: String,
    rel_file: String,
    expected_ctx: CertBranchCtx,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
struct LocalBundleCompletedEntry {
    shard_id: String,
    rel_file: String,
    sha256: String,
    expected_ctx: CertBranchCtx,
    children_ids: Vec<String>,
    nodes_visited: u64,
    leaves_pruned: u64,
    eliminated_branches: u64,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
struct LocalBundleCheckpoint {
    bound: String,
    root_sha256: String,
    config: AdaptiveShardConfig,
    skeleton_nodes: u64,
    skeleton_leaves: u64,
    skeleton_eliminated: u64,
    pending: Vec<LocalBundlePendingEntry>,
    completed: BTreeMap<String, LocalBundleCompletedEntry>,
}

const LOCAL_BUNDLE_CHECKPOINT_FILE: &str = ".bundle_checkpoint.json";

/// Deterministically emits an adaptive, budget-bounded, resumable sharded proof-tree
/// certificate bundle into `out_dir`. Hot subtrees exceeding `config.max_shard_nodes` or
/// `config.max_shard_bytes` are automatically split into nested sub-skeleton shards with
/// strictly decreasing topological `level`s verified by Lean 4's `checkShardedCert_sound`.
pub fn emit_adaptive_sharded_proof_tree_bundle(
    bound: Uint,
    out_dir: &Path,
    config: AdaptiveShardConfig,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
    emit_progress: bool,
) -> Result<ShardedBundleSummary, ProofTreeError> {
    let dir = crate::proof_tree_io::preflight_proof_tree_bundle_dir(out_dir).map_err(|e| {
        ProofTreeError::IoError {
            message: format!(
                "failed to prepare bundle directory '{}': {}",
                out_dir.display(),
                e
            ),
        }
    })?;

    let bound_str = bound.to_string();
    let checkpoint_path = dir.join(LOCAL_BUNDLE_CHECKPOINT_FILE);

    let mut ckpt = if checkpoint_path.exists() {
        let raw =
            std::fs::read_to_string(&checkpoint_path).map_err(|e| ProofTreeError::IoError {
                message: format!("failed to read '{}': {}", checkpoint_path.display(), e),
            })?;
        let loaded: LocalBundleCheckpoint =
            serde_json::from_str(&raw).map_err(|e| ProofTreeError::IoError {
                message: format!("failed to parse '{}': {}", checkpoint_path.display(), e),
            })?;
        if loaded.bound != bound_str {
            return Err(ProofTreeError::IoError {
                message: format!(
                    "checkpoint bound '{}' does not match requested bound '{}'",
                    loaded.bound, bound_str
                ),
            });
        }
        if emit_progress {
            eprintln!(
                "[proof-tree-bundle] resumed adaptive checkpoint (completed={}, pending={})",
                loaded.completed.len(),
                loaded.pending.len()
            );
        }
        loaded
    } else {
        let init = build_initial_skeleton_shards(
            bound,
            &dir,
            config.initial_shard_depth,
            shutdown_flag,
            emit_progress,
        )?;
        if emit_progress {
            eprintln!(
                "[proof-tree-bundle] skeleton written (initial_shards={}, root_sha256={})",
                init.pending_shards.len(),
                init.root_sha256
            );
        }
        let pending = init
            .pending_shards
            .into_iter()
            .map(|p| LocalBundlePendingEntry {
                shard_id: p.shard_id,
                rel_file: p.rel_file,
                expected_ctx: p.state.to_cert_branch_ctx(),
            })
            .collect();
        let initial_ckpt = LocalBundleCheckpoint {
            bound: bound_str.clone(),
            root_sha256: init.root_sha256,
            config,
            skeleton_nodes: init.nodes_visited,
            skeleton_leaves: init.leaves_pruned,
            skeleton_eliminated: init.eliminated_branches,
            pending,
            completed: BTreeMap::new(),
        };
        let _ =
            crate::proof_tree_io::write_json_atomic_with_sha256(&checkpoint_path, &initial_ckpt)
                .map_err(|e| ProofTreeError::IoError {
                    message: format!("failed to write '{}': {}", checkpoint_path.display(), e),
                })?;
        initial_ckpt
    };

    let _witness_guard = crate::math::factorization::CompositenessWitnessRecordingGuard::disable();

    while !ckpt.pending.is_empty() {
        if let Some(flag) = shutdown_flag {
            if flag.load(std::sync::atomic::Ordering::Relaxed) {
                let _ =
                    crate::proof_tree_io::write_json_atomic_with_sha256(&checkpoint_path, &ckpt);
                return Err(ProofTreeError::Interrupted {
                    nodes_visited: ckpt.skeleton_nodes,
                    leaves_pruned: ckpt.skeleton_leaves,
                });
            }
        }

        let wave: Vec<LocalBundlePendingEntry> = ckpt
            .pending
            .drain(..)
            .filter(|entry| !ckpt.completed.contains_key(&entry.shard_id))
            .collect();
        if wave.is_empty() {
            break;
        }

        let wave_results: Vec<(LocalBundleCompletedEntry, Vec<LocalBundlePendingEntry>)> = wave
            .par_iter()
            .map(|entry| {
                let state = CertBranchState::from_cert_branch_ctx(&entry.expected_ctx)?;
                let outcome = build_adaptive_shard_unit(
                    &entry.shard_id,
                    &state,
                    bound,
                    config,
                    shutdown_flag,
                )?;
                let shard_path = dir.join(&entry.rel_file);
                match outcome {
                    AdaptiveShardOutcome::LeafShard {
                        json_bytes,
                        sha256,
                        nodes_visited,
                        leaves_pruned,
                        eliminated_branches,
                    } => {
                        let written_sha = crate::proof_tree_io::write_raw_shard_bytes_atomic(
                            &shard_path,
                            &json_bytes,
                        )
                        .map_err(|e| ProofTreeError::IoError {
                            message: format!("failed to write '{}': {}", shard_path.display(), e),
                        })?;
                        debug_assert_eq!(written_sha, sha256);
                        Ok((
                            LocalBundleCompletedEntry {
                                shard_id: entry.shard_id.clone(),
                                rel_file: entry.rel_file.clone(),
                                sha256: written_sha,
                                expected_ctx: entry.expected_ctx.clone(),
                                children_ids: Vec::new(),
                                nodes_visited,
                                leaves_pruned,
                                eliminated_branches,
                            },
                            Vec::new(),
                        ))
                    }
                    AdaptiveShardOutcome::SubSkeleton {
                        json_bytes,
                        sha256,
                        children,
                        nodes_visited,
                        leaves_pruned,
                        eliminated_branches,
                    } => {
                        let written_sha = crate::proof_tree_io::write_raw_shard_bytes_atomic(
                            &shard_path,
                            &json_bytes,
                        )
                        .map_err(|e| ProofTreeError::IoError {
                            message: format!("failed to write '{}': {}", shard_path.display(), e),
                        })?;
                        debug_assert_eq!(written_sha, sha256);
                        let mut children_ids = Vec::with_capacity(children.len());
                        let mut child_entries = Vec::with_capacity(children.len());
                        for child in children {
                            children_ids.push(child.shard_id.clone());
                            child_entries.push(LocalBundlePendingEntry {
                                shard_id: child.shard_id,
                                rel_file: child.rel_file,
                                expected_ctx: child.state.to_cert_branch_ctx(),
                            });
                        }
                        Ok((
                            LocalBundleCompletedEntry {
                                shard_id: entry.shard_id.clone(),
                                rel_file: entry.rel_file.clone(),
                                sha256: written_sha,
                                expected_ctx: entry.expected_ctx.clone(),
                                children_ids,
                                nodes_visited,
                                leaves_pruned,
                                eliminated_branches,
                            },
                            child_entries,
                        ))
                    }
                }
            })
            .collect::<Result<Vec<_>, ProofTreeError>>()?;

        for (done, child_entries) in wave_results {
            ckpt.completed.insert(done.shard_id.clone(), done);
            ckpt.pending.extend(child_entries);
        }

        let _ = crate::proof_tree_io::write_json_atomic_with_sha256(&checkpoint_path, &ckpt)
            .map_err(|e| ProofTreeError::IoError {
                message: format!("failed to write '{}': {}", checkpoint_path.display(), e),
            })?;

        if emit_progress {
            eprintln!(
                "[proof-tree-bundle] wave complete (completed={}, pending={})",
                ckpt.completed.len(),
                ckpt.pending.len()
            );
        }
    }

    let shards_dir = dir.join("shards");
    crate::proof_tree_io::sync_directory(&shards_dir).map_err(|e| ProofTreeError::IoError {
        message: format!("failed to sync '{}': {}", shards_dir.display(), e),
    })?;

    let children_map: HashMap<String, Vec<String>> = ckpt
        .completed
        .iter()
        .map(|(k, v)| (k.clone(), v.children_ids.clone()))
        .collect();
    let levels = compute_shard_levels(&children_map);

    let mut total_nodes = ckpt.skeleton_nodes;
    let mut total_leaves = ckpt.skeleton_leaves;
    let mut eliminated_branches = ckpt.skeleton_eliminated;
    let mut max_level = 0u32;
    let mut sub_skeleton_shards = 0usize;
    let mut shard_specs = Vec::with_capacity(ckpt.completed.len());

    for entry in ckpt.completed.values() {
        let level = *levels.get(&entry.shard_id).unwrap_or(&0);
        if level > max_level {
            max_level = level;
        }
        if level > 0 {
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

    let manifest = ProofTreeBundleManifest {
        bound: bound_str.clone(),
        root_file: "root.json".to_string(),
        root_sha256: ckpt.root_sha256.clone(),
        shards: shard_specs,
    };
    let manifest_path = dir.join("bundle_manifest.json");
    let manifest_sha256 =
        crate::proof_tree_io::write_json_atomic_with_sha256(&manifest_path, &manifest).map_err(
            |e| ProofTreeError::IoError {
                message: format!("failed to write '{}': {}", manifest_path.display(), e),
            },
        )?;
    let _ = std::fs::remove_file(&checkpoint_path);
    crate::proof_tree_io::sync_directory(&dir).map_err(|e| ProofTreeError::IoError {
        message: format!("failed to sync '{}': {}", dir.display(), e),
    })?;

    Ok(ShardedBundleSummary {
        bound: bound_str,
        shard_count: manifest.shards.len(),
        max_level,
        sub_skeleton_shards,
        total_nodes,
        total_leaves,
        eliminated_branches,
        manifest_path,
        root_sha256: ckpt.root_sha256,
        manifest_sha256,
    })
}

/// Deterministically emits a SHA-256-indexed sharded proof-tree certificate bundle
/// into `out_dir` (`root.json`, `shards/shard_XXXXXX.json`, `bundle_manifest.json`)
/// using Rayon parallelism across independent shards and atomic file staging.
/// Legacy fixed-depth sharded proof-tree bundle emitter (retained for unit tests).
#[cfg(test)]
pub fn emit_sharded_proof_tree_bundle(
    bound: Uint,
    out_dir: &Path,
    shard_depth: usize,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
    emit_progress: bool,
) -> Result<ShardedBundleSummary, ProofTreeError> {
    let init =
        build_initial_skeleton_shards(bound, out_dir, shard_depth, shutdown_flag, emit_progress)?;
    let dir = out_dir.to_path_buf();
    let bound_str = bound.to_string();

    if emit_progress {
        eprintln!(
            "[proof-tree-bundle] skeleton written (shards={}, root_sha256={})",
            init.pending_shards.len(),
            init.root_sha256
        );
    }

    // Build and write each shard in parallel; Rayon preserves the deterministic
    // order of `pending_shards` in the collected results.
    let _witness_guard = crate::math::factorization::CompositenessWitnessRecordingGuard::disable();
    let shard_outputs: Vec<(ProofTreeShardSpec, u64, u64, u64)> = init
        .pending_shards
        .par_iter()
        .map(|pending| {
            let mut local_ctx = ProofTreeBuildCtx::new(shutdown_flag, false);
            let subtree = build_proof_tree_node(&pending.state, bound, &mut local_ctx)?;
            let expected_ctx = pending.state.to_cert_branch_ctx();
            let shard_file = ProofTreeShardFile {
                shard_id: pending.shard_id.clone(),
                bound: bound_str.clone(),
                ctx: expected_ctx.clone(),
                tree: subtree,
            };
            let shard_path = dir.join(&pending.rel_file);
            let sha256 =
                crate::proof_tree_io::write_shard_json_atomic_with_sha256(&shard_path, &shard_file)
                    .map_err(|e| ProofTreeError::IoError {
                        message: format!("failed to write '{}': {}", shard_path.display(), e),
                    })?;
            Ok((
                ProofTreeShardSpec {
                    shard_id: pending.shard_id.clone(),
                    file: pending.rel_file.clone(),
                    sha256,
                    expected_ctx,
                    level: 0,
                },
                local_ctx.nodes_visited,
                local_ctx.leaves_pruned,
                local_ctx.eliminated_branches,
            ))
        })
        .collect::<Result<Vec<_>, ProofTreeError>>()?;

    let shards_dir = dir.join("shards");
    crate::proof_tree_io::sync_directory(&shards_dir).map_err(|e| ProofTreeError::IoError {
        message: format!("failed to sync '{}': {}", shards_dir.display(), e),
    })?;

    let mut total_nodes = init.nodes_visited;
    let mut total_leaves = init.leaves_pruned;
    let mut eliminated_branches = init.eliminated_branches;
    let mut shard_specs = Vec::with_capacity(shard_outputs.len());
    for (spec, nodes, leaves, eliminated) in shard_outputs {
        total_nodes = total_nodes.saturating_add(nodes);
        total_leaves = total_leaves.saturating_add(leaves);
        eliminated_branches = eliminated_branches.saturating_add(eliminated);
        shard_specs.push(spec);
    }

    let manifest = ProofTreeBundleManifest {
        bound: bound_str.clone(),
        root_file: "root.json".to_string(),
        root_sha256: init.root_sha256.clone(),
        shards: shard_specs,
    };
    let manifest_path = dir.join("bundle_manifest.json");
    let manifest_sha256 =
        crate::proof_tree_io::write_json_atomic_with_sha256(&manifest_path, &manifest).map_err(
            |e| ProofTreeError::IoError {
                message: format!("failed to write '{}': {}", manifest_path.display(), e),
            },
        )?;
    crate::proof_tree_io::sync_directory(&dir).map_err(|e| ProofTreeError::IoError {
        message: format!("failed to sync '{}': {}", dir.display(), e),
    })?;

    Ok(ShardedBundleSummary {
        bound: bound_str,
        shard_count: manifest.shards.len(),
        max_level: 0,
        sub_skeleton_shards: 0,
        total_nodes,
        total_leaves,
        eliminated_branches,
        manifest_path,
        root_sha256: init.root_sha256,
        manifest_sha256,
    })
}

/// Deterministically emits a standalone proof-tree certificate certifying that
/// no quasiperfect number exists for `N <= bound`, using strictly sound split
/// and leaf rules accepted by Lean 4's `UALBF.Certificate.checkCert`, with
/// cooperative cancellation and optional throttled progress logging to `stderr`.
pub fn emit_bounded_proof_tree_checked(
    bound: u128,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
    emit_progress: bool,
) -> Result<crate::proof_tree_io::ProofTreeCertificate, ProofTreeError> {
    let mut ctx = ProofTreeBuildCtx::new(shutdown_flag, emit_progress);
    let tree = build_proof_tree_node(&CertBranchState::root(), Uint::from_u128(bound), &mut ctx)?;
    Ok(crate::proof_tree_io::ProofTreeCertificate {
        bound: bound.to_string(),
        tree,
    })
}

/// Deterministically emits a standalone proof-tree certificate certifying that
/// no quasiperfect number exists for `N <= bound`, using strictly sound split
/// and leaf rules accepted by Lean 4's `UALBF.Certificate.checkCert`.
#[cfg_attr(not(test), allow(dead_code))]
pub fn emit_bounded_proof_tree(bound: u128) -> crate::proof_tree_io::ProofTreeCertificate {
    emit_bounded_proof_tree_checked(bound, None, false)
        .expect("bounded proof-tree emission failed unexpectedly")
}
