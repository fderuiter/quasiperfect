use super::builder::{build_proof_tree_node, build_skeleton_node};
use super::leaves::ProofTreeBuildCtx;
use super::state::CertBranchState;
use super::ProofTreeError;
use crate::types::{Uint, UintExt};
use rayon::prelude::*;
use std::path::{Path, PathBuf};

/// Summary of a successfully emitted sharded proof-tree bundle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardedBundleSummary {
    pub bound: String,
    pub shard_count: usize,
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

/// Deterministically emits a SHA-256-indexed sharded proof-tree certificate bundle
/// into `out_dir` (`root.json`, `shards/shard_XXXXXX.json`, `bundle_manifest.json`)
/// using Rayon parallelism across independent shards and atomic file staging.
pub fn emit_sharded_proof_tree_bundle(
    bound: Uint,
    out_dir: &Path,
    shard_depth: usize,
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
    let root_cert = crate::proof_tree_io::ProofTreeCertificate {
        bound: bound_str.clone(),
        tree: skeleton_tree,
    };
    let root_path = dir.join("root.json");
    let root_sha256 = crate::proof_tree_io::write_json_atomic_with_sha256(&root_path, &root_cert)
        .map_err(|e| ProofTreeError::IoError {
        message: format!("failed to write '{}': {}", root_path.display(), e),
    })?;

    if emit_progress {
        eprintln!(
            "[proof-tree-bundle] skeleton written (shards={}, root_sha256={})",
            pending_shards.len(),
            root_sha256
        );
    }

    // Build and write each shard in parallel; Rayon preserves the deterministic
    // order of `pending_shards` in the collected results.
    let _witness_guard = crate::math::factorization::CompositenessWitnessRecordingGuard::disable();
    let shard_outputs: Vec<(crate::proof_tree_io::ProofTreeShardSpec, u64, u64, u64)> =
        pending_shards
            .par_iter()
            .map(|pending| {
                let mut local_ctx = ProofTreeBuildCtx::new(shutdown_flag, false);
                let subtree = build_proof_tree_node(&pending.state, bound, &mut local_ctx)?;
                let expected_ctx = pending.state.to_cert_branch_ctx();
                let shard_file = crate::proof_tree_io::ProofTreeShardFile {
                    shard_id: pending.shard_id.clone(),
                    bound: bound_str.clone(),
                    ctx: expected_ctx.clone(),
                    tree: subtree,
                };
                let shard_path = dir.join(&pending.rel_file);
                let sha256 = crate::proof_tree_io::write_shard_json_atomic_with_sha256(
                    &shard_path,
                    &shard_file,
                )
                .map_err(|e| ProofTreeError::IoError {
                    message: format!("failed to write '{}': {}", shard_path.display(), e),
                })?;
                Ok((
                    crate::proof_tree_io::ProofTreeShardSpec {
                        shard_id: pending.shard_id.clone(),
                        file: pending.rel_file.clone(),
                        sha256,
                        expected_ctx,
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

    let mut total_nodes = skeleton_ctx.nodes_visited;
    let mut total_leaves = skeleton_ctx.leaves_pruned;
    let mut eliminated_branches = skeleton_ctx.eliminated_branches;
    let mut shard_specs = Vec::with_capacity(shard_outputs.len());
    for (spec, nodes, leaves, eliminated) in shard_outputs {
        total_nodes = total_nodes.saturating_add(nodes);
        total_leaves = total_leaves.saturating_add(leaves);
        eliminated_branches = eliminated_branches.saturating_add(eliminated);
        shard_specs.push(spec);
    }

    let manifest = crate::proof_tree_io::ProofTreeBundleManifest {
        bound: bound_str.clone(),
        root_file: "root.json".to_string(),
        root_sha256: root_sha256.clone(),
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
        total_nodes,
        total_leaves,
        eliminated_branches,
        manifest_path,
        root_sha256,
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
