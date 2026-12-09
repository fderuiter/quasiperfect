//! Public sharded omega certificate emission orchestrating Rayon solving, frontier checkpointing,
//! single-pass parallel verification, Lean 4 rendering, and atomic SHA-256-indexed bundle I/O.

use super::config::{
    OmegaBundleManifest, OmegaCertError, OmegaCertSummary, OmegaSearchConfig,
    OmegaShardManifestEntry,
};
use super::lean_render::{
    infer_omega_lean_namespace, render_omega_assembly_module, render_omega_shard_module,
};
use super::model::AbundancyState;
use super::prime_table::OmegaPrimeTable;
use super::search::build_omega_cert;
use super::sharding::{
    assign_uniform_fuels, build_skeleton, pack_into_shards, skeleton_fuel,
    split_oversized_skeleton, PendingSubCert, SolvedSubCert,
};
use super::verifier::verify_cert;
use super::{MAX_SUPPORTED_OMEGA, OMEGA_CHECKPOINT_DIR_NAME};
use crate::proof_tree_io::{write_json_atomic_with_sha256, write_text_atomic_with_sha256};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn write_text_atomic(path: &Path, content: &str) -> Result<(), OmegaCertError> {
    write_text_atomic_with_sha256(path, content)
        .map(|_| ())
        .map_err(|e| {
            OmegaCertError::IoError(format!("failed to write '{}': {}", path.display(), e))
        })
}

// ---------------------------------------------------------------------------
// Incremental Frontier Checkpointing
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct OmegaCheckpointMeta {
    schema_version: u32,
    config_digest: String,
    omega_max: usize,
    div3: bool,
    shard_depth: usize,
    max_exp: u32,
    max_branch_primes: usize,
    frontier_count: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct FrontierCheckpointFile {
    schema_version: u32,
    config_digest: String,
    frontier_id: usize,
    subcert_sha256: String,
    subcert_json: String,
}

fn frontier_checkpoint_path(ckpt_dir: &Path, frontier_id: usize) -> PathBuf {
    ckpt_dir.join(format!("frontier_{:06}.json", frontier_id))
}

fn ensure_checkpoint_meta(
    ckpt_dir: &Path,
    cfg: &OmegaSearchConfig,
    config_digest: &str,
    frontier_count: usize,
) -> Result<(), OmegaCertError> {
    std::fs::create_dir_all(ckpt_dir).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to create checkpoint directory '{}': {}",
            ckpt_dir.display(),
            e
        ))
    })?;
    let meta_path = ckpt_dir.join("meta.json");
    let expected = OmegaCheckpointMeta {
        schema_version: 1,
        config_digest: config_digest.to_string(),
        omega_max: cfg.omega_max,
        div3: cfg.div3,
        shard_depth: cfg.shard_depth,
        max_exp: cfg.max_exp,
        max_branch_primes: cfg.max_branch_primes,
        frontier_count,
    };
    if meta_path.exists() {
        let raw = std::fs::read_to_string(&meta_path).map_err(|e| {
            OmegaCertError::IoError(format!(
                "failed to read checkpoint metadata '{}': {}",
                meta_path.display(),
                e
            ))
        })?;
        let existing: OmegaCheckpointMeta = serde_json::from_str(&raw).map_err(|e| {
            OmegaCertError::InvalidConfig(format!(
                "corrupt checkpoint metadata '{}': {}",
                meta_path.display(),
                e
            ))
        })?;
        if existing.config_digest != expected.config_digest
            || existing.frontier_count != expected.frontier_count
        {
            return Err(OmegaCertError::InvalidConfig(format!(
                "checkpoint config mismatch in '{}': existing checkpoint has omega_max={}, div3={}, shard_depth={}, max_exp={}, max_branch_primes={}, frontier_count={} (digest={}), but current run has omega_max={}, div3={}, shard_depth={}, max_exp={}, max_branch_primes={}, frontier_count={} (digest={}); remove '{}' to start fresh",
                ckpt_dir.display(),
                existing.omega_max,
                existing.div3,
                existing.shard_depth,
                existing.max_exp,
                existing.max_branch_primes,
                existing.frontier_count,
                existing.config_digest,
                expected.omega_max,
                expected.div3,
                expected.shard_depth,
                expected.max_exp,
                expected.max_branch_primes,
                expected.frontier_count,
                expected.config_digest,
                ckpt_dir.display(),
            )));
        }
        Ok(())
    } else {
        let json = serde_json::to_string(&expected).map_err(|e| {
            OmegaCertError::IoError(format!("failed to serialize checkpoint metadata: {}", e))
        })?;
        write_text_atomic(&meta_path, &json)
    }
}

pub(crate) fn write_frontier_checkpoint(
    ckpt_dir: &Path,
    config_digest: &str,
    subcert: &SolvedSubCert,
) -> Result<(), OmegaCertError> {
    let subcert_json = serde_json::to_string(subcert).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to serialize frontier {} checkpoint: {}",
            subcert.id, e
        ))
    })?;
    let subcert_sha256 = sha256_hex(subcert_json.as_bytes());
    let wrapper = FrontierCheckpointFile {
        schema_version: 1,
        config_digest: config_digest.to_string(),
        frontier_id: subcert.id,
        subcert_sha256,
        subcert_json,
    };
    let content = serde_json::to_string(&wrapper).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to serialize frontier {} checkpoint envelope: {}",
            subcert.id, e
        ))
    })?;
    let path = frontier_checkpoint_path(ckpt_dir, subcert.id);
    write_text_atomic(&path, &content)
}

fn verify_frontier_checkpoint_file(
    path: &Path,
    expected_digest: &str,
    expected_id: usize,
) -> Result<FrontierCheckpointFile, OmegaCertError> {
    let raw = std::fs::read_to_string(path).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to read frontier checkpoint '{}': {}",
            path.display(),
            e
        ))
    })?;
    let ckpt: FrontierCheckpointFile = serde_json::from_str(&raw).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to parse frontier checkpoint '{}': {}",
            path.display(),
            e
        ))
    })?;
    if ckpt.config_digest != expected_digest {
        return Err(OmegaCertError::InvalidConfig(format!(
            "frontier checkpoint '{}' config digest mismatch (found {}, expected {})",
            path.display(),
            ckpt.config_digest,
            expected_digest
        )));
    }
    if ckpt.frontier_id != expected_id {
        return Err(OmegaCertError::InvalidConfig(format!(
            "frontier checkpoint '{}' frontier_id mismatch (found {}, expected {})",
            path.display(),
            ckpt.frontier_id,
            expected_id
        )));
    }
    let actual_sha = sha256_hex(ckpt.subcert_json.as_bytes());
    if actual_sha != ckpt.subcert_sha256 {
        return Err(OmegaCertError::IoError(format!(
            "frontier checkpoint '{}' SHA-256 mismatch (found {}, expected {})",
            path.display(),
            actual_sha,
            ckpt.subcert_sha256
        )));
    }
    Ok(ckpt)
}

fn load_frontier_checkpoint(
    ckpt_dir: &Path,
    expected_digest: &str,
    frontier_id: usize,
) -> Result<SolvedSubCert, OmegaCertError> {
    let path = frontier_checkpoint_path(ckpt_dir, frontier_id);
    let ckpt = verify_frontier_checkpoint_file(&path, expected_digest, frontier_id)?;
    serde_json::from_str(&ckpt.subcert_json).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to deserialize frontier {} subcert from '{}': {}",
            frontier_id,
            path.display(),
            e
        ))
    })
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct EmitOmegaStats {
    pub frontier_total: usize,
    pub resumed_frontiers: usize,
    pub solved_frontiers: usize,
    pub verify_calls: usize,
}

/// Exhaustively explores `(3 ∣ N, ω(N) ≤ k)` (or `gcd(N, 3) = 1, ω(N) ≤ k`) and emits:
/// - Zero-Mathlib sharded Lean 4 certificate modules (`<Prefix>Shard<i>.lean`)
/// - Compositional Lean 4 assembly module (`<Prefix>.lean`)
/// - Optional SHA-256-indexed JSON bundle (`manifest.json` + `shards/shard_XXXXXX.json`)
pub fn emit_omega_sharded_cert(
    cfg: &OmegaSearchConfig,
    out_dir: &Path,
    shutdown_flag: Option<&AtomicBool>,
    emit_progress: bool,
) -> Result<OmegaCertSummary, OmegaCertError> {
    emit_omega_sharded_cert_with_stats(cfg, out_dir, shutdown_flag, emit_progress)
        .map(|(summary, _)| summary)
}

pub(crate) fn emit_omega_sharded_cert_with_stats(
    cfg: &OmegaSearchConfig,
    out_dir: &Path,
    shutdown_flag: Option<&AtomicBool>,
    emit_progress: bool,
) -> Result<(OmegaCertSummary, EmitOmegaStats), OmegaCertError> {
    if cfg.omega_max == 0 || cfg.omega_max > MAX_SUPPORTED_OMEGA {
        return Err(OmegaCertError::InvalidConfig(format!(
            "omega_max must be in 1..={}, got {}",
            MAX_SUPPORTED_OMEGA, cfg.omega_max
        )));
    }
    if cfg.max_shard_nodes == 0 {
        return Err(OmegaCertError::InvalidConfig(
            "max_shard_nodes must be >= 1".to_string(),
        ));
    }

    std::fs::create_dir_all(out_dir).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to create output directory '{}': {}",
            out_dir.display(),
            e
        ))
    })?;

    let table = OmegaPrimeTable::new();
    let (init_es, init_last_p, init_rem) = cfg.initial_state();
    let init_state = AbundancyState::from_entries(&init_es);
    let namespace = infer_omega_lean_namespace(out_dir);
    let module_prefix = cfg.resolved_module_prefix();

    let mut pending = Vec::new();
    let raw_skel = build_skeleton(
        &init_es,
        &init_state,
        init_last_p,
        init_rem,
        0,
        cfg,
        &table,
        &mut pending,
    );

    let config_digest = cfg.checkpoint_fingerprint();
    let ckpt_dir = out_dir.join(OMEGA_CHECKPOINT_DIR_NAME);
    ensure_checkpoint_meta(&ckpt_dir, cfg, &config_digest, pending.len())?;

    // Inspect existing checkpoint files and solve only missing frontier IDs.
    // Completed frontier ASTs are written atomically to disk and dropped from RAM until final packing.
    let mut missing: Vec<&PendingSubCert> = Vec::with_capacity(pending.len());
    let mut resumed_frontiers = 0usize;
    for p in &pending {
        let ckpt_path = frontier_checkpoint_path(&ckpt_dir, p.id);
        if ckpt_path.exists() {
            let _ = verify_frontier_checkpoint_file(&ckpt_path, &config_digest, p.id)?;
            resumed_frontiers += 1;
        } else {
            missing.push(p);
        }
    }

    if emit_progress {
        eprintln!(
            "[omega-cert] skeleton built for {}omega <= {} (frontier={}, resumed={}, remaining={}, prefix={}, namespace={})",
            if cfg.div3 {
                "3 | N, "
            } else {
                "gcd(N, 3) = 1, "
            },
            cfg.omega_max,
            pending.len(),
            resumed_frontiers,
            missing.len(),
            module_prefix,
            namespace
        );
    }

    let solved_frontiers = AtomicUsize::new(0);
    missing.par_iter().try_for_each(|p| {
        if shutdown_flag.is_some_and(|f| f.load(Ordering::Relaxed)) {
            return Err(OmegaCertError::Interrupted);
        }
        if emit_progress {
            eprintln!(
                "[omega-cert] solving frontier {}/{}: last_p={}, rem={}, es={:?}",
                p.id + 1,
                pending.len(),
                p.last_p,
                p.rem,
                p.es.iter().map(|x| (x.p, x.e, x.fixed)).collect::<Vec<_>>()
            );
        }
        let cert = build_omega_cert(&p.es, p.last_p, p.rem, cfg, &table, shutdown_flag)?;
        let fuel = cert.required_fuel();
        let node_count = cert.node_count();
        let sc = SolvedSubCert {
            id: p.id,
            es: p.es.clone(),
            last_p: p.last_p,
            rem: p.rem,
            fuel,
            node_count,
            cert,
        };
        write_frontier_checkpoint(&ckpt_dir, &config_digest, &sc)?;
        // Drop `sc` immediately so its AST does not stay resident in RAM while other frontiers run.
        drop(sc);
        solved_frontiers.fetch_add(1, Ordering::Relaxed);
        Ok(())
    })?;

    // Reload all verified frontier checkpoints in deterministic frontier ID order for final packing.
    let solved_vec: Vec<SolvedSubCert> = (0..pending.len())
        .into_par_iter()
        .map(|id| load_frontier_checkpoint(&ckpt_dir, &config_digest, id))
        .collect::<Result<Vec<_>, OmegaCertError>>()?;

    let mut solved_slots: Vec<Option<SolvedSubCert>> = solved_vec.into_iter().map(Some).collect();
    let skel = split_oversized_skeleton(raw_skel, &mut solved_slots, cfg.max_shard_nodes);

    // Compute exact uniform root fuel and propagate exact per-leaf fuels
    let min_fuels: Vec<usize> = solved_slots
        .iter()
        .map(|s| s.as_ref().map_or(0, |sc| sc.fuel))
        .collect();
    let root_fuel = skeleton_fuel(&skel, &min_fuels);
    let mut leaf_fuels = vec![0usize; solved_slots.len()];
    assign_uniform_fuels(&skel, root_fuel, &mut leaf_fuels);

    let mut active_subcerts = Vec::new();
    for (id, slot) in solved_slots.into_iter().enumerate() {
        if let Some(mut sc) = slot {
            sc.fuel = leaf_fuels[id].max(sc.fuel);
            active_subcerts.push(sc);
        }
    }

    // Single parallel self-verification pass over all active sub-certificates with final fuels.
    let verify_calls = AtomicUsize::new(0);
    active_subcerts.par_iter().try_for_each(|sc| {
        verify_calls.fetch_add(1, Ordering::Relaxed);
        if !verify_cert(sc.fuel, &sc.cert, &sc.es, sc.last_p, sc.rem) {
            return Err(OmegaCertError::SelfVerificationFailed(format!(
                "subCert_{} failed verify_cert after sharding (fuel={})",
                sc.id, sc.fuel
            )));
        }
        Ok(())
    })?;

    let total_subcerts = active_subcerts.len();
    let total_nodes: usize = active_subcerts.iter().map(|s| s.node_count).sum();
    let shards = pack_into_shards(active_subcerts, cfg.max_shard_nodes);

    let json_shards_dir = out_dir.join("shards");
    if cfg.emit_json_bundle {
        std::fs::create_dir_all(&json_shards_dir).map_err(|e| {
            OmegaCertError::IoError(format!(
                "failed to create JSON shards directory '{}': {}",
                json_shards_dir.display(),
                e
            ))
        })?;
    }

    // Parallelize shard Lean rendering, compact JSON serialization, SHA-256 hashing, and atomic writes,
    // collecting manifest entries in deterministic shard index order.
    let emitted: Vec<(String, PathBuf, OmegaShardManifestEntry)> = shards
        .par_iter()
        .enumerate()
        .map(|(idx, shard_subcerts)| {
            let shard_id = format!("shard_{:06}", idx);
            let shard_mod = format!("{}Shard{}", module_prefix, idx);
            let lean_file = format!("{}.lean", shard_mod);
            let lean_path = out_dir.join(&lean_file);
            let lean_content = render_omega_shard_module(&module_prefix, idx, cfg, shard_subcerts);
            let lean_sha256 =
                write_text_atomic_with_sha256(&lean_path, &lean_content).map_err(|e| {
                    OmegaCertError::IoError(format!(
                        "failed to write '{}': {}",
                        lean_path.display(),
                        e
                    ))
                })?;

            let (json_file, json_sha256) = if cfg.emit_json_bundle {
                let jf = format!("shards/{}.json", shard_id);
                let jp = out_dir.join(&jf);
                let jcontent = serde_json::to_string(shard_subcerts).map_err(|e| {
                    OmegaCertError::IoError(format!("failed to serialize shard JSON: {}", e))
                })?;
                let jhash = write_text_atomic_with_sha256(&jp, &jcontent).map_err(|e| {
                    OmegaCertError::IoError(format!(
                        "failed to write shard JSON '{}': {}",
                        jp.display(),
                        e
                    ))
                })?;
                (Some(jf), Some(jhash))
            } else {
                (None, None)
            };

            let shard_nodes: usize = shard_subcerts.iter().map(|s| s.node_count).sum();
            let entry = OmegaShardManifestEntry {
                shard_id,
                module_name: shard_mod.clone(),
                lean_file,
                lean_sha256,
                json_file,
                json_sha256,
                subcert_count: shard_subcerts.len(),
                node_count: shard_nodes,
            };
            Ok((shard_mod, lean_path, entry))
        })
        .collect::<Result<Vec<_>, OmegaCertError>>()?;

    let mut shard_modules = Vec::with_capacity(emitted.len());
    let mut shard_paths = Vec::with_capacity(emitted.len());
    let mut manifest_entries = Vec::with_capacity(emitted.len());
    for (shard_mod, lean_path, entry) in emitted {
        shard_modules.push(shard_mod);
        shard_paths.push(lean_path);
        manifest_entries.push(entry);
    }

    let assembly_file = format!("{}.lean", module_prefix);
    let assembly_path = out_dir.join(&assembly_file);
    let assembly_content = render_omega_assembly_module(
        &namespace,
        &module_prefix,
        cfg,
        &shard_modules,
        &skel,
        root_fuel,
    );
    let assembly_sha256 = write_text_atomic_with_sha256(&assembly_path, &assembly_content)
        .map_err(|e| {
            OmegaCertError::IoError(format!(
                "failed to write '{}': {}",
                assembly_path.display(),
                e
            ))
        })?;

    let manifest_path = if cfg.emit_json_bundle {
        let manifest = OmegaBundleManifest {
            schema_version: 1,
            verifier_core: "UALBF.QPN.HagisCohenCore".to_string(),
            omega_max: cfg.omega_max,
            div3: cfg.div3,
            namespace: namespace.clone(),
            module_prefix: module_prefix.clone(),
            assembly_file,
            assembly_sha256,
            total_shards: manifest_entries.len(),
            total_subcerts,
            total_nodes,
            root_fuel,
            shards: manifest_entries,
        };
        let mpath = out_dir.join("manifest.json");
        write_json_atomic_with_sha256(&mpath, &manifest).map_err(|e| {
            OmegaCertError::IoError(format!(
                "failed to write bundle manifest '{}': {}",
                mpath.display(),
                e
            ))
        })?;
        Some(mpath)
    } else {
        None
    };

    // Clean up frontier checkpoints only after all final artifacts have been written atomically.
    let _ = std::fs::remove_dir_all(&ckpt_dir);

    let stats = EmitOmegaStats {
        frontier_total: pending.len(),
        resumed_frontiers,
        solved_frontiers: solved_frontiers.load(Ordering::Relaxed),
        verify_calls: verify_calls.load(Ordering::Relaxed),
    };

    Ok((
        OmegaCertSummary {
            omega_max: cfg.omega_max,
            div3: cfg.div3,
            namespace,
            module_prefix,
            shard_count: shard_paths.len(),
            subcert_count: total_subcerts,
            total_nodes,
            root_fuel,
            assembly_path,
            manifest_path,
            shard_paths,
        },
        stats,
    ))
}
