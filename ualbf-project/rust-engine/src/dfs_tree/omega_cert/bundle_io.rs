//! Public sharded omega certificate emission orchestrating Rayon solving, verification,
//! Lean 4 rendering, and atomic SHA-256-indexed bundle I/O.

use super::config::{
    OmegaBundleManifest, OmegaCertError, OmegaCertSummary, OmegaSearchConfig,
    OmegaShardManifestEntry,
};
use super::lean_render::{
    infer_omega_lean_namespace, render_omega_assembly_module, render_omega_shard_module,
};
use super::prime_table::OmegaPrimeTable;
use super::search::build_omega_cert;
use super::sharding::{
    assign_uniform_fuels, build_skeleton, pack_into_shards, skeleton_fuel,
    split_oversized_skeleton, SolvedSubCert,
};
use super::verifier::verify_cert;
use super::MAX_SUPPORTED_OMEGA;
use crate::proof_tree_io::{write_json_atomic_with_sha256, write_text_atomic_with_sha256};
use rayon::prelude::*;
use std::path::Path;
use std::sync::atomic::AtomicBool;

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
    let namespace = infer_omega_lean_namespace(out_dir);
    let module_prefix = cfg.resolved_module_prefix();

    let mut pending = Vec::new();
    let raw_skel = build_skeleton(
        &init_es,
        init_last_p,
        init_rem,
        0,
        cfg,
        &table,
        &mut pending,
    );

    if emit_progress {
        eprintln!(
            "[omega-cert] skeleton built for {}omega <= {} (frontier={}, prefix={}, namespace={})",
            if cfg.div3 {
                "3 | N, "
            } else {
                "gcd(N, 3) = 1, "
            },
            cfg.omega_max,
            pending.len(),
            module_prefix,
            namespace
        );
    }

    // Solve all frontier subtrees in parallel via Rayon
    let solved_vec: Vec<SolvedSubCert> = pending
        .par_iter()
        .map(|p| {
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
            if !verify_cert(fuel, &cert, &p.es, p.last_p, p.rem) {
                return Err(OmegaCertError::SelfVerificationFailed(format!(
                    "frontier subcert {} failed verify_cert (last_p={}, rem={}, fuel={})",
                    p.id, p.last_p, p.rem, fuel
                )));
            }
            Ok(SolvedSubCert {
                id: p.id,
                es: p.es.clone(),
                last_p: p.last_p,
                rem: p.rem,
                fuel,
                node_count,
                cert,
            })
        })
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
            if !verify_cert(sc.fuel, &sc.cert, &sc.es, sc.last_p, sc.rem) {
                return Err(OmegaCertError::SelfVerificationFailed(format!(
                    "subCert_{} failed verify_cert after sharding (fuel={})",
                    sc.id, sc.fuel
                )));
            }
            active_subcerts.push(sc);
        }
    }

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

    let mut shard_modules = Vec::with_capacity(shards.len());
    let mut shard_paths = Vec::with_capacity(shards.len());
    let mut manifest_entries = Vec::with_capacity(shards.len());

    for (idx, shard_subcerts) in shards.iter().enumerate() {
        let shard_id = format!("shard_{:06}", idx);
        let shard_mod = format!("{}Shard{}", module_prefix, idx);
        let lean_file = format!("{}.lean", shard_mod);
        let lean_path = out_dir.join(&lean_file);
        let lean_content = render_omega_shard_module(&module_prefix, idx, cfg, shard_subcerts);
        let lean_sha256 =
            write_text_atomic_with_sha256(&lean_path, &lean_content).map_err(|e| {
                OmegaCertError::IoError(format!("failed to write '{}': {}", lean_path.display(), e))
            })?;

        let (json_file, json_sha256) = if cfg.emit_json_bundle {
            let jf = format!("shards/{}.json", shard_id);
            let jp = out_dir.join(&jf);
            let jhash = write_json_atomic_with_sha256(&jp, shard_subcerts).map_err(|e| {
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
        shard_modules.push(shard_mod.clone());
        shard_paths.push(lean_path);
        manifest_entries.push(OmegaShardManifestEntry {
            shard_id,
            module_name: shard_mod,
            lean_file,
            lean_sha256,
            json_file,
            json_sha256,
            subcert_count: shard_subcerts.len(),
            node_count: shard_nodes,
        });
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

    Ok(OmegaCertSummary {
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
    })
}
