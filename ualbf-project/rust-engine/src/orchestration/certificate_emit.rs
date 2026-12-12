#[cfg(feature = "signing")]
use super::bootstrap::{Phase1Artifacts, RuntimeBootstrap};
#[cfg(feature = "signing")]
use super::modes::ModeExecutionOutcome;
#[cfg(feature = "signing")]
use crate::certificate::{
    compute_required_trace_hash, load_signing_key, Certificate, CertificateCitations,
    ConjectureMetadata, SearchTelemetry, VerificationProfile,
};
#[cfg(feature = "signing")]
use crate::startup::{EXIT_CONFIG_ERROR, EXIT_RUNTIME_IO_ERROR};
#[cfg(feature = "signing")]
use crate::{lean_ffi, policy};
#[cfg(feature = "signing")]
use ed25519_dalek::Signer;
#[cfg(feature = "signing")]
use std::fs;

#[cfg(feature = "signing")]
pub(crate) fn resolve_signing_trace_hash(
    trace_path: &str,
    precomputed_trace_hash: Option<String>,
) -> Result<String, String> {
    match precomputed_trace_hash {
        Some(hash) => Ok(hash),
        None => compute_required_trace_hash(trace_path),
    }
}

#[cfg(feature = "signing")]
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_formal_certificate(
    config: &policy::EngineConfig,
    bootstrap: RuntimeBootstrap,
    phase1: &Phase1Artifacts,
    outcome: ModeExecutionOutcome,
    sidecar_hash: String,
    sidecar_resolution_hash: Option<String>,
    proof_tree_sha256: Option<String>,
    bundle_manifest_sha256: Option<String>,
    bounds_exceeded: bool,
    phase2_elapsed: std::time::Duration,
    total_start: std::time::Instant,
) {
    if let Err(e) = crate::certificate::ensure_certificate_signing_allowed() {
        eprintln!("ERROR: {}", e);
        std::process::exit(EXIT_CONFIG_ERROR);
    }

    if let Err(e) =
        crate::distributed::verify_both_partitions_complete(&outcome.explored_ranges_out)
    {
        eprintln!("ERROR: Refusing to generate formal certificate: {}", e);
        std::process::exit(1);
    }

    let trace_path = "trace.jsonl";
    let trace_hash = match resolve_signing_trace_hash(trace_path, outcome.merged_trace_hash) {
        Ok(h) => h,
        Err(e) => {
            eprintln!("ERROR: {}", e);
            std::process::exit(1);
        }
    };

    let signing_key = match bootstrap.preloaded_signing_key {
        Some(key) => key,
        None => match load_signing_key(
            config.signing_key_path.as_deref(),
            config.allow_ephemeral_signing_key,
        ) {
            Ok(key) => key,
            Err(e) => {
                eprintln!("ERROR: {}", e);
                std::process::exit(1);
            }
        },
    };

    let (signature_hex, public_key_hex) = {
        let payload_to_sign = verification_lib::format_payload(
            &bootstrap.manifest_hash,
            &bootstrap.verified_logic_hash,
            bootstrap.verified_extension_hash.as_deref(),
            outcome.telemetry_data.total_branches,
            config.target_min_log10,
            config.target_max_log10,
            &trace_hash,
            crate::lean_ffi::get_pollard_rho_iteration_limit(),
            config.sampling_rate,
            config.deterministic_seed,
            Some(crate::lean_ffi::is_conjectural_active()),
            if crate::lean_ffi::is_conjectural_active() {
                Some(crate::manifest_constants::CONJECTURE_NAME)
            } else {
                None
            },
            serde_json::to_value(&outcome.explored_ranges_out).ok(),
            Some(&config.proof_mode),
            Some(&sidecar_hash),
            Some(outcome.telemetry_data.math_interruptions as u64),
            Some(bounds_exceeded),
            sidecar_resolution_hash.as_deref(),
            proof_tree_sha256.as_deref(),
            bundle_manifest_sha256.as_deref(),
        );
        let signature = signing_key.sign(payload_to_sign.as_bytes());
        (
            hex::encode(signature.to_bytes()),
            hex::encode(signing_key.verifying_key().to_bytes()),
        )
    };

    let telemetry = SearchTelemetry {
        target_min_log10: config.target_min_log10,
        target_max_log10: config.target_max_log10,
        sieve_limit: config.sieve_limit,
        max_exponent: config.max_exponent,
        prefix_stop: config.prefix_stop,
        total_branches_searched: outcome.telemetry_data.total_branches,
        abundance_pruned: outcome.telemetry_data.abundance_pruned,
        raycast_pruned: outcome.telemetry_data.raycast_pruned,
        boundary_pruned: outcome.telemetry_data.boundary_pruned,
        phase1_retained: phase1.div3_sieve_result.components.len()
            + phase1.coprime3_sieve_result.components.len(),
        phase1_pruned: phase1.div3_sieve_result.pruned + phase1.coprime3_sieve_result.pruned,
        phase1_trial_only: phase1.div3_sieve_result.trial_only
            + phase1.coprime3_sieve_result.trial_only,
        phase1_ecm_fallback: phase1.div3_sieve_result.ecm_fallback
            + phase1.coprime3_sieve_result.ecm_fallback,
        phase1_execution_time_ms: phase1
            .div3_sieve_result
            .execution_time_ms
            .max(phase1.coprime3_sieve_result.execution_time_ms),
        search_space_density: outcome.telemetry_data.search_space_density,
        math_interruptions: outcome.telemetry_data.math_interruptions,
        phase2_execution_time_ms: phase2_elapsed.as_millis(),
        total_execution_time_ms: total_start.elapsed().as_millis(),
        baseline_min_prime_factors: lean_ffi::get_baseline_min_prime_factors(),
        prasad_sunitha_bound: lean_ffi::get_prasad_sunitha_bound(),
        trace_hash: trace_hash.clone(),
        sidecar_hash: sidecar_hash.clone(),
        sidecar_resolution_hash: sidecar_resolution_hash.clone(),
        proof_tree_sha256: proof_tree_sha256.clone(),
        bundle_manifest_sha256: bundle_manifest_sha256.clone(),
        factorization_depth: crate::lean_ffi::get_pollard_rho_iteration_limit(),
        bounds_exceeded,
        explored_ranges: outcome.explored_ranges_out,
        verification_profile: config.sampling_rate.map(|rate| VerificationProfile {
            sampling_rate: rate,
            deterministic_seed: config.deterministic_seed.unwrap_or(0),
        }),
    };

    let bounds_manifest_str = include_str!("../../../bounds_manifest.json");
    let bounds_json: serde_json::Value =
        serde_json::from_str(bounds_manifest_str).expect("Failed to parse bounds_manifest.json");

    let cert_citations = CertificateCitations {
        target_min_log10: serde_json::from_value(
            bounds_json["search_bounds"]["target_min_log10"]["citation"].clone(),
        )
        .unwrap_or(None),
        baseline_min_prime_factors: serde_json::from_value(
            bounds_json["omega_bounds"]["hagis1982"]["citation"].clone(),
        )
        .unwrap_or(None),
        prasad_sunitha_bound: serde_json::from_value(
            bounds_json["omega_bounds"]["prasad_sunitha"]["citation"].clone(),
        )
        .unwrap_or(None),
        euler_ceiling: serde_json::from_value(bounds_json["euler_ceiling"]["citation"].clone())
            .unwrap_or(None),
    };

    let is_cond = crate::lean_ffi::is_conjectural_active();
    let conjecture_meta = if is_cond {
        Some(ConjectureMetadata {
            conditional: true,
            conjecture_name: crate::manifest_constants::CONJECTURE_NAME.to_string(),
            conjectural_max_log10_ceiling: crate::lean_ffi::get_conjectural_max_log10_ceiling(),
        })
    } else {
        None
    };

    let lattice_witnesses = if let Some(witnesses) = outcome.distributed_lattice_witnesses {
        if witnesses.is_empty() {
            None
        } else {
            serde_json::to_value(witnesses).ok()
        }
    } else {
        #[cfg(feature = "lattice")]
        {
            let witnesses = crate::lattice::get_lattice_witnesses();
            if witnesses.is_empty() {
                None
            } else {
                serde_json::to_value(witnesses).ok()
            }
        }
        #[cfg(not(feature = "lattice"))]
        {
            None
        }
    };

    let compositeness_witnesses =
        if let Some(witnesses) = outcome.distributed_compositeness_witnesses {
            if witnesses.is_empty() {
                None
            } else {
                serde_json::to_value(witnesses).ok()
            }
        } else {
            let witnesses = crate::math_utils::get_compositeness_witnesses();
            if witnesses.is_empty() {
                None
            } else {
                serde_json::to_value(witnesses).ok()
            }
        };

    let cert = Certificate {
        manifest_hash: bootstrap.manifest_hash,
        verified_logic_hash: bootstrap.verified_logic_hash,
        verified_extension_hash: bootstrap.verified_extension_hash,
        is_conditional: is_cond,
        conjecture: conjecture_meta,
        telemetry,
        citations: cert_citations,
        signature: signature_hex,
        public_key: public_key_hex,
        engine_version: env!("CARGO_PKG_VERSION").to_string(),
        commit_hash: option_env!("GIT_HASH").unwrap_or("unknown").to_string(),
        verification_mode: config.proof_mode.clone(),
        lattice_witnesses,
        compositeness_witnesses,
        proof_tree_sha256,
        bundle_manifest_sha256,
    };

    let cert_json = match serde_json::to_string_pretty(&cert) {
        Ok(json) => json,
        Err(e) => {
            eprintln!("ERROR: Failed to serialize certificate: {}", e);
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
    };
    if let Err(e) = fs::write("formal_certificate.json", &cert_json) {
        eprintln!("ERROR: Failed to write formal_certificate.json: {}", e);
        std::process::exit(EXIT_RUNTIME_IO_ERROR);
    }
    if let Err(e) = fs::write("certificate.json", &cert_json) {
        eprintln!("ERROR: Failed to write certificate.json: {}", e);
        std::process::exit(EXIT_RUNTIME_IO_ERROR);
    }
    println!("=== Certificate Generated: formal_certificate.json & certificate.json ===");
}
