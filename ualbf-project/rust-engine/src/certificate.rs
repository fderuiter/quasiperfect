use crate::dfs_tree;
use crate::sidecar_resolver;
#[cfg(feature = "signing")]
use ed25519_dalek::SigningKey;
#[cfg(feature = "signing")]
use rand::rngs::OsRng;
#[cfg(feature = "signing")]
use rand::TryRngCore;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
#[cfg(feature = "signing")]
use std::fs;

#[derive(Serialize, Deserialize, Debug, Clone)]
pub struct VerificationProfile {
    pub sampling_rate: f64,
    pub deterministic_seed: u64,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Debug)]
pub(crate) struct SearchTelemetry {
    pub(crate) target_min_log10: u32,
    pub(crate) target_max_log10: u32,
    pub(crate) sieve_limit: usize,
    pub(crate) max_exponent: u32,
    pub(crate) prefix_stop: u64,
    pub(crate) total_branches_searched: usize,
    pub(crate) abundance_pruned: usize,
    pub(crate) raycast_pruned: usize,
    pub(crate) boundary_pruned: usize,
    pub(crate) phase1_retained: usize,
    pub(crate) phase1_pruned: usize,
    pub(crate) phase1_trial_only: usize,
    pub(crate) phase1_ecm_fallback: usize,
    pub(crate) phase1_execution_time_ms: u128,
    pub(crate) search_space_density: f64,
    pub(crate) math_interruptions: usize,
    pub(crate) phase2_execution_time_ms: u128,
    pub(crate) total_execution_time_ms: u128,
    pub(crate) baseline_min_prime_factors: usize,
    pub(crate) prasad_sunitha_bound: usize,
    pub(crate) trace_hash: String,
    #[serde(alias = "sidecar_log_digest")]
    pub(crate) sidecar_hash: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) sidecar_resolution_hash: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) proof_tree_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) bundle_manifest_sha256: Option<String>,
    pub(crate) factorization_depth: u32,
    pub(crate) bounds_exceeded: bool,
    pub explored_ranges: Vec<crate::distributed::RangeWorkUnit>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) verification_profile: Option<VerificationProfile>,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Deserialize, Debug, Clone)]
pub(crate) struct Citation {
    author: String,
    year: String,
    title: String,
    identifier: String,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Debug)]
pub(crate) struct CertificateCitations {
    pub(crate) target_min_log10: Option<Citation>,
    pub(crate) baseline_min_prime_factors: Option<Citation>,
    pub(crate) prasad_sunitha_bound: Option<Citation>,
    pub(crate) euler_ceiling: Option<Citation>,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Deserialize, Debug, Clone)]
pub(crate) struct ConjectureMetadata {
    pub conditional: bool,
    pub conjecture_name: String,
    pub conjectural_max_log10_ceiling: u32,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Debug)]
pub(crate) struct Certificate {
    pub(crate) manifest_hash: String,
    pub(crate) verified_logic_hash: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) verified_extension_hash: Option<String>,
    pub is_conditional: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub conjecture: Option<ConjectureMetadata>,
    pub(crate) telemetry: SearchTelemetry,
    pub(crate) citations: CertificateCitations,
    pub(crate) signature: String,
    pub(crate) public_key: String,
    pub(crate) engine_version: String,
    pub(crate) commit_hash: String,
    pub(crate) verification_mode: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lattice_witnesses: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub compositeness_witnesses: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) proof_tree_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) bundle_manifest_sha256: Option<String>,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
pub(crate) fn ensure_certificate_signing_allowed() -> Result<(), String> {
    if cfg!(feature = "allow-unverified-stub-fallback") {
        return Err(
            "Refusing to sign or emit exhaustion certificate: engine was built with unverified stub fallback (`allow-unverified-stub-fallback`)."
                .to_string(),
        );
    }
    Ok(())
}

pub fn validate_certificate_readiness(
    math_interruptions: usize,
    bounds_exceeded: bool,
) -> Result<(), String> {
    if math_interruptions > 0 || bounds_exceeded {
        return Err(format!(
            "Refusing to sign exhaustion certificate: math_interruptions={}, bounds_exceeded={}.",
            math_interruptions, bounds_exceeded
        ));
    }
    Ok(())
}

#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn validate_certificate_eligibility(
    math_interruptions: usize,
    bounds_exceeded: bool,
) -> Result<(), String> {
    if math_interruptions > 0 {
        return Err(format!(
            "Refusing to generate formal certificate: {} branch(es) were abandoned or interrupted (math_interruptions > 0).",
            math_interruptions
        ));
    }
    if bounds_exceeded {
        return Err(
            "Refusing to generate formal certificate: search bounds were exceeded (bounds_exceeded == true)."
                .to_string(),
        );
    }
    Ok(())
}

#[cfg(feature = "signing")]
pub(crate) fn preflight_signing_key(
    will_skip_cert: bool,
    mode: &str,
    signing_key_path: Option<&str>,
    allow_ephemeral: bool,
) -> Result<Option<SigningKey>, String> {
    if !will_skip_cert && mode != "worker" {
        load_signing_key(signing_key_path, allow_ephemeral).map(Some)
    } else {
        Ok(None)
    }
}

#[cfg(feature = "signing")]
pub(crate) fn load_signing_key(
    signing_key_path: Option<&str>,
    allow_ephemeral: bool,
) -> Result<SigningKey, String> {
    if let Some(path) = signing_key_path {
        let raw_bytes = fs::read(path).map_err(|e| {
            format!(
                "Refusing to generate formal certificate: failed to read signing key file '{}': {}",
                path, e
            )
        })?;

        if raw_bytes.len() == 32 {
            let mut key_bytes = [0u8; 32];
            key_bytes.copy_from_slice(&raw_bytes);
            return Ok(SigningKey::from_bytes(&key_bytes));
        }

        if let Ok(text) = std::str::from_utf8(&raw_bytes) {
            let trimmed = text.trim();
            if trimmed.len() == 64 {
                if let Ok(decoded) = hex::decode(trimmed) {
                    if decoded.len() == 32 {
                        let mut key_bytes = [0u8; 32];
                        key_bytes.copy_from_slice(&decoded);
                        return Ok(SigningKey::from_bytes(&key_bytes));
                    }
                }
            }
        }

        return Err(format!(
            "Refusing to generate formal certificate: invalid Ed25519 signing key format in '{}' (expected 32 raw bytes or 64 hex characters).",
            path
        ));
    }

    if allow_ephemeral {
        eprintln!(
            "WARNING: Generating ephemeral Ed25519 signing key (--allow-ephemeral-signing-key). Formal verification with a pinned UALBF_TRUSTED_PUBLIC_KEY will fail."
        );
        let mut secret = [0u8; 32];
        OsRng.try_fill_bytes(&mut secret).map_err(|e| {
            format!("Failed to generate ephemeral Ed25519 signing key from OS CSPRNG: {e}")
        })?;
        return Ok(SigningKey::from_bytes(&secret));
    }

    Err(
        "Refusing to generate formal certificate: no Ed25519 signing key configured. Set --signing-key-path or UALBF_SIGNING_KEY_PATH (or pass --allow-ephemeral-signing-key for local testing)."
            .to_string(),
    )
}

#[cfg(feature = "signing")]
pub(crate) fn compute_required_trace_hash(trace_path: &str) -> Result<String, String> {
    if !std::path::Path::new(trace_path).exists() {
        return Err(format!(
            "Refusing to generate formal certificate: required trace file '{}' is missing.",
            trace_path
        ));
    }

    crate::trace::canonicalize_trace_file_with_hash(trace_path).map_err(|e| {
        format!(
            "Refusing to generate formal certificate: failed to canonicalize trace file '{}': {}",
            trace_path, e
        )
    })
}

pub(crate) fn compute_sidecar_hash(sidecar_path: &str) -> String {
    let mut hasher = Sha256::new();
    if std::path::Path::new(sidecar_path).exists() {
        let bytes = std::fs::read(sidecar_path).unwrap_or_default();
        hasher.update(&bytes);
    } else {
        hasher.update(b"");
    }
    hex::encode(hasher.finalize())
}

pub(crate) fn resolve_merged_sidecar_and_hash(
    sidecar_path: &str,
    budget: sidecar_resolver::SidecarResolutionBudget,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    telemetry_data: &mut dfs_tree::DfsTelemetry,
) -> (Option<sidecar_resolver::SidecarResolutionSummary>, String) {
    let summary_opt = match sidecar_resolver::run_sidecar_post_pass(sidecar_path, budget, reporter)
    {
        Ok(summary) => {
            telemetry_data.math_interruptions = telemetry_data
                .math_interruptions
                .saturating_add(summary.unresolved_count)
                .saturating_add(summary.matches_found);
            Some(summary)
        }
        Err(e) => {
            eprintln!("ERROR: Sidecar post-pass failed: {}", e);
            telemetry_data.math_interruptions = telemetry_data.math_interruptions.saturating_add(1);
            None
        }
    };
    let sidecar_hash = compute_sidecar_hash(sidecar_path);
    (summary_opt, sidecar_hash)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sidecar_resolver::{SidecarResolutionBudget, UnresolvedCandidateRecord};
    use num_bigint::BigUint;
    use num_traits::One;

    #[test]
    fn test_resolve_merged_sidecar_unresolved_blocks_certificate_readiness() {
        let dir = std::env::temp_dir().join(format!(
            "ualbf_cert_sidecar_gate_{}_{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::create_dir_all(&dir);
        let sidecar_path = dir.join("unresolved_sidecar.log");

        // Hard 196-bit semiprime M_89 * M_107 that cannot be factored under a tiny rho budget.
        let p1 = (BigUint::one() << 89usize) - BigUint::one();
        let p2 = (BigUint::one() << 107usize) - BigUint::one();
        let hard_z = (&p1 * &p2).to_string();
        let rec = UnresolvedCandidateRecord {
            n_l: "15".to_string(),
            z: hard_z,
            required_s_r: "123456789".to_string(),
            reason: "factorization_failure".to_string(),
        };
        crate::distributed::write_sidecar_records_atomic(&sidecar_path, 1, &[rec]).unwrap();

        let tiny_budget = SidecarResolutionBudget {
            trial_division_limit: 100,
            pollard_rho_max_iterations: 5,
            pollard_rho_restarts: 1,
            pocklington_max_bases: 5,
        };
        let mut telemetry = dfs_tree::DfsTelemetry {
            total_branches: 1,
            abundance_pruned: 0,
            raycast_pruned: 0,
            search_space_density: 0.0,
            math_interruptions: 0,
            boundary_pruned: 0,
        };
        assert_eq!(telemetry.math_interruptions, 0);

        crate::sidecar_resolver::clear_pending_unresolved_candidates();
        let (summary_opt, sidecar_hash) = resolve_merged_sidecar_and_hash(
            &sidecar_path.to_string_lossy(),
            tiny_budget,
            None,
            &mut telemetry,
        );

        let summary = summary_opt.expect("Sidecar post-pass should return a summary");
        assert_eq!(summary.total_candidates, 1);
        assert_eq!(summary.unresolved_count, 1);
        assert_eq!(telemetry.math_interruptions, 1);
        assert!(!sidecar_hash.is_empty());

        let readiness = validate_certificate_readiness(
            telemetry.math_interruptions,
            telemetry.math_interruptions > 0,
        );
        assert!(
            readiness.is_err(),
            "validate_certificate_readiness must reject signing when sidecar post-pass leaves unresolved candidates"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_resolve_merged_sidecar_match_blocks_certificate_readiness() {
        let dir = std::env::temp_dir().join(format!(
            "ualbf_cert_sidecar_match_gate_{}_{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::create_dir_all(&dir);
        let sidecar_path = dir.join("match_sidecar.log");

        // z = 5 -> sigma(25) = 1 + 5 + 25 = 31, so required_s_r = 31 produces a Match.
        let rec = UnresolvedCandidateRecord {
            n_l: "9".to_string(),
            z: "5".to_string(),
            required_s_r: "31".to_string(),
            reason: "synthetic_match_test".to_string(),
        };
        crate::distributed::write_sidecar_records_atomic(&sidecar_path, 1, &[rec]).unwrap();

        let mut telemetry = dfs_tree::DfsTelemetry {
            total_branches: 1,
            abundance_pruned: 0,
            raycast_pruned: 0,
            search_space_density: 0.0,
            math_interruptions: 0,
            boundary_pruned: 0,
        };

        crate::sidecar_resolver::clear_pending_unresolved_candidates();
        let (summary_opt, sidecar_hash) = resolve_merged_sidecar_and_hash(
            &sidecar_path.to_string_lossy(),
            SidecarResolutionBudget::default(),
            None,
            &mut telemetry,
        );

        let summary = summary_opt.expect("Sidecar post-pass should return a summary");
        assert_eq!(summary.total_candidates, 1);
        assert_eq!(summary.matches_found, 1);
        assert_eq!(summary.unresolved_count, 0);
        assert!(summary.blocks_non_existence_certificate());
        assert!(
            summary.resolution_bundle_sha256.is_none(),
            "Must not emit a discharge resolution bundle when a match is found"
        );
        assert_eq!(telemetry.math_interruptions, 1);
        assert!(!sidecar_hash.is_empty());

        let readiness = validate_certificate_readiness(
            telemetry.math_interruptions,
            telemetry.math_interruptions > 0,
        );
        assert!(
            readiness.is_err(),
            "validate_certificate_readiness must reject signing when sidecar post-pass finds a match"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_ensure_certificate_signing_allowed_blocks_unverified_stub_fallback() {
        let res = ensure_certificate_signing_allowed();
        if cfg!(feature = "allow-unverified-stub-fallback") {
            let err = res.expect_err(
                "Certificate signing must be refused when allow-unverified-stub-fallback is enabled",
            );
            assert!(
                err.contains("allow-unverified-stub-fallback"),
                "Expected error to mention allow-unverified-stub-fallback, got: {}",
                err
            );
        } else {
            assert!(
                res.is_ok(),
                "Certificate signing should be allowed in verified builds, got: {:?}",
                res
            );
        }
    }
}
