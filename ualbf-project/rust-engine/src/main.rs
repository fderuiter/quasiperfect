pub mod backbone;
pub mod cdg;
pub mod events;
pub mod ffi_boundary;
use crate::types::UintExt;
pub mod obstruction;
#[cfg(feature = "signing")]
use ed25519_dalek::{Signer, SigningKey};
#[cfg(feature = "signing")]
use rand::rngs::OsRng;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fs;

mod dfs_tree;
mod lean_ffi;
// Constants shared with Verus proofs and bounds_manifest.json.
#[allow(dead_code)]
mod manifest_constants;
pub mod math;
mod profile;
pub mod pruning_dispatch;
pub mod residue;
pub mod trace;
// vstd::prelude::* is required by Verus ghost verification.
#[allow(unused_imports)]
pub mod verus_proofs;

mod distributed;
mod math_utils;
mod policy;
mod raycast;
// Auto-generated from schema_manifest.json.
#[allow(dead_code, unused_imports, clippy::clone_on_copy)]
mod schema_generated;
mod sieve;
pub mod state;
mod types;
// Proc-macro generates multi-argument pruning bound functions from bounds_manifest.json.
#[allow(clippy::too_many_arguments)]
mod universal_bounds;

#[cfg(feature = "lattice")]
pub mod lattice;
use crate::types::Uint;

#[derive(Deserialize, Debug)]
struct Theorem {
    name: String,
    file: String,
    status: String,
    checksum: String,
}

#[derive(Deserialize, Debug)]
struct GhostBinding {
    lean_theorem: String,
    theorem_hash: String,
}

#[derive(Deserialize, Debug)]
struct Manifest {
    theorems: Vec<Theorem>,
    verus_hashes: std::collections::HashMap<String, String>,
    ghost_pruning_bindings: Option<std::collections::HashMap<String, GhostBinding>>,
    bounds_manifest_hash: String,
}

#[derive(Serialize, Deserialize, Debug, Clone)]
pub struct VerificationProfile {
    pub sampling_rate: f64,
    pub deterministic_seed: u64,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Debug)]
struct SearchTelemetry {
    target_min_log10: u32,
    target_max_log10: u32,
    sieve_limit: usize,
    max_exponent: u32,
    prefix_stop: u64,
    total_branches_searched: usize,
    abundance_pruned: usize,
    raycast_pruned: usize,
    boundary_pruned: usize,
    phase1_retained: usize,
    phase1_pruned: usize,
    phase1_trial_only: usize,
    phase1_ecm_fallback: usize,
    phase1_execution_time_ms: u128,
    search_space_density: f64,
    math_interruptions: usize,
    phase2_execution_time_ms: u128,
    total_execution_time_ms: u128,
    baseline_min_prime_factors: usize,
    prasad_sunitha_bound: usize,
    trace_hash: String,
    #[serde(alias = "sidecar_log_digest")]
    sidecar_hash: String,
    factorization_depth: u32,
    bounds_exceeded: bool,
    pub explored_ranges: Vec<crate::distributed::RangeWorkUnit>,
    #[serde(skip_serializing_if = "Option::is_none")]
    verification_profile: Option<VerificationProfile>,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Deserialize, Debug, Clone)]
struct Citation {
    author: String,
    year: String,
    title: String,
    identifier: String,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Debug)]
struct CertificateCitations {
    target_min_log10: Option<Citation>,
    baseline_min_prime_factors: Option<Citation>,
    prasad_sunitha_bound: Option<Citation>,
    euler_ceiling: Option<Citation>,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Deserialize, Debug, Clone)]
struct ConjectureMetadata {
    pub conditional: bool,
    pub conjecture_name: String,
    pub conjectural_max_log10_ceiling: u32,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Debug)]
struct Certificate {
    manifest_hash: String,
    verified_logic_hash: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    verified_extension_hash: Option<String>,
    pub is_conditional: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub conjecture: Option<ConjectureMetadata>,
    telemetry: SearchTelemetry,
    citations: CertificateCitations,
    signature: String,
    public_key: String,
    engine_version: String,
    commit_hash: String,
    verification_mode: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lattice_witnesses: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gpu_witnesses: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub compositeness_witnesses: Option<serde_json::Value>,
}

#[derive(Serialize, Deserialize, Debug, Clone)]
pub struct WorkerTaskReceipt {
    pub node_id: u32,
    pub mode: String,
    pub status: String,
    pub target_min_log10: u32,
    pub target_max_log10: u32,
    pub total_branches_searched: usize,
    pub abundance_pruned: usize,
    pub raycast_pruned: usize,
    pub boundary_pruned: usize,
    pub math_interruptions: usize,
    pub phase2_execution_time_ms: u128,
    pub explored_ranges: Vec<crate::distributed::RangeWorkUnit>,
}

pub fn validate_suffix_bounds_sequence(suffix_abundance: &[u128]) -> Result<(), String> {
    let expected_k0 = 1u128 << 64;
    if suffix_abundance.is_empty() {
        return Err(
            "FATAL: Loaded bounds sequence is empty! Boundary value verification cannot proceed."
                .to_string(),
        );
    }

    if suffix_abundance[0] != expected_k0 {
        return Err(format!(
            "FATAL: Initial boundary value does not match the expected core model fixed-point limit!\n\
             Expected (expected_k0): {}\n\
             Actual: {}",
            expected_k0, suffix_abundance[0]
        ));
    }

    if suffix_abundance.len() > 1 {
        let expected_k1 = (1u128 << 64) * 3 / 2;
        if suffix_abundance[1] != expected_k1 {
            return Err(format!(
                "FATAL: Boundary value suffix_abundance[1] does not match the expected core model fixed-point limit!\n\
                 Expected (expected_k1): {}\n\
                 Actual: {}",
                expected_k1, suffix_abundance[1]
            ));
        }
    }

    for k in 1..suffix_abundance.len() {
        if suffix_abundance[k] < suffix_abundance[k - 1] {
            return Err(format!(
                "FATAL: Monotonicity violation detected in FFI bounds sequence!\n\
                 suffix_abundance[{}] ({}) is less than suffix_abundance[{}] ({})",
                k,
                suffix_abundance[k],
                k - 1,
                suffix_abundance[k - 1]
            ));
        }
    }

    Ok(())
}

/// Program entry point that runs the full UALBF engine, performs the verified search,
/// and optionally emits a signed formal certificate.
///
/// This is the program entry point. It performs the following high-level actions:
/// - Loads and hashes a proof manifest and verifies no theorems are marked `sorry` or `axiom`.
/// - Computes a SHA-256 hash over the engine's verified search logic source files (including FFI bridge files).
/// - Initializes the Lean runtime and configures Rayon worker thread initialization.
/// - Reads configurable search parameters from environment variables and enforces certificate bounds.
/// - Runs phase-1 sieving and precomputations, then executes the phase-2 search in the selected mode.
/// - If standard bounds are used, signs and writes a JSON certificate containing telemetry and cryptographic metadata.
///
/// The function aborts if the manifest contains incomplete theorems (`"sorry"` or
/// `"axiom"`). Network modes (`controller` / `worker`) run the distributed protocol
/// and exit the process after completion; standalone mode runs the local fused search.
///
/// # Examples
///
/// ```no_run
/// // Run the compiled binary after placing a valid `proof_manifest.json` in the
/// // working directory:
/// // UALBF_PROOF_MANIFEST=proof_manifest.json UALBF_MODE=standalone ./ualbf_engine
/// ```
fn find_lean_file(thm_file: &str, manifest_path: &str) -> Option<std::path::PathBuf> {
    use std::path::{Path, PathBuf};

    let candidates = [
        Path::new("lean4-proofs").join(thm_file),
        PathBuf::from(thm_file),
        if let Some(parent) = Path::new(manifest_path).parent() {
            parent.join("lean4-proofs").join(thm_file)
        } else {
            PathBuf::new()
        },
        if let Some(parent) = Path::new(manifest_path).parent() {
            parent.join(thm_file)
        } else {
            PathBuf::new()
        },
        Path::new("../lean4-proofs").join(thm_file),
    ];

    for cand in candidates {
        if cand.as_os_str().is_empty() {
            continue;
        }
        if cand.exists() && cand.is_file() {
            return Some(cand);
        }
    }
    None
}

fn sha256_digest_file(path: &std::path::Path) -> std::io::Result<String> {
    use sha2::{Digest, Sha256};
    use std::fs::File;
    use std::io::Read;

    let mut file = File::open(path)?;
    let mut hasher = Sha256::new();
    let mut buffer = vec![0; 4096];
    loop {
        let count = file.read(&mut buffer)?;
        if count == 0 {
            break;
        }
        hasher.update(&buffer[..count]);
    }
    Ok(hex::encode(hasher.finalize()))
}

const EXIT_SUCCESS: i32 = 0;
const EXIT_RUNTIME_IO_ERROR: i32 = 1;
const EXIT_CONFIG_ERROR: i32 = 2;
const EXIT_MANIFEST_ERROR: i32 = 3;

const REQUIRED_GHOST_FUNCTIONS: &[&str] = &[
    "ruleA_safe",
    "ruleB_safe",
    "ruleA_pruning",
    "ruleB_pruning",
    "check_starvation_kill",
    "check_abundancy_overflow",
    "check_cdg_forced_kill",
    "lean_abundancy_starvation_theorem",
    "verify_starvation_pruning",
    "is_starved",
    "is_cdg_forced_pruned",
    "lemma_sigma_multiplicative",
    "lemma_coprime_implies_multiplicative_nonlinear",
    "lemma_coprime_implies_multiplicative",
    "lemma_disjoint_by_construction",
    "prasad_sunitha_bound_satisfied",
    "verify_prasad_sunitha",
    "screen_mod_8",
    "reachability_soundness",
    "is_valid_mod_8",
    "passes_raycast_sieve_spec",
    "verified_passes_raycast_sieve",
    "zsigmondy_preconditions_satisfied",
    "proof_verify_zsigmondy_preconditions",
    "lemma_composite_has_prime_factor_le_sqrt",
    "lemma_smallest_factor_is_prime",
    "lemma_modpow_mod_divisibility",
    "lemma_modpow_add_mul",
    "lemma_order_exists",
    "lemma_order_prime_factor",
    "lemma_divisibility_bounds",
    "lemma_fermat_little_theorem",
    "lemma_order_le_p_minus_1",
    "lemma_square_comparison_contradiction",
    "lemma_f_squared_gt_n_minus_1",
    "lemma_pocklington_certificate",
    "lemma_divisibility_transitive",
    "scale_bound_ceil",
];

#[derive(Debug)]
enum StartupError {
    SigningUnavailable,
    ManifestRead {
        path: String,
        source: std::io::Error,
    },
    ManifestParse {
        path: String,
        source: serde_json::Error,
    },
    VerusHashMismatch {
        manifest_hashes: std::collections::HashMap<String, String>,
        runtime_hashes: std::collections::HashMap<String, String>,
    },
    BoundsHashMismatch {
        manifest_hash: String,
        runtime_hash: String,
    },
    TheoremChecksumMismatch {
        theorem: String,
        file: String,
    },
    IncompleteProofs {
        theorems: Vec<(String, String, String)>,
    },
    MissingGhostPruningBindings,
    MissingGhostBinding {
        function: String,
    },
    UnknownGhostTheorem {
        function: String,
        lean_theorem: String,
    },
    IncompleteGhostTheorem {
        function: String,
        lean_theorem: String,
        status: String,
    },
    GhostTheoremHashMismatch {
        function: String,
        lean_theorem: String,
        expected: String,
        found: String,
    },
}

impl StartupError {
    fn exit_code(&self) -> i32 {
        match self {
            StartupError::SigningUnavailable => EXIT_CONFIG_ERROR,
            StartupError::ManifestRead { .. }
            | StartupError::ManifestParse { .. }
            | StartupError::VerusHashMismatch { .. }
            | StartupError::BoundsHashMismatch { .. }
            | StartupError::TheoremChecksumMismatch { .. }
            | StartupError::IncompleteProofs { .. }
            | StartupError::MissingGhostPruningBindings
            | StartupError::MissingGhostBinding { .. }
            | StartupError::UnknownGhostTheorem { .. }
            | StartupError::IncompleteGhostTheorem { .. }
            | StartupError::GhostTheoremHashMismatch { .. } => EXIT_MANIFEST_ERROR,
        }
    }
}

impl std::fmt::Display for StartupError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StartupError::SigningUnavailable => write!(
                f,
                "ERROR: Certificate generation requires the 'signing' Cargo feature, which is disabled in this build.\n\
                 Hint: Rebuild with default features enabled (`cargo run --release`) to emit signed certificates,\n\
                       or opt out explicitly for unsigned development runs (`cargo run --release --no-default-features -- --skip-cert` or set `UALBF_SKIP_CERT=1`)."
            ),
            StartupError::ManifestRead { path, source } => write!(
                f,
                "ERROR: Failed to read proof manifest at '{}': {}.\n\
                 Hint: Pass a valid path with --proof-manifest <path> (or UALBF_PROOF_MANIFEST), or generate proof_manifest.json via `cd ualbf-project && ./scripts/export_lean_specs.py`.",
                path, source
            ),
            StartupError::ManifestParse { path, source } => write!(
                f,
                "ERROR: Failed to parse proof manifest JSON at '{}': {}.\n\
                 Hint: Verify '{}' is valid JSON or regenerate it via `cd ualbf-project && ./scripts/export_lean_specs.py`.",
                path, source, path
            ),
            StartupError::VerusHashMismatch {
                manifest_hashes,
                runtime_hashes,
            } => write!(
                f,
                "ERROR: Runtime Verus specification hashes do not match the proof manifest (logic version mismatch).\n\
                 Manifest hashes: {:?}\n\
                 Runtime hashes: {:?}\n\
                 Hint: Regenerate proof_manifest.json and rebuild the engine via `cd ualbf-project && make verify-sync && make rust`.",
                manifest_hashes, runtime_hashes
            ),
            StartupError::BoundsHashMismatch {
                manifest_hash,
                runtime_hash,
            } => write!(
                f,
                "ERROR: Configuration bounds hash in proof_manifest.json does not match the compiled binary bounds.\n\
                 Manifest hash: {}\n\
                 Runtime hash: {}\n\
                 Hint: Synchronize bounds_manifest.json and proof_manifest.json via `cd ualbf-project && make verify-sync && make rust`.",
                manifest_hash, runtime_hash
            ),
            StartupError::TheoremChecksumMismatch { theorem, file } => write!(
                f,
                "ERROR: Checksum mismatch for theorem '{}' (file '{}'). The proof manifest does not match the Lean sources.\n\
                 Hint: Rebuild Lean proofs and regenerate proof_manifest.json via `cd ualbf-project && make lean && make verify-sync`.",
                theorem, file
            ),
            StartupError::IncompleteProofs { theorems } => {
                writeln!(
                    f,
                    "ERROR: Refusing to start because incomplete theorems ('sorry', 'axiom', or 'unverified') were found in the formal proof manifest:"
                )?;
                for (name, file, status) in theorems {
                    writeln!(f, "  - {} in {} (status: {})", name, file, status)?;
                }
                write!(
                    f,
                    "Hint: Complete all Lean proofs without 'sorry' or 'axiom', then regenerate proof_manifest.json via `cd ualbf-project && make lean && make verify-sync`."
                )
            }
            StartupError::MissingGhostPruningBindings => write!(
                f,
                "ERROR: proof_manifest.json is missing the required 'ghost_pruning_bindings' field.\n\
                 Hint: Regenerate proof_manifest.json via `cd ualbf-project && ./scripts/export_lean_specs.py`."
            ),
            StartupError::MissingGhostBinding { function } => write!(
                f,
                "ERROR: Search pruning assumption '{}' lacks a matching Lean 4 manifest entry in 'ghost_pruning_bindings'.\n\
                 Hint: Update ghost pruning bindings and regenerate proof_manifest.json via `cd ualbf-project && ./scripts/export_lean_specs.py`.",
                function
            ),
            StartupError::UnknownGhostTheorem {
                function,
                lean_theorem,
            } => write!(
                f,
                "ERROR: Search pruning assumption '{}' references unknown Lean theorem '{}'.\n\
                 Hint: Ensure '{}' is exported in proof_manifest.json via `cd ualbf-project && make lean && make verify-sync`.",
                function, lean_theorem, lean_theorem
            ),
            StartupError::IncompleteGhostTheorem {
                function,
                lean_theorem,
                status,
            } => write!(
                f,
                "ERROR: Lean theorem '{}' bound to pruning assumption '{}' is incomplete (status: {}).\n\
                 Hint: Prove '{}' in Lean 4 and regenerate proof_manifest.json via `cd ualbf-project && make lean && make verify-sync`.",
                lean_theorem, function, status, lean_theorem
            ),
            StartupError::GhostTheoremHashMismatch {
                function,
                lean_theorem,
                expected,
                found,
            } => write!(
                f,
                "ERROR: SHA-256 hash mismatch for Lean theorem '{}' bound to pruning assumption '{}' (expected '{}', found '{}').\n\
                 Hint: Regenerate proof_manifest.json via `cd ualbf-project && make verify-sync`.",
                lean_theorem, function, expected, found
            ),
        }
    }
}

impl std::error::Error for StartupError {}

fn is_custom_bounds(
    target_min_log10: u32,
    target_max_log10: u32,
    manifest_min: u32,
    manifest_max: u32,
) -> bool {
    !(target_max_log10 == manifest_max && target_min_log10 == manifest_min)
}

fn check_signing_preflight(
    signing_enabled: bool,
    explicit_skip_cert: bool,
    custom_bounds: bool,
    mode: &str,
) -> Result<(), StartupError> {
    if !signing_enabled && !explicit_skip_cert && !custom_bounds && mode != "worker" {
        return Err(StartupError::SigningUnavailable);
    }
    Ok(())
}

fn load_and_verify_manifest(
    manifest_path: &str,
    runtime_verus_hashes: &std::collections::HashMap<String, String>,
    runtime_bounds_hash: &str,
) -> Result<(Manifest, String), StartupError> {
    let manifest_content =
        fs::read_to_string(manifest_path).map_err(|source| StartupError::ManifestRead {
            path: manifest_path.to_string(),
            source,
        })?;
    let manifest: Manifest =
        serde_json::from_str(&manifest_content).map_err(|source| StartupError::ManifestParse {
            path: manifest_path.to_string(),
            source,
        })?;

    let manifest_hash = {
        let mut hasher = Sha256::new();
        hasher.update(&manifest_content);
        hex::encode(hasher.finalize())
    };

    if runtime_verus_hashes != &manifest.verus_hashes {
        return Err(StartupError::VerusHashMismatch {
            manifest_hashes: manifest.verus_hashes.clone(),
            runtime_hashes: runtime_verus_hashes.clone(),
        });
    }

    if manifest.bounds_manifest_hash != runtime_bounds_hash {
        return Err(StartupError::BoundsHashMismatch {
            manifest_hash: manifest.bounds_manifest_hash.clone(),
            runtime_hash: runtime_bounds_hash.to_string(),
        });
    }

    let mut incomplete_theorems = Vec::new();
    for thm in &manifest.theorems {
        let mut matched = false;
        if let Some(file_path) = find_lean_file(&thm.file, manifest_path) {
            if let Ok(file_hash) = sha256_digest_file(&file_path) {
                if file_hash == thm.checksum {
                    matched = true;
                }
            }
        }

        if !matched {
            let expected_payload = format!("{}|{}|{}", thm.name, thm.file, thm.status);
            let mut hasher = sha2::Sha256::new();
            sha2::Digest::update(&mut hasher, expected_payload.as_bytes());
            let computed_checksum = hex::encode(hasher.finalize());
            if computed_checksum == thm.checksum {
                matched = true;
            }
        }

        if !matched {
            return Err(StartupError::TheoremChecksumMismatch {
                theorem: thm.name.clone(),
                file: thm.file.clone(),
            });
        }

        // No Lean axioms are whitelisted, so an axiom is as incomplete as a sorry.
        if thm.status == "sorry" || thm.status == "unverified" || thm.status == "axiom" {
            incomplete_theorems.push((thm.name.clone(), thm.file.clone(), thm.status.clone()));
        }
    }
    if !incomplete_theorems.is_empty() {
        return Err(StartupError::IncompleteProofs {
            theorems: incomplete_theorems,
        });
    }

    let bindings = manifest
        .ghost_pruning_bindings
        .as_ref()
        .ok_or(StartupError::MissingGhostPruningBindings)?;

    let thm_map: std::collections::HashMap<String, &Theorem> = manifest
        .theorems
        .iter()
        .map(|t| (t.name.clone(), t))
        .collect();

    for fn_name in REQUIRED_GHOST_FUNCTIONS {
        let binding = bindings
            .get(*fn_name)
            .ok_or_else(|| StartupError::MissingGhostBinding {
                function: (*fn_name).to_string(),
            })?;

        let target_thm = thm_map.get(&binding.lean_theorem).ok_or_else(|| {
            StartupError::UnknownGhostTheorem {
                function: (*fn_name).to_string(),
                lean_theorem: binding.lean_theorem.clone(),
            }
        })?;

        if target_thm.status != "proven" {
            return Err(StartupError::IncompleteGhostTheorem {
                function: (*fn_name).to_string(),
                lean_theorem: target_thm.name.clone(),
                status: target_thm.status.clone(),
            });
        }

        if target_thm.checksum != binding.theorem_hash {
            return Err(StartupError::GhostTheoremHashMismatch {
                function: (*fn_name).to_string(),
                lean_theorem: target_thm.name.clone(),
                expected: target_thm.checksum.clone(),
                found: binding.theorem_hash.clone(),
            });
        }
    }

    Ok((manifest, manifest_hash))
}

fn main() {
    let cli_args: Vec<String> = std::env::args().collect();
    if cli_args.len() == 4 && cli_args[1] == "--emit-proof-tree" {
        let bound: u128 = cli_args[2].parse().unwrap_or_else(|e| {
            eprintln!("ERROR: Invalid bound '{}': {}", cli_args[2], e);
            std::process::exit(EXIT_CONFIG_ERROR);
        });
        let out_path = &cli_args[3];
        let cert = dfs_tree::emit_bounded_proof_tree(bound);
        if let Err(e) = trace::write_proof_tree_certificate(out_path, &cert) {
            eprintln!(
                "ERROR: Failed to write proof-tree certificate to '{}': {}",
                out_path, e
            );
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
        println!(
            "Emitted proof-tree certificate for N <= {} to {}",
            bound, out_path
        );
        std::process::exit(EXIT_SUCCESS);
    }

    let config = match policy::init_safe_config() {
        Ok(cfg) => cfg,
        Err(err) => {
            eprintln!("{}", err);
            std::process::exit(EXIT_CONFIG_ERROR);
        }
    };

    if let Some(path) = &config.verify_sidecar {
        if let Err(e) = sieve::run_offline_verification(path) {
            eprintln!("Verification failed: {}", e);
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
        std::process::exit(EXIT_SUCCESS);
    }

    let total_start = std::time::Instant::now();
    crate::lean_ffi::initialize_lean_runtime();

    let custom_bounds = is_custom_bounds(
        config.target_min_log10,
        config.target_max_log10,
        crate::lean_ffi::get_target_min_log10(),
        crate::lean_ffi::get_target_max_log10(),
    );

    if let Err(err) = check_signing_preflight(
        cfg!(feature = "signing"),
        config.skip_cert,
        custom_bounds,
        &config.mode,
    ) {
        eprintln!("{}", err);
        std::process::exit(err.exit_code());
    }

    // Initialize sidecar logger
    let sidecar_path = &config.sidecar_path;
    if let Err(e) = sieve::init_sidecar_logger(sidecar_path) {
        eprintln!(
            "ERROR: Failed to initialize sidecar logger at {}: {}",
            sidecar_path, e
        );
        std::process::exit(EXIT_RUNTIME_IO_ERROR);
    }

    // ── Formal Certification Initialization ──
    let manifest_path = config.proof_manifest.clone();

    // Hash the verified search logic (Verus proofs + core logic)
    let verified_logic_hash = verification_lib::compute_core_tcb_hash_at_compile_time!();
    let verified_extension_hash: Option<String> = None;

    // --- Runtime Audit: Verus Specification Hashes ---
    let verus_content = include_str!("verus_proofs.rs");
    let lean_export_content = include_str!("lean_export.rs");
    let mut runtime_verus_hashes = verification_lib::compute_verus_hashes(verus_content);
    runtime_verus_hashes.extend(verification_lib::compute_verus_hashes(lean_export_content));

    let (_manifest, manifest_hash) = match load_and_verify_manifest(
        &manifest_path,
        &runtime_verus_hashes,
        crate::manifest_constants::MANIFEST_HASH,
    ) {
        Ok(result) => result,
        Err(err) => {
            eprintln!("{}", err);
            sieve::finalize_sidecar_logger();
            std::process::exit(err.exit_code());
        }
    };

    #[cfg(feature = "signing")]
    let is_verified_build = true;
    #[cfg(not(feature = "signing"))]
    let is_verified_build = false;

    println!("=== Formal Certification Framework ===");
    println!(
        "Verification Status: {}",
        if is_verified_build {
            "VERIFIED (Signing Enabled)"
        } else {
            "UNVERIFIED (Signing Disabled)"
        }
    );
    println!("Ingested proof manifest: {}", manifest_hash);

    if config.proof_mode == "pure" {
        println!();
        println!(
            "!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!"
        );
        println!(
            "! WARNING: PURE PROOFS MODE ACTIVE                                             !"
        );
        println!(
            "! Hagis-Cohen 11-factor pruning is disabled. Falling back to proven bounds.    !"
        );
        println!(
            "! The search space is significantly expanded and execution will be slower.      !"
        );
        println!(
            "!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!"
        );
        println!();
    }

    if crate::lean_ffi::is_conjectural_active() {
        println!();
        println!(
            "!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!"
        );
        println!(
            "! WARNING: CONJECTURAL MODE IS ACTIVATED                                       !"
        );
        println!(
            "! The search is running with conjectural limits ({}).                         !",
            crate::manifest_constants::CONJECTURE_NAME
        );
        println!(
            "! Any generated exhaustion certificates are conditional and NOT absolute.      !"
        );
        println!(
            "!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!"
        );
        println!();
    }

    println!("Verified core search logic hash: {}", verified_logic_hash);
    println!("Epistemological Linkage Verified.");

    // Initialize the Lean 4 runtime before any FFI calls
    lean_ffi::initialize_lean_runtime();

    // Execute runtime bridge negotiation parity checks
    println!("Executing Runtime Bridge Negotiation Parity Checks...");
    println!("FFI Signature: pub fn ualbf_mod_inverse(a_obj: *mut lean_object, a_neg: u8, m_obj: *mut lean_object) -> *mut lean_object");
    println!(
        "FFI Mapping: U512 representation mapped to [u64; {}] ({}-bit representation)",
        lean_ffi::LIMB_COUNT,
        lean_ffi::LIMB_COUNT * 64
    );
    lean_ffi::run_runtime_parity_check();
    crate::lean_ffi::STARTUP_COMPLETE.store(true, std::sync::atomic::Ordering::SeqCst);
    println!("Bridge Negotiation Successful: Data representations strictly match.");

    // Eagerly resolve unified mathematical bounds from Lean 4 proof environment
    dfs_tree::init_bounds();

    // Force Rayon to initialize Lean's memory allocator on all worker threads
    rayon::ThreadPoolBuilder::new()
        .start_handler(|_| lean_ffi::initialize_lean_worker_thread())
        .build_global()
        .unwrap();

    // ── Read configurable parameters via Policy Registry ──
    let target_min_log10 = config.target_min_log10;
    let target_max_log10 = config.target_max_log10;
    let sieve_limit = config.sieve_limit;
    let max_exponent = config.max_exponent;
    let prefix_stop = config.prefix_stop;

    println!("=== UALBF Engine Initializing ===");
    println!(
        "Target Bound: 10^{} < N < 10^{}",
        target_min_log10, target_max_log10
    );
    println!(
        "Sieve: limit={}, max_exponent={}, prefix_stop={}",
        sieve_limit, max_exponent, prefix_stop
    );
    // The DFS only extends prefixes from the Phase 1 component list, so a run covers
    // N built from p^(2e) with p < sieve_limit and e <= max_exponent. Say so (#565).
    println!(
        "Search scope: only N whose prime powers p^(2e) have p < {} and e <= {}. \
         This run is NOT an exhaustive search of the target interval.",
        sieve_limit, max_exponent
    );

    let (euler_num, euler_den) = lean_ffi::get_euler_ceiling();
    println!(
        "Euler Ceiling: {}/{} (proven via manifest)",
        euler_num, euler_den
    );

    let mut skip_cert = config.skip_cert;
    if config.skip_cert {
        println!(
            "Notice: Certificate generation explicitly disabled via --skip-cert / UALBF_SKIP_CERT."
        );
    }
    if custom_bounds {
        println!("WARNING: Immutable Bounds constraint violated. The engine prohibits the generation of a 'Formal' certificate if custom, non-standard search bounds are used. The bound must be 10^{} < N < 10^{}. Certificate generation will be skipped.", crate::lean_ffi::get_target_min_log10(), crate::lean_ffi::get_target_max_log10());
        skip_cert = true;
    }

    let target_min: Uint = Uint::from_u32(10).pow(target_min_log10);

    let target_bound: Uint = Uint::from_u32(10).pow(target_max_log10);
    let threshold: Uint = Uint::from_u128(prefix_stop as u128);

    let sieve_result =
        sieve::phase1_global_annihilation_sieve(sieve_limit, max_exponent, target_bound);
    let valid_components = sieve_result.components;
    let sigma_cache = sieve_result.sigma_cache;

    // GPU sieve execution is permanently disabled in favor of Lean-verified CPU sieving.
    println!("GPU sieve execution disabled (CPU-only verified pipeline active).");

    // Precompute suffix-max abundance product array for DFS pruning.
    // We dynamically calculate the maximum possible depth before the 256-bit product overflows target_bound.
    let mut max_factors_needed = 0;
    let mut p_prod = crate::types::Uint::one();
    for p in primal::Primes::all() {
        if let Some(new_p) = p_prod.checked_mul(crate::types::Uint::from_u64(p as u64)) {
            if new_p <= target_bound {
                p_prod = new_p;
                max_factors_needed += 1;
            } else {
                break;
            }
        } else {
            break;
        }
    }

    let max_factors = max_factors_needed.min(valid_components.len());
    let mut suffix_abundance = vec![0u128; max_factors + 1];
    for (k, slot) in suffix_abundance.iter_mut().enumerate() {
        *slot = lean_ffi::get_static_suffix_bound(k as u32);
    }

    {
        println!("Executing Startup Invariant Validation checks on FFI bounds sequence...");
        if let Err(err_msg) = validate_suffix_bounds_sequence(&suffix_abundance) {
            eprintln!("{}", err_msg);
            sieve::finalize_sidecar_logger();
            std::process::exit(1);
        }
        println!("Startup Invariant Validation Successful: Monotonicity and fixed-point boundary limits are verified.");
    }

    // Precompute illegal valuations once to pass into the parallel pipeline
    let illegal_z_valuations =
        raycast::generate_illegal_z_valuations(sieve_limit as u64, max_exponent);

    // Check illegal valuations

    // Launch fused perfectly-balanced parallel pipeline!
    #[cfg(feature = "lattice")]
    crate::lattice::clear_lattice_witnesses();
    crate::math_utils::clear_compositeness_witnesses();

    let mode = config.mode.clone();
    let phase2_start = std::time::Instant::now();
    let mut explored_ranges_out = Vec::new();
    let telemetry_data;
    let mut controller_is_complete = true;

    let mut controller_state: Option<crate::distributed::ControllerExecutionState> = None;
    #[cfg(feature = "signing")]
    let mut distributed_lattice_witnesses: Option<Vec<serde_json::Value>> = None;
    #[cfg(feature = "signing")]
    let mut distributed_compositeness_witnesses: Option<
        Vec<crate::math::factorization::CompositenessWitness>,
    > = None;

    let handshake_cfg = distributed::HandshakeConfig {
        target_min_log10,
        target_max_log10,
        sieve_limit,
        max_exponent,
        prefix_stop,
        proof_mode: config.proof_mode.clone(),
        manifest_hash: manifest_hash.clone(),
        verified_logic_hash: verified_logic_hash.clone(),
    };

    if mode == "controller" {
        let depth_limit = 1; // shallow DFS depths
        let work_units =
            distributed::generate_work_units(&valid_components, &target_bound, depth_limit);
        let total_work_units = work_units.len();
        let addr = config.controller_addr.clone();
        match distributed::run_controller_with_config(
            &addr,
            work_units,
            "checkpoint.json",
            &handshake_cfg,
            &config.cluster_token,
        ) {
            Ok(ctrl_out) => {
                let tel = ctrl_out.telemetry;
                let mut ranges = ctrl_out.completed_ranges;
                let is_complete = ctrl_out.is_complete;
                if tel.math_interruptions > 0 || ranges.len() < total_work_units {
                    eprintln!(
                        "FATAL: Controller run terminated with unrecovered evaluation interruptions ({}) or incomplete ranges (completed {}/{}). Aborting search run.",
                        tel.math_interruptions,
                        ranges.len(),
                        total_work_units
                    );
                    std::process::exit(1);
                }
                if let Err(e) = distributed::merge_committed_traces(
                    &ctrl_out.committed_trace_paths,
                    "trace.jsonl",
                ) {
                    eprintln!(
                        "FATAL: Failed to merge committed worker traces into trace.jsonl: {}",
                        e
                    );
                    std::process::exit(1);
                }
                if !ctrl_out.interruption_diagnostics.is_empty() {
                    println!(
                        "Controller recovered from {} worker interruption(s); all committed units are clean.",
                        ctrl_out.interruption_diagnostics.len()
                    );
                }
                if is_complete {
                    distributed::cleanup_staging_dir(&ctrl_out.staging_dir);
                }
                ranges.sort_by(|a, b| {
                    a.start_bound
                        .cmp(&b.start_bound)
                        .then_with(|| a.end_bound.cmp(&b.end_bound))
                });
                telemetry_data = tel;
                explored_ranges_out = ranges;
                controller_is_complete = is_complete;
                #[cfg(feature = "signing")]
                {
                    distributed_lattice_witnesses = Some(ctrl_out.lattice_witnesses);
                    distributed_compositeness_witnesses = Some(ctrl_out.compositeness_witnesses);
                }
                controller_state = Some(if is_complete {
                    crate::distributed::ControllerExecutionState::Completed
                } else {
                    crate::distributed::ControllerExecutionState::Failed
                });
            }
            Err(e) => {
                eprintln!("Controller initialization or execution failed: {}", e);
                std::process::exit(1);
            }
        }
    } else if mode == "worker" {
        let addr = config.controller_addr.clone();
        let total_weight_scaled: usize = valid_components
            .iter()
            .map(|c| (10_000_000.0 / ((c.p as f64) * (c.p as f64))) as usize)
            .sum();
        let max_idx_3 = valid_components.iter().rposition(|c| c.p == 3).unwrap_or(0);
        let max_idx_5 = valid_components.iter().rposition(|c| c.p == 5).unwrap_or(0);

        let (tel, ranges) = distributed::run_worker(
            &addr,
            &valid_components,
            &threshold,
            &target_min,
            &target_bound,
            &illegal_z_valuations,
            &suffix_abundance,
            total_weight_scaled,
            &sigma_cache,
            max_idx_3,
            max_idx_5,
            &handshake_cfg,
            &config.cluster_token,
        );
        telemetry_data = tel;
        explored_ranges_out = ranges;
    } else {
        telemetry_data = dfs_tree::phase2_and_4_fused(
            &valid_components,
            &threshold,
            &target_min,
            &target_bound,
            &illegal_z_valuations,
            &suffix_abundance,
            &sigma_cache,
            None,
        );
        explored_ranges_out.push(crate::distributed::RangeWorkUnit {
            start_bound: vec![],
            end_bound: vec![],
        });
    }
    let phase2_elapsed = phase2_start.elapsed();

    // Finalize sidecar logger so all log writes finish before certificate signature generation
    sieve::finalize_sidecar_logger();

    // Compute sidecar log SHA-256 digest
    let sidecar_path =
        std::env::var("UALBF_SIDECAR_PATH").unwrap_or_else(|_| "overflow_sidecar.log".to_string());
    let sidecar_hash = if std::path::Path::new(&sidecar_path).exists() {
        let bytes = std::fs::read(&sidecar_path).unwrap_or_default();
        let mut hasher = Sha256::new();
        hasher.update(&bytes);
        hex::encode(hasher.finalize())
    } else {
        let mut hasher = Sha256::new();
        hasher.update(b"");
        hex::encode(hasher.finalize())
    };

    // ── Generate and Hash Trace (deferred until certificate generation) ──
    #[cfg(not(feature = "signing"))]
    let trace_hash = "unverified_trace_hash".to_string();

    println!(
        "{}",
        serde_json::to_string(&crate::events::SearchEvent::Done {
            target_min_log10,
            target_max_log10,
            elapsed_ms: phase2_elapsed.as_millis() as u64
        })
        .unwrap()
    );

    if mode == "worker" {
        let pid = std::process::id();
        let receipt = WorkerTaskReceipt {
            node_id: pid,
            mode: "worker".to_string(),
            status: "completed".to_string(),
            target_min_log10,
            target_max_log10,
            total_branches_searched: telemetry_data.total_branches,
            abundance_pruned: telemetry_data.abundance_pruned,
            raycast_pruned: telemetry_data.raycast_pruned,
            boundary_pruned: telemetry_data.boundary_pruned,
            math_interruptions: telemetry_data.math_interruptions,
            phase2_execution_time_ms: phase2_elapsed.as_millis(),
            explored_ranges: explored_ranges_out,
        };
        let receipt_json = match serde_json::to_string_pretty(&receipt) {
            Ok(json) => json,
            Err(e) => {
                eprintln!("ERROR: Failed to serialize worker task receipt: {}", e);
                std::process::exit(EXIT_RUNTIME_IO_ERROR);
            }
        };
        let receipt_path = format!("worker_receipt_{}.json", pid);
        if let Err(e) = fs::write(&receipt_path, &receipt_json) {
            eprintln!(
                "ERROR: Failed to write node-scoped worker receipt '{}': {}",
                receipt_path, e
            );
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
        if let Err(e) = fs::write("worker_receipt.json", &receipt_json) {
            eprintln!("ERROR: Failed to write default worker receipt: {}", e);
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
        println!("=== Worker Task Receipt Generated: {} ===", receipt_path);
        return;
    }

    // ── Generate Formal Exhaustion Certificate ──
    if mode == "controller"
        && controller_state != Some(crate::distributed::ControllerExecutionState::Completed)
    {
        eprintln!(
            "ERROR: Refusing to generate certificate: Controller execution state is not Completed (state: {:?})",
            controller_state
        );
        std::process::exit(EXIT_RUNTIME_IO_ERROR);
    }

    if skip_cert {
        if config.skip_cert {
            println!("=== Certificate Generation Skipped (--skip-cert / UALBF_SKIP_CERT) ===");
        } else {
            println!("=== Certificate Generation Skipped due to custom bounds ===");
        }
        return;
    }

    if mode == "controller" && !controller_is_complete {
        println!("=== Certificate Generation Skipped due to incomplete distributed search ===");
        return;
    }

    #[cfg(not(feature = "signing"))]
    {
        let _ = (
            &total_start,
            &verified_extension_hash,
            &sidecar_hash,
            &trace_hash,
            &manifest_hash,
            &verified_logic_hash,
        );
        eprintln!("{}", StartupError::SigningUnavailable);
        std::process::exit(EXIT_CONFIG_ERROR);
    }

    #[cfg(feature = "signing")]
    {
        let trace_path = "trace.jsonl";
        let trace_hash = match compute_required_trace_hash(trace_path) {
            Ok(h) => h,
            Err(e) => {
                eprintln!("ERROR: {}", e);
                std::process::exit(1);
            }
        };

        let signing_key = match load_signing_key(
            config.signing_key_path.as_deref(),
            config.allow_ephemeral_signing_key,
        ) {
            Ok(key) => key,
            Err(e) => {
                eprintln!("ERROR: {}", e);
                std::process::exit(1);
            }
        };

        let (signature_hex, public_key_hex) = {
            let payload_to_sign = verification_lib::format_payload(
                &manifest_hash,
                &verified_logic_hash,
                verified_extension_hash.as_deref(),
                telemetry_data.total_branches,
                target_min_log10,
                target_max_log10,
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
                serde_json::to_value(&explored_ranges_out).ok(),
                Some(&config.proof_mode),
                Some(&sidecar_hash),
            );
            let signature = signing_key.sign(payload_to_sign.as_bytes());
            (
                hex::encode(signature.to_bytes()),
                hex::encode(signing_key.verifying_key().to_bytes()),
            )
        };

        let telemetry = SearchTelemetry {
            target_min_log10,
            target_max_log10,
            sieve_limit,
            max_exponent,
            prefix_stop,
            total_branches_searched: telemetry_data.total_branches,
            abundance_pruned: telemetry_data.abundance_pruned,
            raycast_pruned: telemetry_data.raycast_pruned,
            boundary_pruned: telemetry_data.boundary_pruned,
            phase1_retained: valid_components.len(),
            phase1_pruned: sieve_result.pruned,
            phase1_trial_only: sieve_result.trial_only,
            phase1_ecm_fallback: sieve_result.ecm_fallback,
            phase1_execution_time_ms: sieve_result.execution_time_ms,
            search_space_density: telemetry_data.search_space_density,
            math_interruptions: telemetry_data.math_interruptions,
            phase2_execution_time_ms: phase2_elapsed.as_millis(),
            total_execution_time_ms: total_start.elapsed().as_millis(),
            baseline_min_prime_factors: lean_ffi::get_baseline_min_prime_factors(),
            prasad_sunitha_bound: lean_ffi::get_prasad_sunitha_bound(),
            trace_hash: trace_hash.clone(),
            sidecar_hash: sidecar_hash.clone(),
            factorization_depth: crate::lean_ffi::get_pollard_rho_iteration_limit(),
            bounds_exceeded: false,
            explored_ranges: explored_ranges_out,
            verification_profile: config.sampling_rate.map(|rate| VerificationProfile {
                sampling_rate: rate,
                deterministic_seed: config.deterministic_seed.unwrap_or(0),
            }),
        };

        let bounds_manifest_str = include_str!("../../bounds_manifest.json");
        let bounds_json: serde_json::Value = serde_json::from_str(bounds_manifest_str)
            .expect("Failed to parse bounds_manifest.json");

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

        let lattice_witnesses = if let Some(witnesses) = distributed_lattice_witnesses {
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

        let gpu_witnesses: Option<serde_json::Value> = None;

        let compositeness_witnesses = if let Some(witnesses) = distributed_compositeness_witnesses {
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
            manifest_hash,
            verified_logic_hash,
            verified_extension_hash,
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
            gpu_witnesses,
            compositeness_witnesses,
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
}

#[cfg(feature = "signing")]
fn load_signing_key(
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
        let mut csprng = OsRng;
        return Ok(SigningKey::generate(&mut csprng));
    }

    Err(
        "Refusing to generate formal certificate: no Ed25519 signing key configured. Set --signing-key-path or UALBF_SIGNING_KEY_PATH (or pass --allow-ephemeral-signing-key for local testing)."
            .to_string(),
    )
}

#[cfg(feature = "signing")]
fn compute_required_trace_hash(trace_path: &str) -> Result<String, String> {
    if !std::path::Path::new(trace_path).exists() {
        return Err(format!(
            "Refusing to generate formal certificate: required trace file '{}' is missing.",
            trace_path
        ));
    }

    crate::trace::canonicalize_trace_file(trace_path).map_err(|e| {
        format!(
            "Refusing to generate formal certificate: failed to canonicalize trace file '{}': {}",
            trace_path, e
        )
    })?;

    let bytes = fs::read(trace_path).map_err(|e| {
        format!(
            "Refusing to generate formal certificate: failed to read trace file '{}': {}",
            trace_path, e
        )
    })?;
    let mut hasher = Sha256::new();
    hasher.update(&bytes);
    Ok(hex::encode(hasher.finalize()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value;

    fn sample_telemetry(baseline: usize, ps_bound: usize) -> SearchTelemetry {
        crate::lean_ffi::initialize_lean_runtime();
        SearchTelemetry {
            target_min_log10: crate::lean_ffi::get_target_min_log10(),
            target_max_log10: crate::lean_ffi::get_target_max_log10(),
            sieve_limit: 1000,
            max_exponent: 4,
            prefix_stop: 100_000_000_000,
            total_branches_searched: 42,
            abundance_pruned: 10,
            raycast_pruned: 0,
            boundary_pruned: 0,
            phase1_retained: 0,
            phase1_pruned: 0,
            phase1_trial_only: 0,
            phase1_ecm_fallback: 0,
            phase1_execution_time_ms: 0,
            search_space_density: 0.5,
            math_interruptions: 0,
            phase2_execution_time_ms: 1234,
            total_execution_time_ms: 1234,
            explored_ranges: vec![],
            baseline_min_prime_factors: baseline,
            prasad_sunitha_bound: ps_bound,
            trace_hash: "dummy_hash".to_string(),
            sidecar_hash: "dummy_sidecar_hash".to_string(),
            factorization_depth: crate::lean_ffi::get_pollard_rho_iteration_limit(),
            bounds_exceeded: false,
            verification_profile: None,
        }
    }

    /// SearchTelemetry must serialise the new baseline_min_prime_factors field.
    #[test]
    fn test_telemetry_serialises_baseline_min_prime_factors() {
        let tel = sample_telemetry(
            7,
            crate::lean_ffi::get_prasad_sunitha_bound() as u64 as usize,
        );
        let json: Value = serde_json::to_value(&tel).expect("serialisation must succeed");
        assert!(
            json.get("baseline_min_prime_factors").is_some(),
            "JSON must contain 'baseline_min_prime_factors' key"
        );
        assert_eq!(
            json["baseline_min_prime_factors"].as_u64().unwrap(),
            7,
            "baseline_min_prime_factors must serialise as 7"
        );
    }

    /// SearchTelemetry must serialise the new boundary_pruned field.
    #[test]
    fn test_telemetry_serialises_boundary_pruned() {
        let mut tel = sample_telemetry(
            7,
            crate::lean_ffi::get_prasad_sunitha_bound() as u64 as usize,
        );
        tel.boundary_pruned = 123;
        let json: Value = serde_json::to_value(&tel).expect("serialisation must succeed");
        assert!(
            json.get("boundary_pruned").is_some(),
            "JSON must contain 'boundary_pruned' key"
        );
        assert_eq!(
            json["boundary_pruned"].as_u64().unwrap(),
            123,
            "boundary_pruned must serialise as 123"
        );
    }

    /// SearchTelemetry must serialise the new prasad_sunitha_bound field.
    #[test]
    fn test_telemetry_serialises_prasad_sunitha_bound() {
        let ps_bound = crate::lean_ffi::get_prasad_sunitha_bound() as u64;
        let tel = sample_telemetry(7, ps_bound as usize);
        let json: Value = serde_json::to_value(&tel).expect("serialisation must succeed");
        assert!(
            json.get("prasad_sunitha_bound").is_some(),
            "JSON must contain 'prasad_sunitha_bound' key"
        );
        assert_eq!(
            json["prasad_sunitha_bound"].as_u64().unwrap(),
            ps_bound,
            "prasad_sunitha_bound must serialise correctly"
        );
    }

    /// Both new fields must survive a round-trip through JSON deserialisation.
    #[test]
    fn test_telemetry_new_fields_round_trip() {
        let ps_bound = crate::lean_ffi::get_prasad_sunitha_bound() as u64;
        let tel = sample_telemetry(7, ps_bound as usize);
        let json_str = serde_json::to_string(&tel).expect("serialisation must succeed");
        let decoded: Value = serde_json::from_str(&json_str).expect("deserialisation must succeed");
        assert_eq!(decoded["baseline_min_prime_factors"], 7);
        assert_eq!(decoded["prasad_sunitha_bound"], ps_bound);
    }

    /// The Prasad-Sunitha bound stored in the telemetry must exceed the baseline.
    #[test]
    fn test_telemetry_ps_bound_exceeds_baseline() {
        let ps_bound = crate::lean_ffi::get_prasad_sunitha_bound() as u64;
        let tel = sample_telemetry(7, ps_bound as usize);
        assert!(
            tel.prasad_sunitha_bound > tel.baseline_min_prime_factors,
            "prasad_sunitha_bound ({}) must exceed baseline_min_prime_factors ({})",
            tel.prasad_sunitha_bound,
            tel.baseline_min_prime_factors
        );
    }

    /// Verify neither new field is accidentally zero, which would indicate a
    /// failed FFI resolution.
    #[test]
    fn test_telemetry_new_fields_nonzero() {
        let tel = sample_telemetry(
            7,
            crate::lean_ffi::get_prasad_sunitha_bound() as u64 as usize,
        );
        assert!(
            tel.baseline_min_prime_factors > 0,
            "baseline_min_prime_factors must be > 0"
        );
        assert!(
            tel.prasad_sunitha_bound > 0,
            "prasad_sunitha_bound must be > 0"
        );
    }

    #[test]
    fn test_certificate_verification_mode_serialization() {
        let ps_bound = crate::lean_ffi::get_prasad_sunitha_bound() as u64;
        let tel = sample_telemetry(7, ps_bound as usize);
        let cert_citations = CertificateCitations {
            target_min_log10: None,
            baseline_min_prime_factors: None,
            prasad_sunitha_bound: None,
            euler_ceiling: None,
        };
        let cert = Certificate {
            manifest_hash: "dummy_manifest_hash".to_string(),
            verified_logic_hash: "dummy_logic_hash".to_string(),
            verified_extension_hash: None,
            is_conditional: false,
            conjecture: None,
            telemetry: tel,
            citations: cert_citations,
            signature: "dummy_sig".to_string(),
            public_key: "dummy_pub".to_string(),
            engine_version: "1.0.0".to_string(),
            commit_hash: "dummy_commit".to_string(),
            verification_mode: "pure".to_string(),
            lattice_witnesses: None,
            gpu_witnesses: None,
            compositeness_witnesses: None,
        };
        let json_val: serde_json::Value = serde_json::to_value(&cert).unwrap();
        assert_eq!(json_val["verification_mode"], "pure");
    }

    #[test]
    fn test_worker_task_receipt_serialization() {
        let receipt = WorkerTaskReceipt {
            node_id: 12345,
            mode: "worker".to_string(),
            status: "completed".to_string(),
            target_min_log10: 37,
            target_max_log10: 43,
            total_branches_searched: 100,
            abundance_pruned: 10,
            raycast_pruned: 5,
            boundary_pruned: 2,
            math_interruptions: 0,
            phase2_execution_time_ms: 123,
            explored_ranges: vec![crate::distributed::RangeWorkUnit {
                start_bound: vec![2],
                end_bound: vec![3],
            }],
        };
        let json_val: Value = serde_json::to_value(&receipt).unwrap();
        assert_eq!(json_val["mode"], "worker");
        assert_eq!(json_val["status"], "completed");
        assert_eq!(json_val["node_id"], 12345);
        assert_eq!(json_val["explored_ranges"][0]["start_bound"][0], 2);
    }

    #[test]
    fn test_validate_suffix_bounds_valid() {
        let expected_k0 = 1u128 << 64;
        let expected_k1 = (1u128 << 64) * 3 / 2;
        let valid_seq = vec![expected_k0, expected_k1, expected_k1 + 10, expected_k1 + 20];
        assert!(validate_suffix_bounds_sequence(&valid_seq).is_ok());
    }

    #[test]
    fn test_validate_suffix_bounds_invalid_k0() {
        let invalid_seq = vec![0, 100];
        assert!(validate_suffix_bounds_sequence(&invalid_seq).is_err());
    }

    #[test]
    fn test_validate_suffix_bounds_invalid_k1() {
        let expected_k0 = 1u128 << 64;
        let invalid_seq = vec![expected_k0, 100];
        assert!(validate_suffix_bounds_sequence(&invalid_seq).is_err());
    }

    #[test]
    fn test_validate_suffix_bounds_non_monotonic() {
        let expected_k0 = 1u128 << 64;
        let expected_k1 = (1u128 << 64) * 3 / 2;
        let invalid_seq = vec![expected_k0, expected_k1, expected_k1 - 1];
        assert!(validate_suffix_bounds_sequence(&invalid_seq).is_err());
    }

    #[test]
    fn test_validate_suffix_bounds_empty() {
        let invalid_seq = vec![];
        assert!(validate_suffix_bounds_sequence(&invalid_seq).is_err());
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_load_signing_key_fails_closed_when_unconfigured() {
        let err = load_signing_key(None, false).unwrap_err();
        assert!(
            err.contains("no Ed25519 signing key configured"),
            "Unexpected error: {}",
            err
        );
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_load_signing_key_ephemeral_opt_in_succeeds() {
        let key = load_signing_key(None, true).expect("ephemeral opt-in should succeed");
        assert_eq!(key.verifying_key().to_bytes().len(), 32);
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_load_signing_key_raw_and_hex_formats_match_public_key() {
        let seed = [0x42u8; 32];
        let expected_pub = SigningKey::from_bytes(&seed).verifying_key().to_bytes();

        let dir =
            std::env::temp_dir().join(format!("ualbf_test_signing_key_{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let raw_path = dir.join("signing_key.bin");
        fs::write(&raw_path, seed).unwrap();
        let raw_loaded = load_signing_key(Some(raw_path.to_str().unwrap()), false).unwrap();
        assert_eq!(raw_loaded.verifying_key().to_bytes(), expected_pub);

        let hex_path = dir.join("signing_key.hex");
        let hex_content = format!("{}\n", hex::encode(seed));
        fs::write(&hex_path, &hex_content).unwrap();
        let hex_loaded = load_signing_key(Some(hex_path.to_str().unwrap()), false).unwrap();
        assert_eq!(hex_loaded.verifying_key().to_bytes(), expected_pub);

        let bad_path = dir.join("bad_key.txt");
        let secret_sentinel = "super_secret_invalid_material_12345";
        fs::write(&bad_path, secret_sentinel).unwrap();
        let err = load_signing_key(Some(bad_path.to_str().unwrap()), false).unwrap_err();
        assert!(err.contains("invalid Ed25519 signing key format"));
        assert!(
            !err.contains(secret_sentinel),
            "Error message must never leak key material"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_compute_required_trace_hash_fails_when_missing_and_hashes_when_present() {
        let dir =
            std::env::temp_dir().join(format!("ualbf_test_trace_hash_{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let missing_path = dir.join("missing_trace.jsonl");
        let err = compute_required_trace_hash(missing_path.to_str().unwrap()).unwrap_err();
        assert!(err.contains("missing"));

        let trace_path = dir.join("trace.jsonl");
        let line = r#"{"work_unit_id":0,"step_index":0,"factors":[3],"n_l":"9","s_l":"13","reason":"target_bound","event_kind":"prune","verification_status":"lean: UALBF.Engine.ruleA_safe"}"#;
        fs::write(&trace_path, format!("{}\n", line)).unwrap();

        let digest = compute_required_trace_hash(trace_path.to_str().unwrap()).unwrap();
        assert_eq!(digest.len(), 64);
        let mut hasher = Sha256::new();
        hasher.update(format!("{}\n", line).as_bytes());
        assert_eq!(digest, hex::encode(hasher.finalize()));
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_check_signing_preflight_behavior() {
        // Signing disabled, standard bounds, standalone/controller, no --skip-cert => fails with code 2
        let err = check_signing_preflight(false, false, false, "standalone").unwrap_err();
        assert_eq!(err.exit_code(), EXIT_CONFIG_ERROR);
        let msg = err.to_string();
        assert!(msg.contains("--skip-cert"));
        assert!(msg.contains("cargo run --release"));

        let ctrl_err = check_signing_preflight(false, false, false, "controller").unwrap_err();
        assert_eq!(ctrl_err.exit_code(), EXIT_CONFIG_ERROR);

        // Allowed when signing enabled, or --skip-cert, or custom bounds, or worker mode
        assert!(check_signing_preflight(true, false, false, "standalone").is_ok());
        assert!(check_signing_preflight(false, true, false, "standalone").is_ok());
        assert!(check_signing_preflight(false, false, true, "standalone").is_ok());
        assert!(check_signing_preflight(false, false, false, "worker").is_ok());
    }

    fn build_valid_test_manifest_json(
        verus_hashes: &std::collections::HashMap<String, String>,
        bounds_hash: &str,
    ) -> serde_json::Value {
        let thm_name = "UALBF.Test.proven_theorem";
        let thm_file = "nonexistent_test_file.lean";
        let thm_status = "proven";
        let mut hasher = Sha256::new();
        hasher.update(format!("{}|{}|{}", thm_name, thm_file, thm_status).as_bytes());
        let thm_checksum = hex::encode(hasher.finalize());

        let mut bindings = serde_json::Map::new();
        for fn_name in REQUIRED_GHOST_FUNCTIONS {
            bindings.insert(
                (*fn_name).to_string(),
                serde_json::json!({
                    "lean_theorem": thm_name,
                    "theorem_hash": thm_checksum,
                }),
            );
        }

        serde_json::json!({
            "theorems": [{
                "name": thm_name,
                "file": thm_file,
                "status": thm_status,
                "checksum": thm_checksum,
            }],
            "verus_hashes": verus_hashes,
            "ghost_pruning_bindings": bindings,
            "bounds_manifest_hash": bounds_hash,
        })
    }

    #[test]
    fn test_load_and_verify_manifest_typed_errors() {
        let dir =
            std::env::temp_dir().join(format!("ualbf_test_manifest_errors_{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();

        let mut verus_hashes = std::collections::HashMap::new();
        verus_hashes.insert("fn_a".to_string(), "hash_a".to_string());
        let bounds_hash = "bounds_hash_123";

        // 1. Missing manifest file -> ManifestRead (exit code 3)
        let missing_path = dir.join("missing.json");
        let err =
            load_and_verify_manifest(missing_path.to_str().unwrap(), &verus_hashes, bounds_hash)
                .unwrap_err();
        assert!(matches!(err, StartupError::ManifestRead { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 2. Malformed JSON -> ManifestParse (exit code 3)
        let bad_json_path = dir.join("bad.json");
        fs::write(&bad_json_path, "{ not valid json").unwrap();
        let err =
            load_and_verify_manifest(bad_json_path.to_str().unwrap(), &verus_hashes, bounds_hash)
                .unwrap_err();
        assert!(matches!(err, StartupError::ManifestParse { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 3. Valid manifest succeeds
        let valid_path = dir.join("valid.json");
        let valid_val = build_valid_test_manifest_json(&verus_hashes, bounds_hash);
        fs::write(
            &valid_path,
            serde_json::to_string_pretty(&valid_val).unwrap(),
        )
        .unwrap();
        let (_m, hash) =
            load_and_verify_manifest(valid_path.to_str().unwrap(), &verus_hashes, bounds_hash)
                .expect("valid manifest should verify");
        assert_eq!(hash.len(), 64);

        // 4. Verus hash mismatch -> VerusHashMismatch (exit code 3)
        let mut wrong_verus = verus_hashes.clone();
        wrong_verus.insert("fn_a".to_string(), "different".to_string());
        let err = load_and_verify_manifest(valid_path.to_str().unwrap(), &wrong_verus, bounds_hash)
            .unwrap_err();
        assert!(matches!(err, StartupError::VerusHashMismatch { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 5. Bounds hash mismatch -> BoundsHashMismatch (exit code 3)
        let err = load_and_verify_manifest(
            valid_path.to_str().unwrap(),
            &verus_hashes,
            "different_bounds_hash",
        )
        .unwrap_err();
        assert!(matches!(err, StartupError::BoundsHashMismatch { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 6. Theorem checksum mismatch -> TheoremChecksumMismatch (exit code 3)
        let mut bad_checksum = valid_val.clone();
        bad_checksum["theorems"][0]["checksum"] = serde_json::json!("tampered_checksum");
        let bad_checksum_path = dir.join("bad_checksum.json");
        fs::write(
            &bad_checksum_path,
            serde_json::to_string_pretty(&bad_checksum).unwrap(),
        )
        .unwrap();
        let err = load_and_verify_manifest(
            bad_checksum_path.to_str().unwrap(),
            &verus_hashes,
            bounds_hash,
        )
        .unwrap_err();
        assert!(matches!(err, StartupError::TheoremChecksumMismatch { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 7. Incomplete proof (sorry) -> IncompleteProofs (exit code 3)
        let mut sorry_val = valid_val.clone();
        sorry_val["theorems"][0]["status"] = serde_json::json!("sorry");
        let mut hasher = Sha256::new();
        hasher.update(b"UALBF.Test.proven_theorem|nonexistent_test_file.lean|sorry");
        sorry_val["theorems"][0]["checksum"] = serde_json::json!(hex::encode(hasher.finalize()));
        let sorry_path = dir.join("sorry.json");
        fs::write(
            &sorry_path,
            serde_json::to_string_pretty(&sorry_val).unwrap(),
        )
        .unwrap();
        let err =
            load_and_verify_manifest(sorry_path.to_str().unwrap(), &verus_hashes, bounds_hash)
                .unwrap_err();
        assert!(matches!(err, StartupError::IncompleteProofs { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 8. Missing ghost_pruning_bindings -> MissingGhostPruningBindings (exit code 3)
        let mut no_ghost = valid_val.clone();
        no_ghost
            .as_object_mut()
            .unwrap()
            .remove("ghost_pruning_bindings");
        let no_ghost_path = dir.join("no_ghost.json");
        fs::write(
            &no_ghost_path,
            serde_json::to_string_pretty(&no_ghost).unwrap(),
        )
        .unwrap();
        let err =
            load_and_verify_manifest(no_ghost_path.to_str().unwrap(), &verus_hashes, bounds_hash)
                .unwrap_err();
        assert!(matches!(err, StartupError::MissingGhostPruningBindings));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        let _ = fs::remove_dir_all(&dir);
    }
}
