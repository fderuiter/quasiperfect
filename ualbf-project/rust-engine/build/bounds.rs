use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;

pub use verification_lib::manifest::{GhostBinding, ProofManifest, Theorem};

#[derive(Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct Citation {
    pub author: String,
    pub year: String,
    pub title: String,
    pub identifier: String,
}

#[derive(Deserialize, Debug, Clone)]
pub struct PrasadSunithaBounds {
    pub proof_bound: u64,
    pub engine_justified_gap: u64,
    pub is_axiomatic: bool,
    pub citation: Option<Citation>,
}

#[derive(Deserialize, Debug, Clone)]
pub struct BaselineBounds {
    pub proof_bound: u64,
    pub engine_justified_gap: u64,
    pub is_axiomatic: bool,
    pub citation: Option<Citation>,
}

#[derive(Deserialize, Debug, Clone)]
pub struct BoundValueU32 {
    pub value: u32,
    pub is_axiomatic: bool,
    pub citation: Option<Citation>,
}

#[derive(Deserialize, Debug, Clone)]
pub struct BoundValueU64 {
    pub value: u64,
    pub is_axiomatic: bool,
    pub citation: Option<Citation>,
}

#[derive(Deserialize, Debug, Clone)]
pub struct BoundValueUsize {
    pub value: usize,
    pub is_axiomatic: bool,
    pub citation: Option<Citation>,
}

#[derive(Deserialize, Debug, Clone)]
pub struct PollardRhoBounds {
    pub iteration_limit: u32,
    pub batch_size: u32,
    pub is_axiomatic: bool,
    pub citation: Option<Citation>,
}

#[derive(Deserialize, Debug, Clone)]
pub struct RaycastBounds {
    pub chunk_size: usize,
    pub is_axiomatic: bool,
}

#[derive(Deserialize, Debug, Clone)]
pub struct SearchBounds {
    pub target_min_log10: BoundValueU32,
    pub target_max_log10: BoundValueU32,
    pub sieve_limit: BoundValueUsize,
    pub max_exponent: BoundValueU32,
    pub prefix_stop_threshold: BoundValueU64,
    pub pollard_rho: PollardRhoBounds,
    pub raycast: RaycastBounds,
    pub prime_split_threshold: Option<BoundValueU64>,
    pub trial_division_limit: Option<BoundValueUsize>,
}

#[derive(Deserialize, Debug, Clone)]
pub struct OmegaBounds {
    pub prasad_sunitha: PrasadSunithaBounds,
    pub div_5_coprime_3: Option<PrasadSunithaBounds>,
    pub hagis1982: BaselineBounds,
}

#[derive(Deserialize, Debug, Clone)]
pub struct EulerCeiling {
    pub num: u64,
    pub den: u64,
    pub is_axiomatic: bool,
    pub citation: Option<Citation>,
}

#[derive(Deserialize, Debug, Clone)]
pub struct OverflowThreshold {
    pub num: u64,
    pub den: u64,
    pub is_axiomatic: bool,
}

#[derive(Deserialize, Debug, Clone)]
pub struct ConjecturalBounds {
    pub active: bool,
    pub conjecture_name: String,
    pub target_max_log10_ceiling: u32,
}

#[derive(Deserialize, Debug, Clone)]
pub struct BoundsManifest {
    pub omega_bounds: OmegaBounds,
    pub search_bounds: SearchBounds,
    pub euler_ceiling: EulerCeiling,
    pub overflow_threshold: OverflowThreshold,
    pub conjectural_bounds: Option<ConjecturalBounds>,
}

pub fn parse_bounds_manifest(content: &str) -> Result<BoundsManifest, String> {
    serde_json::from_str(content)
        .map_err(|e| format!("Failed to parse bounds_manifest.json: {}", e))
}

pub fn validate_bounds_manifest(manifest: &BoundsManifest) -> Result<(), String> {
    if let Some(ref prime_split) = manifest.search_bounds.prime_split_threshold {
        let val = prime_split.value;
        if val != 61 {
            return Err(format!(
                "FATAL: Invalid configuration! The configured prime split threshold ({}) does not equal the baseline of 61. The threshold must equal 61.",
                val
            ));
        }
    } else {
        return Err("FATAL: prime_split_threshold not found in bounds_manifest.json!".to_string());
    }

    if let Some(ref trial_div) = manifest.search_bounds.trial_division_limit {
        let val = trial_div.value;
        if val > 100_000_000 {
            return Err(format!(
                "FATAL: Invalid configuration! Configured value for trial_division_limit ({}) exceeds maximum safe limit allowed (100000000).",
                val
            ));
        }
    }

    if let Some(ref cb) = manifest.conjectural_bounds {
        if cb.active {
            let floor = manifest.search_bounds.target_min_log10.value;
            let ceiling = cb.target_max_log10_ceiling;
            if ceiling < floor {
                return Err(format!(
                    "FATAL: Conflicting bounds parameters detected! Active conjectural ceiling (target_max_log10_ceiling = {}) is set below the target search floor (target_min_log10 = {}). This configuration is invalid.",
                    ceiling, floor
                ));
            }
        }
    }

    if manifest.omega_bounds.hagis1982.is_axiomatic
        && manifest.omega_bounds.hagis1982.citation.is_none()
    {
        return Err(
            "FATAL: baseline bound marked axiomatic but lacks citation metadata.".to_string(),
        );
    }
    if manifest.search_bounds.target_min_log10.is_axiomatic {
        return Err(
            "FATAL: search engine floor (target_min_log10) cannot rely on axiomatic assumptions."
                .to_string(),
        );
    }
    if manifest.omega_bounds.prasad_sunitha.is_axiomatic
        && manifest.omega_bounds.prasad_sunitha.citation.is_none()
    {
        return Err(
            "FATAL: prasad_sunitha marked axiomatic but lacks citation metadata.".to_string(),
        );
    }
    if let Some(ref div_5) = manifest.omega_bounds.div_5_coprime_3 {
        if div_5.is_axiomatic && div_5.citation.is_none() {
            return Err(
                "FATAL: div_5_coprime_3 marked axiomatic but lacks citation metadata.".to_string(),
            );
        }
    }
    if manifest.euler_ceiling.is_axiomatic && manifest.euler_ceiling.citation.is_none() {
        return Err(
            "FATAL: euler_ceiling marked axiomatic but lacks citation metadata.".to_string(),
        );
    }

    let target_min_log10 = manifest.search_bounds.target_min_log10.value;
    let target_max_log10 = manifest.search_bounds.target_max_log10.value;
    if target_min_log10 > target_max_log10 {
        return Err(format!(
            "FATAL: target_min_log10 ({}) exceeds target_max_log10 ({}). Inverted range boundaries are not permitted.",
            target_min_log10, target_max_log10
        ));
    }

    let prasad_proof = manifest.omega_bounds.prasad_sunitha.proof_bound;
    let primes = [
        7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
    ];
    let mut min_val: f64 = 1.0;
    for &p in primes.iter().take(prasad_proof as usize) {
        min_val *= (p as f64) * (p as f64);
    }
    let verified_floor = min_val.log10().floor() as u32;
    if target_max_log10 < verified_floor {
        return Err(format!(
            "FATAL: target_max_log10 ({}) cannot be lower than the highest available verified bound ({}).",
            target_max_log10, verified_floor
        ));
    }

    Ok(())
}

pub fn parse_proof_manifest(content: &str) -> Result<ProofManifest, String> {
    verification_lib::manifest::parse_proof_manifest(content)
        .map_err(|e| format!("Failed to parse proof_manifest.json: {}", e))
}

pub fn validate_proof_manifest(
    proof_manifest: &ProofManifest,
    current_bounds_manifest_hash: &str,
) -> Result<(), String> {
    verification_lib::manifest::validate_proof_manifest(
        proof_manifest,
        current_bounds_manifest_hash,
    )
    .map_err(|e| e.to_string())
}

pub fn validate_schema_hash_sync(
    schema_manifest_content: &str,
    generated_rs_content: &str,
    error_message: &str,
) -> Result<(), String> {
    let mut hasher = Sha256::new();
    hasher.update(schema_manifest_content.as_bytes());
    let current_schema_hash = hex::encode(hasher.finalize());

    if let Some(idx) = generated_rs_content.find("pub const EXPORTED_SCHEMA_MANIFEST_HASH") {
        let rest = &generated_rs_content[idx..];
        let start = rest.find('"').unwrap_or(0) + 1;
        let end = rest[start..].find('"').unwrap_or(0) + start;
        if start < end {
            let recorded_hash = &rest[start..end];
            if current_schema_hash != recorded_hash {
                return Err(format!(
                    "{}\n\
                     Current hash : {}\n\
                     Recorded hash: {}\n\
                     Please run `scripts/export_lean_specs.py` to update before building.",
                    error_message, current_schema_hash, recorded_hash
                ));
            }
        }
    }
    Ok(())
}

pub fn validate_bounds_hash_sync(
    manifest_content: &str,
    manifest_constants_content: &str,
) -> Result<(), String> {
    let mut hasher = Sha256::new();
    hasher.update(manifest_content.as_bytes());
    let current_manifest_hash = hex::encode(hasher.finalize());

    let idx = manifest_constants_content
        .find("pub const MANIFEST_HASH")
        .ok_or_else(|| {
            "FATAL: Mathematical Bound Synchronization Guardrail Triggered!\n\
             `MANIFEST_HASH` constant not found in `src/manifest_constants.rs`.\n\
             Please run `scripts/export_lean_specs.py` (or `make rust`) to regenerate \
             `src/manifest_constants.rs` before building the engine."
                .to_string()
        })?;
    let rest = &manifest_constants_content[idx..];
    let start = rest.find('"').ok_or_else(|| {
        "FATAL: Malformed `MANIFEST_HASH` in `src/manifest_constants.rs`.".to_string()
    })? + 1;
    let end = rest[start..].find('"').ok_or_else(|| {
        "FATAL: Malformed `MANIFEST_HASH` in `src/manifest_constants.rs`.".to_string()
    })? + start;
    let recorded_hash = &rest[start..end];
    if current_manifest_hash != recorded_hash {
        return Err(format!(
            "FATAL: Mathematical Bound Synchronization Guardrail Triggered!\n\
             The contents of 'bounds_manifest.json' have changed, but the generated constants \
             have not been regenerated. This risks a silent desynchronization between \
             mathematical bounds and verified specifications.\n\
             Current hash : {}\n\
             Recorded hash: {}\n\
             Please run `scripts/export_lean_specs.py` (or `make rust`) to update the exported \
             specifications before building the engine.",
            current_manifest_hash, recorded_hash
        ));
    }
    Ok(())
}

/// Validates `bounds_manifest.json`, schema/bounds generated code synchronization,
/// and `proof_manifest.json` against the current bounds hash.
pub fn verify_bounds_and_manifests(manifest_dir: &Path) {
    let manifest_path = manifest_dir.join("../bounds_manifest.json");
    if !manifest_path.exists() {
        panic!(
            "FATAL: bounds_manifest.json not found at {}. \
             The build requires a valid manifest to generate verified constants.",
            manifest_path.display()
        );
    }

    let manifest_content =
        fs::read_to_string(&manifest_path).expect("Failed to read bounds_manifest.json");
    let manifest = parse_bounds_manifest(&manifest_content).unwrap_or_else(|e| panic!("{}", e));
    if let Err(e) = validate_bounds_manifest(&manifest) {
        panic!("{}", e);
    }

    let mut hasher = Sha256::new();
    hasher.update(manifest_content.as_bytes());
    let current_manifest_hash = hex::encode(hasher.finalize());

    let schema_manifest_path = manifest_dir.join("../schema_manifest.json");
    if schema_manifest_path.exists() {
        let schema_manifest_content =
            fs::read_to_string(&schema_manifest_path).expect("Failed to read schema_manifest.json");

        let schema_gen_path = manifest_dir.join("src/schema_generated.rs");
        if schema_gen_path.exists() {
            let schema_gen_content =
                fs::read_to_string(&schema_gen_path).expect("Failed to read schema_generated.rs");
            if let Err(e) = validate_schema_hash_sync(
                &schema_manifest_content,
                &schema_gen_content,
                "FATAL: Schema Manifest Synchronization Guardrail Triggered!\n\
                 The contents of 'schema_manifest.json' have changed, but the generated types \
                 have not been regenerated.",
            ) {
                panic!("{}", e);
            }
        }

        let ffi_gen_path = manifest_dir.join("src/ffi_generated.rs");
        if ffi_gen_path.exists() {
            let ffi_gen_content =
                fs::read_to_string(&ffi_gen_path).expect("Failed to read ffi_generated.rs");
            if let Err(e) = validate_schema_hash_sync(
                &schema_manifest_content,
                &ffi_gen_content,
                "FATAL: FFI bindings out of sync with schema manifest!",
            ) {
                panic!("{}", e);
            }
        }
    }

    let manifest_constants_path = manifest_dir.join("src/manifest_constants.rs");
    if manifest_constants_path.exists() {
        let manifest_constants_content = fs::read_to_string(&manifest_constants_path)
            .expect("Failed to read manifest_constants.rs");
        if let Err(e) = validate_bounds_hash_sync(&manifest_content, &manifest_constants_content) {
            panic!("{}", e);
        }
    } else {
        println!("cargo:warning=manifest_constants.rs not found, skipping manifest hash check. Please ensure specifications are exported.");
    }

    let proof_manifest_path = manifest_dir.join("../proof_manifest.json");
    if !proof_manifest_path.exists() {
        panic!("FATAL: proof_manifest.json not found!");
    }
    let proof_manifest_content =
        fs::read_to_string(&proof_manifest_path).expect("Failed to read proof_manifest.json");
    let proof_manifest =
        parse_proof_manifest(&proof_manifest_content).unwrap_or_else(|e| panic!("{}", e));

    if let Err(e) = validate_proof_manifest(&proof_manifest, &current_manifest_hash) {
        panic!("{}", e);
    }
}
