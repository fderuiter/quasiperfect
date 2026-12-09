// build.rs — Compile the Lean 4 C-IR for UALBF and link it with the Lean runtime.

use serde::Deserialize;
use std::collections::HashMap;
use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

pub use verification_lib::{
    clean_source, compute_verified_core_hash_runtime, count_non_literal_braces,
    discover_core_tcb_files,
};

pub fn compute_compile_time_tcb_directives(
    repo_root: &std::path::Path,
) -> Result<(String, Vec<String>), String> {
    let discovery = discover_core_tcb_files(repo_root)
        .map_err(|e| format!("FATAL: Failed to discover core TCB files: {}", e))?;
    let hash = compute_verified_core_hash_runtime(repo_root)
        .map_err(|e| format!("FATAL: Failed to compute compile-time core TCB hash: {}", e))?;

    let mut directives = Vec::with_capacity(discovery.dirs.len() + discovery.files.len());
    for dir in &discovery.dirs {
        directives.push(format!("cargo:rerun-if-changed=../{}", dir));
    }
    for file in &discovery.files {
        directives.push(format!("cargo:rerun-if-changed=../{}", file));
    }
    Ok((hash, directives))
}

pub const REQUIRED_LEAN_SYMBOLS: &[&str] = &[
    "ualbf_compute_sigma",
    "ualbf_mod_inverse_opt",
    "ualbf_check_mod_3",
    "ualbf_check_mod_5",
    "ualbf_check_mod_8",
    "ualbf_check_mod_9",
    "ualbf_check_crt_1155_limbs",
    "ualbf_check_touchard",
    "ualbf_cyclotomic_eval_pub",
    "ualbf_target_abundance_num",
    "ualbf_target_abundance_den",
    "ualbf_check_starvation_kill",
    "ualbf_check_cdg_forced_kill",
];

#[derive(Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct Theorem {
    pub name: String,
    pub file: String,
    pub status: String,
    pub checksum: String,
    #[serde(default)]
    pub hypothesis_dependency: Option<String>,
}

#[derive(Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct GhostBinding {
    pub lean_theorem: String,
    pub theorem_hash: String,
}

#[derive(Deserialize, Debug, Clone)]
pub struct ProofManifest {
    pub theorems: Vec<Theorem>,
    pub verified_logic_hash: String,
    pub verified_extension_hash: String,
    pub ghost_pruning_bindings: Option<HashMap<String, GhostBinding>>,
    pub proof_files: Vec<serde_json::Value>,
    pub bounds_manifest_hash: String,
}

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

// --- Pure Helper Functions for Manifest Parsing & Validation ---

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
    serde_json::from_str(content).map_err(|e| format!("Failed to parse proof_manifest.json: {}", e))
}

pub fn validate_proof_manifest(
    proof_manifest: &ProofManifest,
    current_bounds_manifest_hash: &str,
) -> Result<(), String> {
    if proof_manifest.bounds_manifest_hash != current_bounds_manifest_hash {
        return Err(format!(
            "FATAL: Configuration mismatch. The proof manifest bounds hash ('{}') does not match current bounds_manifest.json hash ('{}').",
            proof_manifest.bounds_manifest_hash,
            current_bounds_manifest_hash
        ));
    }

    // Verify theorem statuses: proven theorems or conjectural theorems with hypothesis_dependency
    for thm in &proof_manifest.theorems {
        if thm.status == "conjectural" {
            if thm
                .hypothesis_dependency
                .as_ref()
                .is_none_or(|s| s.trim().is_empty())
            {
                return Err(format!(
                    "FATAL: Conjectural theorem '{}' in '{}' lacks required 'hypothesis_dependency'. Compilation halted.",
                    thm.name, thm.file
                ));
            }
        } else if thm.status != "proven" {
            return Err(format!(
                "FATAL: Theorem '{}' in '{}' is incomplete (status: {}). Compilation halted.",
                thm.name, thm.file, thm.status
            ));
        }
    }

    let required_ghost_functions = [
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

    if let Some(ref bindings) = proof_manifest.ghost_pruning_bindings {
        let thm_map: HashMap<String, &Theorem> = proof_manifest
            .theorems
            .iter()
            .map(|t| (t.name.clone(), t))
            .collect();

        for fn_name in &required_ghost_functions {
            let binding = match bindings.get(*fn_name) {
                Some(b) => b,
                None => return Err(format!(
                    "FATAL: Search pruning assumption '{}' lacks a matching Lean 4 manifest entry in ghost_pruning_bindings!",
                    fn_name
                )),
            };

            let target_thm = match thm_map.get(&binding.lean_theorem) {
                Some(t) => t,
                None => {
                    return Err(format!(
                    "FATAL: Search pruning assumption '{}' references unknown Lean theorem '{}'!",
                    fn_name, binding.lean_theorem
                ))
                }
            };

            if target_thm.status != "proven" {
                return Err(format!(
                    "FATAL: Lean theorem '{}' bound to pruning assumption '{}' is incomplete (status: {}). Compilation halted.",
                    target_thm.name, fn_name, target_thm.status
                ));
            }

            if target_thm.checksum != binding.theorem_hash {
                return Err(format!(
                    "FATAL: SHA-256 hash mismatch for Lean theorem '{}' bound to pruning assumption '{}'! Expected: '{}', Found in binding: '{}'",
                    target_thm.name, fn_name, target_thm.checksum, binding.theorem_hash
                ));
            }
        }
    } else {
        return Err(
            "FATAL: proof_manifest.json is missing required 'ghost_pruning_bindings' field!"
                .to_string(),
        );
    }

    Ok(())
}

pub fn validate_schema_hash_sync(
    schema_manifest_content: &str,
    generated_rs_content: &str,
    error_message: &str,
) -> Result<(), String> {
    use sha2::{Digest, Sha256};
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
    use sha2::{Digest, Sha256};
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

pub const LEAN_FINGERPRINT_STAMP_FILE: &str = "lean_input_fingerprint.sha256";

const LEAN_ROOT_INPUT_FILES: &[&str] = &[
    "UALBF.lean",
    "lakefile.lean",
    "lake-manifest.json",
    "lean-toolchain",
    "ffi.c",
    "include/verification_lib.h",
];

fn normalize_posix_rel_path(path: &std::path::Path) -> String {
    path.components()
        .filter_map(|c| match c {
            std::path::Component::Normal(os) => Some(os.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect::<Vec<String>>()
        .join("/")
}

fn collect_lean_files_recursive(
    root: &std::path::Path,
    dir: &std::path::Path,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), String> {
    if !dir.is_dir() {
        return Ok(());
    }
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("Failed to read directory '{}': {}", dir.display(), e))?;
    for entry in entries {
        let entry = entry.map_err(|e| {
            format!(
                "Failed to read directory entry in '{}': {}",
                dir.display(),
                e
            )
        })?;
        let path = entry.path();
        let file_type = entry
            .file_type()
            .map_err(|e| format!("Failed to inspect '{}': {}", path.display(), e))?;
        if file_type.is_dir() {
            collect_lean_files_recursive(root, &path, out)?;
        } else if file_type.is_file()
            && path.extension().and_then(|ext| ext.to_str()) == Some("lean")
        {
            let rel = path.strip_prefix(root).map_err(|e| {
                format!(
                    "Failed to compute relative path for '{}': {}",
                    path.display(),
                    e
                )
            })?;
            out.push((normalize_posix_rel_path(rel), path));
        }
    }
    Ok(())
}

pub fn collect_lean_input_files(
    lean_project: &std::path::Path,
) -> Result<Vec<(String, PathBuf)>, String> {
    let mut files = Vec::new();
    for rel in LEAN_ROOT_INPUT_FILES {
        let abs = lean_project.join(rel);
        if abs.is_file() {
            files.push(((*rel).to_string(), abs));
        }
    }
    collect_lean_files_recursive(lean_project, &lean_project.join("UALBF"), &mut files)?;
    files.sort_by(|a, b| a.0.cmp(&b.0));
    files.dedup_by(|a, b| a.0 == b.0);
    Ok(files)
}

pub fn compute_lean_input_fingerprint(
    lean_project: &std::path::Path,
    lean_version: &str,
) -> Result<String, String> {
    use sha2::{Digest, Sha256};

    let files = collect_lean_input_files(lean_project)?;
    let mut hasher = Sha256::new();
    hasher.update(b"lean-version\0");
    hasher.update(lean_version.trim().as_bytes());
    hasher.update(b"\0");

    for (rel_path, abs_path) in files {
        let bytes = fs::read(&abs_path)
            .map_err(|e| format!("Failed to read Lean input '{}': {}", abs_path.display(), e))?;
        hasher.update(b"file\0");
        hasher.update(rel_path.as_bytes());
        hasher.update(b"\0");
        hasher.update((bytes.len() as u64).to_le_bytes());
        hasher.update(&bytes);
    }

    Ok(hex::encode(hasher.finalize()))
}

fn resolve_lean_version(lean_project: &std::path::Path, lean_sysroot: &str) -> String {
    let sysroot_lean = PathBuf::from(lean_sysroot).join("bin/lean");
    let lean_cmd: PathBuf = if !lean_sysroot.is_empty() && sysroot_lean.is_file() {
        sysroot_lean
    } else {
        PathBuf::from("lean")
    };

    if let Ok(output) = Command::new(&lean_cmd)
        .arg("--version")
        .current_dir(lean_project)
        .output()
    {
        if output.status.success() {
            let version = String::from_utf8_lossy(&output.stdout).trim().to_string();
            if !version.is_empty() {
                return version;
            }
        }
    }

    format!("sysroot:{}", lean_sysroot)
}

pub fn can_reuse_prebuilt_lean_artifacts(
    lean_project: &std::path::Path,
    stamp_path: &std::path::Path,
    current_fingerprint: &str,
    is_mock: bool,
    allow_unstamped_prebuilt: bool,
) -> bool {
    if is_mock {
        return false;
    }
    let ualbf_ir_dir = lean_project.join(".lake/build/ir/UALBF");
    let has_ir = ualbf_ir_dir.exists()
        && ualbf_ir_dir
            .read_dir()
            .is_ok_and(|mut entries| entries.next().is_some());
    let has_archive = lean_project.join(PREBUILT_LEAN_LIB_FILE).exists();
    if !has_ir || !has_archive {
        return false;
    }

    match fs::read_to_string(stamp_path) {
        Ok(recorded) => recorded.trim() == current_fingerprint,
        Err(_) => allow_unstamped_prebuilt,
    }
}

fn clear_readonly_recursively(path: &std::path::Path) {
    if let Ok(metadata) = fs::metadata(path) {
        let mut perms = metadata.permissions();
        if perms.readonly() {
            // Restore writability on read-only Nix/cache .lake/build artifacts only when a Lake rebuild is required.
            #[allow(clippy::permissions_set_readonly_false)]
            perms.set_readonly(false);
            let _ = fs::set_permissions(path, perms);
        }
    }
    if path.is_dir() {
        if let Ok(entries) = fs::read_dir(path) {
            for entry in entries.flatten() {
                clear_readonly_recursively(&entry.path());
            }
        }
    }
}

pub fn ensure_lake_build_writable(lake_build_dir: &std::path::Path) {
    if lake_build_dir.exists()
        && fs::metadata(lake_build_dir).is_ok_and(|m| m.permissions().readonly())
    {
        clear_readonly_recursively(lake_build_dir);
    }
}

pub fn audit_nm_symbol_table(nm_output: &str) -> Result<(), String> {
    let mut lean_defined = std::collections::HashSet::new();
    let mut current_obj = String::new();

    for raw_line in nm_output.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if line.ends_with(':') {
            current_obj = line.trim_end_matches(':').to_string();
            continue;
        }
        let parts: Vec<&str> = line.split_whitespace().collect();
        let (sym_type, raw_name) = match parts.as_slice() {
            [_, ty, name, ..] => (*ty, *name),
            [ty, name] => (*ty, *name),
            _ => continue,
        };
        if sym_type == "U" || sym_type == "u" {
            continue;
        }
        let name = raw_name.strip_prefix('_').unwrap_or(raw_name);
        let is_defined = matches!(sym_type, "T" | "D" | "R" | "B" | "S" | "W" | "C" | "G");
        if !is_defined {
            continue;
        }
        let in_c_shims = current_obj.contains("c_shims");
        if in_c_shims && REQUIRED_LEAN_SYMBOLS.contains(&name) {
            return Err(format!(
                "FATAL: Lean export '{}' is shadowed by C shim object '{}'!",
                name, current_obj
            ));
        }
        if !in_c_shims {
            lean_defined.insert(name.to_string());
        }
    }

    let missing: Vec<&str> = REQUIRED_LEAN_SYMBOLS
        .iter()
        .copied()
        .filter(|sym| !lean_defined.contains(*sym))
        .collect();
    if !missing.is_empty() {
        return Err(format!(
            "FATAL: Required Lean 4 compiled exports missing from linked archive: {:?}",
            missing
        ));
    }

    Ok(())
}

fn verify_compiled_lean_symbols(archives: &[PathBuf]) {
    let mut combined_nm = String::new();
    for archive in archives {
        let output = Command::new("nm")
            .args(["-g", archive.to_str().unwrap_or_default()])
            .output()
            .unwrap_or_else(|e| {
                panic!(
                    "FATAL: Failed to run `nm -g` on '{}' for Lean symbol audit: {}",
                    archive.display(),
                    e
                )
            });
        if !output.status.success() {
            panic!(
                "FATAL: `nm -g` failed on '{}': {}",
                archive.display(),
                String::from_utf8_lossy(&output.stderr)
            );
        }
        combined_nm.push_str(&String::from_utf8_lossy(&output.stdout));
        combined_nm.push('\n');
    }
    if let Err(e) = audit_nm_symbol_table(&combined_nm) {
        panic!("{}", e);
    }
}

/// Build script entry point that locates a Lean sysroot, compiles generated Lean C-IR into a static
/// library when available, and emits Cargo directives to link the Lean runtime and trigger reruns.
/// Links libstdc++ and records its directory as a runtime search path.
/// Under `nix develop` the compiler's libstdc++ lives in the Nix store,
/// which the system loader does not search, so test binaries failed to
/// start with "libstdc++.so.6: cannot open shared object file".
fn link_stdcxx() {
    let target = env::var("TARGET").unwrap_or_default();
    if target.contains("apple") || target.contains("freebsd") {
        println!("cargo:rustc-link-lib=dylib=c++");
    } else {
        println!("cargo:rustc-link-lib=dylib=stdc++");
    }
    let compiler = cc::Build::new().get_compiler();
    let Ok(output) = Command::new(compiler.path())
        .arg("-print-file-name=libstdc++.so")
        .output()
    else {
        return;
    };
    let path = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
    // Without a match the compiler echoes the bare file name back.
    if !output.status.success() || !path.is_absolute() {
        return;
    }
    // The unversioned name may be a symlink into another directory; search
    // both its own directory and that of the file it resolves to.
    let mut dirs: Vec<PathBuf> = Vec::new();
    for candidate in [Some(path.clone()), path.canonicalize().ok()]
        .into_iter()
        .flatten()
    {
        if let Some(dir) = candidate.parent() {
            if !dirs.iter().any(|d| d == dir) {
                dirs.push(dir.to_path_buf());
            }
        }
    }
    for dir in dirs {
        println!("cargo:rustc-link-search=native={}", dir.display());
        println!("cargo:rustc-link-arg=-Wl,-rpath,{}", dir.display());
    }
}

/// Static library `lake build UALBF:static` writes. Lake prefixes the package
/// name, so the archive is `libualbf_UALBF.a`, not `libUALBF.a`.
const PREBUILT_LEAN_LIB_NAME: &str = "ualbf_UALBF";
const PREBUILT_LEAN_LIB_FILE: &str = ".lake/build/lib/libualbf_UALBF.a";

fn main() {
    let manifest_dir = env::var("CARGO_MANIFEST_DIR").unwrap();
    println!("cargo:rerun-if-env-changed=UALBF_RUN_BUILD_LITERALS_CHECK");
    println!("cargo:rerun-if-env-changed=UALBF_BUILD_DIAGNOSTICS");
    let build_diagnostics = env::var("UALBF_BUILD_DIAGNOSTICS").unwrap_or_default() == "1";
    if env::var("UALBF_RUN_BUILD_LITERALS_CHECK").unwrap_or_default() == "1" {
        println!("cargo:rerun-if-changed=../scripts/check_literals.py");
        let check_literals_script =
            PathBuf::from(&manifest_dir).join("../scripts/check_literals.py");
        let scan_status = Command::new("python3")
            .arg(&check_literals_script)
            .current_dir(&manifest_dir)
            .status()
            .expect("Failed to run literal scanner");
        if !scan_status.success() {
            panic!("Mathematical literals found in pruning logic! Verify that all dynamic bounds are mapped to Lean FFI.");
        }
    }
    let lean_project = PathBuf::from(&manifest_dir).join("../lean4-proofs");

    // --- 0. Read bounds_manifest.json and generate constants ---
    let manifest_path = PathBuf::from(&manifest_dir).join("../bounds_manifest.json");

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

    use sha2::{Digest, Sha256};
    let mut hasher = Sha256::new();
    hasher.update(manifest_content.as_bytes());
    let current_manifest_hash = hex::encode(hasher.finalize());

    let manifest_constants_path = PathBuf::from(&manifest_dir).join("src/manifest_constants.rs");

    // --- Schema Manifest Synchronization Guardrail ---
    let schema_manifest_path = PathBuf::from(&manifest_dir).join("../schema_manifest.json");
    if schema_manifest_path.exists() {
        let schema_manifest_content =
            fs::read_to_string(&schema_manifest_path).expect("Failed to read schema_manifest.json");

        let schema_gen_path = PathBuf::from(&manifest_dir).join("src/schema_generated.rs");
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

        let ffi_gen_path = PathBuf::from(&manifest_dir).join("src/ffi_generated.rs");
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

    if manifest_constants_path.exists() {
        let manifest_constants_content = fs::read_to_string(&manifest_constants_path)
            .expect("Failed to read manifest_constants.rs");
        if let Err(e) = validate_bounds_hash_sync(&manifest_content, &manifest_constants_content) {
            panic!("{}", e);
        }
    } else {
        println!("cargo:warning=manifest_constants.rs not found, skipping manifest hash check. Please ensure specifications are exported.");
    }

    // --- Proof Manifest Check ---
    let proof_manifest_path = PathBuf::from(&manifest_dir).join("../proof_manifest.json");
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

    // --- Compile-time Core TCB Hash & Rerun Directives ---
    let repo_root = PathBuf::from(&manifest_dir).join("..");
    let (tcb_hash, tcb_directives) =
        compute_compile_time_tcb_directives(&repo_root).unwrap_or_else(|e| panic!("{}", e));
    let out_dir = env::var("OUT_DIR").expect("OUT_DIR must be set by Cargo");
    fs::write(
        PathBuf::from(&out_dir).join("verified_logic_hash.txt"),
        &tcb_hash,
    )
    .expect("Failed to write verified_logic_hash.txt");
    for directive in tcb_directives {
        println!("{}", directive);
    }

    println!("cargo:rustc-check-cfg=cfg(unverified_build)");
    println!("cargo:rerun-if-changed=../bounds_manifest.json");
    println!("cargo:rerun-if-changed=../schema_manifest.json");

    // --- 1. Resolve Lean sysroot ---
    if env::var("ALLOW_UNVERIFIED_BUILD").is_ok() || env::var("UALBF_SKIP_VALIDATION").is_ok() {
        panic!("FATAL: Bypass options are deprecated. Verification cannot be skipped.");
    }

    let sysroot_env = env::var("LEAN_SYSROOT").unwrap_or_default();
    let is_mock = env::var("MOCK_LEAN").unwrap_or_default() == "1"
        || sysroot_env == "DUMMY"
        || sysroot_env.contains("mock_lean_sysroot");
    let mut lean_sysroot = sysroot_env;
    if env::var("MOCK_LEAN").unwrap_or_default() == "1" {
        lean_sysroot = "DUMMY".to_string();
    }

    if lean_sysroot.is_empty() {
        if let Ok(output) = Command::new("lean")
            .arg("--print-prefix")
            .current_dir(&lean_project)
            .output()
        {
            if output.status.success() {
                let prefix = String::from_utf8_lossy(&output.stdout).trim().to_string();
                if !prefix.is_empty() {
                    lean_sysroot = prefix;
                }
            }
        }
    }

    if lean_sysroot.is_empty() || lean_sysroot == "DUMMY" {
        let allow_fallback = env::var("CARGO_FEATURE_ALLOW_UNVERIFIED_STUB_FALLBACK").is_ok();
        if !allow_fallback {
            panic!(
                "FATAL: Lean sysroot not found or set to DUMMY (LEAN_SYSROOT='{}'). Verified Lean toolchain is required. To explicitly allow unverified fallback stubs when Lean is missing, run with `--features allow-unverified-stub-fallback`.",
                lean_sysroot
            );
        }

        println!(
            "cargo:warning=Lean sysroot not found or set to DUMMY (LEAN_SYSROOT='{}'). 'allow-unverified-stub-fallback' feature flag is active; continuing build with unverified fallback stubs.",
            lean_sysroot
        );
        println!("cargo:rustc-cfg=unverified_build");

        let mut builder = cc::Build::new();
        builder.warnings(false).opt_level(2);
        builder.file("src/unverified/dummy_ffi.c");
        builder.compile("ualbf_shims");

        let target = env::var("TARGET").unwrap_or_default();
        if target.contains("apple") {
            println!("cargo:rustc-link-lib=dylib=c++");
        } else {
            link_stdcxx();
        }

        println!("cargo:rerun-if-changed=src/unverified/dummy_ffi.c");
        println!("cargo:rerun-if-changed=src/c_shims.c");
        println!("cargo:rerun-if-changed=../bounds_manifest.json");
        println!("cargo:rerun-if-changed=../schema_manifest.json");
        return;
    }

    let lean_include = PathBuf::from(&lean_sysroot).join("include");
    let ir_dir = lean_project.join(".lake/build/ir");
    let is_gha = env::var("GITHUB_ACTIONS").unwrap_or_default() == "true";
    let is_nix_sandbox = env::var_os("NIX_BUILD_TOP").is_some();
    let lean_version = resolve_lean_version(&lean_project, &lean_sysroot);
    let current_lean_fingerprint = compute_lean_input_fingerprint(&lean_project, &lean_version)
        .unwrap_or_else(|e| panic!("FATAL: Failed to compute Lean input fingerprint: {}", e));
    let fingerprint_stamp_path = PathBuf::from(&out_dir).join(LEAN_FINGERPRINT_STAMP_FILE);

    let has_prebuilt = can_reuse_prebuilt_lean_artifacts(
        &lean_project,
        &fingerprint_stamp_path,
        &current_lean_fingerprint,
        is_mock,
        is_gha || is_nix_sandbox,
    );

    let lake_success = if has_prebuilt {
        if !fingerprint_stamp_path.exists() {
            fs::write(&fingerprint_stamp_path, &current_lean_fingerprint)
                .expect("Failed to write Lean input fingerprint stamp");
        }
        if build_diagnostics {
            println!("cargo:warning=Reusing prebuilt Lean archive (fingerprint matched). Skipping lake build.");
        }
        true
    } else {
        ensure_lake_build_writable(&lean_project.join(".lake/build"));
        if build_diagnostics {
            println!("cargo:warning=Lean input fingerprint changed or prebuilt archive is missing. Running incremental lake build UALBF UALBF:static...");
        }
        let status = Command::new("lake")
            .args(["build", "UALBF", "UALBF:static"])
            .current_dir(&lean_project)
            .status();

        match status {
            Ok(exit_status) if exit_status.success() => {
                if !is_mock {
                    fs::write(&fingerprint_stamp_path, &current_lean_fingerprint)
                        .expect("Failed to write Lean input fingerprint stamp");
                }
                true
            }
            _ => false,
        }
    };

    if !lake_success {
        let build_dir = lean_project.join(".lake/build");
        eprintln!(
            "================================================================================"
        );
        eprintln!("FATAL: Lean proof verification failed!");
        eprintln!(
            "================================================================================"
        );
        eprintln!("The Lean verification tool returned a non-zero exit code during build.");
        eprintln!();
        eprintln!("Proof Logs / Build Directory:");
        eprintln!("    {}", build_dir.display());
        eprintln!();
        eprintln!("To troubleshoot and rerun the verification manually, execute:");
        eprintln!("    cd lean4-proofs && lake build UALBF UALBF:static");
        eprintln!(
            "================================================================================"
        );
        panic!("Lean verification failed. See diagnostics above.");
    }

    // --- 2. Compile all UALBF C-IR files into a static library ---
    let mut c_files = Vec::new();
    fn visit_dirs(
        dir: &std::path::Path,
        c_files: &mut Vec<std::path::PathBuf>,
    ) -> std::io::Result<()> {
        if dir.is_dir() {
            for entry in std::fs::read_dir(dir)? {
                let entry = entry?;
                let path = entry.path();
                if path.is_dir() {
                    visit_dirs(&path, c_files)?;
                } else if path.extension().and_then(|s| s.to_str()) == Some("c") {
                    c_files.push(path);
                }
            }
        }
        Ok(())
    }
    if build_diagnostics {
        println!("cargo:warning=Diagnostic: ir_dir is: {}", ir_dir.display());
        println!(
            "cargo:warning=Diagnostic: ir_dir exists: {}",
            ir_dir.exists()
        );
    }
    if ir_dir.exists() {
        visit_dirs(&ir_dir, &mut c_files).unwrap();
        if build_diagnostics {
            println!(
                "cargo:warning=Diagnostic: Found {} C-IR files in {}",
                c_files.len(),
                ir_dir.display()
            );
            for f in &c_files {
                println!("cargo:warning=Diagnostic: C-IR file: {}", f.display());
            }
        }
    }

    let mut extern_funcs = std::collections::HashSet::new();
    let mut defined_funcs = std::collections::HashSet::new();

    for f in &c_files {
        if let Ok(content) = fs::read_to_string(f) {
            for mut line in content.lines() {
                line = line.trim();
                if let Some(idx) = line.find("extern lean_object* ") {
                    let rest = &line[idx + "extern lean_object* ".len()..];
                    if let Some(end) = rest.find('(') {
                        extern_funcs.insert(rest[..end].to_string());
                    }
                }
                if let Some(idx) = line.find("lean_object* initialize_") {
                    let rest = &line[idx + "lean_object* ".len()..];
                    if let Some(end) = rest.find('(') {
                        extern_funcs.insert(rest[..end].to_string());
                    }
                }
                if let Some(idx) = line.find("LEAN_EXPORT lean_object* ") {
                    let rest = &line[idx + "LEAN_EXPORT lean_object* ".len()..];
                    if let Some(end) = rest.find('(') {
                        defined_funcs.insert(rest[..end].to_string());
                    }
                }
            }
        }
    }

    let dynamic_stubs_path = PathBuf::from(&out_dir).join("dynamic_stubs.c");
    let mut stubs = String::new();
    stubs.push_str("#include <lean/lean.h>\n#include <stdlib.h>\n\n");

    let mut extern_funcs_sorted: Vec<_> = extern_funcs.into_iter().collect();
    extern_funcs_sorted.sort();

    for func in extern_funcs_sorted {
        if !defined_funcs.contains(&func)
            && !func.starts_with("initialize_Init")
            && !func.starts_with("initialize_Lean")
        {
            if func.starts_with("initialize_") {
                stubs.push_str(&format!("LEAN_EXPORT lean_object* {}(uint8_t builtin) {{ return lean_io_result_mk_ok(lean_box(0)); }}\n", func));
            } else if func.starts_with("lp_") {
                stubs.push_str(&format!(
                    "LEAN_EXPORT lean_object* {}() {{ abort(); return NULL; }}\n",
                    func
                ));
            }
        }
    }

    fs::write(&dynamic_stubs_path, stubs).expect("Failed to write dynamic stubs");
    let stubs_path = dynamic_stubs_path.clone();
    c_files.push(dynamic_stubs_path);

    for f in &c_files {
        assert!(
            f.exists(),
            "Missing C-IR file: {}. Did you run `lake build` in lean4-proofs/?",
            f.display()
        );
    }

    let prebuilt_lib_path = lean_project.join(PREBUILT_LEAN_LIB_FILE);
    let has_static_lean_lib = !is_mock && prebuilt_lib_path.exists();

    let mut builder = cc::Build::new();
    builder.include(&lean_include).warnings(false).opt_level(2);

    if has_static_lean_lib {
        builder.file(&stubs_path);
    } else {
        for f in &c_files {
            builder.file(f);
        }
    }

    builder.file("src/c_shims.c");
    println!("cargo:rerun-if-changed=src/c_shims.c");
    builder.compile("ualbf_shims");

    // --- Build-time Lean symbol audit (fail closed if any export is missing or shadowed) ---
    if !is_mock {
        let mut audit_archives = vec![PathBuf::from(&out_dir).join("libualbf_shims.a")];
        if has_static_lean_lib {
            audit_archives.push(prebuilt_lib_path);
        }
        verify_compiled_lean_symbols(&audit_archives);
    }

    // --- 3. Link the Lean runtime ---
    let lean_lib_dir = lean_project.join(".lake/build/lib");
    println!("cargo:rustc-link-search=native={}", lean_lib_dir.display());

    let lean_rt_dir = PathBuf::from(&lean_sysroot).join("lib/lean");
    println!("cargo:rustc-link-search=native={}", lean_rt_dir.display());

    let lean_root_lib = PathBuf::from(&lean_sysroot).join("lib");
    println!("cargo:rustc-link-search=native={}", lean_root_lib.display());

    // The dummy FFI build writes its archive into the same OUT_DIR. Remove any
    // copy left by an earlier unverified build (including the old libUALBF.a
    // name) so its no-op Lean runtime stubs cannot shadow the real runtime.
    for stale in ["libualbf_dummy_ffi.a", "libUALBF.a"] {
        let _ = fs::remove_file(PathBuf::from(&out_dir).join(stale));
    }

    // Link Lake's static archive whenever libualbf_UALBF.a is present.
    if has_static_lean_lib {
        println!("cargo:rustc-link-lib=static={}", PREBUILT_LEAN_LIB_NAME);
    }
    println!("cargo:rustc-link-lib=static=Init");
    println!("cargo:rustc-link-lib=static=leanrt");

    println!("cargo:rustc-link-lib=static=uv");
    println!("cargo:rustc-link-lib=static=gmp");

    // --- 4. System libraries ---
    if lean_root_lib.join("libc++.a").exists() {
        println!("cargo:rustc-link-lib=static=c++");
        if lean_root_lib.join("libc++abi.a").exists() {
            println!("cargo:rustc-link-lib=static=c++abi");
        }
    }
    let target = env::var("TARGET").unwrap_or_default();
    if target.contains("apple") {
        println!("cargo:rustc-link-lib=dylib=c++");
    } else {
        link_stdcxx();
    }

    // --- Git Commit Hash ---
    println!("cargo:rerun-if-env-changed=GIT_HASH");
    let git_hash = env::var("GIT_HASH")
        .ok()
        .map(|h| h.trim().to_string())
        .filter(|h| !h.is_empty())
        .or_else(|| {
            Command::new("git")
                .args(["rev-parse", "HEAD"])
                .current_dir(&manifest_dir)
                .output()
                .ok()
                .filter(|output| output.status.success())
                .and_then(|output| String::from_utf8(output.stdout).ok())
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
        });
    if let Some(hash) = git_hash {
        println!("cargo:rustc-env=GIT_HASH={}", hash);
    }

    // --- 5. Rerun triggers ---
    println!("cargo:rerun-if-changed=../lean4-proofs/UALBF.lean");
    println!("cargo:rerun-if-changed=../lean4-proofs/lakefile.lean");
    println!("cargo:rerun-if-changed=../lean4-proofs/lake-manifest.json");
    println!("cargo:rerun-if-changed=../lean4-proofs/lean-toolchain");
    println!("cargo:rerun-if-changed=../lean4-proofs/ffi.c");
    println!("cargo:rerun-if-changed=../lean4-proofs/include/verification_lib.h");
    println!("cargo:rerun-if-changed=../lean4-proofs/UALBF/FFI.lean");
    println!("cargo:rerun-if-changed=../lean4-proofs/UALBF/Basic.lean");
    println!("cargo:rerun-if-changed=../lean4-proofs/UALBF/Pure");
    println!("cargo:rerun-if-changed=../lean4-proofs/UALBF/QPN");
    println!("cargo:rerun-if-changed=../lean4-proofs/UALBF/Engine");
    if let Ok(lean_inputs) = collect_lean_input_files(&lean_project) {
        for (rel_path, _) in lean_inputs {
            if rel_path.starts_with("UALBF/") {
                println!("cargo:rerun-if-changed=../lean4-proofs/{}", rel_path);
            }
        }
    }
    println!("cargo:rerun-if-env-changed=LEAN_SYSROOT");
    println!("cargo:rerun-if-env-changed=MOCK_LEAN");
}
