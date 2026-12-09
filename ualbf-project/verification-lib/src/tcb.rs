pub const CORE_TCB_SOURCE_DIRS: &[&str] = &[
    "rust-engine/build",
    "rust-engine/src",
    "rust-engine/ualbf-macros/src",
];

pub const CORE_TCB_EXTRA_FILES: &[&str] = &[
    "bounds_manifest.json",
    "proof_manifest.json",
    "rust-engine/Cargo.toml",
    "rust-engine/build.rs",
    "verification-lib/src/manifest.rs",
];

/// Explicitly documented test-only Rust source files excluded from the core TCB hash.
/// Each file listed here is included only under `#[cfg(test)]` and is never compiled into
/// release engine binaries or proof-signing code paths.
pub const CORE_TCB_EXCLUDED_FILES: &[&str] = &[
    "rust-engine/src/biguint_verify_tests.rs",
    "rust-engine/src/dfs_tree/tests/active_mask_dfs.rs",
    "rust-engine/src/dfs_tree/tests/bounds_ffi.rs",
    "rust-engine/src/dfs_tree/tests/candidate_and_raycast.rs",
    "rust-engine/src/dfs_tree/tests/context_stack.rs",
    "rust-engine/src/dfs_tree/tests/evaluation_e2e.rs",
    "rust-engine/src/dfs_tree/tests/mod.rs",
    "rust-engine/src/dfs_tree/tests/offset_suffix_bounds.rs",
    "rust-engine/src/dfs_tree/tests/omega_render_io.rs",
    "rust-engine/src/dfs_tree/tests/omega_search_sharding.rs",
    "rust-engine/src/dfs_tree/tests/omega_verifier.rs",
    "rust-engine/src/dfs_tree/tests/proof_tree.rs",
    "rust-engine/src/dfs_tree/tests/pruning_and_reachability.rs",
    "rust-engine/src/dfs_tree/tests/pruning_rules_euler.rs",
    "rust-engine/src/dfs_tree/tests/touchard_and_bounds.rs",
    "rust-engine/src/dfs_tree/tests/trace_gating.rs",
    "rust-engine/src/distributed/tests/artifact_promotion.rs",
    "rust-engine/src/distributed/tests/checkpoint.rs",
    "rust-engine/src/distributed/tests/checkpoint_coalescing.rs",
    "rust-engine/src/distributed/tests/controller_dispatch.rs",
    "rust-engine/src/distributed/tests/drain_shutdown.rs",
    "rust-engine/src/distributed/tests/framing.rs",
    "rust-engine/src/distributed/tests/handshake_and_trace.rs",
    "rust-engine/src/distributed/tests/mod.rs",
    "rust-engine/src/distributed/tests/multi_slot_and_wait.rs",
    "rust-engine/src/distributed/tests/sidecar.rs",
    "rust-engine/src/distributed/tests/status_http.rs",
    "rust-engine/src/distributed/tests/work_units.rs",
    "rust-engine/src/distributed/tests/worker_reconnect.rs",
    "rust-engine/src/distributed/tests/worker_shutdown.rs",
    "rust-engine/src/distributed/tests/worker_streaming.rs",
    "rust-engine/src/lean_ffi_tests.rs",
    "rust-engine/src/main_tests.rs",
    "rust-engine/src/math/tests/crt_and_tonelli.rs",
    "rust-engine/src/math/tests/mod.rs",
    "rust-engine/src/math/tests/modular_arithmetic.rs",
    "rust-engine/src/math/tests/primality_and_factorization.rs",
    "rust-engine/src/math/tests/proptests.rs",
    "rust-engine/src/orchestration/tests.rs",
    "rust-engine/src/policy/tests/bounds_and_modes.rs",
    "rust-engine/src/policy/tests/cli_and_env.rs",
    "rust-engine/src/policy/tests/json_config.rs",
    "rust-engine/src/policy/tests/mod.rs",
    "rust-engine/src/policy/tests/validation_rules.rs",
    "rust-engine/src/pruning_dispatch_tests.rs",
    "rust-engine/src/raycast/tests/candidate_verification.rs",
    "rust-engine/src/raycast/tests/math_and_witness.rs",
    "rust-engine/src/raycast/tests/mod.rs",
    "rust-engine/src/raycast/tests/prime_stride_sieve.rs",
    "rust-engine/src/raycast/tests/sieve_and_raycast.rs",
    "rust-engine/src/sidecar_resolver_tests.rs",
    "rust-engine/src/sieve_tests.rs",
    "rust-engine/src/standalone_tests/checkpoint_resume.rs",
    "rust-engine/src/standalone_tests/durability_and_errors.rs",
    "rust-engine/src/standalone_tests/mod.rs",
    "rust-engine/src/standalone_tests/sidecar_and_retries.rs",
    "rust-engine/src/trace_tests.rs",
];

pub const EXTENSION_TCB_FILES: &[&str] = &[];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoreTcbDiscovery {
    pub files: Vec<String>,
    pub dirs: Vec<String>,
}

#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct CoreTcbFileDigest {
    pub file: String,
    pub checksum: String,
}

fn to_canonical_posix_rel_path(rel_path: &std::path::Path) -> String {
    rel_path
        .components()
        .filter_map(|c| match c {
            std::path::Component::Normal(os) => Some(os.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect::<Vec<String>>()
        .join("/")
}

fn walk_rust_sources(
    repo_root: &std::path::Path,
    dir: &std::path::Path,
    files: &mut Vec<String>,
    dirs: &mut Vec<String>,
) -> std::io::Result<()> {
    let rel_dir = dir.strip_prefix(repo_root).map_err(std::io::Error::other)?;
    dirs.push(to_canonical_posix_rel_path(rel_dir));

    for entry in std::fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let file_type = entry.file_type()?;
        if file_type.is_dir() {
            walk_rust_sources(repo_root, &path, files, dirs)?;
        } else if file_type.is_file() && path.extension().and_then(|ext| ext.to_str()) == Some("rs")
        {
            let rel_path = path
                .strip_prefix(repo_root)
                .map_err(std::io::Error::other)?;
            let posix = to_canonical_posix_rel_path(rel_path);
            if !CORE_TCB_EXCLUDED_FILES.contains(&posix.as_str()) {
                files.push(posix);
            }
        }
    }
    Ok(())
}

fn discover_core_tcb_files_inner(
    repo_root: &std::path::Path,
    include_proof_manifest: bool,
) -> std::io::Result<CoreTcbDiscovery> {
    let mut files = Vec::new();
    let mut dirs = Vec::new();

    for source_dir in CORE_TCB_SOURCE_DIRS {
        let abs_dir = repo_root.join(source_dir);
        if !abs_dir.is_dir() {
            return Err(std::io::Error::new(
                std::io::ErrorKind::NotFound,
                format!(
                    "Required TCB source directory not found: {}",
                    abs_dir.display()
                ),
            ));
        }
        walk_rust_sources(repo_root, &abs_dir, &mut files, &mut dirs)?;
    }

    for extra_file in CORE_TCB_EXTRA_FILES {
        if !include_proof_manifest && *extra_file == "proof_manifest.json" {
            continue;
        }
        let abs_file = repo_root.join(extra_file);
        if !abs_file.is_file() {
            return Err(std::io::Error::new(
                std::io::ErrorKind::NotFound,
                format!("Required TCB file not found: {}", abs_file.display()),
            ));
        }
        files.push((*extra_file).to_string());
    }

    files.sort_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    files.dedup();
    dirs.sort_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    dirs.dedup();

    Ok(CoreTcbDiscovery { files, dirs })
}

/// Discovers all core TCB files and walked source directories under `repo_root`,
/// returning canonical POSIX relative paths sorted lexicographically by UTF-8 bytes.
pub fn discover_core_tcb_files(repo_root: &std::path::Path) -> std::io::Result<CoreTcbDiscovery> {
    discover_core_tcb_files_inner(repo_root, true)
}

pub fn normalize_proof_manifest(content: &str) -> String {
    let zero_hash = "0000000000000000000000000000000000000000000000000000000000000000";
    let mut lines = Vec::new();
    for line in content.lines() {
        if line.contains("\"verified_logic_hash\":")
            || line.contains("\"verified_extension_hash\":")
        {
            if let Some(first_colon) = line.find(':') {
                if let Some(q1) = line[first_colon..].find('"') {
                    let start = first_colon + q1 + 1;
                    if let Some(q2) = line[start..].find('"') {
                        let end = start + q2;
                        let mut new_line = String::new();
                        new_line.push_str(&line[..start]);
                        new_line.push_str(zero_hash);
                        new_line.push_str(&line[end..]);
                        lines.push(new_line);
                        continue;
                    }
                }
            }
        }
        lines.push(line.to_string());
    }
    let mut result = lines.join("\n");
    if content.ends_with('\n') {
        result.push('\n');
    }
    result
}

#[macro_export]
macro_rules! compute_extension_tcb_hash_at_compile_time {
    () => {
        "unverified_extension_hash".to_string()
    };
}

fn hash_framed_entry(hasher: &mut sha2::Sha256, rel_posix_path: &str, content: &[u8]) {
    use sha2::Digest;
    let path_bytes = rel_posix_path.as_bytes();
    hasher.update((path_bytes.len() as u64).to_be_bytes());
    hasher.update(path_bytes);
    hasher.update((content.len() as u64).to_be_bytes());
    hasher.update(content);
}

pub fn compute_verified_core_hash_runtime(repo_root: &std::path::Path) -> std::io::Result<String> {
    use sha2::{Digest, Sha256};
    let discovery = discover_core_tcb_files(repo_root)?;
    let mut logic_hasher = Sha256::new();

    for rel_path in &discovery.files {
        let abs_path = repo_root.join(rel_path);
        let content = std::fs::read(&abs_path)?;
        if rel_path == "proof_manifest.json" {
            let manifest_str = String::from_utf8_lossy(&content);
            let normalized = normalize_proof_manifest(&manifest_str);
            hash_framed_entry(&mut logic_hasher, rel_path, normalized.as_bytes());
        } else {
            hash_framed_entry(&mut logic_hasher, rel_path, &content);
        }
    }
    Ok(hex::encode(logic_hasher.finalize()))
}

/// Computes sorted per-file SHA-256 digests for all core TCB files except `proof_manifest.json`
/// (which cannot embed its own digest and is bound via `manifest_hash` and normalized TCB hashing).
pub fn compute_core_tcb_file_digests(
    repo_root: &std::path::Path,
) -> std::io::Result<Vec<CoreTcbFileDigest>> {
    use sha2::{Digest, Sha256};
    let discovery = discover_core_tcb_files_inner(repo_root, false)?;
    let mut digests = Vec::with_capacity(discovery.files.len());

    for rel_path in discovery.files {
        let abs_path = repo_root.join(&rel_path);
        let content = std::fs::read(&abs_path)?;
        let checksum = hex::encode(Sha256::digest(&content));
        digests.push(CoreTcbFileDigest {
            file: rel_path,
            checksum,
        });
    }
    Ok(digests)
}

pub fn compute_verified_extension_hash_runtime(
    repo_root: &std::path::Path,
) -> std::io::Result<String> {
    use sha2::{Digest, Sha256};
    let mut logic_hasher = Sha256::new();
    let base_dir = repo_root.join("rust-engine/src");

    for file in EXTENSION_TCB_FILES {
        let path = base_dir.join(file);
        let path = path.canonicalize().unwrap_or(path);
        let content = std::fs::read(&path)?;
        logic_hasher.update(&content);
    }
    Ok(hex::encode(logic_hasher.finalize()))
}
