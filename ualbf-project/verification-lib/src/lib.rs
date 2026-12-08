pub mod ffi_boundary;

#[cfg(feature = "signing")]
pub use ed25519_dalek;
#[cfg(feature = "signing")]
pub use hex;
#[cfg(feature = "signing")]
pub use sha2;

pub const CORE_TCB_SOURCE_DIRS: &[&str] = &["rust-engine/src", "rust-engine/ualbf-macros/src"];

pub const CORE_TCB_EXTRA_FILES: &[&str] = &[
    "bounds_manifest.json",
    "proof_manifest.json",
    "rust-engine/Cargo.toml",
    "rust-engine/build.rs",
];

/// Explicitly documented test-only Rust source files excluded from the core TCB hash.
/// Each file listed here is included only under `#[cfg(test)]` and is never compiled into
/// release engine binaries or proof-signing code paths.
pub const CORE_TCB_EXCLUDED_FILES: &[&str] = &[
    "rust-engine/src/biguint_verify_tests.rs",
    "rust-engine/src/dfs_tree/tests.rs",
    "rust-engine/src/distributed/tests.rs",
    "rust-engine/src/lean_ffi_tests.rs",
    "rust-engine/src/main_tests.rs",
    "rust-engine/src/math/tests.rs",
    "rust-engine/src/policy/tests.rs",
    "rust-engine/src/pruning_dispatch_tests.rs",
    "rust-engine/src/raycast/tests.rs",
    "rust-engine/src/sidecar_resolver_tests.rs",
    "rust-engine/src/sieve_tests.rs",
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

#[allow(clippy::too_many_arguments)]
pub fn format_payload(
    manifest_hash: &str,
    verified_logic_hash: &str,
    verified_extension_hash: Option<&str>,
    total_branches_searched: usize,
    target_min_log10: u32,
    target_max_log10: u32,
    trace_hash: &str,
    factorization_depth: u32,
    sampling_rate: Option<f64>,
    deterministic_seed: Option<u64>,
    is_conditional: Option<bool>,
    conjecture_name: Option<&str>,
    path_ranges: Option<serde_json::Value>,
    verification_mode: Option<&str>,
    sidecar_hash: Option<&str>,
    math_interruptions: Option<u64>,
    bounds_exceeded: Option<bool>,
) -> String {
    let mut map = std::collections::BTreeMap::new();
    map.insert(
        "manifest_hash",
        serde_json::Value::String(manifest_hash.to_string()),
    );
    map.insert(
        "verified_logic_hash",
        serde_json::Value::String(verified_logic_hash.to_string()),
    );
    if let Some(ext_hash) = verified_extension_hash {
        map.insert(
            "verified_extension_hash",
            serde_json::Value::String(ext_hash.to_string()),
        );
    }
    map.insert(
        "total_branches_searched",
        serde_json::Value::Number(serde_json::Number::from(total_branches_searched)),
    );
    map.insert(
        "target_min_log10",
        serde_json::Value::Number(serde_json::Number::from(target_min_log10)),
    );
    map.insert(
        "target_max_log10",
        serde_json::Value::Number(serde_json::Number::from(target_max_log10)),
    );
    map.insert(
        "trace_hash",
        serde_json::Value::String(trace_hash.to_string()),
    );
    if let Some(sh) = sidecar_hash {
        map.insert("sidecar_hash", serde_json::Value::String(sh.to_string()));
    }
    if let Some(mi) = math_interruptions {
        map.insert(
            "math_interruptions",
            serde_json::Value::Number(serde_json::Number::from(mi)),
        );
    }
    if let Some(be) = bounds_exceeded {
        map.insert("bounds_exceeded", serde_json::Value::Bool(be));
    }
    map.insert(
        "factorization_depth",
        serde_json::Value::Number(serde_json::Number::from(factorization_depth)),
    );

    if let Some(rate) = sampling_rate {
        map.insert(
            "sampling_rate",
            serde_json::Value::Number(serde_json::Number::from_f64(rate).unwrap()),
        );
    }
    if let Some(seed) = deterministic_seed {
        map.insert(
            "deterministic_seed",
            serde_json::Value::Number(serde_json::Number::from(seed)),
        );
    }
    if let Some(cond) = is_conditional {
        map.insert("is_conditional", serde_json::Value::Bool(cond));
    }
    if let Some(conj) = conjecture_name {
        map.insert(
            "conjecture_name",
            serde_json::Value::String(conj.to_string()),
        );
    }
    if let Some(ranges) = path_ranges {
        map.insert("path_ranges", ranges);
    }
    if let Some(mode) = verification_mode {
        map.insert(
            "verification_mode",
            serde_json::Value::String(mode.to_string()),
        );
    }

    serde_json::to_string(&map).unwrap()
}

#[cfg(feature = "signing")]
pub fn verify_signature(
    public_key_hex: &str,
    signature_hex: &str,
    payload: &str,
) -> Result<bool, String> {
    use ed25519_dalek::{Signature, Verifier, VerifyingKey};

    let pub_bytes = hex::decode(public_key_hex).map_err(|e| e.to_string())?;
    let sig_bytes = hex::decode(signature_hex).map_err(|e| e.to_string())?;

    let public_key = VerifyingKey::from_bytes(
        pub_bytes
            .as_slice()
            .try_into()
            .map_err(|_| "Invalid key length")?,
    )
    .map_err(|e| e.to_string())?;
    let signature = Signature::from_bytes(
        sig_bytes
            .as_slice()
            .try_into()
            .map_err(|_| "Invalid sig length")?,
    );

    Ok(public_key.verify(payload.as_bytes(), &signature).is_ok())
}

#[cfg(any(feature = "signing", test))]
#[allow(clippy::manual_range_contains)]
fn validate_telemetry_numbers(val: &serde_json::Value) -> Result<(), String> {
    match val {
        serde_json::Value::Number(n) => {
            if let Some(f) = n.as_f64() {
                if f.fract() == 0.0 {
                    let fits_i64 = (i64::MIN as f64..=i64::MAX as f64).contains(&f);
                    let fits_u64 = (0.0..18446744073709551616.0).contains(&f);
                    if !fits_i64 && !fits_u64 {
                        return Err(format!(
                            "Telemetry number {} exceeds 64-bit integer limits",
                            n
                        ));
                    }
                }
            } else {
                if n.as_i64().is_none() && n.as_u64().is_none() {
                    return Err(format!(
                        "Telemetry number {} exceeds 64-bit integer limits",
                        n
                    ));
                }
            }
        }
        serde_json::Value::Array(arr) => {
            for v in arr {
                validate_telemetry_numbers(v)?;
            }
        }
        serde_json::Value::Object(obj) => {
            for (_, v) in obj {
                validate_telemetry_numbers(v)?;
            }
        }
        _ => {}
    }
    Ok(())
}

#[cfg(feature = "signing")]
#[derive(Debug)]
enum CertificateValidationError {
    Input(String),
    Runtime(String),
}

#[cfg(feature = "signing")]
impl CertificateValidationError {
    fn message(&self) -> &str {
        match self {
            Self::Input(msg) | Self::Runtime(msg) => msg,
        }
    }
}

#[cfg(feature = "signing")]
#[derive(Debug)]
struct VerifiedCertificate {
    cert: serde_json::Value,
    manifest_hash: String,
}

#[cfg(feature = "signing")]
fn verify_certificate_core(
    cert_json_str: &str,
    trusted_key_str: &str,
    expected_manifest_hash: Option<&str>,
) -> Result<VerifiedCertificate, CertificateValidationError> {
    // Parse the JSON string
    let cert: serde_json::Value = serde_json::from_str(cert_json_str).map_err(|e| {
        CertificateValidationError::Input(format!("Failed to parse certificate JSON: {}", e))
    })?;

    let obj = cert.as_object().ok_or_else(|| {
        CertificateValidationError::Input("Certificate is not a JSON object".to_string())
    })?;

    let telemetry_val = obj.get("telemetry").ok_or_else(|| {
        CertificateValidationError::Input("Missing 'telemetry' object".to_string())
    })?;

    // Perform strict telemetry number validation
    validate_telemetry_numbers(telemetry_val).map_err(|e| {
        CertificateValidationError::Input(format!("Telemetry validation failed: {}", e))
    })?;

    let telemetry = telemetry_val.as_object().ok_or_else(|| {
        CertificateValidationError::Input("Invalid 'telemetry' object".to_string())
    })?;

    let math_interruptions_opt = telemetry
        .get("math_interruptions")
        .and_then(|v| v.as_u64().or_else(|| v.as_i64().map(|i| i as u64)));
    let math_interruptions = math_interruptions_opt.unwrap_or(0);
    if math_interruptions > 0 {
        return Err(CertificateValidationError::Input(format!(
            "ERROR: Certificate contains non-zero math_interruptions ({})",
            math_interruptions
        )));
    }

    let bounds_exceeded_opt = telemetry.get("bounds_exceeded").and_then(|v| v.as_bool());
    if bounds_exceeded_opt == Some(true) {
        return Err(CertificateValidationError::Input(
            "ERROR: Certificate has bounds_exceeded set to true".to_string(),
        ));
    }

    // Extract signed fields
    let manifest_hash = obj
        .get("manifest_hash")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    let verified_logic_hash = obj
        .get("verified_logic_hash")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    let verified_extension_hash = obj.get("verified_extension_hash").and_then(|v| v.as_str());
    let public_key = obj.get("public_key").and_then(|v| v.as_str()).unwrap_or("");
    let signature = obj.get("signature").and_then(|v| v.as_str()).unwrap_or("");

    // Check mandatory fields upfront to prevent empty strings being valid
    if manifest_hash.is_empty() {
        return Err(CertificateValidationError::Input(
            "Missing manifest_hash".to_string(),
        ));
    }
    if public_key.is_empty() {
        return Err(CertificateValidationError::Input(
            "Missing public_key".to_string(),
        ));
    }
    if signature.is_empty() {
        return Err(CertificateValidationError::Input(
            "Missing signature".to_string(),
        ));
    }

    // Ensure embedded certificate public key matches trusted public key
    if public_key != trusted_key_str {
        return Err(CertificateValidationError::Input(format!(
            "ERROR: Certificate public key does not match trusted signer key!\nCertificate key: {}\nTrusted key: {}",
            public_key, trusted_key_str
        )));
    }

    let actual_manifest_hash = match expected_manifest_hash {
        Some(expected) => expected.to_string(),
        None => get_manifest_hash_at_runtime().map_err(|e| {
            CertificateValidationError::Runtime(format!(
                "Failed to retrieve runtime manifest hash: {}",
                e
            ))
        })?,
    };
    if manifest_hash != actual_manifest_hash {
        return Err(CertificateValidationError::Runtime(
            "Manifest hash mismatch in core verification engine!".to_string(),
        ));
    }

    let total_branches_searched = telemetry
        .get("total_branches_searched")
        .and_then(|v| v.as_u64())
        .unwrap_or(0) as usize;
    let target_min_log10 = telemetry
        .get("target_min_log10")
        .and_then(|v| v.as_u64())
        .unwrap_or(0) as u32;
    let target_max_log10 = telemetry
        .get("target_max_log10")
        .and_then(|v| v.as_u64())
        .unwrap_or(0) as u32;
    let trace_hash = telemetry
        .get("trace_hash")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    let factorization_depth = telemetry
        .get("factorization_depth")
        .and_then(|v| v.as_u64())
        .unwrap_or(0) as u32;

    let (sampling_rate, deterministic_seed) = if let Some(profile) = telemetry
        .get("verification_profile")
        .and_then(|v| v.as_object())
    {
        (
            profile.get("sampling_rate").and_then(|v| v.as_f64()),
            profile.get("deterministic_seed").and_then(|v| v.as_u64()),
        )
    } else {
        (None, None)
    };

    let is_conditional = obj.get("is_conditional").and_then(|v| v.as_bool());
    let conjecture_name = obj
        .get("conjecture")
        .and_then(|v| v.as_object())
        .and_then(|o| o.get("conjecture_name"))
        .and_then(|v| v.as_str());

    let path_ranges = telemetry
        .get("path_ranges")
        .or_else(|| telemetry.get("inner_paths"))
        .or_else(|| telemetry.get("explored_ranges"))
        .cloned();

    let sidecar_hash = telemetry
        .get("sidecar_hash")
        .or_else(|| telemetry.get("sidecar_log_digest"))
        .or_else(|| obj.get("sidecar_hash"))
        .or_else(|| obj.get("sidecar_log_digest"))
        .and_then(|v| v.as_str());

    let verification_mode = obj.get("verification_mode").and_then(|v| v.as_str());

    // Reconstruct payload
    let payload = format_payload(
        manifest_hash,
        verified_logic_hash,
        verified_extension_hash,
        total_branches_searched,
        target_min_log10,
        target_max_log10,
        trace_hash,
        factorization_depth,
        sampling_rate,
        deterministic_seed,
        is_conditional,
        conjecture_name,
        path_ranges,
        verification_mode,
        sidecar_hash,
        math_interruptions_opt,
        bounds_exceeded_opt,
    );

    // Verify signature strictly against the verified trusted key
    let is_valid = verify_signature(trusted_key_str, signature, &payload).map_err(|e| {
        CertificateValidationError::Runtime(format!("Signature verification error: {}", e))
    })?;

    if !is_valid {
        return Err(CertificateValidationError::Runtime(
            "Invalid cryptographic signature".to_string(),
        ));
    }

    let manifest_hash = manifest_hash.to_string();
    Ok(VerifiedCertificate {
        cert,
        manifest_hash,
    })
}

#[cfg(feature = "python")]
fn serde_to_py<'py>(py: Python<'py>, value: &serde_json::Value) -> PyResult<Bound<'py, PyAny>> {
    use pyo3::IntoPyObject;
    match value {
        serde_json::Value::Null => Ok(py.None().into_bound(py)),
        serde_json::Value::Bool(b) => {
            let py_val = (*b).into_pyobject(py)?;
            Ok(py_val.as_any().clone())
        }
        serde_json::Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                let py_val = i.into_pyobject(py)?;
                Ok(py_val.as_any().clone())
            } else if let Some(u) = n.as_u64() {
                let py_val = u.into_pyobject(py)?;
                Ok(py_val.as_any().clone())
            } else if let Some(f) = n.as_f64() {
                let py_val = f.into_pyobject(py)?;
                Ok(py_val.as_any().clone())
            } else {
                Err(pyo3::exceptions::PyValueError::new_err(
                    "Invalid number value",
                ))
            }
        }
        serde_json::Value::String(s) => {
            let py_val = s.as_str().into_pyobject(py)?;
            Ok(py_val.as_any().clone())
        }
        serde_json::Value::Array(arr) => {
            let list = PyList::new(py, Vec::<Bound<'py, PyAny>>::new())?;
            for val in arr {
                list.append(serde_to_py(py, val)?)?;
            }
            Ok(list.as_any().clone())
        }
        serde_json::Value::Object(obj) => {
            let dict = PyDict::new(py);
            for (k, v) in obj {
                dict.set_item(k, serde_to_py(py, v)?)?;
            }
            Ok(dict.as_any().clone())
        }
    }
}

#[cfg(feature = "python")]
use pyo3::prelude::*;
#[cfg(feature = "python")]
use pyo3::types::{PyDict, PyList};

#[cfg(feature = "python")]
#[pyfunction]
#[pyo3(signature = (cert_json_str, trusted_public_key=None, expected_manifest_hash=None))]
pub fn validate_certificate<'py>(
    py: Python<'py>,
    cert_json_str: &str,
    trusted_public_key: Option<&str>,
    expected_manifest_hash: Option<&str>,
) -> PyResult<Bound<'py, PyAny>> {
    use pyo3::exceptions::{PyException, PyValueError};

    // Null-byte check before parsing
    if cert_json_str.contains('\0') {
        return Err(PyValueError::new_err(
            "Null byte detected in certificate content",
        ));
    }

    // Resolve expected trusted public key from argument or environment variable
    let env_key = std::env::var("UALBF_TRUSTED_PUBLIC_KEY").ok();
    let trusted_key_str = match trusted_public_key.filter(|k| !k.trim().is_empty()) {
        Some(k) => k.trim(),
        None => match env_key.as_deref().filter(|k| !k.trim().is_empty()) {
            Some(k) => k.trim(),
            None => {
                return Err(PyValueError::new_err(
                    "ERROR: No trusted public key is pinned (UALBF_TRUSTED_PUBLIC_KEY not set).",
                ));
            }
        },
    };

    let verified = verify_certificate_core(cert_json_str, trusted_key_str, expected_manifest_hash)
        .map_err(|e| match e {
            CertificateValidationError::Input(msg) => PyValueError::new_err(msg),
            CertificateValidationError::Runtime(msg) => PyException::new_err(msg),
        })?;

    // Return PyObject/PyDict directly to Python
    serde_to_py(py, &verified.cert)
}

#[cfg(feature = "python")]
#[pyfunction]
pub fn hash_tcb(repo_root: &str) -> PyResult<String> {
    use pyo3::exceptions::PyException;
    let path = std::path::Path::new(repo_root);
    compute_verified_core_hash_runtime(path)
        .map_err(|e| PyException::new_err(format!("Failed to hash TCB: {}", e)))
}

#[cfg(feature = "python")]
#[pyfunction]
pub fn list_tcb_files(repo_root: &str) -> PyResult<Vec<(String, String)>> {
    use pyo3::exceptions::PyException;
    let path = std::path::Path::new(repo_root);
    let digests = compute_core_tcb_file_digests(path)
        .map_err(|e| PyException::new_err(format!("Failed to list TCB files: {}", e)))?;
    Ok(digests.into_iter().map(|d| (d.file, d.checksum)).collect())
}

#[cfg(feature = "python")]
#[pyfunction]
pub fn hash_extension_tcb(repo_root: &str) -> PyResult<String> {
    use pyo3::exceptions::PyException;
    let path = std::path::Path::new(repo_root);
    compute_verified_extension_hash_runtime(path)
        .map_err(|e| PyException::new_err(format!("Failed to hash extension TCB: {}", e)))
}

#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct RangeWorkUnit {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub partition: Option<String>,
    pub start_bound: Vec<u64>,
    pub end_bound: Vec<u64>,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub struct ContinuityResult {
    pub is_continuous: bool,
    pub gaps: Vec<RangeWorkUnit>,
}

fn check_single_partition_continuity(
    mut ranges: Vec<RangeWorkUnit>,
    partition: Option<&str>,
) -> (bool, Vec<RangeWorkUnit>) {
    // Sort ranges lexicographically by start_bound, then by end_bound
    ranges.sort_by(|a, b| match a.start_bound.cmp(&b.start_bound) {
        std::cmp::Ordering::Equal => a.end_bound.cmp(&b.end_bound),
        other => other,
    });

    let mut gaps: Vec<RangeWorkUnit> = Vec::new();
    let mut is_continuous = true;
    let part_opt = partition.map(|s| s.to_string());

    if ranges.is_empty() {
        is_continuous = false;
        gaps.push(RangeWorkUnit {
            partition: part_opt,
            start_bound: vec![],
            end_bound: vec![],
        });
    } else {
        if !ranges[0].start_bound.is_empty() {
            is_continuous = false;
            gaps.push(RangeWorkUnit {
                partition: part_opt.clone(),
                start_bound: vec![],
                end_bound: ranges[0].start_bound.clone(),
            });
        }

        for i in 0..ranges.len() - 1 {
            let current_end = &ranges[i].end_bound;
            let next_start = &ranges[i + 1].start_bound;
            if current_end != next_start {
                is_continuous = false;
                if current_end < next_start {
                    gaps.push(RangeWorkUnit {
                        partition: part_opt.clone(),
                        start_bound: current_end.clone(),
                        end_bound: next_start.clone(),
                    });
                }
            }
        }

        if let Some(last_range) = ranges.last() {
            if !last_range.end_bound.is_empty() {
                is_continuous = false;
                gaps.push(RangeWorkUnit {
                    partition: part_opt,
                    start_bound: last_range.end_bound.clone(),
                    end_bound: vec![],
                });
            }
        }
    }

    (is_continuous, gaps)
}

pub fn compute_path_continuity(path_ranges_json: &str) -> Result<String, String> {
    let val: serde_json::Value = serde_json::from_str(path_ranges_json)
        .map_err(|e| format!("Failed to parse path ranges JSON: {}", e))?;
    if let Some(arr) = val.as_array() {
        for item in arr {
            if let Some(m) = item.get("math_interruptions") {
                let count = m
                    .as_u64()
                    .or_else(|| m.as_i64().map(|i| i as u64))
                    .unwrap_or(0);
                if count > 0 {
                    return Err(format!(
                        "Validation error: path range contains non-zero math_interruptions ({})",
                        count
                    ));
                }
            }
        }
    }

    let ranges: Vec<RangeWorkUnit> = serde_json::from_value(val)
        .map_err(|e| format!("Failed to parse path ranges JSON: {}", e))?;

    let has_partitioned = ranges.iter().any(|r| r.partition.is_some());

    let (is_continuous, gaps) = if has_partitioned {
        let mut div3 = Vec::new();
        let mut cop3 = Vec::new();
        for r in ranges {
            match r.partition.as_deref() {
                Some("divisible_by_3") => div3.push(r),
                Some("coprime_to_3") => cop3.push(r),
                Some(other) => {
                    return Err(format!(
                        "Validation error: unknown mod-3 partition '{}'",
                        other
                    ));
                }
                None => {
                    return Err(
                        "Validation error: mixed partitioned and unpartitioned path ranges"
                            .to_string(),
                    );
                }
            }
        }
        let (ok_div3, mut gaps_div3) =
            check_single_partition_continuity(div3, Some("divisible_by_3"));
        let (ok_cop3, gaps_cop3) = check_single_partition_continuity(cop3, Some("coprime_to_3"));
        gaps_div3.extend(gaps_cop3);
        (ok_div3 && ok_cop3, gaps_div3)
    } else {
        check_single_partition_continuity(ranges, None)
    };

    let result = ContinuityResult {
        is_continuous,
        gaps,
    };

    serde_json::to_string(&result).map_err(|e| format!("Failed to serialize gaps JSON: {}", e))
}

#[cfg(feature = "python")]
#[pyfunction]
pub fn check_path_continuity(path_ranges_json: &str) -> PyResult<String> {
    use pyo3::exceptions::PyValueError;
    compute_path_continuity(path_ranges_json).map_err(PyValueError::new_err)
}

/// Strips comments and docstrings, preserving string and character literals.
/// Replaces non-newline comment characters with space/nothing, but keeps newlines to preserve line numbering and structure.
pub fn clean_source(content: &str) -> String {
    let mut cleaned = String::with_capacity(content.len());
    let chars: Vec<char> = content.chars().collect();
    let mut i = 0;
    let n = chars.len();

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum State {
        Normal,
        InString,
        InChar,
        InLineComment,
        InBlockComment(usize),
    }

    let mut state = State::Normal;

    while i < n {
        match state {
            State::Normal => {
                if i + 1 < n && chars[i] == '/' && chars[i + 1] == '/' {
                    state = State::InLineComment;
                    i += 2;
                } else if i + 1 < n && chars[i] == '/' && chars[i + 1] == '*' {
                    state = State::InBlockComment(1);
                    i += 2;
                } else if chars[i] == '"' {
                    state = State::InString;
                    cleaned.push('"');
                    i += 1;
                } else if chars[i] == '\'' {
                    state = State::InChar;
                    cleaned.push('\'');
                    i += 1;
                } else {
                    cleaned.push(chars[i]);
                    i += 1;
                }
            }
            State::InString => {
                if chars[i] == '\\' {
                    cleaned.push('\\');
                    if i + 1 < n {
                        cleaned.push(chars[i + 1]);
                        i += 2;
                    } else {
                        i += 1;
                    }
                } else if chars[i] == '"' {
                    state = State::Normal;
                    cleaned.push('"');
                    i += 1;
                } else {
                    cleaned.push(chars[i]);
                    i += 1;
                }
            }
            State::InChar => {
                if chars[i] == '\\' {
                    cleaned.push('\\');
                    if i + 1 < n {
                        cleaned.push(chars[i + 1]);
                        i += 2;
                    } else {
                        i += 1;
                    }
                } else if chars[i] == '\'' {
                    state = State::Normal;
                    cleaned.push('\'');
                    i += 1;
                } else {
                    cleaned.push(chars[i]);
                    i += 1;
                }
            }
            State::InLineComment => {
                if chars[i] == '\n' {
                    state = State::Normal;
                    cleaned.push('\n');
                    i += 1;
                } else {
                    i += 1;
                }
            }
            State::InBlockComment(depth) => {
                if i + 1 < n && chars[i] == '/' && chars[i + 1] == '*' {
                    state = State::InBlockComment(depth + 1);
                    i += 2;
                } else if i + 1 < n && chars[i] == '*' && chars[i + 1] == '/' {
                    if depth == 1 {
                        state = State::Normal;
                    } else {
                        state = State::InBlockComment(depth - 1);
                    }
                    i += 2;
                } else if chars[i] == '\n' {
                    cleaned.push('\n');
                    i += 1;
                } else {
                    i += 1;
                }
            }
        }
    }
    cleaned
}

pub fn count_non_literal_braces(line: &str) -> (i32, i32) {
    let chars: Vec<char> = line.chars().collect();
    let mut open = 0;
    let mut close = 0;
    let mut in_string = false;
    let mut in_char = false;
    let mut i = 0;
    let n = chars.len();

    while i < n {
        if in_string {
            if chars[i] == '\\' {
                i += 2;
            } else if chars[i] == '"' {
                in_string = false;
                i += 1;
            } else {
                i += 1;
            }
        } else if in_char {
            if chars[i] == '\\' {
                i += 2;
            } else if chars[i] == '\'' {
                in_char = false;
                i += 1;
            } else {
                i += 1;
            }
        } else {
            if chars[i] == '"' {
                in_string = true;
                i += 1;
            } else if chars[i] == '\'' {
                in_char = true;
                i += 1;
            } else if chars[i] == '{' {
                open += 1;
                i += 1;
            } else if chars[i] == '}' {
                close += 1;
                i += 1;
            } else {
                i += 1;
            }
        }
    }
    (open, close)
}

pub fn compute_verus_hashes(content: &str) -> std::collections::HashMap<String, String> {
    use sha2::{Digest, Sha256};
    let cleaned = clean_source(content);
    let mut verus_hashes = std::collections::HashMap::new();
    let mut current_fn = String::new();
    let mut current_body = String::new();
    let mut in_spec = false;
    let mut brace_count = 0;
    let mut module_stack: Vec<(String, usize)> = Vec::new();
    let mut global_brace_depth = 0;

    let kw_list = [
        "pub spec fn ",
        "pub open spec fn ",
        "pub uninterp spec fn ",
        "pub proof fn ",
        "pub fn ",
    ];

    for line in cleaned.lines() {
        let trimmed = line.trim();

        // Track module declarations
        if !in_spec
            && trimmed.contains('{')
            && (trimmed.starts_with("mod ") || trimmed.starts_with("pub mod "))
        {
            let mod_name = if trimmed.starts_with("pub mod ") {
                trimmed.strip_prefix("pub mod ").unwrap_or("")
            } else {
                trimmed.strip_prefix("mod ").unwrap_or("")
            };
            let mod_name = mod_name.split('{').next().unwrap_or("").trim();
            if !mod_name.is_empty() {
                module_stack.push((mod_name.to_string(), global_brace_depth));
            }
        }

        let mut matched_kw = None;
        if !in_spec {
            for &kw in kw_list.iter() {
                if line.contains(kw) {
                    matched_kw = Some(kw);
                    break;
                }
            }
        }

        let mut processed_spec_start = false;
        if !in_spec {
            if let Some(kw) = matched_kw {
                let parts: Vec<&str> = line.split(kw).collect();
                if parts.len() > 1 {
                    let bare_fn_name = parts[1].split('(').next().unwrap_or("").trim().to_string();
                    let mod_prefix = module_stack
                        .iter()
                        .map(|m| &m.0)
                        .cloned()
                        .collect::<Vec<String>>()
                        .join("::");
                    let qualified_name = if mod_prefix.is_empty() {
                        bare_fn_name
                    } else {
                        format!("{}::{}", mod_prefix, bare_fn_name)
                    };
                    current_fn = qualified_name;
                    in_spec = true;
                    current_body = line.to_string();

                    let (open, close) = count_non_literal_braces(line);
                    brace_count = open - close;
                    processed_spec_start = true;
                    if brace_count == 0 && line.contains('{') {
                        let mut hasher = Sha256::new();
                        hasher.update(current_body.as_bytes());
                        verus_hashes.insert(current_fn.clone(), hex::encode(hasher.finalize()));
                        in_spec = false;
                    }
                }
            }
        } else if in_spec {
            current_body.push('\n');
            current_body.push_str(line);
            let (open, close) = count_non_literal_braces(line);
            brace_count += open - close;
            if brace_count == 0 {
                let mut hasher = Sha256::new();
                hasher.update(current_body.as_bytes());
                verus_hashes.insert(current_fn.clone(), hex::encode(hasher.finalize()));
                in_spec = false;
            }
        }

        if !in_spec && !processed_spec_start {
            let (open, close) = count_non_literal_braces(line);
            global_brace_depth += open as usize;
            if global_brace_depth >= close as usize {
                global_brace_depth -= close as usize;
            } else {
                global_brace_depth = 0;
            }
            while !module_stack.is_empty() && global_brace_depth <= module_stack.last().unwrap().1 {
                module_stack.pop();
            }
        }
    }

    verus_hashes
}

#[cfg(feature = "python")]
#[pyfunction]
#[pyo3(name = "compute_verus_hashes")]
pub fn compute_verus_hashes_py(
    content: &str,
) -> PyResult<std::collections::HashMap<String, String>> {
    Ok(compute_verus_hashes(content))
}

#[cfg(feature = "python")]
#[pymodule]
fn verification_lib(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(validate_certificate, m)?)?;
    m.add_function(wrap_pyfunction!(hash_tcb, m)?)?;
    m.add_function(wrap_pyfunction!(list_tcb_files, m)?)?;
    m.add_function(wrap_pyfunction!(hash_extension_tcb, m)?)?;
    m.add_function(wrap_pyfunction!(check_path_continuity, m)?)?;
    m.add_function(wrap_pyfunction!(compute_verus_hashes_py, m)?)?;
    Ok(())
}

pub const MAX_PATH_LEN: usize = 4096;
pub const MAX_CERT_JSON_LEN: usize = 10 * 1024 * 1024;
pub const MAX_PUB_KEY_LEN: usize = 64 * 1024;

#[cfg(feature = "signing")]
#[no_mangle]
pub extern "C" fn verify_certificate(
    cert_json_ptr: *const std::ffi::c_char,
    pub_key_ptr: *const std::ffi::c_char,
    is_valid_out: *mut bool,
    out_manifest_hash_buf: *mut std::ffi::c_char,
    out_manifest_hash_len: usize,
) -> *mut std::ffi::c_void {
    use ffi_boundary::{FfiMutPtr, FfiPtr};

    safe_ffi_boundary!(std::ptr::null_mut(), {
        if let Some(mut valid_out) = FfiMutPtr::new(is_valid_out) {
            *valid_out = false;
        }

        let write_error = |err: &str| {
            if let Some(mut buf_ptr) = FfiMutPtr::new(out_manifest_hash_buf) {
                if out_manifest_hash_len > 0 {
                    let bytes = err.as_bytes();
                    let copy_len = std::cmp::min(bytes.len(), out_manifest_hash_len - 1);
                    unsafe {
                        std::ptr::copy_nonoverlapping(
                            bytes.as_ptr(),
                            buf_ptr.as_mut() as *mut std::ffi::c_char as *mut u8,
                            copy_len,
                        );
                        *(buf_ptr.as_mut() as *mut std::ffi::c_char as *mut std::ffi::c_char)
                            .add(copy_len) = 0;
                    }
                }
            }
        };

        let cert_json_ffi = match FfiPtr::new(cert_json_ptr) {
            Some(p) => p,
            None => return std::ptr::null_mut(),
        };
        let pub_key_ffi = match FfiPtr::new(pub_key_ptr) {
            Some(p) => p,
            None => return std::ptr::null_mut(),
        };

        let cert_json_c = match cert_json_ffi.to_cstr_bounded(MAX_CERT_JSON_LEN) {
            Ok(c) => c,
            Err(_) => return std::ptr::null_mut(),
        };
        let pub_key_c = match pub_key_ffi.to_cstr_bounded(MAX_PUB_KEY_LEN) {
            Ok(c) => c,
            Err(_) => return std::ptr::null_mut(),
        };

        let cert_json_str = cert_json_c.to_string_lossy();
        let expected_pub_key = pub_key_c.to_string_lossy();

        let verified = match verify_certificate_core(&cert_json_str, &expected_pub_key, None) {
            Ok(v) => v,
            Err(e) => {
                write_error(e.message());
                return std::ptr::null_mut();
            }
        };

        if let Some(mut valid_out) = FfiMutPtr::new(is_valid_out) {
            *valid_out = true;
        }
        write_error(&verified.manifest_hash);

        Box::into_raw(Box::new(verified.cert)) as *mut std::ffi::c_void
    })
}

#[cfg(feature = "signing")]
#[no_mangle]
pub extern "C" fn free_certificate(cert_ptr: *mut std::ffi::c_void) {
    use ffi_boundary::FfiMutPtr;

    safe_ffi_boundary!((), {
        if let Some(mut ptr) = FfiMutPtr::new(cert_ptr) {
            unsafe {
                let _ =
                    Box::from_raw(ptr.as_mut() as *mut std::ffi::c_void as *mut serde_json::Value);
            }
        }
    });
}

#[cfg(feature = "signing")]
fn get_manifest_hash_at_runtime() -> Result<String, String> {
    use sha2::{Digest, Sha256};
    let (paths_to_try, is_explicit) = match std::env::var("UALBF_PROOF_MANIFEST") {
        Ok(path) => (vec![std::path::PathBuf::from(path)], true),
        Err(_) => (
            vec![
                std::path::PathBuf::from("proof_manifest.json"),
                std::path::PathBuf::from("../proof_manifest.json"),
                std::path::PathBuf::from("../../proof_manifest.json"),
            ],
            false,
        ),
    };

    let mut content = None;
    for path in &paths_to_try {
        if path.exists() {
            if let Ok(bytes) = std::fs::read(path) {
                content = Some(bytes);
                break;
            }
        }
    }

    let bytes = content.ok_or_else(|| {
        if is_explicit {
            format!(
                "explicitly configured manifest not found: {:?}",
                paths_to_try[0]
            )
        } else {
            "proof_manifest.json not found".to_string()
        }
    })?;
    let mut hasher = Sha256::new();
    hasher.update(&bytes);
    Ok(hex::encode(hasher.finalize()))
}

#[cfg(feature = "signing")]
#[no_mangle]
pub extern "C" fn rust_sha256_file(path_ptr: *const std::ffi::c_char) -> *mut std::ffi::c_char {
    use ffi_boundary::FfiPtr;
    use sha2::{Digest, Sha256};

    safe_ffi_boundary!(std::ptr::null_mut(), {
        let path_ffi = match FfiPtr::new(path_ptr) {
            Some(p) => p,
            None => return std::ptr::null_mut(),
        };
        let c_str = match path_ffi.to_cstr_bounded(MAX_PATH_LEN) {
            Ok(c) => c,
            Err(_) => return std::ptr::null_mut(),
        };
        let path_str = match c_str.to_str() {
            Ok(s) => s,
            Err(_) => return std::ptr::null_mut(),
        };
        let bytes = match std::fs::read(path_str) {
            Ok(b) => b,
            Err(_) => return std::ptr::null_mut(),
        };
        let mut hasher = Sha256::new();
        hasher.update(&bytes);
        let hash_str = hex::encode(hasher.finalize());
        let c_string = std::ffi::CString::new(hash_str).unwrap();
        c_string.into_raw()
    })
}

#[cfg(feature = "signing")]
#[no_mangle]
pub extern "C" fn rust_free_string(ptr: *mut std::ffi::c_char) {
    use ffi_boundary::FfiMutPtr;

    safe_ffi_boundary!((), {
        if let Some(mut p) = FfiMutPtr::new(ptr) {
            unsafe {
                let _ = std::ffi::CString::from_raw(p.as_mut() as *mut std::ffi::c_char);
            }
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_strip_comments_simple() {
        let code = "fn main() {\n  // comment here\n  let x = 1; /* block comment */\n}";
        let cleaned = clean_source(code);
        assert!(!cleaned.contains("comment here"));
        assert!(!cleaned.contains("block comment"));
        assert!(cleaned.contains("fn main() {"));
        assert!(cleaned.contains("let x = 1;"));
    }

    #[test]
    fn test_clean_source_nested_comments_and_literals() {
        let code = r#"
            // Line comment with { braces }
            /* Outer comment
               /* Nested comment */
            */
            let s = "String with // not a comment and /* block */";
            let c = '/';
        "#;
        let cleaned = clean_source(code);
        assert!(!cleaned.contains("Line comment"));
        assert!(!cleaned.contains("Outer comment"));
        assert!(!cleaned.contains("Nested comment"));
        assert!(cleaned.contains(r#"let s = "String with // not a comment and /* block */";"#));
        assert!(cleaned.contains("let c = '/';"));
    }

    #[test]
    fn test_braces_in_comments_and_strings() {
        let code = r#"
            pub fn my_func() {
                // } unmatched commented brace
                let s = "{ braces in string }";
                let c = '}'; // char brace
            }
        "#;
        let hashes = compute_verus_hashes(code);
        assert!(hashes.contains_key("my_func"));
    }

    #[test]
    fn test_path_continuity_contiguous() {
        let input = r#"[
            {"start_bound": [], "end_bound": [10]},
            {"start_bound": [10], "end_bound": [20]},
            {"start_bound": [20], "end_bound": []}
        ]"#;
        let res_json = compute_path_continuity(input).expect("Should parse");
        let res: ContinuityResult = serde_json::from_str(&res_json).unwrap();
        assert!(res.is_continuous);
        assert!(res.gaps.is_empty());
    }

    #[test]
    fn test_path_continuity_out_of_order() {
        let input = r#"[
            {"start_bound": [10], "end_bound": [20]},
            {"start_bound": [], "end_bound": [10]},
            {"start_bound": [20], "end_bound": []}
        ]"#;
        let res_json = compute_path_continuity(input).expect("Should parse");
        let res: ContinuityResult = serde_json::from_str(&res_json).unwrap();
        assert!(res.is_continuous);
        assert!(res.gaps.is_empty());
    }

    #[test]
    fn test_path_continuity_overlapping() {
        let input = r#"[
            {"start_bound": [], "end_bound": [15]},
            {"start_bound": [10], "end_bound": []}
        ]"#;
        let res_json = compute_path_continuity(input).expect("Should parse");
        let res: ContinuityResult = serde_json::from_str(&res_json).unwrap();
        assert!(!res.is_continuous);
    }

    #[test]
    fn test_path_continuity_gap_recovery() {
        // Gap in middle
        let input_mid_gap = r#"[
            {"start_bound": [], "end_bound": [10]},
            {"start_bound": [15], "end_bound": []}
        ]"#;
        let res_json = compute_path_continuity(input_mid_gap).expect("Should parse");
        let res: ContinuityResult = serde_json::from_str(&res_json).unwrap();
        assert!(!res.is_continuous);
        assert_eq!(res.gaps.len(), 1);
        assert_eq!(res.gaps[0].start_bound, vec![10]);
        assert_eq!(res.gaps[0].end_bound, vec![15]);

        // Empty input
        let empty_json = compute_path_continuity("[]").expect("Should parse");
        let res_empty: ContinuityResult = serde_json::from_str(&empty_json).unwrap();
        assert!(!res_empty.is_continuous);
        assert_eq!(res_empty.gaps.len(), 1);
    }

    #[test]
    fn test_path_continuity_rejects_math_interruptions() {
        let input_with_interruptions = r#"[
            {"start_bound": [], "end_bound": [10], "math_interruptions": 1}
        ]"#;
        let res = compute_path_continuity(input_with_interruptions);
        assert!(res.is_err());
        assert!(res.unwrap_err().contains("non-zero math_interruptions"));
    }

    #[test]
    fn test_path_continuity_dual_mod3_partitions() {
        let both_complete = r#"[
            {"partition": "divisible_by_3", "start_bound": [], "end_bound": [3, 5]},
            {"partition": "divisible_by_3", "start_bound": [3, 5], "end_bound": []},
            {"partition": "coprime_to_3", "start_bound": [], "end_bound": [5, 7]},
            {"partition": "coprime_to_3", "start_bound": [5, 7], "end_bound": []}
        ]"#;
        let res_ok: ContinuityResult =
            serde_json::from_str(&compute_path_continuity(both_complete).unwrap()).unwrap();
        assert!(res_ok.is_continuous);
        assert!(res_ok.gaps.is_empty());

        // Single partition only -> must fail with gap for missing partition
        let only_div3 = r#"[
            {"partition": "divisible_by_3", "start_bound": [], "end_bound": []}
        ]"#;
        let res_missing: ContinuityResult =
            serde_json::from_str(&compute_path_continuity(only_div3).unwrap()).unwrap();
        assert!(!res_missing.is_continuous);
        assert_eq!(res_missing.gaps.len(), 1);
        assert_eq!(
            res_missing.gaps[0].partition.as_deref(),
            Some("coprime_to_3")
        );

        // Unknown partition -> error
        let unknown = r#"[
            {"partition": "mod_7", "start_bound": [], "end_bound": []}
        ]"#;
        assert!(compute_path_continuity(unknown).is_err());
    }

    #[test]
    fn test_validate_telemetry_numbers_valid() {
        let v1 = serde_json::json!(100);
        let v2 = serde_json::json!(-500);
        let v3 = serde_json::json!(9223372036854775807u64);
        let v4 = serde_json::json!({"branches": 1000, "depths": [1, 2, 3]});
        assert!(validate_telemetry_numbers(&v1).is_ok());
        assert!(validate_telemetry_numbers(&v2).is_ok());
        assert!(validate_telemetry_numbers(&v3).is_ok());
        assert!(validate_telemetry_numbers(&v4).is_ok());
    }

    #[test]
    fn test_validate_telemetry_numbers_exceeds_limits() {
        // Number exceeding 64-bit integer limits
        let v_huge = serde_json::json!(1e25);
        assert!(validate_telemetry_numbers(&v_huge).is_err());
    }

    fn create_minimal_tcb_fixture(root: &std::path::Path) {
        let files = [
            "bounds_manifest.json",
            "proof_manifest.json",
            "rust-engine/Cargo.toml",
            "rust-engine/build.rs",
            "rust-engine/src/backbone.rs",
            "rust-engine/src/biguint_verify.rs",
            "rust-engine/src/cdg.rs",
            "rust-engine/src/dfs_tree.rs",
            "rust-engine/src/lattice.rs",
            "rust-engine/src/math/factorization.rs",
            "rust-engine/src/math/modular.rs",
            "rust-engine/src/math/tests.rs",
            "rust-engine/src/obstruction.rs",
            "rust-engine/src/raycast.rs",
            "rust-engine/src/sidecar_resolver.rs",
            "rust-engine/src/universal_bounds.rs",
            "rust-engine/ualbf-macros/src/lib.rs",
        ];
        for rel in files {
            let path = root.join(rel);
            if let Some(parent) = path.parent() {
                std::fs::create_dir_all(parent).unwrap();
            }
            let content = if rel == "proof_manifest.json" {
                "{\n  \"verified_logic_hash\": \"0000000000000000000000000000000000000000000000000000000000000000\",\n  \"verified_extension_hash\": \"0000000000000000000000000000000000000000000000000000000000000000\"\n}\n"
            } else {
                "// baseline fixture content\n"
            };
            std::fs::write(&path, content).unwrap();
        }
    }

    #[test]
    fn test_hash_tcb_runtime() {
        let temp_dir = std::env::temp_dir().join(format!("ualbf_tcb_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&temp_dir);
        create_minimal_tcb_fixture(&temp_dir);

        let discovery = discover_core_tcb_files(&temp_dir).expect("discovery should succeed");
        assert!(discovery
            .files
            .contains(&"rust-engine/src/biguint_verify.rs".to_string()));
        assert!(discovery
            .files
            .contains(&"rust-engine/src/sidecar_resolver.rs".to_string()));
        assert!(discovery
            .files
            .contains(&"rust-engine/ualbf-macros/src/lib.rs".to_string()));
        assert!(!discovery
            .files
            .contains(&"rust-engine/src/math/tests.rs".to_string()));

        let hash = compute_verified_core_hash_runtime(&temp_dir).unwrap();
        assert_eq!(hash.len(), 64);

        let digests = compute_core_tcb_file_digests(&temp_dir).unwrap();
        assert!(!digests.iter().any(|d| d.file == "proof_manifest.json"));
        assert!(digests
            .iter()
            .any(|d| d.file == "rust-engine/ualbf-macros/src/lib.rs"));

        let hash_ext_res = compute_verified_extension_hash_runtime(&temp_dir);
        assert!(hash_ext_res.is_ok());

        let _ = std::fs::remove_dir_all(&temp_dir);
    }

    #[test]
    fn test_single_byte_edit_changes_core_tcb_hash_for_all_critical_modules() {
        let temp_dir =
            std::env::temp_dir().join(format!("ualbf_tcb_sensitivity_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&temp_dir);
        create_minimal_tcb_fixture(&temp_dir);

        let baseline = compute_verified_core_hash_runtime(&temp_dir).unwrap();

        let critical_modules = [
            "rust-engine/src/obstruction.rs",
            "rust-engine/src/raycast.rs",
            "rust-engine/src/backbone.rs",
            "rust-engine/src/math/factorization.rs",
            "rust-engine/src/math/modular.rs",
            "rust-engine/src/universal_bounds.rs",
            "rust-engine/src/cdg.rs",
            "rust-engine/src/lattice.rs",
            "rust-engine/ualbf-macros/src/lib.rs",
        ];

        for rel in critical_modules {
            let path = temp_dir.join(rel);
            let orig = std::fs::read(&path).unwrap();
            let mut modified = orig.clone();
            modified.push(b' ');
            std::fs::write(&path, &modified).unwrap();

            let mutated = compute_verified_core_hash_runtime(&temp_dir).unwrap();
            assert_ne!(
                baseline, mutated,
                "Single-byte edit in {} must change compute_verified_core_hash_runtime",
                rel
            );

            std::fs::write(&path, &orig).unwrap();
            assert_eq!(
                baseline,
                compute_verified_core_hash_runtime(&temp_dir).unwrap()
            );
        }

        // Editing an explicitly excluded test-only file must NOT change the core TCB hash
        let excluded_path = temp_dir.join("rust-engine/src/math/tests.rs");
        std::fs::write(&excluded_path, b"// edited test-only file\n").unwrap();
        assert_eq!(
            baseline,
            compute_verified_core_hash_runtime(&temp_dir).unwrap()
        );

        let _ = std::fs::remove_dir_all(&temp_dir);
    }

    #[test]
    fn test_tcb_length_prefixed_framing_prevents_boundary_collision() {
        let dir_a =
            std::env::temp_dir().join(format!("ualbf_tcb_framing_a_{}", std::process::id()));
        let dir_b =
            std::env::temp_dir().join(format!("ualbf_tcb_framing_b_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir_a);
        let _ = std::fs::remove_dir_all(&dir_b);
        create_minimal_tcb_fixture(&dir_a);
        create_minimal_tcb_fixture(&dir_b);

        // Same concatenated bytes ("ab" + "c" == "a" + "bc"), different file boundaries
        std::fs::write(dir_a.join("rust-engine/src/backbone.rs"), b"ab").unwrap();
        std::fs::write(dir_a.join("rust-engine/src/cdg.rs"), b"c").unwrap();

        std::fs::write(dir_b.join("rust-engine/src/backbone.rs"), b"a").unwrap();
        std::fs::write(dir_b.join("rust-engine/src/cdg.rs"), b"bc").unwrap();

        let hash_a = compute_verified_core_hash_runtime(&dir_a).unwrap();
        let hash_b = compute_verified_core_hash_runtime(&dir_b).unwrap();
        assert_ne!(hash_a, hash_b);

        let _ = std::fs::remove_dir_all(&dir_a);
        let _ = std::fs::remove_dir_all(&dir_b);
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_rust_free_string_and_sha256() {
        let temp_path = std::env::temp_dir().join("test_sha256_file.txt");
        let _ = std::fs::write(&temp_path, b"hello world");

        let c_path = std::ffi::CString::new(temp_path.to_str().unwrap()).unwrap();
        let ptr = rust_sha256_file(c_path.as_ptr());
        assert!(!ptr.is_null());

        let c_str = unsafe { std::ffi::CStr::from_ptr(ptr) };
        assert_eq!(
            c_str.to_str().unwrap(),
            "b94d27b9934d3e08a52e52d7da7dabfac484efe37a5380ee9088f7ace2efcde9"
        );

        // Safe free pointer
        rust_free_string(ptr);

        // Safe free null pointer
        rust_free_string(std::ptr::null_mut());

        let _ = std::fs::remove_file(&temp_path);
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_rust_sha256_file_non_null_terminated() {
        let no_null_path = vec![b'a'; MAX_PATH_LEN];
        let ptr = rust_sha256_file(no_null_path.as_ptr() as *const std::ffi::c_char);
        assert!(ptr.is_null());
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_verify_certificate_non_null_terminated() {
        let no_null_json = vec![b'{'; MAX_CERT_JSON_LEN];
        let valid_key = b"pubkey\0";
        let mut is_valid = true;
        let mut err_buf = [0i8; 256];

        let res = verify_certificate(
            no_null_json.as_ptr() as *const std::ffi::c_char,
            valid_key.as_ptr() as *const std::ffi::c_char,
            &mut is_valid,
            err_buf.as_mut_ptr(),
            256,
        );
        assert!(res.is_null());
        assert!(!is_valid);

        let valid_json = b"{}\0";
        let no_null_key = vec![b'k'; MAX_PUB_KEY_LEN];
        let res2 = verify_certificate(
            valid_json.as_ptr() as *const std::ffi::c_char,
            no_null_key.as_ptr() as *const std::ffi::c_char,
            &mut is_valid,
            err_buf.as_mut_ptr(),
            256,
        );
        assert!(res2.is_null());
        assert!(!is_valid);
    }

    #[test]
    fn test_normalize_proof_manifest() {
        let raw = r#"{
  "verified_logic_hash": "73b1c6a115b09bf8a39ac1c0536aefe55ef90731b75b3427cdddba8a365ee9f3",
  "verified_extension_hash": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
}"#;
        let normalized = normalize_proof_manifest(raw);
        assert!(normalized.contains("\"verified_logic_hash\": \"0000000000000000000000000000000000000000000000000000000000000000\""));
        assert!(normalized.contains("\"verified_extension_hash\": \"0000000000000000000000000000000000000000000000000000000000000000\""));
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_verify_certificate_core_and_ffi_upfront_checks_and_valid_flow() {
        use ed25519_dalek::{Signer, SigningKey};
        use sha2::{Digest, Sha256};

        // 1. Upfront empty field checks before runtime manifest or signature verification
        let base_telemetry = serde_json::json!({
            "total_branches_searched": 42,
            "target_min_log10": 35,
            "target_max_log10": 37,
            "trace_hash": "",
            "factorization_depth": 0,
            "math_interruptions": 0
        });

        let empty_manifest_cert = serde_json::json!({
            "manifest_hash": "",
            "verified_logic_hash": "abcd",
            "public_key": "00",
            "signature": "00",
            "telemetry": base_telemetry
        })
        .to_string();
        let err = verify_certificate_core(&empty_manifest_cert, "00", None).unwrap_err();
        assert!(matches!(err, CertificateValidationError::Input(_)));
        assert_eq!(err.message(), "Missing manifest_hash");

        let empty_pubkey_cert = serde_json::json!({
            "manifest_hash": "abcd",
            "verified_logic_hash": "abcd",
            "public_key": "",
            "signature": "00",
            "telemetry": base_telemetry
        })
        .to_string();
        let err = verify_certificate_core(&empty_pubkey_cert, "", None).unwrap_err();
        assert!(matches!(err, CertificateValidationError::Input(_)));
        assert_eq!(err.message(), "Missing public_key");

        let empty_sig_cert = serde_json::json!({
            "manifest_hash": "abcd",
            "verified_logic_hash": "abcd",
            "public_key": "00",
            "signature": "",
            "telemetry": base_telemetry
        })
        .to_string();
        let err = verify_certificate_core(&empty_sig_cert, "00", None).unwrap_err();
        assert!(matches!(err, CertificateValidationError::Input(_)));
        assert_eq!(err.message(), "Missing signature");

        // Verify C FFI also reports upfront empty-field error before signature verification
        let c_empty_sig = std::ffi::CString::new(empty_sig_cert).unwrap();
        let c_pub_dummy = std::ffi::CString::new("00").unwrap();
        let mut is_valid = true;
        let mut out_buf = [0i8; 256];
        let ptr = verify_certificate(
            c_empty_sig.as_ptr(),
            c_pub_dummy.as_ptr(),
            &mut is_valid,
            out_buf.as_mut_ptr(),
            out_buf.len(),
        );
        assert!(ptr.is_null());
        assert!(!is_valid);
        let ffi_err = unsafe { std::ffi::CStr::from_ptr(out_buf.as_ptr()) }
            .to_str()
            .unwrap();
        assert_eq!(ffi_err, "Missing signature");

        // 2. End-to-end valid certificate via both verify_certificate_core and C FFI
        let temp_manifest = std::env::temp_dir().join("ualbf_verify_cert_core_test_manifest.json");
        let manifest_content = br#"{"theorems":[],"proof_files":[]}"#;
        std::fs::write(&temp_manifest, manifest_content).unwrap();
        let manifest_hash = hex::encode(Sha256::digest(manifest_content));

        let prev_env = std::env::var("UALBF_PROOF_MANIFEST").ok();
        std::env::set_var("UALBF_PROOF_MANIFEST", &temp_manifest);

        let signing_key = SigningKey::from_bytes(&[7u8; 32]);
        let pub_hex = hex::encode(signing_key.verifying_key().to_bytes());
        let verified_logic_hash = "deadbeef";
        let payload = format_payload(
            &manifest_hash,
            verified_logic_hash,
            None,
            42,
            35,
            37,
            "",
            0,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            Some(0),
            None,
        );
        let sig_hex = hex::encode(signing_key.sign(payload.as_bytes()).to_bytes());
        let valid_cert_json = serde_json::json!({
            "manifest_hash": manifest_hash,
            "verified_logic_hash": verified_logic_hash,
            "public_key": pub_hex,
            "signature": sig_hex,
            "telemetry": base_telemetry
        })
        .to_string();

        let verified = verify_certificate_core(&valid_cert_json, &pub_hex, None)
            .expect("Valid signed certificate should pass core validator");
        assert_eq!(verified.manifest_hash, manifest_hash);

        let c_valid_json = std::ffi::CString::new(valid_cert_json).unwrap();
        let c_pub_hex = std::ffi::CString::new(pub_hex).unwrap();
        let mut ffi_valid = false;
        let mut hash_buf = [0i8; 256];
        let cert_ptr = verify_certificate(
            c_valid_json.as_ptr(),
            c_pub_hex.as_ptr(),
            &mut ffi_valid,
            hash_buf.as_mut_ptr(),
            hash_buf.len(),
        );
        assert!(!cert_ptr.is_null());
        assert!(ffi_valid);
        let out_hash = unsafe { std::ffi::CStr::from_ptr(hash_buf.as_ptr()) }
            .to_str()
            .unwrap();
        assert_eq!(out_hash, manifest_hash);
        free_certificate(cert_ptr);

        match prev_env {
            Some(v) => std::env::set_var("UALBF_PROOF_MANIFEST", v),
            None => std::env::remove_var("UALBF_PROOF_MANIFEST"),
        }
        let _ = std::fs::remove_file(&temp_manifest);
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_verify_certificate_core_rejects_bounds_exceeded_and_binds_fields() {
        use ed25519_dalek::{Signer, SigningKey};

        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let discovery = discover_core_tcb_files(&repo_root).unwrap();
        assert!(discovery
            .files
            .contains(&"rust-engine/src/biguint_verify.rs".to_string()));
        assert!(discovery
            .files
            .contains(&"rust-engine/src/sidecar_resolver.rs".to_string()));

        let manifest_hash = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

        let signing_key = SigningKey::from_bytes(&[9u8; 32]);
        let pub_hex = hex::encode(signing_key.verifying_key().to_bytes());
        let sidecar_hash = "ab".repeat(32);

        // 1. bounds_exceeded = true must be rejected even with valid signature
        let bad_payload = format_payload(
            manifest_hash,
            "logic_hash",
            None,
            10,
            35,
            37,
            "",
            0,
            None,
            None,
            None,
            None,
            None,
            None,
            Some(&sidecar_hash),
            Some(0),
            Some(true),
        );
        let bad_sig = hex::encode(signing_key.sign(bad_payload.as_bytes()).to_bytes());
        let bad_cert = serde_json::json!({
            "manifest_hash": manifest_hash,
            "verified_logic_hash": "logic_hash",
            "public_key": pub_hex,
            "signature": bad_sig,
            "telemetry": {
                "total_branches_searched": 10,
                "target_min_log10": 35,
                "target_max_log10": 37,
                "trace_hash": "",
                "factorization_depth": 0,
                "sidecar_hash": sidecar_hash,
                "math_interruptions": 0,
                "bounds_exceeded": true
            }
        })
        .to_string();
        let err = verify_certificate_core(&bad_cert, &pub_hex, Some(manifest_hash)).unwrap_err();
        assert!(err.message().contains("bounds_exceeded"));

        // 2. Valid certificate with math_interruptions = 0, bounds_exceeded = false, sidecar_hash bound
        let good_payload = format_payload(
            manifest_hash,
            "logic_hash",
            None,
            10,
            35,
            37,
            "",
            0,
            None,
            None,
            None,
            None,
            None,
            None,
            Some(&sidecar_hash),
            Some(0),
            Some(false),
        );
        assert!(good_payload.contains("\"math_interruptions\":0"));
        assert!(good_payload.contains("\"bounds_exceeded\":false"));
        assert!(good_payload.contains(&sidecar_hash));

        let good_sig = hex::encode(signing_key.sign(good_payload.as_bytes()).to_bytes());
        let good_cert = serde_json::json!({
            "manifest_hash": manifest_hash,
            "verified_logic_hash": "logic_hash",
            "public_key": pub_hex,
            "signature": good_sig,
            "telemetry": {
                "total_branches_searched": 10,
                "target_min_log10": 35,
                "target_max_log10": 37,
                "trace_hash": "",
                "factorization_depth": 0,
                "sidecar_hash": sidecar_hash,
                "math_interruptions": 0,
                "bounds_exceeded": false
            }
        })
        .to_string();
        assert!(verify_certificate_core(&good_cert, &pub_hex, Some(manifest_hash)).is_ok());

        // 3. Tampering sidecar_hash invalidates signature
        let tampered_cert = good_cert.replace(&sidecar_hash, &"cd".repeat(32));
        let tamper_err =
            verify_certificate_core(&tampered_cert, &pub_hex, Some(manifest_hash)).unwrap_err();
        assert!(tamper_err
            .message()
            .contains("Invalid cryptographic signature"));
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_verify_certificate_core_with_expected_manifest_hash_skips_disk_read() {
        use ed25519_dalek::{Signer, SigningKey};

        let base_telemetry = serde_json::json!({
            "total_branches_searched": 42,
            "target_min_log10": 35,
            "target_max_log10": 37,
            "trace_hash": "",
            "factorization_depth": 0,
            "math_interruptions": 0
        });

        let manifest_hash = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let verified_logic_hash = "deadbeef";
        let signing_key = SigningKey::from_bytes(&[9u8; 32]);
        let pub_hex = hex::encode(signing_key.verifying_key().to_bytes());
        let payload = format_payload(
            manifest_hash,
            verified_logic_hash,
            None,
            42,
            35,
            37,
            "",
            0,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            Some(0),
            None,
        );
        let sig_hex = hex::encode(signing_key.sign(payload.as_bytes()).to_bytes());
        let valid_cert_json = serde_json::json!({
            "manifest_hash": manifest_hash,
            "verified_logic_hash": verified_logic_hash,
            "public_key": pub_hex,
            "signature": sig_hex,
            "telemetry": base_telemetry
        })
        .to_string();

        // manifest_hash is synthetic and matches no file on disk; succeeding with Some(...)
        // proves verify_certificate_core uses the pre-verified digest instead of reading disk.
        let verified = verify_certificate_core(&valid_cert_json, &pub_hex, Some(manifest_hash))
            .expect("Pre-verified manifest digest should bypass runtime disk read");
        assert_eq!(verified.manifest_hash, manifest_hash);

        let err = verify_certificate_core(&valid_cert_json, &pub_hex, Some("wrong_manifest_hash"))
            .unwrap_err();
        assert!(matches!(err, CertificateValidationError::Runtime(_)));
        assert_eq!(
            err.message(),
            "Manifest hash mismatch in core verification engine!"
        );
    }
}
