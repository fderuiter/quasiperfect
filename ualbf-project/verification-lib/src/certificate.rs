/// SHA-256 digest of an empty (0-byte) sidecar log file.
pub const EMPTY_SIDECAR_SHA256: &str =
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";

/// Validate that any non-empty sidecar log digest (i.e., present, non-whitespace, and not equal
/// to `EMPTY_SIDECAR_SHA256`) is accompanied by a non-empty `sidecar_resolution_hash`.
#[cfg(any(feature = "signing", test))]
pub(crate) fn validate_sidecar_hash_binding(
    sidecar_hash: Option<&str>,
    sidecar_resolution_hash: Option<&str>,
) -> Result<(), String> {
    let sh = sidecar_hash.map(str::trim).filter(|s| !s.is_empty());
    let srh = sidecar_resolution_hash
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let has_non_empty_sidecar = sh
        .map(|h| !h.eq_ignore_ascii_case(EMPTY_SIDECAR_SHA256))
        .unwrap_or(false);
    if has_non_empty_sidecar && srh.is_none() {
        return Err(
            "ERROR: Certificate carries a non-empty sidecar digest without 'sidecar_resolution_hash'."
                .to_string(),
        );
    }
    Ok(())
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
    sidecar_resolution_hash: Option<&str>,
    proof_tree_sha256: Option<&str>,
    bundle_manifest_sha256: Option<&str>,
) -> String {
    format_payload_with_synthetic(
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
        math_interruptions,
        bounds_exceeded,
        sidecar_resolution_hash,
        proof_tree_sha256,
        bundle_manifest_sha256,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn format_payload_with_synthetic(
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
    sidecar_resolution_hash: Option<&str>,
    proof_tree_sha256: Option<&str>,
    bundle_manifest_sha256: Option<&str>,
    is_synthetic: Option<bool>,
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
    if let Some(sh) = sidecar_hash.map(str::trim).filter(|s| !s.is_empty()) {
        map.insert("sidecar_hash", serde_json::Value::String(sh.to_string()));
    }
    if let Some(srh) = sidecar_resolution_hash
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        map.insert(
            "sidecar_resolution_hash",
            serde_json::Value::String(srh.to_string()),
        );
    }
    if let Some(pt_sha) = proof_tree_sha256 {
        map.insert(
            "proof_tree_sha256",
            serde_json::Value::String(pt_sha.to_string()),
        );
    }
    if let Some(bm_sha) = bundle_manifest_sha256 {
        map.insert(
            "bundle_manifest_sha256",
            serde_json::Value::String(bm_sha.to_string()),
        );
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
    if let Some(synthetic) = is_synthetic {
        map.insert("is_synthetic", serde_json::Value::Bool(synthetic));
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
pub(crate) fn validate_telemetry_numbers(val: &serde_json::Value) -> Result<(), String> {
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
pub(crate) enum CertificateValidationError {
    Input(String),
    Runtime(String),
}

#[cfg(feature = "signing")]
impl CertificateValidationError {
    pub(crate) fn message(&self) -> &str {
        match self {
            Self::Input(msg) | Self::Runtime(msg) => msg,
        }
    }
}

#[cfg(feature = "signing")]
#[derive(Debug)]
pub(crate) struct VerifiedCertificate {
    pub(crate) cert: serde_json::Value,
    pub(crate) manifest_hash: String,
}

#[cfg(feature = "signing")]
pub(crate) fn verify_certificate_core(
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
        .and_then(|v| v.as_str())
        .map(str::trim)
        .filter(|s| !s.is_empty());

    let tel_sidecar_resolution_hash = telemetry
        .get("sidecar_resolution_hash")
        .and_then(|v| v.as_str())
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let top_sidecar_resolution_hash = obj
        .get("sidecar_resolution_hash")
        .and_then(|v| v.as_str())
        .map(str::trim)
        .filter(|s| !s.is_empty());
    if let (Some(t), Some(top)) = (tel_sidecar_resolution_hash, top_sidecar_resolution_hash) {
        if t != top {
            return Err(CertificateValidationError::Input(
                "ERROR: Conflicting 'sidecar_resolution_hash' between certificate top-level and telemetry"
                    .to_string(),
            ));
        }
    }
    let sidecar_resolution_hash = tel_sidecar_resolution_hash.or(top_sidecar_resolution_hash);

    validate_sidecar_hash_binding(sidecar_hash, sidecar_resolution_hash)
        .map_err(CertificateValidationError::Input)?;

    let tel_proof_tree_sha256 = telemetry.get("proof_tree_sha256").and_then(|v| v.as_str());
    let top_proof_tree_sha256 = obj.get("proof_tree_sha256").and_then(|v| v.as_str());
    if let (Some(t), Some(top)) = (tel_proof_tree_sha256, top_proof_tree_sha256) {
        if t != top {
            return Err(CertificateValidationError::Input(
                "ERROR: Conflicting 'proof_tree_sha256' between certificate top-level and telemetry"
                    .to_string(),
            ));
        }
    }
    let proof_tree_sha256 = tel_proof_tree_sha256.or(top_proof_tree_sha256);

    let tel_bundle_manifest_sha256 = telemetry
        .get("bundle_manifest_sha256")
        .and_then(|v| v.as_str());
    let top_bundle_manifest_sha256 = obj.get("bundle_manifest_sha256").and_then(|v| v.as_str());
    if let (Some(t), Some(top)) = (tel_bundle_manifest_sha256, top_bundle_manifest_sha256) {
        if t != top {
            return Err(CertificateValidationError::Input(
                "ERROR: Conflicting 'bundle_manifest_sha256' between certificate top-level and telemetry"
                    .to_string(),
            ));
        }
    }
    let bundle_manifest_sha256 = tel_bundle_manifest_sha256.or(top_bundle_manifest_sha256);

    let verification_mode = obj.get("verification_mode").and_then(|v| v.as_str());
    let is_synthetic = obj.get("is_synthetic").and_then(|v| v.as_bool());

    // Reconstruct payload
    let payload = format_payload_with_synthetic(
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
        sidecar_resolution_hash,
        proof_tree_sha256,
        bundle_manifest_sha256,
        is_synthetic,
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

#[cfg(feature = "signing")]
pub(crate) fn get_manifest_hash_at_runtime() -> Result<String, String> {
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
pub(crate) fn verify_certificate_ffi(
    cert_json_ptr: *const std::ffi::c_char,
    pub_key_ptr: *const std::ffi::c_char,
    is_valid_out: *mut bool,
    out_manifest_hash_buf: *mut std::ffi::c_char,
    out_manifest_hash_len: usize,
) -> *mut std::ffi::c_void {
    use crate::ffi_boundary::{FfiMutPtr, FfiPtr};
    use crate::{MAX_CERT_JSON_LEN, MAX_PUB_KEY_LEN};

    crate::safe_ffi_boundary!(std::ptr::null_mut(), {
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
pub(crate) fn free_certificate_ffi(cert_ptr: *mut std::ffi::c_void) {
    use crate::ffi_boundary::FfiMutPtr;

    crate::safe_ffi_boundary!((), {
        if let Some(mut ptr) = FfiMutPtr::new(cert_ptr) {
            unsafe {
                let _ =
                    Box::from_raw(ptr.as_mut() as *mut std::ffi::c_void as *mut serde_json::Value);
            }
        }
    });
}

#[cfg(feature = "signing")]
pub(crate) fn rust_sha256_file_ffi(path_ptr: *const std::ffi::c_char) -> *mut std::ffi::c_char {
    use crate::ffi_boundary::FfiPtr;
    use crate::MAX_PATH_LEN;
    use sha2::{Digest, Sha256};

    crate::safe_ffi_boundary!(std::ptr::null_mut(), {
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
pub(crate) fn rust_free_string_ffi(ptr: *mut std::ffi::c_char) {
    use crate::ffi_boundary::FfiMutPtr;

    crate::safe_ffi_boundary!((), {
        if let Some(mut p) = FfiMutPtr::new(ptr) {
            unsafe {
                let _ = std::ffi::CString::from_raw(p.as_mut() as *mut std::ffi::c_char);
            }
        }
    });
}
