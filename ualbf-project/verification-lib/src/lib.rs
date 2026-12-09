pub mod certificate;
pub mod continuity;
pub mod ffi_boundary;
pub mod manifest;
#[cfg(feature = "python")]
mod python;
pub mod tcb;
pub mod verus;

#[cfg(test)]
mod tests;

#[cfg(feature = "signing")]
pub use ed25519_dalek;
#[cfg(feature = "signing")]
pub use hex;
#[cfg(feature = "signing")]
pub use sha2;

pub use certificate::format_payload;
#[cfg(feature = "signing")]
pub use certificate::verify_signature;
pub use continuity::{compute_path_continuity, ContinuityResult, RangeWorkUnit};
pub use manifest::{
    parse_proof_manifest, validate_proof_manifest, GhostBinding, ManifestValidationError,
    ProofManifest, Theorem, REQUIRED_GHOST_FUNCTIONS,
};
#[cfg(feature = "python")]
pub use python::{
    check_path_continuity, hash_extension_tcb, hash_tcb, list_tcb_files, required_ghost_functions,
    validate_certificate,
};
pub use tcb::{
    compute_core_tcb_file_digests, compute_verified_core_hash_runtime,
    compute_verified_extension_hash_runtime, discover_core_tcb_files, normalize_proof_manifest,
    CoreTcbDiscovery, CoreTcbFileDigest, CORE_TCB_EXCLUDED_FILES, CORE_TCB_EXTRA_FILES,
    CORE_TCB_SOURCE_DIRS, EXTENSION_TCB_FILES,
};
pub use verus::{clean_source, count_non_literal_braces};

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
    certificate::verify_certificate_ffi(
        cert_json_ptr,
        pub_key_ptr,
        is_valid_out,
        out_manifest_hash_buf,
        out_manifest_hash_len,
    )
}

#[cfg(feature = "signing")]
#[no_mangle]
pub extern "C" fn free_certificate(cert_ptr: *mut std::ffi::c_void) {
    certificate::free_certificate_ffi(cert_ptr);
}

#[cfg(feature = "signing")]
#[no_mangle]
pub extern "C" fn rust_sha256_file(path_ptr: *const std::ffi::c_char) -> *mut std::ffi::c_char {
    certificate::rust_sha256_file_ffi(path_ptr)
}

#[cfg(feature = "signing")]
#[no_mangle]
pub extern "C" fn rust_free_string(ptr: *mut std::ffi::c_char) {
    certificate::rust_free_string_ffi(ptr);
}
