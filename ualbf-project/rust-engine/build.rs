// build.rs — Compile the Lean 4 C-IR for UALBF and link it with the Lean runtime.

#[path = "build/bounds.rs"]
pub mod bounds;
#[path = "build/c_ir.rs"]
pub mod c_ir;
#[path = "build/lean.rs"]
pub mod lean;
#[path = "build/link.rs"]
pub mod link;

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

pub use bounds::{
    parse_bounds_manifest, parse_proof_manifest, validate_bounds_hash_sync,
    validate_bounds_manifest, validate_proof_manifest, validate_schema_hash_sync,
    ConjecturalBounds, GhostBinding, Theorem,
};
pub use c_ir::{audit_nm_symbol_table, generate_dynamic_stubs_source, REQUIRED_LEAN_SYMBOLS};
pub use lean::{
    can_reuse_prebuilt_lean_artifacts, compute_lean_input_fingerprint, ensure_lake_build_writable,
    LeanBuildOutcome, LEAN_FINGERPRINT_STAMP_FILE,
};
pub use verification_lib::{compute_verified_core_hash_runtime, discover_core_tcb_files};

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

/// Build script entry point that coordinates manifest verification, TCB hashing,
/// Lean C-IR compilation/auditing, and runtime linking.
fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR must be set by Cargo"));
    let repo_root = manifest_dir.join("..");
    let git_root = manifest_dir.join("../..");
    let lean_project = if git_root.join("lakefile.toml").is_file() {
        git_root
    } else {
        manifest_dir.join("../lean4-proofs")
    };

    println!("cargo:rerun-if-env-changed=UALBF_RUN_BUILD_LITERALS_CHECK");
    println!("cargo:rerun-if-env-changed=UALBF_BUILD_DIAGNOSTICS");
    let build_diagnostics = env::var("UALBF_BUILD_DIAGNOSTICS").unwrap_or_default() == "1";

    if env::var("UALBF_RUN_BUILD_LITERALS_CHECK").unwrap_or_default() == "1" {
        println!("cargo:rerun-if-changed=../scripts/check_literals.py");
        let check_literals_script = manifest_dir.join("../scripts/check_literals.py");
        let scan_status = Command::new("python3")
            .arg(&check_literals_script)
            .current_dir(&manifest_dir)
            .status()
            .expect("Failed to run literal scanner");
        if !scan_status.success() {
            panic!("Mathematical literals found in pruning logic! Verify that all dynamic bounds are mapped to Lean FFI.");
        }
    }

    bounds::verify_bounds_and_manifests(&manifest_dir);

    let (tcb_hash, tcb_directives) =
        compute_compile_time_tcb_directives(&repo_root).unwrap_or_else(|e| panic!("{}", e));
    fs::write(out_dir.join("verified_logic_hash.txt"), &tcb_hash)
        .expect("Failed to write verified_logic_hash.txt");
    for directive in tcb_directives {
        println!("{}", directive);
    }

    println!("cargo:rustc-check-cfg=cfg(unverified_build)");
    println!("cargo:rerun-if-changed=../bounds_manifest.json");
    println!("cargo:rerun-if-changed=../schema_manifest.json");

    let LeanBuildOutcome::Verified {
        lean_sysroot,
        lean_include,
        ir_dir,
        is_mock,
    } = lean::prepare_lean_toolchain(&lean_project, &out_dir, build_diagnostics)
    else {
        return;
    };

    let has_static_lean_lib = c_ir::compile_and_audit_c_ir(
        &lean_project,
        &lean_include,
        &ir_dir,
        &out_dir,
        is_mock,
        build_diagnostics,
    );

    link::link_lean_runtime_and_emit_metadata(
        &manifest_dir,
        &lean_project,
        &lean_sysroot,
        &out_dir,
        has_static_lean_lib,
    );
}
