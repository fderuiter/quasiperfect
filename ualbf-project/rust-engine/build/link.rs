use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::lean::{collect_lean_input_files, is_root_lake_workspace, prebuilt_lean_lib_names};

/// Links libstdc++ and records its directory as a runtime search path.
/// Under `nix develop` the compiler's libstdc++ lives in the Nix store,
/// which the system loader does not search, so test binaries failed to
/// start with "libstdc++.so.6: cannot open shared object file".
pub fn link_stdcxx() {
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

/// Emits Cargo link directives for the Lean runtime and system libraries,
/// records `GIT_HASH`, and emits rerun triggers for Lean inputs and env vars.
pub fn link_lean_runtime_and_emit_metadata(
    manifest_dir: &Path,
    lean_project: &Path,
    lean_sysroot: &str,
    out_dir: &Path,
    has_static_lean_lib: bool,
) {
    let lean_lib_dir = lean_project.join(".lake/build/lib");
    println!("cargo:rustc-link-search=native={}", lean_lib_dir.display());

    let lean_rt_dir = PathBuf::from(lean_sysroot).join("lib/lean");
    println!("cargo:rustc-link-search=native={}", lean_rt_dir.display());

    let lean_root_lib = PathBuf::from(lean_sysroot).join("lib");
    println!("cargo:rustc-link-search=native={}", lean_root_lib.display());

    // The dummy FFI build writes its archive into the same OUT_DIR. Remove any
    // copy left by an earlier unverified build (including the old libUALBF.a
    // name) so its no-op Lean runtime stubs cannot shadow the real runtime.
    for stale in ["libualbf_dummy_ffi.a", "libUALBF.a"] {
        let _ = fs::remove_file(out_dir.join(stale));
    }

    // Link Lake's static archive(s) whenever prebuilt archives are present.
    if has_static_lean_lib {
        for lib_name in prebuilt_lean_lib_names(lean_project) {
            println!("cargo:rustc-link-lib=static={}", lib_name);
        }
    }
    println!("cargo:rustc-link-lib=static=Init");
    println!("cargo:rustc-link-lib=static=leanrt");

    println!("cargo:rustc-link-lib=static=uv");
    println!("cargo:rustc-link-lib=static=gmp");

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

    println!("cargo:rerun-if-env-changed=GIT_HASH");
    let git_hash = env::var("GIT_HASH")
        .ok()
        .map(|h| h.trim().to_string())
        .filter(|h| !h.is_empty())
        .or_else(|| {
            Command::new("git")
                .args(["rev-parse", "HEAD"])
                .current_dir(manifest_dir)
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

    if is_root_lake_workspace(lean_project) {
        println!("cargo:rerun-if-changed=../../lakefile.toml");
        println!("cargo:rerun-if-changed=../../lake-manifest.json");
        println!("cargo:rerun-if-changed=../../lean-toolchain");
        println!("cargo:rerun-if-changed=../../NumberTheory.lean");
        println!("cargo:rerun-if-changed=../../Quasiperfect.lean");
        println!("cargo:rerun-if-changed=../../Search.lean");
        println!("cargo:rerun-if-changed=../../NumberTheory");
        println!("cargo:rerun-if-changed=../../Quasiperfect");
        println!("cargo:rerun-if-changed=../../Search");
        println!("cargo:rerun-if-changed=../lean4-proofs/ffi.c");
        println!("cargo:rerun-if-changed=../lean4-proofs/include/verification_lib.h");
        if let Ok(lean_inputs) = collect_lean_input_files(lean_project) {
            for (rel_path, _) in lean_inputs {
                if rel_path.starts_with("NumberTheory/")
                    || rel_path.starts_with("Quasiperfect/")
                    || rel_path.starts_with("Search/")
                {
                    println!("cargo:rerun-if-changed=../../{}", rel_path);
                }
            }
        }
    } else {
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
        if let Ok(lean_inputs) = collect_lean_input_files(lean_project) {
            for (rel_path, _) in lean_inputs {
                if rel_path.starts_with("UALBF/") {
                    println!("cargo:rerun-if-changed=../lean4-proofs/{}", rel_path);
                }
            }
        }
    }
    println!("cargo:rerun-if-env-changed=LEAN_SYSROOT");
    println!("cargo:rerun-if-env-changed=MOCK_LEAN");
}
