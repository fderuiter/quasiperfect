use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::link::link_stdcxx;

pub const LEAN_FINGERPRINT_STAMP_FILE: &str = "lean_input_fingerprint.sha256";

/// Static library `lake build UALBF:static` writes in legacy layout.
pub const PREBUILT_LEAN_LIB_NAME: &str = "ualbf_UALBF";
pub const PREBUILT_LEAN_LIB_FILE: &str = ".lake/build/lib/libualbf_UALBF.a";

/// Static libraries for the root Lake workspace (`lakefile.toml`, package `quasiperfect`).
/// Ordered from highest-level consumer to lowest-level dependency for static linking.
pub const ROOT_PREBUILT_LEAN_LIB_NAMES: &[&str] = &[
    "quasiperfect_Search",
    "quasiperfect_Quasiperfect",
    "quasiperfect_NumberTheory",
];
pub const ROOT_PREBUILT_LEAN_LIB_FILES: &[&str] = &[
    ".lake/build/lib/libquasiperfect_Search.a",
    ".lake/build/lib/libquasiperfect_Quasiperfect.a",
    ".lake/build/lib/libquasiperfect_NumberTheory.a",
];

const LEAN_ROOT_INPUT_FILES: &[&str] = &[
    "UALBF.lean",
    "lakefile.lean",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
    "NumberTheory.lean",
    "Quasiperfect.lean",
    "Search.lean",
    "ffi.c",
    "include/verification_lib.h",
    "ualbf-project/lean4-proofs/ffi.c",
    "ualbf-project/lean4-proofs/include/verification_lib.h",
];

pub fn is_root_lake_workspace(lean_project: &Path) -> bool {
    lean_project.join("lakefile.toml").is_file()
}

pub fn prebuilt_lean_lib_files(lean_project: &Path) -> &'static [&'static str] {
    if is_root_lake_workspace(lean_project) {
        ROOT_PREBUILT_LEAN_LIB_FILES
    } else {
        &[PREBUILT_LEAN_LIB_FILE]
    }
}

pub fn prebuilt_lean_lib_names(lean_project: &Path) -> &'static [&'static str] {
    if is_root_lake_workspace(lean_project) {
        ROOT_PREBUILT_LEAN_LIB_NAMES
    } else {
        &[PREBUILT_LEAN_LIB_NAME]
    }
}

pub enum LeanBuildOutcome {
    UnverifiedStubFallback,
    Verified {
        lean_sysroot: String,
        lean_include: PathBuf,
        ir_dir: PathBuf,
        is_mock: bool,
    },
}

fn normalize_posix_rel_path(path: &Path) -> String {
    path.components()
        .filter_map(|c| match c {
            std::path::Component::Normal(os) => Some(os.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect::<Vec<String>>()
        .join("/")
}

fn collect_lean_files_recursive(
    root: &Path,
    dir: &Path,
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

pub fn collect_lean_input_files(lean_project: &Path) -> Result<Vec<(String, PathBuf)>, String> {
    let mut files = Vec::new();
    for rel in LEAN_ROOT_INPUT_FILES {
        let abs = lean_project.join(rel);
        if abs.is_file() {
            files.push(((*rel).to_string(), abs));
        }
    }
    for subdir in ["UALBF", "NumberTheory", "Quasiperfect", "Search"] {
        collect_lean_files_recursive(lean_project, &lean_project.join(subdir), &mut files)?;
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    files.dedup_by(|a, b| a.0 == b.0);
    Ok(files)
}

pub fn compute_lean_input_fingerprint(
    lean_project: &Path,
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

fn resolve_lean_version(lean_project: &Path, lean_sysroot: &str) -> String {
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
    lean_project: &Path,
    stamp_path: &Path,
    current_fingerprint: &str,
    is_mock: bool,
    allow_unstamped_prebuilt: bool,
) -> bool {
    if is_mock {
        return false;
    }
    let ir_check_dir = if is_root_lake_workspace(lean_project) {
        lean_project.join(".lake/build/ir/Search")
    } else {
        lean_project.join(".lake/build/ir/UALBF")
    };
    let has_ir = ir_check_dir.exists()
        && ir_check_dir
            .read_dir()
            .is_ok_and(|mut entries| entries.next().is_some());
    let has_archive = prebuilt_lean_lib_files(lean_project)
        .iter()
        .all(|rel| lean_project.join(rel).exists());
    if !has_ir || !has_archive {
        return false;
    }

    match fs::read_to_string(stamp_path) {
        Ok(recorded) => recorded.trim() == current_fingerprint,
        Err(_) => allow_unstamped_prebuilt,
    }
}

fn clear_readonly_recursively(path: &Path) {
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

pub fn ensure_lake_build_writable(lake_build_dir: &Path) {
    if lake_build_dir.exists()
        && fs::metadata(lake_build_dir).is_ok_and(|m| m.permissions().readonly())
    {
        clear_readonly_recursively(lake_build_dir);
    }
}

/// Resolves the Lean sysroot, handles unverified stub fallback when enabled,
/// and reuses or rebuilds Lean 4 artifacts via `lake build UALBF UALBF:static`.
pub fn prepare_lean_toolchain(
    lean_project: &Path,
    out_dir: &Path,
    build_diagnostics: bool,
) -> LeanBuildOutcome {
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
            .current_dir(lean_project)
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
        return LeanBuildOutcome::UnverifiedStubFallback;
    }

    let lean_include = PathBuf::from(&lean_sysroot).join("include");
    let root_workspace = is_root_lake_workspace(lean_project);
    let ir_dir = if root_workspace {
        lean_project.join(".lake/build/ir")
    } else {
        lean_project.join(".lake/build/ir/UALBF")
    };
    let is_gha = env::var("GITHUB_ACTIONS").unwrap_or_default() == "true";
    let is_nix_sandbox = env::var_os("NIX_BUILD_TOP").is_some();
    let lean_version = resolve_lean_version(lean_project, &lean_sysroot);
    let current_lean_fingerprint = compute_lean_input_fingerprint(lean_project, &lean_version)
        .unwrap_or_else(|e| panic!("FATAL: Failed to compute Lean input fingerprint: {}", e));
    let fingerprint_stamp_path = out_dir.join(LEAN_FINGERPRINT_STAMP_FILE);

    let has_prebuilt = can_reuse_prebuilt_lean_artifacts(
        lean_project,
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
        let build_args: &[&str] = if root_workspace {
            &[
                "build",
                "NumberTheory",
                "Quasiperfect",
                "Search",
                "NumberTheory:static",
                "Quasiperfect:static",
                "Search:static",
            ]
        } else {
            &["build", "UALBF", "UALBF:static"]
        };
        if build_diagnostics {
            println!(
                "cargo:warning=Lean input fingerprint changed or prebuilt archive is missing. Running incremental lake {}...",
                build_args.join(" ")
            );
        }
        let status = Command::new("lake")
            .args(build_args)
            .current_dir(lean_project)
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
        if root_workspace {
            eprintln!("    lake build NumberTheory Quasiperfect Search NumberTheory:static Quasiperfect:static Search:static");
        } else {
            eprintln!("    cd lean4-proofs && lake build UALBF UALBF:static");
        }
        eprintln!(
            "================================================================================"
        );
        panic!("Lean verification failed. See diagnostics above.");
    }

    LeanBuildOutcome::Verified {
        lean_sysroot,
        lean_include,
        ir_dir,
        is_mock,
    }
}
