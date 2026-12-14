use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::lean::{is_root_lake_workspace, prebuilt_lean_lib_files};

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
];

pub fn audit_nm_symbol_table(nm_output: &str) -> Result<(), String> {
    let mut lean_defined = HashSet::new();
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

pub fn discover_c_ir_files(dir: &Path, c_files: &mut Vec<PathBuf>) -> std::io::Result<()> {
    if dir.is_dir() {
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let path = entry.path();
            if path.is_dir() {
                discover_c_ir_files(&path, c_files)?;
            } else if path.extension().and_then(|s| s.to_str()) == Some("c") {
                c_files.push(path);
            }
        }
    }
    Ok(())
}

/// Scans Lean-generated C-IR files for external `initialize_*` and `lp_*` declarations
/// lacking local `LEAN_EXPORT` definitions and returns the C source for `dynamic_stubs.c`.
pub fn generate_dynamic_stubs_source(c_files: &[PathBuf]) -> String {
    let mut extern_funcs = HashSet::new();
    let mut defined_funcs = HashSet::new();
    let mut references_register_tag_attr = false;

    for f in c_files {
        if let Ok(content) = fs::read_to_string(f) {
            for mut line in content.lines() {
                line = line.trim();
                if line.contains("l_Lean_registerTagAttribute(") {
                    references_register_tag_attr = true;
                }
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

    let mut stubs = String::new();
    stubs.push_str("#include <lean/lean.h>\n#include <stdlib.h>\n\n");

    let references_lean_attributes_init = extern_funcs.contains("initialize_Lean_Attributes")
        && !defined_funcs.contains("initialize_Lean_Attributes");

    let mut extern_funcs_sorted: Vec<_> = extern_funcs.into_iter().collect();
    extern_funcs_sorted.sort();

    for func in extern_funcs_sorted {
        if !defined_funcs.contains(&func)
            && !func.starts_with("initialize_Init")
            && !func.starts_with("initialize_Lean")
        {
            if func.starts_with("initialize_") {
                stubs.push_str(&format!(
                    "LEAN_EXPORT lean_object* {}(uint8_t builtin) {{ return lean_io_result_mk_ok(lean_box(0)); }}\n",
                    func
                ));
            } else if func.starts_with("lp_") {
                stubs.push_str(&format!(
                    "LEAN_EXPORT lean_object* {}() {{ abort(); return NULL; }}\n",
                    func
                ));
            }
        }
    }

    // Compile-time Lean 4 tag attribute registration (UALBF/Attributes.lean)
    // references Lean.Attributes and Lean.registerTagAttribute from libLean.a,
    // which is not linked into ualbf_engine. Emit no-op runtime stubs only for
    // those two compile-time metadata symbols when referenced in Lean C-IR.
    if references_lean_attributes_init {
        stubs.push_str(
            "LEAN_EXPORT lean_object* initialize_Lean_Attributes(uint8_t builtin) { (void)builtin; return lean_io_result_mk_ok(lean_box(0)); }\n",
        );
    }
    if references_register_tag_attr && !defined_funcs.contains("l_Lean_registerTagAttribute") {
        stubs.push_str(
            "LEAN_EXPORT lean_object* l_Lean_registerTagAttribute(lean_object* name, lean_object* descr, lean_object* validate, lean_object* ref, uint8_t application_time, lean_object* world) { (void)application_time; (void)world; lean_dec(name); lean_dec(descr); lean_dec(validate); lean_dec(ref); return lean_io_result_mk_ok(lean_box(0)); }\n",
        );
    }

    stubs
}

/// Discovers C-IR files, generates `dynamic_stubs.c`, compiles `ualbf_shims`,
/// and audits compiled Lean exports via `nm`. Returns whether Lake's static archive is used.
pub fn compile_and_audit_c_ir(
    lean_project: &Path,
    lean_include: &Path,
    ir_dir: &Path,
    out_dir: &Path,
    is_mock: bool,
    build_diagnostics: bool,
) -> bool {
    let mut c_files = Vec::new();
    if build_diagnostics {
        println!("cargo:warning=Diagnostic: ir_dir is: {}", ir_dir.display());
        println!(
            "cargo:warning=Diagnostic: ir_dir exists: {}",
            ir_dir.exists()
        );
    }
    if ir_dir.exists() {
        if is_root_lake_workspace(lean_project) {
            for pkg in ["NumberTheory", "Quasiperfect", "Search"] {
                let pkg_dir = ir_dir.join(pkg);
                if pkg_dir.exists() {
                    discover_c_ir_files(&pkg_dir, &mut c_files).unwrap();
                }
                let root_c = ir_dir.join(format!("{}.c", pkg));
                if root_c.is_file() {
                    c_files.push(root_c);
                }
            }
        } else {
            discover_c_ir_files(ir_dir, &mut c_files).unwrap();
        }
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

    let dynamic_stubs_path = out_dir.join("dynamic_stubs.c");
    let stubs = generate_dynamic_stubs_source(&c_files);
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

    let prebuilt_lib_paths: Vec<PathBuf> = prebuilt_lean_lib_files(lean_project)
        .iter()
        .map(|rel| lean_project.join(rel))
        .collect();
    let has_static_lean_lib = !is_mock && prebuilt_lib_paths.iter().all(|p| p.exists());

    let mut builder = cc::Build::new();
    builder.include(lean_include).warnings(false).opt_level(2);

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

    if !is_mock {
        let mut audit_archives = vec![out_dir.join("libualbf_shims.a")];
        if has_static_lean_lib {
            audit_archives.extend(prebuilt_lib_paths);
        }
        verify_compiled_lean_symbols(&audit_archives);
    }

    has_static_lean_lib
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_generate_dynamic_stubs_source_emits_only_unresolved_external_stubs() {
        let dir =
            std::env::temp_dir().join(format!("ualbf_c_ir_stubs_unit_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let file_a = dir.join("A.c");
        let file_b = dir.join("B.c");
        fs::write(
            &file_a,
            r#"
lean_object* initialize_Init_Prelude(uint8_t builtin);
lean_object* initialize_Lean_Core(uint8_t builtin);
lean_object* initialize_Mathlib_Extra(uint8_t builtin);
lean_object* initialize_UALBF_Local(uint8_t builtin);
extern lean_object* lp_mathlib_unused(lean_object* x);
extern lean_object* lp_ualbf_defined(lean_object* x);
extern lean_object* regular_helper(lean_object* x);
"#,
        )
        .unwrap();
        fs::write(
            &file_b,
            r#"
LEAN_EXPORT lean_object* initialize_UALBF_Local(uint8_t builtin) { return NULL; }
LEAN_EXPORT lean_object* lp_ualbf_defined(lean_object* x) { return x; }
"#,
        )
        .unwrap();

        let stubs = generate_dynamic_stubs_source(&[file_a, file_b]);

        assert!(stubs.starts_with("#include <lean/lean.h>\n#include <stdlib.h>\n\n"));
        assert!(stubs.contains(
            "LEAN_EXPORT lean_object* initialize_Mathlib_Extra(uint8_t builtin) { return lean_io_result_mk_ok(lean_box(0)); }"
        ));
        assert!(stubs
            .contains("LEAN_EXPORT lean_object* lp_mathlib_unused() { abort(); return NULL; }"));

        // Init/Lean initializers, locally defined symbols, and non-lp_ externs must not be stubbed.
        assert!(!stubs.contains("initialize_Init_Prelude"));
        assert!(!stubs.contains("initialize_Lean_Core"));
        assert!(!stubs.contains("initialize_UALBF_Local"));
        assert!(!stubs.contains("lp_ualbf_defined"));
        assert!(!stubs.contains("regular_helper"));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_generate_dynamic_stubs_source_emits_lean_attribute_shims_when_referenced() {
        let dir = std::env::temp_dir().join(format!(
            "ualbf_c_ir_attr_stubs_unit_test_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let attr_file = dir.join("Attributes.c");
        fs::write(
            &attr_file,
            r#"
lean_object* initialize_Lean_Attributes(uint8_t builtin);
lean_object* l_Lean_registerTagAttribute(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
"#,
        )
        .unwrap();

        let stubs = generate_dynamic_stubs_source(&[attr_file]);
        assert!(stubs.contains("LEAN_EXPORT lean_object* initialize_Lean_Attributes("));
        assert!(stubs.contains("LEAN_EXPORT lean_object* l_Lean_registerTagAttribute("));

        let _ = fs::remove_dir_all(&dir);
    }
}
