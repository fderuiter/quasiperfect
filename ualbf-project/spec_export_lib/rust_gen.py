"""Rust schema struct generation, FFI binding generation, and rustfmt invocation."""

import os
import re
import subprocess
import sys
from typing import Any

from spec_export_lib.layout import compute_transport_layout, map_type
from spec_export_lib.lean_verus_gen import parse_lean_exports, parse_lean_externs


def _format_rust_file(rust_path: str, repo_root: str, strict: bool = True) -> None:
    """Format a generated Rust source file using cargo fmt or rustfmt."""
    cargo_toml = os.path.join(repo_root, "Cargo.toml")
    if os.path.exists(cargo_toml):
        cmd = ["cargo", "fmt", "--", rust_path]
    else:
        rustfmt_toml = os.path.join(repo_root, "rustfmt.toml")
        cmd = ["rustfmt", "--edition", "2021"]
        if os.path.isfile(rustfmt_toml):
            cmd.extend(["--config-path", rustfmt_toml])
        cmd.append(rust_path)
    try:
        subprocess.run(cmd, check=True, cwd=repo_root)
    except Exception:
        if strict:
            raise


def generate_rust_types(
    schema: dict[str, Any], repo_root: str, schema_hash: str
) -> None:
    """Generate rust-engine/src/schema_generated.rs from schema_manifest.json."""
    rust_path = os.path.join(repo_root, "rust-engine", "src", "schema_generated.rs")

    with open(rust_path, "w", encoding="utf-8") as f:
        f.write("// AUTO-GENERATED from schema_manifest.json. DO NOT EDIT.\n\n")
        f.write(f'pub const EXPORTED_SCHEMA_MANIFEST_HASH: &str = "{schema_hash}";\n\n')
        f.write("use crate::state::BitSet;\n")
        f.write("use crate::types::Uint;\n")
        f.write("use serde::{Deserialize, Serialize};\n")
        f.write("use smallvec::SmallVec;\n\n")

        for struct_name, struct_def in schema.items():
            if "fields" not in struct_def:
                continue
            fields = struct_def["fields"]

            f.write("#[derive(Clone, Debug)]\n")
            rust_name = "Prefix" if struct_name == "SearchState" else struct_name

            f.write(f"pub struct {rust_name} {{\n")
            for field in fields:
                f.write(f"    pub {field['name']}: {field['rust_type']},\n")
            f.write("}\n\n")

            ser_name = f"Serialized{rust_name}"
            f.write("#[derive(Serialize, Deserialize, Debug)]\n")
            f.write(f"pub struct {ser_name} {{\n")
            for field in fields:
                f.write(
                    f"    pub {field['name']}: {field.get('rust_ser_type', field['rust_type'])},\n"
                )
            f.write("}\n\n")

            f.write(f"impl {ser_name} {{\n")
            f.write(
                f"    pub fn from_{rust_name.lower()}(p: &{rust_name}) -> Self {{\n"
            )
            f.write("        Self {\n")
            for field in fields:
                conv = field.get("rust_ser_convert", "v.clone()").replace(
                    "v", f"p.{field['name']}"
                )
                f.write(f"            {field['name']}: {conv},\n")
            f.write("        }\n")
            f.write("    }\n\n")

            f.write(f"    pub fn to_{rust_name.lower()}(&self) -> {rust_name} {{\n")
            f.write(f"        {rust_name} {{\n")
            for field in fields:
                conv = field.get("rust_deser_convert", "v.clone()").replace(
                    "v", f"self.{field['name']}"
                )
                f.write(f"            {field['name']}: {conv},\n")
            f.write("        }\n")
            f.write("    }\n")
            f.write("}\n\n")

            transport_fields = [
                field for field in fields if not field.get("rust_only", False)
            ]
            has_transport = any(
                "ffi_transport_type" in field for field in transport_fields
            )
            if has_transport:
                transport_name = f"{rust_name}Transport"
                f.write("#[repr(C)]\n")
                f.write("#[derive(Clone, Debug)]\n")
                f.write(f"pub struct {transport_name} {{\n")
                for field in transport_fields:
                    if "ffi_transport_type" in field:
                        ffi_t = field["ffi_transport_type"]
                        if ffi_t == "U512":
                            f.write(
                                f"    pub {field['name']}: crate::lean_ffi::U512Data,\n"
                            )
                        elif ffi_t == "Array U512":
                            f.write(
                                f"    pub {field['name']}: *const crate::lean_ffi::U512Data,\n"
                            )
                            f.write(f"    pub {field['name']}_len: usize,\n")
                        else:
                            f.write(f"    pub {field['name']}: {ffi_t},\n")
                    else:
                        rust_t = field["rust_type"]
                        if "Vec<" in rust_t:
                            inner = rust_t.replace("Vec<", "").replace(">", "")
                            f.write(f"    pub {field['name']}: *const {inner},\n")
                            f.write(f"    pub {field['name']}_len: usize,\n")
                        elif rust_t == "BitSet":
                            f.write(f"    pub {field['name']}: *const u64,\n")
                            f.write(f"    pub {field['name']}_len: usize,\n")
                        else:
                            f.write(f"    pub {field['name']}: {rust_t},\n")
                f.write("}\n\n")

                f.write(f"impl {rust_name} {{\n")
                f.write(f"    pub fn to_transport(&self) -> {transport_name} {{\n")
                f.write(f"        {transport_name} {{\n")
                for field in transport_fields:
                    if "ffi_transport_type" in field:
                        ffi_t = field["ffi_transport_type"]
                        if ffi_t == "U512":
                            f.write(f"            {field['name']}: {{\n")
                            f.write(
                                f"                let bytes = self.{field['name']}.to_le_bytes();\n"
                            )
                            f.write(
                                "                crate::lean_ffi::bytes_to_words::<{crate::lean_ffi::LIMB_COUNT * 8}, {crate::lean_ffi::LIMB_COUNT}>(&bytes)\n"
                            )
                            f.write("            },\n")
                        elif ffi_t == "Array U512":
                            f.write(
                                f"            {field['name']}: self.{field['name']}.as_ptr() as *const _,\n"
                            )
                            f.write(
                                f"            {field['name']}_len: self.{field['name']}.len(),\n"
                            )
                    else:
                        rust_t = field["rust_type"]
                        if "Vec<" in rust_t or rust_t == "BitSet":
                            f.write(
                                f"            {field['name']}: self.{field['name']}.as_ptr(),\n"
                            )
                            f.write(
                                f"            {field['name']}_len: self.{field['name']}.len(),\n"
                            )
                        else:
                            f.write(
                                f"            {field['name']}: self.{field['name']}.clone(),\n"
                            )
                f.write("        }\n")
                f.write("    }\n")
                f.write("}\n\n")

                layout, total_size = compute_transport_layout(transport_fields, schema)
                f.write("const _: () = {\n")
                for fname, _, offset in layout:
                    f.write(
                        f"    assert!(core::mem::offset_of!({transport_name}, {fname}) == {offset});\n"
                    )
                f.write(
                    f"    assert!(core::mem::size_of::<{transport_name}>() == {total_size});\n"
                )
                f.write("};\n\n")

    _format_rust_file(rust_path, repo_root, strict=True)


def generate_ffi(repo_root: str, schema: dict[str, Any], schema_hash: str) -> None:
    """Generate rust-engine/src/ffi_generated.rs from Lean FFI exports."""
    monorepo_root = (
        os.path.dirname(repo_root)
        if os.path.basename(repo_root) == "ualbf-project"
        else repo_root
    )
    search_dir = os.path.join(monorepo_root, "Search")
    if os.path.isdir(search_dir):
        ffi_paths = [
            os.path.join(search_dir, "FFI_generated.lean"),
            os.path.join(search_dir, "FFI.lean"),
            os.path.join(search_dir, "BloomFilter.lean"),
        ]
    else:
        ffi_paths = [
            os.path.join(repo_root, "lean4-proofs", "UALBF", "FFI_generated.lean"),
            os.path.join(repo_root, "lean4-proofs", "UALBF", "FFI.lean"),
            os.path.join(repo_root, "lean4-proofs", "UALBF", "BloomFilter.lean"),
        ]
    out_path = os.path.join(repo_root, "rust-engine", "src", "ffi_generated.rs")

    u512_def = schema.get("U512", {"bit_width": 512, "limb_width": 64})
    bit_width = int(u512_def.get("bit_width", 512))
    limb_width = int(u512_def.get("limb_width", 64))
    limb_count = bit_width // limb_width

    exports: list[tuple[str, str, str]] = []
    externs: list[tuple[str, str, str]] = []
    for ffi_path in ffi_paths:
        if not os.path.exists(ffi_path):
            continue
        with open(ffi_path, encoding="utf-8") as f:
            content = f.read()
        exports.extend(parse_lean_exports(content))
        externs.extend(parse_lean_externs(content))

    crt_export: tuple[str, str, str] | None = None
    for exp in exports:
        if exp[0] == "ualbf_check_crt_1155":
            crt_export = exp
            break

    if crt_export is None:
        print(
            "ERROR: FFI Naming Standardization / Build-Time Verification Failed!\n"
            "Expected canonical export function 'ualbf_check_crt_1155' was not found.\n"
            "Target file location: lean4-proofs/UALBF/FFI.lean\n"
            "Please ensure the modulo-1155 Chinese Remainder Theorem check is annotated with @[export ualbf_check_crt_1155].",
            file=sys.stderr,
        )
        sys.exit(1)

    name, args_str, ret_type = crt_export
    args_str_norm = " ".join(args_str.strip().split())
    ret_type_norm = ret_type.strip()

    param_matches = re.findall(r"\(([^:]+):\s*([^)]+)\)", args_str_norm)
    params: list[tuple[str, str]] = []
    for p_names, p_type in param_matches:
        p_type = p_type.strip()
        for p_name in p_names.split():
            params.append((p_name, p_type))

    valid_sig = True
    if len(params) != 2:
        valid_sig = False
    else:
        for _p_name, p_type in params:
            if p_type != "@& U512":
                valid_sig = False

    if ret_type_norm != "Bool":
        valid_sig = False

    if not valid_sig:
        print(
            "ERROR: FFI Naming Standardization / Build-Time Verification Failed!\n"
            f"The signature of '{name}' is invalid.\n"
            f"Found signature: def ualbf_check_crt_1155_impl {args_str.strip()} : {ret_type_norm}\n"
            "Expected canonical name: ualbf_check_crt_1155\n"
            "Expected argument types: '@& U512' for both arguments\n"
            "Expected return type: 'Bool'\n"
            "Target file location: lean4-proofs/UALBF/FFI.lean\n"
            "Please ensure the function accepts two parameters of type '@& U512' and returns 'Bool'.",
            file=sys.stderr,
        )
        sys.exit(1)

    out: list[str] = []
    out.append("// AUTO-GENERATED from Lean metadata. DO NOT EDIT.\n")
    out.append(f'pub const EXPORTED_SCHEMA_MANIFEST_HASH: &str = "{schema_hash}";\n')
    out.append(f"pub const LIMB_COUNT: usize = {limb_count};\n")
    out.append(f"pub type U512Data = [u64; {limb_count}];\n")

    out.append('extern "C" {')
    for exp_name, exp_args_str, exp_ret_type in exports:
        args: list[str] = []
        if exp_args_str.strip():
            for match in re.finditer(r"\(([^:]+):\s*([^)]+)\)", exp_args_str):
                names = match.group(1).split()
                t = match.group(2)
                rt = map_type(t)
                for n in names:
                    args.append(f"{n}: {rt}")
        if exp_ret_type.strip().startswith("IO "):
            args.append("w: *mut crate::lean_ffi::lean_object")
        ret = map_type(exp_ret_type)
        if not args:
            out.append(f"    pub static {exp_name}: {ret};")
        else:
            ret_str = f" -> {ret}" if ret != "()" else ""
            out.append(f"    pub fn {exp_name}({', '.join(args)}){ret_str};")
    out.append("}\n")

    for i in range(limb_count):
        out.append(
            f'#[no_mangle]\npub extern "C" fn rust_u512_get_w{i}(obj: *mut crate::lean_ffi::lean_object) -> u64 {{ crate::ffi_boundary::catch_ffi_panic(0, || crate::lean_ffi::get_u512_ptr(obj).map(|data| data[{i}]).unwrap_or(0)) }}\n'
        )

    mk_args = ", ".join(f"w{i}: u64" for i in range(limb_count))
    mk_array = ", ".join(f"w{i}" for i in range(limb_count))
    out.append(f"""
#[no_mangle]
pub extern "C" fn rust_u512_mk({mk_args}) -> *mut crate::lean_ffi::lean_object {{
    crate::lean_ffi::alloc_u512([{mk_array}])
}}
""")

    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(out))

    _format_rust_file(out_path, repo_root, strict=True)
    print(f"FFI bindings generated to {out_path}")
