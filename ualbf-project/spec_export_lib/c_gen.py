"""C schema header and C FFI header generation."""

import os
import re
from typing import Any

from spec_export_lib.layout import (
    compute_transport_layout,
    normalize_mtime_if_lean_spec,
)


def generate_c_schema_header(
    schema: dict[str, Any], repo_root: str, schema_hash: str
) -> None:
    """Generate lean4-proofs/schema_generated.h from schema_manifest.json."""
    c_header_path = os.path.join(repo_root, "lean4-proofs", "schema_generated.h")
    u512_def = schema.get("U512", {"bit_width": 512, "limb_width": 64})
    limb_count = int(u512_def.get("bit_width", 512)) // int(
        u512_def.get("limb_width", 64)
    )

    with open(c_header_path, "w", encoding="utf-8") as f:
        f.write("// AUTO-GENERATED from schema_manifest.json. DO NOT EDIT.\n\n")
        f.write("#ifndef SCHEMA_GENERATED_H\n")
        f.write("#define SCHEMA_GENERATED_H\n\n")
        f.write("#include <stddef.h>\n")
        f.write("#include <stdint.h>\n")
        f.write("#include <stdbool.h>\n")
        f.write("#include <assert.h>\n\n")
        f.write("#ifndef _Static_assert\n")
        f.write("#  if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L\n")
        f.write("     /* C11 native _Static_assert */\n")
        f.write("#  elif defined(__GNUC__) || defined(__clang__)\n")
        f.write(
            "#    define _Static_assert(expr, msg) __extension__ _Static_assert(expr, msg)\n"
        )
        f.write("#  else\n")
        f.write("#    define SCHEMA_STATIC_ASSERT_CONCAT_IMPL(a, b) a ## b\n")
        f.write(
            "#    define SCHEMA_STATIC_ASSERT_CONCAT(a, b) SCHEMA_STATIC_ASSERT_CONCAT_IMPL(a, b)\n"
        )
        f.write(
            "#    define _Static_assert(expr, msg) typedef char SCHEMA_STATIC_ASSERT_CONCAT(static_assertion_failed_, __LINE__)[(expr) ? 1 : -1]\n"
        )
        f.write("#  endif\n")
        f.write("#endif\n\n")
        f.write(f'#define EXPORTED_SCHEMA_MANIFEST_HASH "{schema_hash}"\n\n')

        f.write("typedef struct U512Data {\n")
        f.write(f"    uint64_t limbs[{limb_count}];\n")
        f.write("} U512Data;\n\n")

        for struct_name, struct_def in schema.items():
            if "fields" not in struct_def:
                continue
            fields = [
                field
                for field in struct_def["fields"]
                if not field.get("rust_only", False)
            ]
            has_transport = any("ffi_transport_type" in field for field in fields)
            if not has_transport:
                continue

            rust_name = "Prefix" if struct_name == "SearchState" else struct_name
            transport_name = f"{rust_name}Transport"

            layout, total_size = compute_transport_layout(fields, schema)

            f.write(f"typedef struct {transport_name} {{\n")
            for fname, c_type, _ in layout:
                f.write(f"    {c_type} {fname};\n")
            f.write(f"}} {transport_name};\n\n")

            if struct_name != rust_name:
                alt_name = f"{struct_name}Transport"
                f.write(f"typedef {transport_name} {alt_name};\n\n")

            for fname, _, offset in layout:
                f.write(
                    f'_Static_assert(offsetof({transport_name}, {fname}) == {offset}, "{transport_name}.{fname} offset mismatch");\n'
                )
            f.write(
                f'_Static_assert(sizeof({transport_name}) == {total_size}, "{transport_name} size mismatch");\n\n'
            )

        f.write("#endif // SCHEMA_GENERATED_H\n")

    normalize_mtime_if_lean_spec(c_header_path)
    print(f"C schema header generated to {c_header_path}")


def _rust_type_to_c(rust_type: str) -> str:
    """Convert a Rust FFI parameter/return type to its C99 declaration string."""
    if not rust_type:
        return "void"
    rust_type = rust_type.strip()
    if rust_type in ("()", "void"):
        return "void"
    if rust_type.startswith("*const "):
        inner = rust_type[7:].strip()
        c_inner = _rust_type_to_c(inner)
        return f"const {c_inner}*"
    if rust_type.startswith("*mut "):
        inner = rust_type[5:].strip()
        c_inner = _rust_type_to_c(inner)
        return f"{c_inner}*"

    type_map = {
        "std::ffi::c_char": "char",
        "c_char": "char",
        "std::ffi::c_void": "void",
        "c_void": "void",
        "std::ffi::c_int": "int",
        "c_int": "int",
        "bool": "bool",
        "usize": "size_t",
        "isize": "intptr_t",
        "u8": "uint8_t",
        "u16": "uint16_t",
        "u32": "uint32_t",
        "u64": "uint64_t",
        "i8": "int8_t",
        "i16": "int16_t",
        "i32": "int32_t",
        "i64": "int64_t",
        "f32": "float",
        "f64": "double",
    }
    return type_map.get(rust_type, rust_type)


def generate_c_headers(repo_root: str) -> None:
    """Generate lean4-proofs/include/verification_lib.h from verification-lib/src/lib.rs."""
    lib_rs_path = os.path.join(repo_root, "verification-lib", "src", "lib.rs")
    header_dir = os.path.join(repo_root, "lean4-proofs", "include")
    header_path = os.path.join(header_dir, "verification_lib.h")

    if not os.path.exists(lib_rs_path):
        print(f"Warning: {lib_rs_path} not found.")
        return

    with open(lib_rs_path, encoding="utf-8") as f:
        content = f.read()

    pattern = re.compile(
        r'pub\s+extern\s+"C"\s+fn\s+([a-zA-Z0-9_]+)\s*\((.*?)\)(?:\s*->\s*([^{]+))?\s*\{',
        re.DOTALL,
    )
    matches = pattern.findall(content)

    decls: list[str] = []
    for name, args_str, ret_str in matches:
        ret_c = _rust_type_to_c(ret_str)
        params: list[str] = []
        if args_str.strip():
            for p in args_str.strip().split(","):
                p = p.strip()
                if not p:
                    continue
                if ":" in p:
                    p_name, p_type = p.split(":", 1)
                    p_name = p_name.strip()
                    p_type_c = _rust_type_to_c(p_type)
                    params.append(f"{p_type_c} {p_name}")
        params_str = ", ".join(params) if params else "void"
        decls.append(f"{ret_c} {name}({params_str});")

    os.makedirs(header_dir, exist_ok=True)
    header_content = (
        "/* AUTO-GENERATED from verification-lib/src/lib.rs. DO NOT EDIT. */\n\n"
        "#ifndef VERIFICATION_LIB_H\n"
        "#define VERIFICATION_LIB_H\n\n"
        "#include <stdbool.h>\n"
        "#include <stddef.h>\n"
        "#include <stdint.h>\n\n"
        "#ifdef __cplusplus\n"
        'extern "C" {\n'
        "#endif\n\n" + "\n".join(decls) + "\n\n"
        "#ifdef __cplusplus\n"
        "}\n"
        "#endif\n\n"
        "#endif /* VERIFICATION_LIB_H */\n"
    )

    with open(header_path, "w", encoding="utf-8") as f:
        f.write(header_content)

    normalize_mtime_if_lean_spec(header_path)
    print(f"C header generated to {header_path}")
