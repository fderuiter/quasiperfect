"""C/Rust/Lean type mapping, transport struct layout computation, and mtime normalization."""

import contextlib
import os
from typing import Any


def normalize_mtime_if_lean_spec(filepath: str) -> None:
    """Normalize mtime on generated Lean spec files for deterministic builds."""
    if "lean4-proofs" in filepath.split(os.sep):
        with contextlib.suppress(Exception):
            os.utime(filepath, (1577836800, 1577836800))


def map_rust_type_to_c_info(rust_type: str) -> tuple[str, int, int]:
    """Map a Rust or Lean scalar type name to (c_type, size_bytes, align_bytes)."""
    t = rust_type.strip()
    if t in ("u8", "UInt8"):
        return ("uint8_t", 1, 1)
    if t in ("u16", "UInt16"):
        return ("uint16_t", 2, 2)
    if t in ("u32", "UInt32"):
        return ("uint32_t", 4, 4)
    if t in ("u64", "UInt64"):
        return ("uint64_t", 8, 8)
    if t == "usize":
        return ("size_t", 8, 8)
    if t in ("bool", "Bool"):
        return ("uint8_t", 1, 1)
    if t == "i8":
        return ("int8_t", 1, 1)
    if t == "i16":
        return ("int16_t", 2, 2)
    if t == "i32":
        return ("int32_t", 4, 4)
    if t == "i64":
        return ("int64_t", 8, 8)
    if t == "isize":
        return ("intptr_t", 8, 8)
    return ("uint64_t", 8, 8)


def compute_transport_layout(
    fields: list[dict[str, Any]], schema: dict[str, Any]
) -> tuple[list[tuple[str, str, int]], int]:
    """Compute C ABI field offsets and total struct size for repr(C) transport structs."""
    u512_def = schema.get("U512", {"bit_width": 512, "limb_width": 64})
    limb_count = int(u512_def.get("bit_width", 512)) // int(
        u512_def.get("limb_width", 64)
    )
    u512_size = limb_count * 8
    u512_align = 8

    transport_fields: list[tuple[str, str, int, int]] = []
    for field in fields:
        fname = str(field["name"])
        if "ffi_transport_type" in field:
            ffi_t = str(field["ffi_transport_type"])
            if ffi_t == "U512":
                transport_fields.append((fname, "U512Data", u512_size, u512_align))
            elif ffi_t == "Array U512":
                transport_fields.append((fname, "const U512Data*", 8, 8))
                transport_fields.append((f"{fname}_len", "size_t", 8, 8))
            else:
                c_type, size, align = map_rust_type_to_c_info(ffi_t)
                transport_fields.append((fname, c_type, size, align))
        else:
            rust_t = str(field["rust_type"])
            if "Vec<" in rust_t:
                inner = rust_t.replace("Vec<", "").replace(">", "")
                c_inner, _, _ = map_rust_type_to_c_info(inner)
                transport_fields.append((fname, f"const {c_inner}*", 8, 8))
                transport_fields.append((f"{fname}_len", "size_t", 8, 8))
            elif rust_t == "BitSet":
                transport_fields.append((fname, "const uint64_t*", 8, 8))
                transport_fields.append((f"{fname}_len", "size_t", 8, 8))
            else:
                c_type, size, align = map_rust_type_to_c_info(rust_t)
                transport_fields.append((fname, c_type, size, align))

    layout: list[tuple[str, str, int]] = []
    current_offset = 0
    max_align = 1
    for fname, c_type, size, align in transport_fields:
        padding = (align - (current_offset % align)) % align
        offset = current_offset + padding
        layout.append((fname, c_type, offset))
        current_offset = offset + size
        max_align = max(max_align, align)

    tail_padding = (max_align - (current_offset % max_align)) % max_align
    total_size = current_offset + tail_padding
    return layout, total_size


def map_type(t: str) -> str:
    """Map a Lean FFI type annotation to its Rust FFI equivalent."""
    t = t.strip()
    if t == "UInt8":
        return "u8"
    if t == "UInt32":
        return "u32"
    if t == "UInt64":
        return "u64"
    if t == "Bool":
        return "u8"
    if "U512" in t or t == "String" or t.startswith("IO "):
        return "*mut crate::lean_ffi::lean_object"
    if t == "Unit":
        return "()"
    return "UNKNOWN"
