#!/usr/bin/env python3
"""
UALBF Standalone Site Data Exporter
===================================

Generates a byte-deterministic JSON bundle (`site-data/verified_claims.json`)
for the static research site from authoritative repository manifests and sources:
  - ualbf-project/proof_manifest.json
  - ualbf-project/bounds_manifest.json
  - env_manifest.json
  - ualbf-project/rust-engine/src/types.rs
  - flake.nix

Validates the exported bundle against `ualbf-project/site_data.schema.json`
using Python standard library modules only, and supports `--check` mode for CI
drift gating.
"""

from __future__ import annotations

import argparse
import difflib
import json
import re
import sys
from pathlib import Path
from typing import Any

# Ensure ualbf-project root is importable for hash_util
_SCRIPT_DIR = Path(__file__).resolve().parent
_UALBF_PROJECT_DIR = _SCRIPT_DIR.parent
if str(_UALBF_PROJECT_DIR) not in sys.path:
    sys.path.insert(0, str(_UALBF_PROJECT_DIR))

import hash_util  # noqa: E402

SCHEMA_VERSION = "1.0.0"

SOURCE_REL_PATHS = (
    "ualbf-project/proof_manifest.json",
    "ualbf-project/bounds_manifest.json",
    "env_manifest.json",
    "ualbf-project/rust-engine/src/types.rs",
    "flake.nix",
)


class SchemaValidationError(ValueError):
    """Raised when an exported site data bundle fails schema or semantic validation."""


def find_monorepo_root(start_dir: Path | None = None) -> Path:
    """Resolve the monorepo root containing flake.nix and ualbf-project/."""
    if start_dir is not None:
        return start_dir.resolve()
    return _UALBF_PROJECT_DIR.parent


def parse_rust_arithmetic_types(types_rs_path: Path) -> dict[str, Any]:
    """Extract Uint/Int type aliases and bit width from rust-engine/src/types.rs."""
    if not types_rs_path.is_file():
        raise FileNotFoundError(f"Rust types file not found: {types_rs_path}")

    content = types_rs_path.read_text(encoding="utf-8")
    uint_match = re.search(
        r"^\s*pub\s+type\s+Uint\s*=\s*([^;]+);", content, re.MULTILINE
    )
    int_match = re.search(r"^\s*pub\s+type\s+Int\s*=\s*([^;]+);", content, re.MULTILINE)

    if uint_match is None or int_match is None:
        raise ValueError(
            f"Could not find `pub type Uint` and `pub type Int` declarations in {types_rs_path}"
        )

    uint_full = uint_match.group(1).strip()
    int_full = int_match.group(1).strip()
    uint_short = uint_full.split("::")[-1]
    int_short = int_full.split("::")[-1]

    uint_bits_match = re.search(r"(\d+)$", uint_short)
    int_bits_match = re.search(r"(\d+)$", int_short)
    if uint_bits_match is None or int_bits_match is None:
        raise ValueError(
            f"Could not determine bit width from Uint={uint_short!r}, Int={int_short!r}"
        )

    uint_bits = int(uint_bits_match.group(1))
    int_bits = int(int_bits_match.group(1))
    if uint_bits != int_bits:
        raise ValueError(
            f"Mismatched arithmetic bit widths: Uint={uint_short} ({uint_bits}) vs Int={int_short} ({int_bits})"
        )

    return {
        "uint_type": uint_short,
        "int_type": int_short,
        "uint_full_type": uint_full,
        "int_full_type": int_full,
        "bit_width": uint_bits,
        "source_file": "ualbf-project/rust-engine/src/types.rs",
    }


def parse_flake_checks(flake_nix_path: Path) -> dict[str, Any]:
    """Extract top-level Nix check attribute names from `checks = { ... };` in flake.nix."""
    if not flake_nix_path.is_file():
        raise FileNotFoundError(f"flake.nix not found: {flake_nix_path}")

    content = flake_nix_path.read_text(encoding="utf-8")
    checks_start = re.search(r"\bchecks\s*=\s*\{", content)
    if checks_start is None:
        raise ValueError(
            f"Could not find `checks = {{ ... }}` block in {flake_nix_path}"
        )

    idx = checks_start.end()
    length = len(content)
    depth = 1
    in_double_quote = False
    in_multiline_str = False
    in_line_comment = False

    # Collect text only at brace depth 1 (direct children of `checks = { ... }`)
    top_level_chars: list[str] = []

    while idx < length and depth > 0:
        ch = content[idx]
        nxt = content[idx + 1] if idx + 1 < length else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                if depth == 1:
                    top_level_chars.append("\n")
            idx += 1
            continue

        if in_multiline_str:
            if ch == "'" and nxt == "'":
                # Escaped '' inside multiline string or closing ''
                third = content[idx + 2] if idx + 2 < length else ""
                if third in ("'", "$", "\\"):
                    idx += 3
                else:
                    in_multiline_str = False
                    idx += 2
            else:
                idx += 1
            continue

        if in_double_quote:
            if ch == "\\":
                idx += 2
            elif ch == '"':
                in_double_quote = False
                idx += 1
            else:
                idx += 1
            continue

        if ch == "#":
            in_line_comment = True
            idx += 1
            continue

        if ch == "'" and nxt == "'":
            in_multiline_str = True
            idx += 2
            continue

        if ch == '"':
            in_double_quote = True
            idx += 1
            continue

        if ch == "{":
            depth += 1
            idx += 1
            continue

        if ch == "}":
            depth -= 1
            idx += 1
            continue

        if depth == 1:
            top_level_chars.append(ch)
        idx += 1

    if depth != 0:
        raise ValueError(f"Unbalanced braces in `checks` block of {flake_nix_path}")

    top_level_body = "".join(top_level_chars)
    check_names = sorted(
        set(
            re.findall(
                r"^\s*([A-Za-z0-9_-]+)\s*=",
                top_level_body,
                flags=re.MULTILINE,
            )
        )
    )

    if not check_names:
        raise ValueError(
            f"No check attributes found in `checks` block of {flake_nix_path}"
        )

    return {
        "checks": check_names,
        "count": len(check_names),
        "source_file": "flake.nix",
    }


def extract_theorems(proof_manifest: dict[str, Any]) -> dict[str, Any]:
    """Separate manifest theorems strictly into proven and conjectural lists."""
    raw_theorems = proof_manifest.get("theorems")
    if not isinstance(raw_theorems, list):
        raise ValueError("proof_manifest.json must contain a 'theorems' list.")

    proven: list[dict[str, Any]] = []
    conjectural: list[dict[str, Any]] = []

    for entry in raw_theorems:
        if not isinstance(entry, dict):
            raise ValueError(
                "Every theorem entry in proof_manifest.json must be an object."
            )
        status = entry.get("status")
        name = entry.get("name")
        file_path = entry.get("file")
        checksum = entry.get("checksum")

        if status == "proven":
            proven.append(
                {
                    "name": name,
                    "file": file_path,
                    "status": "proven",
                    "checksum": checksum,
                }
            )
        elif status == "conjectural":
            hypothesis_dep = entry.get("hypothesis_dependency")
            if not isinstance(hypothesis_dep, str) or not hypothesis_dep.strip():
                raise ValueError(
                    f"Conjectural theorem {name!r} is missing required 'hypothesis_dependency'."
                )
            conjectural.append(
                {
                    "name": name,
                    "file": file_path,
                    "status": "conjectural",
                    "hypothesis_dependency": hypothesis_dep,
                    "checksum": checksum,
                }
            )
        else:
            raise ValueError(
                f"Unsupported theorem status {status!r} for theorem {name!r}; "
                "expected 'proven' or 'conjectural'."
            )

    proven.sort(key=lambda item: (str(item["name"]), str(item["file"])))
    conjectural.sort(key=lambda item: (str(item["name"]), str(item["file"])))

    return {
        "summary": {
            "total_count": len(proven) + len(conjectural),
            "verified_count": len(proven),
            "proven_count": len(proven),
            "conjectural_count": len(conjectural),
        },
        "proven": proven,
        "conjectural": conjectural,
    }


def extract_proof_artifacts(
    proof_manifest: dict[str, Any],
) -> tuple[
    list[dict[str, Any]],
    list[dict[str, Any]],
    list[dict[str, Any]],
    dict[str, Any],
]:
    """Extract proof_files, cross_language_bindings, tcb_files, and manifest_hashes."""
    raw_proof_files = proof_manifest.get("proof_files")
    if not isinstance(raw_proof_files, list):
        raise ValueError("proof_manifest.json must contain a 'proof_files' list.")
    proof_files = sorted(
        (
            {"file": entry["file"], "checksum": entry["checksum"]}
            for entry in raw_proof_files
        ),
        key=lambda item: str(item["file"]),
    )

    raw_bindings = proof_manifest.get("cross_language_bindings")
    if not isinstance(raw_bindings, list):
        raise ValueError(
            "proof_manifest.json must contain a 'cross_language_bindings' list."
        )
    cross_language_bindings = [
        {
            "section": entry["section"],
            "lean_symbols": list(entry["lean_symbols"]),
            "lean_files": list(entry["lean_files"]),
            "rust_functions": list(entry["rust_functions"]),
            "rust_files": list(entry["rust_files"]),
            "component_hashes": dict(sorted(entry["component_hashes"].items())),
            "file_checksums": dict(sorted(entry["file_checksums"].items())),
        }
        for entry in raw_bindings
    ]

    raw_tcb_files = proof_manifest.get("tcb_files")
    if not isinstance(raw_tcb_files, list):
        raise ValueError("proof_manifest.json must contain a 'tcb_files' list.")
    tcb_files = sorted(
        (
            {"file": entry["file"], "checksum": entry["checksum"]}
            for entry in raw_tcb_files
        ),
        key=lambda item: str(item["file"]),
    )

    manifest_hashes = {
        "bounds_manifest_hash": proof_manifest["bounds_manifest_hash"],
        "verified_logic_hash": proof_manifest["verified_logic_hash"],
        "verified_extension_hash": proof_manifest["verified_extension_hash"],
    }

    return proof_files, cross_language_bindings, tcb_files, manifest_hashes


def extract_bounds_details(bounds_manifest: dict[str, Any]) -> dict[str, Any]:
    """Extract algebraic thresholds, modular obstructions, and prime/suffix tables."""
    raw_euler = bounds_manifest.get("euler_ceiling")
    if not isinstance(raw_euler, dict):
        raise ValueError("bounds_manifest.json is missing 'euler_ceiling' object.")
    raw_div_3 = raw_euler.get("div_3")
    raw_div_5_coprime_3 = raw_euler.get("div_5_coprime_3")
    if not isinstance(raw_div_3, dict) or not isinstance(raw_div_5_coprime_3, dict):
        raise ValueError(
            "bounds_manifest.json 'euler_ceiling' must include 'div_3' and 'div_5_coprime_3'."
        )
    euler_ceiling = {
        "num": raw_euler["num"],
        "den": raw_euler["den"],
        "div_3": {"num": raw_div_3["num"], "den": raw_div_3["den"]},
        "div_5_coprime_3": {
            "num": raw_div_5_coprime_3["num"],
            "den": raw_div_5_coprime_3["den"],
        },
        "is_axiomatic": raw_euler["is_axiomatic"],
    }

    raw_overflow = bounds_manifest.get("overflow_threshold")
    if not isinstance(raw_overflow, dict):
        raise ValueError("bounds_manifest.json is missing 'overflow_threshold' object.")
    overflow_threshold = {
        "num": raw_overflow["num"],
        "den": raw_overflow["den"],
        "is_axiomatic": raw_overflow["is_axiomatic"],
    }

    raw_crt = bounds_manifest.get("crt_obstruction")
    if not isinstance(raw_crt, dict):
        raise ValueError("bounds_manifest.json is missing 'crt_obstruction' object.")
    crt_obstruction = {
        "moduli": list(raw_crt["moduli"]),
        "modulus_product": raw_crt["modulus_product"],
        "is_axiomatic": raw_crt["is_axiomatic"],
    }

    raw_touchard = bounds_manifest.get("touchard_mod_24")
    if not isinstance(raw_touchard, dict):
        raise ValueError("bounds_manifest.json is missing 'touchard_mod_24' object.")
    raw_citation = raw_touchard.get("citation")
    if not isinstance(raw_citation, dict):
        raise ValueError(
            "bounds_manifest.json 'touchard_mod_24' is missing 'citation'."
        )
    touchard_mod_24 = {
        "modulus": raw_touchard["modulus"],
        "residues": list(raw_touchard["residues"]),
        "is_axiomatic": raw_touchard["is_axiomatic"],
        "justification": raw_touchard["justification"],
        "citation": {
            "author": raw_citation["author"],
            "year": raw_citation["year"],
            "title": raw_citation["title"],
            "identifier": raw_citation["identifier"],
        },
    }

    raw_mr = bounds_manifest.get("miller_rabin_20_base_sufficiency")
    if not isinstance(raw_mr, dict):
        raise ValueError(
            "bounds_manifest.json is missing 'miller_rabin_20_base_sufficiency' object."
        )
    miller_rabin_20_base_sufficiency = {"is_axiomatic": raw_mr["is_axiomatic"]}

    prime_factor_list = bounds_manifest.get("prime_factor_list")
    if not isinstance(prime_factor_list, list):
        raise ValueError("bounds_manifest.json is missing 'prime_factor_list' array.")

    static_suffix_bounds = bounds_manifest.get("static_suffix_bounds")
    if not isinstance(static_suffix_bounds, list):
        raise ValueError(
            "bounds_manifest.json is missing 'static_suffix_bounds' array."
        )

    return {
        "euler_ceiling": euler_ceiling,
        "overflow_threshold": overflow_threshold,
        "crt_obstruction": crt_obstruction,
        "touchard_mod_24": touchard_mod_24,
        "miller_rabin_20_base_sufficiency": miller_rabin_20_base_sufficiency,
        "prime_factor_list": list(prime_factor_list),
        "static_suffix_bounds": list(static_suffix_bounds),
    }


def extract_bounds(
    bounds_manifest: dict[str, Any],
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    """Extract omega_bounds, search_bounds, and conjectural_bounds from bounds_manifest.json."""
    omega_bounds = bounds_manifest.get("omega_bounds")
    if not isinstance(omega_bounds, dict):
        raise ValueError("bounds_manifest.json is missing 'omega_bounds' object.")

    raw_search = bounds_manifest.get("search_bounds")
    if not isinstance(raw_search, dict):
        raise ValueError("bounds_manifest.json is missing 'search_bounds' object.")

    search_bounds = {
        "sieve_limit": raw_search["sieve_limit"]["value"],
        "max_exponent": raw_search["max_exponent"]["value"],
        "target_min_log10": raw_search["target_min_log10"]["value"],
        "target_max_log10": raw_search["target_max_log10"]["value"],
        "prefix_stop_threshold": raw_search["prefix_stop_threshold"]["value"],
        "prime_split_threshold": raw_search["prime_split_threshold"]["value"],
        "trial_division_limit": raw_search["trial_division_limit"]["value"],
        "pollard_rho": {
            "iteration_limit": raw_search["pollard_rho"]["iteration_limit"],
            "batch_size": raw_search["pollard_rho"]["batch_size"],
            "is_axiomatic": raw_search["pollard_rho"]["is_axiomatic"],
        },
        "raycast": {
            "chunk_size": raw_search["raycast"]["chunk_size"],
            "is_axiomatic": raw_search["raycast"]["is_axiomatic"],
        },
        "modular_obstructions": {
            "is_axiomatic": raw_search["modular_obstructions"]["is_axiomatic"],
        },
    }

    raw_conjectural = bounds_manifest.get("conjectural_bounds")
    if not isinstance(raw_conjectural, dict):
        raise ValueError("bounds_manifest.json is missing 'conjectural_bounds' object.")

    conjectural_bounds = {
        "active": raw_conjectural["active"],
        "conjecture_name": raw_conjectural["conjecture_name"],
        "target_max_log10_ceiling": raw_conjectural["target_max_log10_ceiling"],
    }

    return omega_bounds, search_bounds, conjectural_bounds


def extract_verified_bounds(bounds_manifest: dict[str, Any]) -> dict[str, Any]:
    """Extract sharded proof-tree verified_bounds milestone metadata from bounds_manifest.json."""
    raw_vb = bounds_manifest.get("verified_bounds")
    if not isinstance(raw_vb, dict):
        return {
            "highest_verified_log10": None,
            "milestones": [],
        }

    milestones_out: list[dict[str, Any]] = []
    for item in raw_vb.get("milestones", []):
        if not isinstance(item, dict):
            raise ValueError(
                "Every milestone entry in bounds_manifest.json verified_bounds must be an object."
            )
        milestones_out.append(
            {
                "id": item["id"],
                "label": item["label"],
                "target_log10": item["target_log10"],
                "reference": item["reference"],
                "status": item["status"],
                "artifact_url": item.get("artifact_url"),
                "bundle_sha256": item.get("bundle_sha256"),
                "root_sha256": item.get("root_sha256"),
                "shard_count": item.get("shard_count"),
            }
        )

    return {
        "highest_verified_log10": raw_vb.get("highest_verified_log10"),
        "milestones": milestones_out,
    }


def extract_environment(env_manifest: dict[str, Any]) -> dict[str, Any]:
    """Extract environment variable metadata and status counts from env_manifest.json."""
    if not isinstance(env_manifest, dict):
        raise ValueError("env_manifest.json root must be a JSON object.")

    variables: dict[str, Any] = {}
    active_count = 0
    deprecated_count = 0
    internal_count = 0

    for var_name in sorted(env_manifest.keys()):
        meta = env_manifest[var_name]
        status = meta.get("status")
        if status == "active":
            active_count += 1
        elif status == "deprecated":
            deprecated_count += 1
        elif status == "internal":
            internal_count += 1

        variables[var_name] = {
            "type": meta.get("type"),
            "default": meta.get("default"),
            "allowed_values": meta.get("allowed_values"),
            "status": status,
            "description": meta.get("description"),
        }

    return {
        "total_count": len(variables),
        "active_count": active_count,
        "deprecated_count": deprecated_count,
        "internal_count": internal_count,
        "variables": variables,
    }


def _check_json_type(value: Any, expected_type: str | list[str]) -> bool:
    """Check whether a Python value matches a JSON Schema Draft-07 type specifier."""
    types = [expected_type] if isinstance(expected_type, str) else expected_type
    for t in types:
        if t == "null" and value is None:
            return True
        if t == "boolean" and isinstance(value, bool):
            return True
        if t == "integer" and isinstance(value, int) and not isinstance(value, bool):
            return True
        if (
            t == "number"
            and isinstance(value, (int, float))
            and not isinstance(value, bool)
        ):
            return True
        if t == "string" and isinstance(value, str):
            return True
        if t == "array" and isinstance(value, list):
            return True
        if t == "object" and isinstance(value, dict):
            return True
    return False


def _validate_node(value: Any, schema: dict[str, Any], path: str) -> None:
    """Recursively validate a JSON value against a Draft-07 JSON Schema subset."""
    if "type" in schema and not _check_json_type(value, schema["type"]):
        raise SchemaValidationError(
            f"{path}: expected type {schema['type']!r}, got {type(value).__name__} ({value!r})"
        )

    if "const" in schema and value != schema["const"]:
        raise SchemaValidationError(
            f"{path}: expected constant {schema['const']!r}, got {value!r}"
        )

    if "enum" in schema and value not in schema["enum"]:
        raise SchemaValidationError(
            f"{path}: value {value!r} not in enum {schema['enum']!r}"
        )

    if isinstance(value, str):
        if "minLength" in schema and len(value) < schema["minLength"]:
            raise SchemaValidationError(
                f"{path}: string length {len(value)} < minLength {schema['minLength']}"
            )
        if "pattern" in schema and not re.search(schema["pattern"], value):
            raise SchemaValidationError(
                f"{path}: string {value!r} does not match pattern {schema['pattern']!r}"
            )

    if (
        isinstance(value, (int, float))
        and not isinstance(value, bool)
        and "minimum" in schema
        and value < schema["minimum"]
    ):
        raise SchemaValidationError(
            f"{path}: value {value} < minimum {schema['minimum']}"
        )

    if isinstance(value, list) and "items" in schema:
        item_schema = schema["items"]
        for idx, item in enumerate(value):
            _validate_node(item, item_schema, f"{path}[{idx}]")

    if isinstance(value, dict):
        required = schema.get("required", [])
        for req_key in required:
            if req_key not in value:
                raise SchemaValidationError(f"{path}: missing required key {req_key!r}")

        properties = schema.get("properties", {})
        pattern_properties = schema.get("patternProperties", {})
        additional_properties = schema.get("additionalProperties", True)

        for key, prop_val in value.items():
            matched = False
            if key in properties:
                matched = True
                _validate_node(prop_val, properties[key], f"{path}.{key}")
            for pat, pat_schema in pattern_properties.items():
                if re.search(pat, key):
                    matched = True
                    _validate_node(prop_val, pat_schema, f"{path}.{key}")
            if not matched:
                if additional_properties is False:
                    raise SchemaValidationError(
                        f"{path}: unexpected additional property {key!r}"
                    )
                if isinstance(additional_properties, dict):
                    _validate_node(prop_val, additional_properties, f"{path}.{key}")


def validate_bundle(bundle: dict[str, Any], schema: dict[str, Any]) -> None:
    """Validate bundle structure against site_data.schema.json and semantic invariants."""
    _validate_node(bundle, schema, "$")

    # Semantic invariants that JSON Schema alone cannot express cleanly
    theorems = bundle["theorems"]
    summary = theorems["summary"]
    proven = theorems["proven"]
    conjectural = theorems["conjectural"]

    if summary["proven_count"] != len(proven):
        raise SchemaValidationError(
            f"$.theorems.summary.proven_count ({summary['proven_count']}) != len(proven) ({len(proven)})"
        )
    if summary["verified_count"] != summary["proven_count"]:
        raise SchemaValidationError(
            f"$.theorems.summary.verified_count ({summary['verified_count']}) must equal proven_count ({summary['proven_count']})"
        )
    if summary["conjectural_count"] != len(conjectural):
        raise SchemaValidationError(
            f"$.theorems.summary.conjectural_count ({summary['conjectural_count']}) != len(conjectural) ({len(conjectural)})"
        )
    if summary["total_count"] != summary["proven_count"] + summary["conjectural_count"]:
        raise SchemaValidationError(
            f"$.theorems.summary.total_count ({summary['total_count']}) != proven + conjectural"
        )

    nix_checks = bundle["nix_checks"]
    if nix_checks["count"] != len(nix_checks["checks"]):
        raise SchemaValidationError(
            f"$.nix_checks.count ({nix_checks['count']}) != len(checks) ({len(nix_checks['checks'])})"
        )

    env = bundle["environment"]
    if env["total_count"] != len(env["variables"]):
        raise SchemaValidationError(
            f"$.environment.total_count ({env['total_count']}) != len(variables) ({len(env['variables'])})"
        )
    if (
        env["active_count"] + env["deprecated_count"] + env["internal_count"]
        != env["total_count"]
    ):
        raise SchemaValidationError(
            "$.environment status counts do not sum to total_count"
        )


def build_site_data_bundle(
    repo_root: Path, schema_path: Path | None = None
) -> dict[str, Any]:
    """Build and schema-validate the deterministic site data bundle in memory."""
    repo_root = repo_root.resolve()
    proof_manifest_path = repo_root / "ualbf-project" / "proof_manifest.json"
    bounds_manifest_path = repo_root / "ualbf-project" / "bounds_manifest.json"
    env_manifest_path = repo_root / "env_manifest.json"
    types_rs_path = repo_root / "ualbf-project" / "rust-engine" / "src" / "types.rs"
    flake_nix_path = repo_root / "flake.nix"

    if schema_path is None:
        schema_path = repo_root / "ualbf-project" / "site_data.schema.json"

    with open(proof_manifest_path, encoding="utf-8") as f:
        proof_manifest = json.load(f)
    with open(bounds_manifest_path, encoding="utf-8") as f:
        bounds_manifest = json.load(f)
    with open(env_manifest_path, encoding="utf-8") as f:
        env_manifest = json.load(f)
    with open(schema_path, encoding="utf-8") as f:
        schema = json.load(f)

    provenance_sources = {
        rel_path: hash_util.hash_file(repo_root / rel_path)
        for rel_path in sorted(SOURCE_REL_PATHS)
    }

    omega_bounds, search_bounds, conjectural_bounds = extract_bounds(bounds_manifest)
    bounds_details = extract_bounds_details(bounds_manifest)
    proof_files, cross_language_bindings, tcb_files, manifest_hashes = (
        extract_proof_artifacts(proof_manifest)
    )

    bundle: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "provenance": {
            "hash_algorithm": "sha256",
            "sources": provenance_sources,
        },
        "manifest_hashes": manifest_hashes,
        "theorems": extract_theorems(proof_manifest),
        "proof_files": proof_files,
        "cross_language_bindings": cross_language_bindings,
        "tcb_files": tcb_files,
        "omega_bounds": omega_bounds,
        "search_bounds": search_bounds,
        "euler_ceiling": bounds_details["euler_ceiling"],
        "overflow_threshold": bounds_details["overflow_threshold"],
        "crt_obstruction": bounds_details["crt_obstruction"],
        "touchard_mod_24": bounds_details["touchard_mod_24"],
        "miller_rabin_20_base_sufficiency": bounds_details[
            "miller_rabin_20_base_sufficiency"
        ],
        "prime_factor_list": bounds_details["prime_factor_list"],
        "static_suffix_bounds": bounds_details["static_suffix_bounds"],
        "conjectural_bounds": conjectural_bounds,
        "verified_bounds": extract_verified_bounds(bounds_manifest),
        "arithmetic": parse_rust_arithmetic_types(types_rs_path),
        "nix_checks": parse_flake_checks(flake_nix_path),
        "environment": extract_environment(env_manifest),
    }

    validate_bundle(bundle, schema)
    return bundle


def serialize_bundle(bundle: dict[str, Any]) -> str:
    """Serialize bundle to byte-deterministic JSON with sorted keys and trailing newline."""
    return json.dumps(bundle, indent=2, sort_keys=True) + "\n"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Export or verify the deterministic UALBF site data JSON bundle."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        default=False,
        help="Regenerate bundle in memory and exit non-zero if on-disk bundle differs.",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=None,
        help="Optional override for monorepo root directory.",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help="Optional override for output bundle path (default: <repo-root>/site-data/verified_claims.json).",
    )
    parser.add_argument(
        "--schema",
        type=Path,
        default=None,
        help="Optional override for JSON Schema path (default: <repo-root>/ualbf-project/site_data.schema.json).",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    repo_root = find_monorepo_root(args.repo_root)
    output_path = (
        args.output.resolve()
        if args.output is not None
        else repo_root / "site-data" / "verified_claims.json"
    )
    schema_path = args.schema.resolve() if args.schema is not None else None

    try:
        bundle = build_site_data_bundle(repo_root, schema_path=schema_path)
    except Exception as exc:
        print(f"Error building/validating site data bundle: {exc}", file=sys.stderr)
        return 1

    expected_text = serialize_bundle(bundle)

    if args.check:
        if not output_path.is_file():
            print(
                f"Error: Site data bundle not found at '{output_path}'.\n"
                "Remedy: Run 'make export-site-data' or 'python3 ualbf-project/scripts/export_site_data.py'.",
                file=sys.stderr,
            )
            return 1

        actual_text = output_path.read_text(encoding="utf-8")
        if actual_text != expected_text:
            diff_lines = list(
                difflib.unified_diff(
                    actual_text.splitlines(keepends=True),
                    expected_text.splitlines(keepends=True),
                    fromfile=f"{output_path} (on disk)",
                    tofile=f"{output_path} (expected)",
                    n=3,
                )
            )
            print(
                "Error: Site data bundle is out of sync with authoritative repository manifests!",
                file=sys.stderr,
            )
            sys.stderr.writelines(diff_lines[:120])
            if len(diff_lines) > 120:
                print(
                    f"... ({len(diff_lines) - 120} additional diff lines truncated)",
                    file=sys.stderr,
                )
            print(
                "\nRemedy: Run 'make export-site-data' or 'python3 ualbf-project/scripts/export_site_data.py'.",
                file=sys.stderr,
            )
            return 1

        print(f"Site data bundle verified: {output_path}")
        return 0

    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(expected_text, encoding="utf-8")
    print(f"Exported site data bundle to {output_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
