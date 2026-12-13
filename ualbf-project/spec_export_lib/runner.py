"""Staging, export orchestration, drift checking, and CLI entrypoint for spec generation."""

import argparse
import json
import os
import shutil
import sys
import tempfile
from typing import Any

import hash_util
import manifest_util
from spec_export_lib import SPEC_FILES
from spec_export_lib.c_gen import generate_c_headers, generate_c_schema_header
from spec_export_lib.docs_sync import (
    sync_env_docs,
    sync_proof_manifest_docs,
    sync_toolchain_docs,
)
from spec_export_lib.layout import normalize_mtime_if_lean_spec
from spec_export_lib.lean_verus_gen import (
    generate_ffi_lean_spec,
    generate_lean_types,
)
from spec_export_lib.rust_gen import (
    _format_rust_file,
    generate_ffi,
    generate_rust_types,
)


def _resolve_project_root(repo_root_arg: str | None = None) -> str:
    """Resolve the ualbf-project directory from an optional CLI argument."""
    if repo_root_arg is None:
        return os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    abs_root = os.path.abspath(repo_root_arg)
    nested = os.path.join(abs_root, "ualbf-project")
    if os.path.isdir(nested) and not os.path.exists(
        os.path.join(abs_root, "bounds_manifest.json")
    ):
        return nested
    return abs_root


def _resolve_spec_path(
    rel_path: str, monorepo_root: str, ualbf_project_dir: str
) -> str:
    """Resolve a SPEC_FILES entry relative to monorepo_root or ualbf_project_dir."""
    if rel_path.startswith("../"):
        return os.path.normpath(
            os.path.join(monorepo_root, rel_path.removeprefix("../"))
        )
    return os.path.join(ualbf_project_dir, rel_path)


def _copy_writable_file(src: str, dst: str) -> None:
    """Copy a file to a writable staging destination if the source exists."""
    if os.path.isfile(src):
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copyfile(src, dst)


def _stage_inputs_for_check(
    source_ualbf_dir: str, staging_root: str
) -> tuple[str, str]:
    """Copy manifest and source inputs into a temporary staging workspace for --check."""
    source_monorepo_dir = (
        os.path.dirname(source_ualbf_dir)
        if os.path.basename(source_ualbf_dir) == "ualbf-project"
        else source_ualbf_dir
    )
    staging_ualbf_dir = os.path.join(staging_root, "ualbf-project")
    for subdir in (
        os.path.join("rust-engine", "src"),
        os.path.join("lean4-proofs", "UALBF", "Engine"),
        os.path.join("lean4-proofs", "include"),
        os.path.join("verification-lib", "src"),
    ):
        os.makedirs(os.path.join(staging_ualbf_dir, subdir), exist_ok=True)

    project_inputs = [
        "schema_manifest.json",
        "bounds_manifest.json",
        "proof_manifest.json",
        "rustfmt.toml",
        os.path.join("lean4-proofs", "UALBF", "FFI.lean"),
        os.path.join("verification-lib", "src", "lib.rs"),
        os.path.join("lean4-proofs", "lean-toolchain"),
        "TODO.md",
        "TCB.md",
        "README.md",
        "docs_manifest.json",
        "env_manifest.json",
        "env_manifest.schema.json",
    ]
    for rel in project_inputs:
        _copy_writable_file(
            os.path.join(source_ualbf_dir, rel),
            os.path.join(staging_ualbf_dir, rel),
        )

    monorepo_inputs = [
        "lean-toolchain",
        "README.md",
        "TCB.md",
        "docs_manifest.json",
        "env_manifest.json",
        "env_manifest.schema.json",
        os.path.join("Search", "FFI.lean"),
        os.path.join("Search", "BloomFilter.lean"),
        os.path.join("docs", "assets", "hero-mark.svg"),
        os.path.join("docs", "assets", "architecture-tcb.svg"),
        os.path.join("docs", "assets", "social-preview.svg"),
    ]
    for rel in monorepo_inputs:
        _copy_writable_file(
            os.path.join(source_monorepo_dir, rel),
            os.path.join(staging_root, rel),
        )

    docs_manifest_path = os.path.join(staging_root, "docs_manifest.json")
    if os.path.isfile(docs_manifest_path):
        try:
            with open(docs_manifest_path, encoding="utf-8") as f:
                docs_manifest = json.load(f)
            if isinstance(docs_manifest, dict):
                for doc_rel, classification in docs_manifest.items():
                    if doc_rel == "prefix_rules" or not isinstance(classification, str):
                        continue
                    src_doc = os.path.join(source_monorepo_dir, doc_rel)
                    dst_doc = os.path.join(staging_root, doc_rel)
                    if os.path.isfile(src_doc) and not os.path.exists(dst_doc):
                        _copy_writable_file(src_doc, dst_doc)
        except Exception:
            pass

    return source_monorepo_dir, staging_ualbf_dir


def _run_export(repo_root: str) -> None:
    """Execute full specification export into repo_root."""
    schema_path = os.path.join(repo_root, "schema_manifest.json")
    schema: dict[str, Any]
    if os.path.exists(schema_path):
        with open(schema_path, encoding="utf-8") as f:
            schema = json.loads(f.read())
            schema_hash = hash_util.hash_file(schema_path)
        generate_rust_types(schema, repo_root, schema_hash)
        generate_c_schema_header(schema, repo_root, schema_hash)
        generate_lean_types(schema, repo_root)
        generate_ffi_lean_spec(schema, repo_root, schema_hash)
        print(f"Schema generated from {schema_path}")
    else:
        print(f"Warning: {schema_path} not found.")
        schema = {}
        schema_hash = "0" * 64

    bounds_path = os.path.join(repo_root, "bounds_manifest.json")
    if os.path.exists(bounds_path):
        with open(bounds_path, encoding="utf-8") as f:
            bounds = json.loads(f.read())
            bounds_hash = hash_util.hash_file(bounds_path)
        generate_ffi(repo_root, schema, schema_hash)

        cfg = manifest_util.unpack_bounds_manifest(bounds)
        rust_code = manifest_util.render_rust_manifest_constants(cfg, bounds_hash)
        rust_constants_path = os.path.join(
            repo_root, "rust-engine", "src", "manifest_constants.rs"
        )
        with open(rust_constants_path, "w", encoding="utf-8") as f:
            f.write(rust_code)

        _format_rust_file(rust_constants_path, repo_root, strict=False)

        offset_count = len(cfg.static_suffix_bounds_offset)
        offset_len = (
            len(cfg.static_suffix_bounds_offset[0])
            if cfg.static_suffix_bounds_offset
            else 0
        )
        offset_w0_rows = ", ".join(
            "{ " + ", ".join(f"0x{(b & 0xFFFFFFFFFFFFFFFF):x}ULL" for b in row) + " }"
            for row in cfg.static_suffix_bounds_offset
        )
        offset_w1_rows = ", ".join(
            "{ " + ", ".join(f"0x{(b >> 64):x}ULL" for b in row) + " }"
            for row in cfg.static_suffix_bounds_offset
        )
        offset_lean_rows = ", ".join(
            "#[" + ", ".join(map(str, row)) + "]"
            for row in cfg.static_suffix_bounds_offset
        )

        c_code = f"""// AUTO-GENERATED from bounds_manifest.json. DO NOT EDIT.
#define PRIME_SPLIT_THRESHOLD {cfg.prime_split_threshold}
#define PRASAD_SUNITHA_PROOF_BOUND {cfg.prasad_proof}
#define DIV_5_COPRIME_3_PROOF_BOUND {cfg.div_5_coprime_3_proof}
#define DIV_5_COPRIME_3_BOUND {cfg.div_5_coprime_3_bound}
#define BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND {cfg.hagis1982_proof}
#define BASELINE_MIN_PRIME_FACTORS {cfg.baseline_min}
#define EULER_CEILING_NUM {cfg.euler_num}
#define EULER_CEILING_DEN {cfg.euler_den}
#define EULER_CEILING_DIV_5_COPRIME_3_NUM {cfg.euler_div_5_coprime_3_num}
#define EULER_CEILING_DIV_5_COPRIME_3_DEN {cfg.euler_div_5_coprime_3_den}
#define EULER_CEILING_DIV_3_NUM {cfg.euler_div_3_num}
#define EULER_CEILING_DIV_3_DEN {cfg.euler_div_3_den}
#define EULER_CEILING_DIV_33_NUM {cfg.euler_div_33_num}
#define EULER_CEILING_DIV_33_DEN {cfg.euler_div_33_den}
#define EULER_CEILING_COPRIME_105_NUM {cfg.euler_coprime_105_num}
#define EULER_CEILING_COPRIME_105_DEN {cfg.euler_coprime_105_den}
#define EULER_CEILING_COPRIME_3_DIV_19_NUM {cfg.euler_coprime_3_div_19_num}
#define EULER_CEILING_COPRIME_3_DIV_19_DEN {cfg.euler_coprime_3_div_19_den}
#define TARGET_MIN_LOG10 {cfg.target_min_log10}
#define TARGET_MAX_LOG10 {cfg.target_max_log10}
#define SIEVE_LIMIT {cfg.sieve_limit}
#define TRIAL_DIVISION_LIMIT {cfg.trial_division_limit}
#define MAX_EXPONENT {cfg.max_exponent}
#define PREFIX_STOP_THRESHOLD {cfg.prefix_stop_threshold}
#define POLLARD_RHO_ITERATION_LIMIT {cfg.pollard_rho_iteration_limit}
#define POLLARD_RHO_BATCH_SIZE {cfg.pollard_rho_batch_size}
#define OVERFLOW_THRESHOLD_NUM {cfg.overflow_num}
#define OVERFLOW_THRESHOLD_DEN {cfg.overflow_den}
#define RAYCAST_CHUNK_SIZE {cfg.raycast_chunk_size}
#define CONJECTURAL_ACTIVE {1 if cfg.conjectural_active else 0}
#define CONJECTURE_NAME "{cfg.conjecture_name}"
#define CONJECTURAL_MAX_LOG10_CEILING {cfg.conjectural_max_log10}
#define TOUCHARD_MOD_24_MODULUS {cfg.touchard_mod}
#define TOUCHARD_MOD_24_RESIDUES_LEN {len(cfg.touchard_residues)}
#define TOUCHARD_MOD_24_RESIDUES {{ {", ".join(map(str, cfg.touchard_residues))} }}
#define CRT_MODULUS_PRODUCT {cfg.crt_modulus_product}
#define CRT_MODULI_LEN {len(cfg.crt_moduli)}
#define CRT_MODULI {{ {", ".join(map(str, cfg.crt_moduli))} }}
#define LATTICE_PRECISION_TOLERANCE {cfg.lattice_precision_tolerance}
#define LATTICE_TARGET_PENALTY_BASE {cfg.lattice_target_penalty_base}
#define STATIC_SUFFIX_BOUNDS_LEN {len(cfg.static_suffix_bounds)}
#define STATIC_SUFFIX_BOUNDS_W0 {{ {", ".join(f"0x{(b & 0xFFFFFFFFFFFFFFFF):x}ULL" for b in cfg.static_suffix_bounds)} }}
#define STATIC_SUFFIX_BOUNDS_W1 {{ {", ".join(f"0x{(b >> 64):x}ULL" for b in cfg.static_suffix_bounds)} }}
#define STATIC_SUFFIX_BOUNDS_OFFSET_COUNT {offset_count}
#define STATIC_SUFFIX_BOUNDS_OFFSET_LEN {offset_len}
#define STATIC_SUFFIX_BOUNDS_OFFSET_W0 {{ {offset_w0_rows} }}
#define STATIC_SUFFIX_BOUNDS_OFFSET_W1 {{ {offset_w1_rows} }}
"""
        with open(
            os.path.join(repo_root, "rust-engine", "src", "manifest_constants.h"),
            "w",
            encoding="utf-8",
        ) as f:
            f.write(c_code)

        lean_code = f"""-- AUTO-GENERATED from bounds_manifest.json. DO NOT EDIT.
set_option linter.all false
namespace UALBF.Manifest

def PRIME_SPLIT_THRESHOLD : Nat := 61
def PRASAD_SUNITHA_PROOF_BOUND : Nat := {cfg.prasad_proof}
def PRASAD_SUNITHA_BOUND_NO_3_5 : Nat := {cfg.prasad_bound}
def DIV_5_COPRIME_3_PROOF_BOUND : Nat := {cfg.div_5_coprime_3_proof}
def DIV_5_COPRIME_3_BOUND : Nat := {cfg.div_5_coprime_3_bound}
def BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND : Nat := {cfg.hagis1982_proof}
def BASELINE_MIN_PRIME_FACTORS : Nat := {cfg.baseline_min}
def EULER_CEILING_NUM : Nat := {cfg.euler_num}
def EULER_CEILING_DEN : Nat := {cfg.euler_den}
def EULER_CEILING_DIV_5_COPRIME_3_NUM : Nat := {cfg.euler_div_5_coprime_3_num}
def EULER_CEILING_DIV_5_COPRIME_3_DEN : Nat := {cfg.euler_div_5_coprime_3_den}
def EULER_CEILING_DIV_3_NUM : Nat := {cfg.euler_div_3_num}
def EULER_CEILING_DIV_3_DEN : Nat := {cfg.euler_div_3_den}
def EULER_CEILING_DIV_33_NUM : Nat := {cfg.euler_div_33_num}
def EULER_CEILING_DIV_33_DEN : Nat := {cfg.euler_div_33_den}
def EULER_CEILING_COPRIME_105_NUM : Nat := {cfg.euler_coprime_105_num}
def EULER_CEILING_COPRIME_105_DEN : Nat := {cfg.euler_coprime_105_den}
def EULER_CEILING_COPRIME_3_DIV_19_NUM : Nat := {cfg.euler_coprime_3_div_19_num}
def EULER_CEILING_COPRIME_3_DIV_19_DEN : Nat := {cfg.euler_coprime_3_div_19_den}
def TARGET_MIN_LOG10 : Nat := {cfg.target_min_log10}
def TARGET_MAX_LOG10 : Nat := {cfg.target_max_log10}
def SIEVE_LIMIT : Nat := {cfg.sieve_limit}
def TRIAL_DIVISION_LIMIT : Nat := {cfg.trial_division_limit}
def MAX_EXPONENT : Nat := {cfg.max_exponent}
def PREFIX_STOP_THRESHOLD : Nat := {cfg.prefix_stop_threshold}
def POLLARD_RHO_ITERATION_LIMIT : Nat := {cfg.pollard_rho_iteration_limit}
def POLLARD_RHO_BATCH_SIZE : Nat := {cfg.pollard_rho_batch_size}
def OVERFLOW_THRESHOLD_NUM : Nat := {cfg.overflow_num}
def OVERFLOW_THRESHOLD_DEN : Nat := {cfg.overflow_den}
def RAYCAST_CHUNK_SIZE : Nat := {cfg.raycast_chunk_size}

def CONJECTURAL_ACTIVE : Bool := {"true" if cfg.conjectural_active else "false"}
def CONJECTURE_NAME : String := "{cfg.conjecture_name}"
def CONJECTURAL_MAX_LOG10_CEILING : Nat := {cfg.conjectural_max_log10}

def TOUCHARD_MOD_24_MODULUS : Nat := {cfg.touchard_mod}
def TOUCHARD_MOD_24_RESIDUES : Array Nat := #[{", ".join(map(str, cfg.touchard_residues))}]

def CRT_MODULUS_PRODUCT : Nat := {cfg.crt_modulus_product}
def CRT_MODULI : Array Nat := #[{", ".join(map(str, cfg.crt_moduli))}]

def LATTICE_PRECISION_TOLERANCE : Float := {cfg.lattice_precision_tolerance}
def LATTICE_TARGET_PENALTY_BASE : Float := {cfg.lattice_target_penalty_base}

def PRIME_FACTOR_LIST : Array Nat := #[{", ".join(map(str, cfg.prime_factor_list))}]
def STATIC_SUFFIX_BOUNDS : Array Nat := #[{", ".join(map(str, cfg.static_suffix_bounds))}]
def STATIC_SUFFIX_BOUNDS_OFFSET : Array (Array Nat) := #[{offset_lean_rows}]

def LOGIC_HASH : String := "{bounds_hash}"

end UALBF.Manifest
"""
        lean_constants_path = os.path.join(
            repo_root, "lean4-proofs", "UALBF", "ManifestConstants.lean"
        )
        if os.path.isdir(os.path.dirname(lean_constants_path)):
            with open(lean_constants_path, "w", encoding="utf-8") as f:
                f.write(lean_code)
            normalize_mtime_if_lean_spec(lean_constants_path)
    else:
        print(f"Warning: {bounds_path} not found.")

    sync_toolchain_docs(repo_root)
    sync_env_docs(repo_root)
    proof_manifest_path = os.path.join(repo_root, "proof_manifest.json")
    if os.path.exists(proof_manifest_path):
        sync_proof_manifest_docs(repo_root)
    else:
        print(f"Warning: {proof_manifest_path} not found.")
    generate_c_headers(repo_root)


def check_specs(source_ualbf_dir: str) -> bool:
    """Render specifications in a temporary staging workspace and compare against source_ualbf_dir."""
    has_bounds_manifest = os.path.exists(
        os.path.join(source_ualbf_dir, "bounds_manifest.json")
    )
    bounds_derived_specs = {
        "rust-engine/src/ffi_generated.rs",
        "rust-engine/src/manifest_constants.rs",
        "rust-engine/src/manifest_constants.h",
    }
    with tempfile.TemporaryDirectory(prefix="ualbf_spec_check_") as staging_root:
        source_monorepo_dir, staging_ualbf_dir = _stage_inputs_for_check(
            source_ualbf_dir, staging_root
        )
        _run_export(staging_ualbf_dir)

        mismatched: list[str] = []
        for rel_path in SPEC_FILES:
            if not has_bounds_manifest and rel_path in bounds_derived_specs:
                continue
            src_path = _resolve_spec_path(
                rel_path, source_monorepo_dir, source_ualbf_dir
            )
            stg_path = _resolve_spec_path(rel_path, staging_root, staging_ualbf_dir)

            src_content: str | None = None
            if os.path.exists(src_path):
                with open(src_path, encoding="utf-8") as f:
                    src_content = f.read()

            stg_content: str | None = None
            if os.path.exists(stg_path):
                with open(stg_path, encoding="utf-8") as f:
                    stg_content = f.read()

            if src_content != stg_content:
                mismatched.append(rel_path)

        if mismatched:
            print(
                "Error: Specification synchronization check failed!\n"
                "The following generated specification files are out of sync with bounds_manifest.json / schema_manifest.json / proof_manifest.json:",
                file=sys.stderr,
            )
            for m in mismatched:
                print(f"  - ualbf-project/{m}", file=sys.stderr)
            print(
                "\nRemedy: Run 'make verify-sync' or 'python3 scripts/export_lean_specs.py' to update generated specification artifacts.",
                file=sys.stderr,
            )
            return False

    return True


def build_arg_parser() -> argparse.ArgumentParser:
    """Build the CLI argument parser for export_lean_specs.py."""
    parser = argparse.ArgumentParser(
        description="Export generated Rust, C, Lean, and documentation specifications from manifests."
    )
    parser.add_argument(
        "--repo-root",
        default=None,
        help="Path to the ualbf-project directory (or monorepo root). Defaults to this script's parent project directory.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Render generated specifications into a temporary staging directory and exit non-zero on mismatch without modifying tracked files.",
    )
    return parser


def main(argv: list[str] | None = None) -> None:
    """Main CLI entrypoint for export_lean_specs.py."""
    args = build_arg_parser().parse_args(argv)
    target_root = _resolve_project_root(args.repo_root)
    if args.check:
        if not check_specs(target_root):
            sys.exit(1)
        return
    _run_export(target_root)
