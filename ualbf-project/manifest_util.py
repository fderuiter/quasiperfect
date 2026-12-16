"""
UALBF Manifest & Toolchain Parsing Utility Module
==================================================

Pure helpers for loading `lean-toolchain`, `docs_manifest.json`,
`env_manifest.json`, unpacking `bounds_manifest.json`, and emitting
table-driven Rust manifest constant declarations.
"""

import importlib
import json
import os
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any

DOCS_MANIFEST_PREFIX_RULES_KEY = "prefix_rules"
VALID_DOC_AUTHORITIES: frozenset[str] = frozenset({"authoritative", "informal"})

TOOLCHAIN_VERSION_PATTERN: re.Pattern[str] = re.compile(
    r"(<!--\s*(?:TOOLCHAIN_VERSION|LEAN_TOOLCHAIN)_START\s*-->)(.*?)(<!--\s*(?:TOOLCHAIN_VERSION|LEAN_TOOLCHAIN)_END\s*-->)",
    re.DOTALL,
)

TOOLCHAIN_ENV_PATTERN: re.Pattern[str] = re.compile(
    r"(<!--\s*(?:TOOLCHAIN_ENV|LEAN_TOOLCHAIN_ENV)_START\s*-->)(.*?)(<!--\s*(?:TOOLCHAIN_ENV|LEAN_TOOLCHAIN_ENV)_END\s*-->)",
    re.DOTALL,
)


@dataclass(frozen=True)
class DocsManifest:
    """Validated representation of `docs_manifest.json` exact entries and prefix rules."""

    exact_entries: dict[str, str]
    prefix_rules: dict[str, str]


@dataclass(frozen=True)
class ProofManifestCounts:
    """Live theorem and proof-file counts loaded from `proof_manifest.json`."""

    proven: int
    conjectural: int
    total: int
    proof_files: int


def normalize_repo_path(raw_path: str) -> str | None:
    """
    Normalize a repository-relative POSIX file path, or return None if invalid.

    Rejects empty paths, absolute paths, backslashes, null bytes, trailing
    slashes, and any ``.`` or ``..`` path segments so path traversal fails
    closed.
    """
    cleaned = raw_path.strip()
    if not cleaned:
        return None
    if "\\" in cleaned or "\x00" in cleaned:
        return None
    if cleaned.startswith("/"):
        return None

    while cleaned.startswith("./"):
        cleaned = cleaned[2:]

    if not cleaned or cleaned.endswith("/"):
        return None

    parts = cleaned.split("/")
    if any(part in ("", ".", "..") for part in parts):
        return None

    return "/".join(parts)


def normalize_prefix_rule(raw_prefix: str) -> str | None:
    """
    Normalize a directory prefix rule from `docs_manifest.json`, or return None if invalid.

    Prefix rules must be relative POSIX directory prefixes ending with ``/`` and
    containing no backslashes, null bytes, leading slashes, or ``.``/``..`` segments.
    """
    cleaned = raw_prefix.strip()
    if not cleaned:
        return None
    if "\\" in cleaned or "\x00" in cleaned:
        return None
    if cleaned.startswith("/"):
        return None

    while cleaned.startswith("./"):
        cleaned = cleaned[2:]

    if not cleaned.endswith("/"):
        return None

    stripped = cleaned[:-1]
    if not stripped:
        return None

    parts = stripped.split("/")
    if any(part in ("", ".", "..") for part in parts):
        return None

    return "/".join(parts) + "/"


def parse_docs_manifest(data: Any) -> DocsManifest:
    """
    Validate and parse a decoded `docs_manifest.json` object into a `DocsManifest`.

    Raises `ValueError` on any schema violation so callers fail closed.
    """
    if not isinstance(data, dict):
        raise ValueError("docs_manifest.json must contain a JSON object.")

    exact_entries: dict[str, str] = {}
    prefix_rules: dict[str, str] = {}

    for key, value in data.items():
        if not isinstance(key, str):
            raise ValueError("docs_manifest.json keys must be strings.")

        if key == DOCS_MANIFEST_PREFIX_RULES_KEY:
            if not isinstance(value, dict):
                raise ValueError(
                    "docs_manifest.json 'prefix_rules' must be a JSON object."
                )
            for raw_prefix, authority in value.items():
                if not isinstance(raw_prefix, str) or not isinstance(authority, str):
                    raise ValueError(
                        "docs_manifest.json 'prefix_rules' entries must map strings to strings."
                    )
                if authority not in VALID_DOC_AUTHORITIES:
                    raise ValueError(
                        f"Invalid authority '{authority}' for prefix rule '{raw_prefix}'; "
                        f"expected one of {sorted(VALID_DOC_AUTHORITIES)}."
                    )
                norm_prefix = normalize_prefix_rule(raw_prefix)
                if norm_prefix is None:
                    raise ValueError(
                        f"Invalid prefix rule '{raw_prefix}' in docs_manifest.json; "
                        "expected a normalized relative directory prefix ending with '/'."
                    )
                if norm_prefix in prefix_rules:
                    raise ValueError(
                        f"Duplicate normalized prefix rule '{norm_prefix}' in docs_manifest.json."
                    )
                prefix_rules[norm_prefix] = authority
            continue

        if not isinstance(value, str):
            raise ValueError(
                f"docs_manifest.json entry '{key}' must map to an authority string."
            )
        if value not in VALID_DOC_AUTHORITIES:
            raise ValueError(
                f"Invalid authority '{value}' for '{key}'; "
                f"expected one of {sorted(VALID_DOC_AUTHORITIES)}."
            )
        norm_path = normalize_repo_path(key)
        if norm_path is None:
            raise ValueError(
                f"Invalid path '{key}' in docs_manifest.json; "
                "expected a normalized relative file path."
            )
        if norm_path in exact_entries:
            raise ValueError(
                f"Duplicate normalized path '{norm_path}' in docs_manifest.json."
            )
        exact_entries[norm_path] = value

    return DocsManifest(exact_entries=exact_entries, prefix_rules=prefix_rules)


def load_docs_manifest(manifest_path: str | Path) -> DocsManifest:
    """Load and schema-validate `docs_manifest.json` from disk."""
    with open(manifest_path, encoding="utf-8") as handle:
        data = json.load(handle)
    return parse_docs_manifest(data)


def classify_doc_path(file_path: str, docs_manifest: DocsManifest) -> str | None:
    """
    Classify a repository-relative file path against a validated `DocsManifest`.

    Checks exact file entries first (so exact entries always override prefix rules),
    then matches normalized directory prefixes longest-prefix-first. Returns None
    for invalid/traversal paths or unmatched paths (fail-closed).
    """
    normalized = normalize_repo_path(file_path)
    if normalized is None:
        return None

    exact_match = docs_manifest.exact_entries.get(normalized)
    if exact_match is not None:
        return exact_match

    for prefix, authority in sorted(
        docs_manifest.prefix_rules.items(),
        key=lambda item: (-len(item[0]), item[0]),
    ):
        if normalized.startswith(prefix) and len(normalized) > len(prefix):
            return authority

    return None


def _resolve_repo_layout(repo_root: str | Path) -> tuple[str, str]:
    """Return `(monorepo_root, ualbf_project_dir)` given either root path."""
    root_str = os.fspath(repo_root)
    if os.path.exists(
        os.path.join(root_str, "ualbf-project", "lean4-proofs", "lean-toolchain")
    ):
        return root_str, os.path.join(root_str, "ualbf-project")
    if os.path.exists(os.path.join(root_str, "lean4-proofs", "lean-toolchain")):
        return os.path.dirname(root_str), root_str
    return root_str, os.path.join(root_str, "ualbf-project")


def load_proof_manifest_counts(repo_root: str | Path) -> ProofManifestCounts:
    """
    Load live theorem and proof-file counts from `manifest.json`.

    Accepts either a repository/project root directory or a direct path to a
    manifest JSON file. Fails closed with `FileNotFoundError` or `ValueError`
    when the manifest is missing or malformed.
    """
    root_str = os.fspath(repo_root)
    if os.path.isfile(root_str) or root_str.endswith(".json"):
        manifest_path = root_str
    else:
        monorepo_root, ualbf_project_dir = _resolve_repo_layout(root_str)
        if os.path.basename(os.path.normpath(root_str)) == "ualbf-project":
            ualbf_project_dir = root_str
            monorepo_root = os.path.dirname(os.path.normpath(root_str))
        candidates = [
            os.path.join(monorepo_root, "manifest.json"),
            os.path.join(root_str, "manifest.json"),
            os.path.join(ualbf_project_dir, "proof_manifest.json"),
            os.path.join(root_str, "proof_manifest.json"),
        ]
        manifest_path = next(
            (c for c in candidates if os.path.isfile(c)),
            candidates[0],
        )

    if not os.path.isfile(manifest_path):
        raise FileNotFoundError(f"manifest.json not found at {manifest_path}.")

    try:
        with open(manifest_path, encoding="utf-8") as handle:
            data = json.load(handle)
    except json.JSONDecodeError as exc:
        raise ValueError(f"Invalid JSON in {manifest_path}: {exc}") from exc

    if not isinstance(data, dict):
        raise ValueError(f"{manifest_path} must contain a JSON object.")

    raw_theorems = data.get("theorems")
    if not isinstance(raw_theorems, list):
        raise ValueError(f"{manifest_path} must contain a 'theorems' list.")

    raw_proof_files = data.get("proof_files")
    if not isinstance(raw_proof_files, list):
        raise ValueError(f"{manifest_path} must contain a 'proof_files' list.")

    proven = 0
    conjectural = 0
    for idx, entry in enumerate(raw_theorems):
        if not isinstance(entry, dict):
            raise ValueError(
                f"{manifest_path} theorem entry at index {idx} must be a JSON object."
            )
        status = entry.get("status")
        if not isinstance(status, str) or not status.strip():
            raise ValueError(
                f"{manifest_path} theorem entry at index {idx} must have a non-empty string 'status'."
            )
        if status == "proven":
            proven += 1
        elif status == "conjectural":
            conjectural += 1

    return ProofManifestCounts(
        proven=proven,
        conjectural=conjectural,
        total=len(raw_theorems),
        proof_files=len(raw_proof_files),
    )


def load_lean_toolchain(repo_root: str | Path) -> tuple[str, str] | None:
    """
    Locate and parse `lean4-proofs/lean-toolchain` relative to `repo_root`.
    Returns `(version_str, env_str)` or `None` if the toolchain file does not exist.
    """
    _, ualbf_project_dir = _resolve_repo_layout(repo_root)
    toolchain_path = os.path.join(ualbf_project_dir, "lean4-proofs", "lean-toolchain")
    if not os.path.exists(toolchain_path):
        return None

    with open(toolchain_path, encoding="utf-8") as f:
        raw_toolchain = f.read().strip()

    if ":" in raw_toolchain:
        env_str = raw_toolchain
        version_str = raw_toolchain.split(":")[-1]
    else:
        version_str = raw_toolchain
        env_str = f"leanprover/lean4:{version_str}"

    return version_str, env_str


def load_docs_manifest_paths(
    repo_root: str | Path,
    fallback_paths: list[str] | None = None,
) -> list[str]:
    """
    Load documentation file paths registered in `docs_manifest.json` relative
    to `repo_root` (or its parent monorepo root). Falls back to `fallback_paths`
    or the standard README/TODO paths when `docs_manifest.json` is absent.
    """
    root_str = os.fspath(repo_root)
    monorepo_root, ualbf_project_dir = _resolve_repo_layout(root_str)

    manifest_path = os.path.join(root_str, "docs_manifest.json")
    if not os.path.exists(manifest_path):
        manifest_path = os.path.join(monorepo_root, "docs_manifest.json")
    if not os.path.exists(manifest_path):
        manifest_path = os.path.join(os.path.dirname(root_str), "docs_manifest.json")

    if os.path.exists(manifest_path):
        manifest_root = os.path.dirname(manifest_path)
        with open(manifest_path, encoding="utf-8") as f:
            manifest = json.load(f)
        return [
            os.path.join(manifest_root, p)
            for p in manifest
            if p != DOCS_MANIFEST_PREFIX_RULES_KEY
        ]

    if fallback_paths is not None:
        return list(fallback_paths)

    return [
        os.path.join(monorepo_root, "README.md"),
        os.path.join(ualbf_project_dir, "TODO.md"),
        os.path.join(ualbf_project_dir, "README.md"),
    ]


def load_env_manifest(repo_root: str | Path) -> dict[str, Any] | None:
    """
    Load `env_manifest.json` from `repo_root`, falling back to
    `env_util.find_repo_root()`. Returns `None` if not found.
    """
    manifest_path = os.path.join(os.fspath(repo_root), "env_manifest.json")
    if not os.path.exists(manifest_path):
        env_util_mod = importlib.import_module("env_util")
        real_root = env_util_mod.find_repo_root()
        manifest_path = os.path.join(real_root, "env_manifest.json")

    if not os.path.exists(manifest_path):
        return None

    with open(manifest_path, encoding="utf-8") as f:
        data: dict[str, Any] = json.load(f)
    return data


def format_env_default(val: Any) -> str:
    """Format an env_manifest.json default value for Markdown table cells."""
    if val is None:
        return "`null`"
    if isinstance(val, bool):
        return "`true`" if val else "`false`"
    if isinstance(val, str):
        return f'`"{val}"`'
    return f"`{val}`"


def _sorted_env_items(manifest: dict[str, Any]) -> list[tuple[str, dict[str, Any]]]:
    """Return manifest items sorted by status (active, internal, deprecated) then name."""
    order = {"active": 0, "internal": 1, "deprecated": 2}
    return sorted(
        manifest.items(),
        key=lambda item: (order.get(str(item[1].get("status", "active")), 3), item[0]),
    )


def render_env_reference(manifest: dict[str, Any]) -> str:
    """Render the complete `ualbf-project/ENV_REFERENCE.md` file from `env_manifest.json`."""
    lines = [
        "<!-- AUTO-GENERATED from env_manifest.json. DO NOT EDIT. -->",
        "# Environment Variable Reference",
        "",
        "This reference is automatically generated from `env_manifest.json` (validated against `env_manifest.schema.json`).",
        "To regenerate after updating `env_manifest.json`, run `make verify-sync` from the ualbf-project directory.",
        "",
        "| Variable | Type | Default | Status | Description |",
        "|---|---|---|---|---|",
    ]
    for var_name, meta in _sorted_env_items(manifest):
        var_type = str(meta.get("type", "string"))
        default_str = format_env_default(meta.get("default"))
        status_str = str(meta.get("status", "active")).capitalize()
        desc = str(meta.get("description", "")).rstrip(".")
        lines.append(
            f"| `{var_name}` | {var_type} | {default_str} | {status_str} | {desc} |"
        )
    return "\n".join(lines) + "\n"


@dataclass(frozen=True)
class BoundsConfig:
    """Structured representation of unpacked `bounds_manifest.json` parameters."""

    euler_num: int
    euler_den: int
    euler_div_5_coprime_3_num: int
    euler_div_5_coprime_3_den: int
    euler_div_3_num: int
    euler_div_3_den: int
    euler_div_33_num: int
    euler_div_33_den: int
    euler_coprime_105_num: int
    euler_coprime_105_den: int
    euler_coprime_3_div_19_num: int
    euler_coprime_3_div_19_den: int
    hagis1982_proof: int
    hagis1982_gap: int
    baseline_min: int
    prasad_proof: int
    prasad_gap: int
    prasad_bound: int
    div_5_coprime_3_proof: int
    div_5_coprime_3_gap: int
    div_5_coprime_3_bound: int
    mr_20_base_axiomatic: bool
    conjectural_active: bool
    conjecture_name: str
    conjectural_max_log10: int
    crt_modulus_product: int
    crt_moduli: list[int]
    target_min_log10: int
    target_max_log10: int
    sieve_limit: int
    trial_division_limit: int
    max_exponent: int
    prefix_stop_threshold: int
    prime_split_threshold: int
    pollard_rho_iteration_limit: int
    pollard_rho_batch_size: int
    overflow_num: int
    overflow_den: int
    raycast_chunk_size: int
    touchard_mod: int
    touchard_residues: list[int]
    lattice_precision_tolerance: float
    lattice_target_penalty_base: float
    prime_factor_list: list[int]
    static_suffix_bounds: list[int]
    static_suffix_bounds_offset: list[list[int]]


def unpack_bounds_manifest(bounds: dict[str, Any]) -> BoundsConfig:
    """
    Unpack `bounds_manifest.json` into a typed `BoundsConfig` and enforce
    the safety invariant `prime_split_threshold == 61`.
    """
    omega = bounds["omega_bounds"]
    search = bounds["search_bounds"]

    hagis1982_proof = omega["hagis1982"]["proof_bound"]
    hagis1982_gap = omega["hagis1982"]["engine_justified_gap"]
    prasad_proof = omega["prasad_sunitha"]["proof_bound"]
    prasad_gap = omega["prasad_sunitha"]["engine_justified_gap"]
    div_5_proof = omega["div_5_coprime_3"]["proof_bound"]
    div_5_gap = omega["div_5_coprime_3"]["engine_justified_gap"]

    prime_split_threshold = search.get("prime_split_threshold", {}).get("value", 61)
    if prime_split_threshold != 61:
        raise ValueError(
            f"Safety Constraint Violation: prime_split_threshold ({prime_split_threshold}) "
            "does not equal the baseline of 61. The threshold must equal 61."
        )

    conjectural = bounds.get("conjectural_bounds", {})
    touchard = bounds.get("touchard_mod_24", {})
    crt = bounds["crt_obstruction"]

    euler_cfg = bounds["euler_ceiling"]
    euler_num = euler_cfg["num"]
    euler_den = euler_cfg["den"]
    euler_div_5_cfg = euler_cfg.get("div_5_coprime_3", {})
    euler_div_3_cfg = euler_cfg.get("div_3", {})
    euler_div_33_cfg = euler_cfg.get("div_33", {})
    euler_coprime_105_cfg = euler_cfg.get("coprime_105", {})
    euler_coprime_3_div_19_cfg = euler_cfg.get("coprime_3_div_19", {})

    return BoundsConfig(
        euler_num=euler_num,
        euler_den=euler_den,
        euler_div_5_coprime_3_num=euler_div_5_cfg.get("num", euler_num),
        euler_div_5_coprime_3_den=euler_div_5_cfg.get("den", euler_den),
        euler_div_3_num=euler_div_3_cfg.get("num", euler_num),
        euler_div_3_den=euler_div_3_cfg.get("den", euler_den),
        euler_div_33_num=euler_div_33_cfg.get(
            "num", euler_div_3_cfg.get("num", euler_num)
        ),
        euler_div_33_den=euler_div_33_cfg.get(
            "den", euler_div_3_cfg.get("den", euler_den)
        ),
        euler_coprime_105_num=euler_coprime_105_cfg.get("num", euler_num),
        euler_coprime_105_den=euler_coprime_105_cfg.get("den", euler_den),
        euler_coprime_3_div_19_num=euler_coprime_3_div_19_cfg.get(
            "num", euler_div_5_cfg.get("num", euler_num)
        ),
        euler_coprime_3_div_19_den=euler_coprime_3_div_19_cfg.get(
            "den", euler_div_5_cfg.get("den", euler_den)
        ),
        hagis1982_proof=hagis1982_proof,
        hagis1982_gap=hagis1982_gap,
        baseline_min=hagis1982_proof + hagis1982_gap,
        prasad_proof=prasad_proof,
        prasad_gap=prasad_gap,
        prasad_bound=prasad_proof + prasad_gap,
        div_5_coprime_3_proof=div_5_proof,
        div_5_coprime_3_gap=div_5_gap,
        div_5_coprime_3_bound=div_5_proof + div_5_gap,
        mr_20_base_axiomatic=bounds.get("miller_rabin_20_base_sufficiency", {}).get(
            "is_axiomatic", False
        ),
        conjectural_active=conjectural.get("active", False),
        conjecture_name=conjectural.get("conjecture_name", "None"),
        conjectural_max_log10=conjectural.get("target_max_log10_ceiling", 0),
        crt_modulus_product=crt["modulus_product"],
        crt_moduli=list(crt.get("moduli", [])),
        target_min_log10=search["target_min_log10"]["value"],
        target_max_log10=search["target_max_log10"]["value"],
        sieve_limit=search["sieve_limit"]["value"],
        trial_division_limit=search.get("trial_division_limit", {}).get(
            "value", 10000000
        ),
        max_exponent=search["max_exponent"]["value"],
        prefix_stop_threshold=search["prefix_stop_threshold"]["value"],
        prime_split_threshold=prime_split_threshold,
        pollard_rho_iteration_limit=search["pollard_rho"]["iteration_limit"],
        pollard_rho_batch_size=search["pollard_rho"]["batch_size"],
        overflow_num=bounds["overflow_threshold"]["num"],
        overflow_den=bounds["overflow_threshold"]["den"],
        raycast_chunk_size=search["raycast"]["chunk_size"],
        touchard_mod=touchard.get("modulus", 24),
        touchard_residues=list(touchard.get("residues", [])),
        lattice_precision_tolerance=float(
            bounds.get("lattice_precision_tolerance", 1e-9)
        ),
        lattice_target_penalty_base=float(
            bounds.get("lattice_target_penalty_base", 1e9)
        ),
        prime_factor_list=list(bounds.get("prime_factor_list", [])),
        static_suffix_bounds=list(bounds.get("static_suffix_bounds", [])),
        static_suffix_bounds_offset=[
            list(row) for row in bounds.get("static_suffix_bounds_offset", [])
        ],
    )


def render_rust_manifest_constants(cfg: BoundsConfig, bounds_hash: str) -> str:
    """
    Emit `rust-engine/src/manifest_constants.rs` from a single table of
    constant definitions.
    """
    touchard_residues_str = ", ".join(map(str, cfg.touchard_residues))
    crt_moduli_str = ", ".join(map(str, cfg.crt_moduli))
    conjectural_str = str(cfg.conjectural_active).lower()
    offset_count = len(cfg.static_suffix_bounds_offset)
    offset_len = (
        len(cfg.static_suffix_bounds_offset[0])
        if cfg.static_suffix_bounds_offset
        else 0
    )

    # Tuple layout: (name, rust_type, value_expr)
    const_table: list[tuple[str, str, str]] = [
        ("PRIME_SPLIT_THRESHOLD", "u64", str(cfg.prime_split_threshold)),
        ("PRASAD_SUNITHA_PROOF_BOUND", "u64", str(cfg.prasad_proof)),
        ("PRASAD_SUNITHA_BOUND_NO_3_5", "u64", str(cfg.prasad_bound)),
        ("DIV_5_COPRIME_3_PROOF_BOUND", "u64", str(cfg.div_5_coprime_3_proof)),
        ("DIV_5_COPRIME_3_BOUND", "u64", str(cfg.div_5_coprime_3_bound)),
        ("BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND", "u64", str(cfg.hagis1982_proof)),
        ("BASELINE_MIN_PRIME_FACTORS", "u64", str(cfg.baseline_min)),
        ("EULER_CEILING_NUM", "u64", str(cfg.euler_num)),
        ("EULER_CEILING_DEN", "u64", str(cfg.euler_den)),
        (
            "EULER_CEILING_DIV_5_COPRIME_3_NUM",
            "u64",
            str(cfg.euler_div_5_coprime_3_num),
        ),
        (
            "EULER_CEILING_DIV_5_COPRIME_3_DEN",
            "u64",
            str(cfg.euler_div_5_coprime_3_den),
        ),
        ("EULER_CEILING_DIV_3_NUM", "u64", str(cfg.euler_div_3_num)),
        ("EULER_CEILING_DIV_3_DEN", "u64", str(cfg.euler_div_3_den)),
        ("EULER_CEILING_DIV_33_NUM", "u64", str(cfg.euler_div_33_num)),
        ("EULER_CEILING_DIV_33_DEN", "u64", str(cfg.euler_div_33_den)),
        ("EULER_CEILING_COPRIME_105_NUM", "u64", str(cfg.euler_coprime_105_num)),
        ("EULER_CEILING_COPRIME_105_DEN", "u64", str(cfg.euler_coprime_105_den)),
        (
            "EULER_CEILING_COPRIME_3_DIV_19_NUM",
            "u64",
            str(cfg.euler_coprime_3_div_19_num),
        ),
        (
            "EULER_CEILING_COPRIME_3_DIV_19_DEN",
            "u64",
            str(cfg.euler_coprime_3_div_19_den),
        ),
        ("TARGET_MIN_LOG10", "u32", str(cfg.target_min_log10)),
        ("TARGET_MAX_LOG10", "u32", str(cfg.target_max_log10)),
        ("SIEVE_LIMIT", "usize", str(cfg.sieve_limit)),
        ("TRIAL_DIVISION_LIMIT", "usize", str(cfg.trial_division_limit)),
        ("MAX_EXPONENT", "u32", str(cfg.max_exponent)),
        ("PREFIX_STOP_THRESHOLD", "u64", str(cfg.prefix_stop_threshold)),
        ("POLLARD_RHO_ITERATION_LIMIT", "u32", str(cfg.pollard_rho_iteration_limit)),
        ("POLLARD_RHO_BATCH_SIZE", "u32", str(cfg.pollard_rho_batch_size)),
        ("OVERFLOW_THRESHOLD_NUM", "u64", str(cfg.overflow_num)),
        ("OVERFLOW_THRESHOLD_DEN", "u64", str(cfg.overflow_den)),
        ("RAYCAST_CHUNK_SIZE", "usize", str(cfg.raycast_chunk_size)),
        ("CONJECTURAL_ACTIVE", "bool", conjectural_str),
        ("CONJECTURE_NAME", "&str", f'"{cfg.conjecture_name}"'),
        ("CONJECTURAL_MAX_LOG10_CEILING", "u32", str(cfg.conjectural_max_log10)),
        ("TOUCHARD_MOD_24_MODULUS", "u32", str(cfg.touchard_mod)),
        (
            "TOUCHARD_MOD_24_RESIDUES",
            f"[u32; {len(cfg.touchard_residues)}]",
            f"[{touchard_residues_str}]",
        ),
        ("CRT_MODULUS_PRODUCT", "u32", str(cfg.crt_modulus_product)),
        (
            "CRT_MODULI",
            f"[u32; {len(cfg.crt_moduli)}]",
            f"[{crt_moduli_str}]",
        ),
        ("LATTICE_PRECISION_TOLERANCE", "f64", str(cfg.lattice_precision_tolerance)),
        ("LATTICE_TARGET_PENALTY_BASE", "f64", str(cfg.lattice_target_penalty_base)),
        ("STATIC_SUFFIX_BOUNDS_OFFSET_COUNT", "usize", str(offset_count)),
        ("STATIC_SUFFIX_BOUNDS_OFFSET_LEN", "usize", str(offset_len)),
        ("MANIFEST_HASH", "&str", f'"{bounds_hash}"'),
    ]

    lines = ["// AUTO-GENERATED from bounds_manifest.json. DO NOT EDIT."]
    for name, rust_type, value_expr in const_table:
        lines.append(f"pub const {name}: {rust_type} = {value_expr};")
    lines.append("")
    return "\n".join(lines)


def __getattr__(name: str) -> Any:
    """Lazily expose `env_util` so `--classify-only` callers do not import it."""
    if name == "env_util":
        return importlib.import_module("env_util")
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
