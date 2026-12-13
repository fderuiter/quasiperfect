"""Sidecar schema validation, theorem constants, manifest chain, and checksum helpers."""

import dataclasses
import json
import os
from collections.abc import Mapping
from types import MappingProxyType
from typing import Any

import env_util
import hash_util
import time_utils
from cert_lib import resolve_cert_util_attr
from cert_lib.json_loader import BoundedJSONLoader, CertificateValidationError

_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def validate_sidecar_schema(sidecar_path: str) -> None:
    """
    Streams and validates line-by-line schema and numerical integrity for an overflow sidecar log.

    Each non-empty line must parse as a JSON object matching SearchEvent::Overflow schema:
    {"event": "overflow", "p": "<decimal string>", "pow": <non-negative integer>}

    Raises:
        CertificateValidationError: If any line is malformed, missing required fields,
                                    contains unexpected fields, or has incorrect types.
    """
    if not os.path.exists(sidecar_path):
        raise CertificateValidationError(f"Sidecar log file not found: {sidecar_path}")

    try:
        with open(sidecar_path, encoding="utf-8") as f:
            for line_num, line in enumerate(f, start=1):
                line_str = line.strip()
                if not line_str:
                    continue
                try:
                    record = json.loads(line_str)
                except json.JSONDecodeError as e:
                    raise CertificateValidationError(
                        f"Line {line_num}: invalid JSON syntax in record '{line_str}': {e}"
                    ) from e
                if not isinstance(record, dict):
                    raise CertificateValidationError(
                        f"Line {line_num}: record is not a JSON object: '{line_str}'"
                    )

                event_type = record.get("event")
                actual_keys = set(record.keys())

                if event_type == "overflow":
                    expected_keys = {"event", "p", "pow"}
                    if actual_keys != expected_keys:
                        missing = expected_keys - actual_keys
                        extra = actual_keys - expected_keys
                        err_msg = (
                            f"Line {line_num}: schema mismatch in record '{line_str}'."
                        )
                        if missing:
                            err_msg += f" Missing required key(s): {sorted(missing)}."
                        if extra:
                            err_msg += f" Unexpected extra key(s): {sorted(extra)}."
                        raise CertificateValidationError(err_msg)

                    if not isinstance(record["p"], str) or not record["p"].isdigit():
                        raise CertificateValidationError(
                            f"Line {line_num}: invalid 'p' field value in record '{line_str}' (expected decimal string)"
                        )

                    if (
                        not isinstance(record["pow"], int)
                        or isinstance(record["pow"], bool)
                        or record["pow"] < 0
                    ):
                        raise CertificateValidationError(
                            f"Line {line_num}: invalid 'pow' field value in record '{line_str}' (expected non-negative integer)"
                        )
                elif event_type == "unresolved_candidate":
                    expected_keys = {"event", "n_l", "z", "required_s_r", "reason"}
                    if actual_keys != expected_keys:
                        missing = expected_keys - actual_keys
                        extra = actual_keys - expected_keys
                        err_msg = (
                            f"Line {line_num}: schema mismatch in record '{line_str}'."
                        )
                        if missing:
                            err_msg += f" Missing required key(s): {sorted(missing)}."
                        if extra:
                            err_msg += f" Unexpected extra key(s): {sorted(extra)}."
                        raise CertificateValidationError(err_msg)

                    for num_field in ("n_l", "z", "required_s_r"):
                        val = record[num_field]
                        if not isinstance(val, str) or not val.isdigit():
                            raise CertificateValidationError(
                                f"Line {line_num}: invalid '{num_field}' field value in record '{line_str}' (expected decimal string)"
                            )
                    if not isinstance(record["reason"], str) or not record["reason"]:
                        raise CertificateValidationError(
                            f"Line {line_num}: invalid 'reason' field value in record '{line_str}' (expected non-empty string)"
                        )
                else:
                    if "event" not in record:
                        raise CertificateValidationError(
                            f"Line {line_num}: schema mismatch in record '{line_str}'. Missing required key(s): ['event']."
                        )
                    raise CertificateValidationError(
                        f"Line {line_num}: invalid 'event' value in record '{line_str}' (expected 'overflow' or 'unresolved_candidate', got '{event_type}')"
                    )
    except UnicodeDecodeError as e:
        raise CertificateValidationError(
            f"Sidecar log contains invalid UTF-8 encoding: {e}"
        ) from e


def _validate_nonneg_int_or_decimal(val: Any, field_name: str, path: str) -> None:
    if isinstance(val, bool):
        raise CertificateValidationError(
            f"{path}.{field_name}: boolean is not a valid non-negative integer"
        )
    if isinstance(val, int):
        if val < 0:
            raise CertificateValidationError(
                f"{path}.{field_name}: expected non-negative integer, got {val}"
            )
        return
    if isinstance(val, str) and val.isdigit():
        return
    raise CertificateValidationError(
        f"{path}.{field_name}: expected non-negative integer or decimal string, got {type(val).__name__}"
    )


def _validate_factor_power_list(factors: Any, path: str) -> None:
    if not isinstance(factors, list) or not factors:
        raise CertificateValidationError(
            f"{path}: expected non-empty list of prime factor powers"
        )
    for idx, fac in enumerate(factors):
        fpath = f"{path}[{idx}]"
        if isinstance(fac, list) and len(fac) == 2:
            _validate_nonneg_int_or_decimal(fac[0], "0", fpath)
            _validate_nonneg_int_or_decimal(fac[1], "1", fpath)
            continue
        if not isinstance(fac, dict):
            raise CertificateValidationError(
                f"{fpath}: factor entry must be a JSON object or 2-element array"
            )
        for req in ("p", "e"):
            if req not in fac:
                raise CertificateValidationError(
                    f"{fpath}: missing required field '{req}'"
                )
            _validate_nonneg_int_or_decimal(fac[req], req, fpath)


def validate_primality_cert_schema(cert_obj: Any, path: str = "$") -> None:
    """Validate the JSON schema of a Lean 4 PrimalityCert witness object."""
    if not isinstance(cert_obj, dict):
        raise CertificateValidationError(
            f"{path}: primality certificate must be a JSON object"
        )
    kind = cert_obj.get("kind")
    if kind == "small_prime":
        if "n" not in cert_obj:
            raise CertificateValidationError(f"{path}: small_prime missing 'n' field")
        _validate_nonneg_int_or_decimal(cert_obj["n"], "n", path)
        return
    if kind in ("pocklington", "bls"):
        req_nums: tuple[str, ...] = ("n", "a", "f", "r")
        if kind == "bls":
            req_nums = ("n", "a", "f", "r", "bls_s", "bls_r")
        for req in req_nums:
            if req not in cert_obj:
                raise CertificateValidationError(
                    f"{path}: {kind} certificate missing '{req}' field"
                )
            _validate_nonneg_int_or_decimal(cert_obj[req], req, path)
        if "factors" not in cert_obj:
            raise CertificateValidationError(
                f"{path}: {kind} certificate missing 'factors' field"
            )
        _validate_factor_power_list(cert_obj["factors"], f"{path}.factors")
        sub_certs = cert_obj.get("sub_certs")
        if not isinstance(sub_certs, list):
            raise CertificateValidationError(
                f"{path}.sub_certs: expected JSON array of sub-certificates"
            )
        for idx, sub in enumerate(sub_certs):
            validate_primality_cert_schema(sub, f"{path}.sub_certs[{idx}]")
        return
    raise CertificateValidationError(
        f"{path}.kind: expected 'small_prime', 'pocklington', or 'bls', got {kind!r}"
    )


def validate_sidecar_resolution_bundle_schema(
    bundle_path: str,
    *,
    min_target_bound: int | None = None,
) -> dict[str, Any]:
    """Load and validate the JSON schema of a sidecar resolution witness bundle."""
    if not os.path.exists(bundle_path):
        raise CertificateValidationError(
            f"Sidecar resolution bundle not found: {bundle_path}"
        )
    data = BoundedJSONLoader(max_depth=128).load_file(bundle_path)
    if not isinstance(data, dict):
        raise CertificateValidationError(
            "Sidecar resolution bundle root must be a JSON object"
        )
    raw_sha = data.get("raw_sidecar_sha256")
    if (
        not isinstance(raw_sha, str)
        or len(raw_sha) != 64
        or any(c not in "0123456789abcdefABCDEF" for c in raw_sha)
    ):
        raise CertificateValidationError(
            "Sidecar resolution bundle 'raw_sidecar_sha256' must be a 64-character hex string"
        )
    entries = data.get("entries")
    if not isinstance(entries, list):
        raise CertificateValidationError(
            "Sidecar resolution bundle 'entries' must be a JSON array"
        )
    for idx, entry in enumerate(entries):
        epath = f"$.entries[{idx}]"
        if not isinstance(entry, dict):
            raise CertificateValidationError(f"{epath}: entry must be a JSON object")
        kind = entry.get("kind")
        if kind == "unresolved_candidate":
            for req in ("n_l", "z", "required_s_r", "computed_s_r"):
                if req not in entry:
                    raise CertificateValidationError(
                        f"{epath}: unresolved_candidate missing '{req}'"
                    )
                _validate_nonneg_int_or_decimal(entry[req], req, epath)
            if "factors" not in entry:
                raise CertificateValidationError(
                    f"{epath}: unresolved_candidate missing 'factors'"
                )
            _validate_factor_power_list(entry["factors"], f"{epath}.factors")
            prime_certs = entry.get("prime_certs")
            if not isinstance(prime_certs, list):
                raise CertificateValidationError(
                    f"{epath}.prime_certs: expected JSON array of primality certificates"
                )
            for pidx, pcert in enumerate(prime_certs):
                validate_primality_cert_schema(pcert, f"{epath}.prime_certs[{pidx}]")
        elif kind == "overflow":
            for req in ("p", "pow", "p_pow", "sigma_p_pow", "threshold_bound"):
                if req not in entry:
                    raise CertificateValidationError(
                        f"{epath}: overflow missing '{req}'"
                    )
                _validate_nonneg_int_or_decimal(entry[req], req, epath)
            if min_target_bound is not None:
                threshold_val = int(entry["threshold_bound"])
                if threshold_val < min_target_bound:
                    raise CertificateValidationError(
                        f"{epath}.threshold_bound: {threshold_val} is below required target_bound ({min_target_bound})"
                    )
        else:
            raise CertificateValidationError(
                f"{epath}.kind: expected 'unresolved_candidate' or 'overflow', got {kind!r}"
            )
    return data


@dataclasses.dataclass(frozen=True)
class VerifiedManifestContext:
    """
    Immutable, run-scoped snapshot of verified certificate-independent manifest,
    bounds, TCB, Lean proof file, and theorem checks.

    Never cache or share across separate verification invocations.
    """

    manifest_path: str
    manifest_hash: str
    manifest: dict[str, Any]
    bounds_manifest_hash: str
    bounds_path: str = ""
    repo_root: str | None = None
    computed_logic_hash: str | None = None
    computed_ext_hash: str | None = None
    file_hashes: Mapping[str, str] = dataclasses.field(
        default_factory=lambda: MappingProxyType({})
    )
    allow_missing_sources: bool = False
    has_physical_files: bool = True
    total_theorems: int = 0
    unconditional_proven_count: int = 0
    conjectural_count: int = 0
    proof_files_count: int = 0
    _ext_hash_checked: bool = dataclasses.field(
        default=False, repr=False, compare=False
    )
    _ext_hash_error: Exception | None = dataclasses.field(
        default=None, repr=False, compare=False
    )

    def __post_init__(self) -> None:
        if not isinstance(self.file_hashes, MappingProxyType):
            object.__setattr__(
                self, "file_hashes", MappingProxyType(dict(self.file_hashes))
            )

    def get_or_compute_extension_hash(self) -> tuple[str | None, Exception | None]:
        """Lazily computes and caches the GPU extension TCB hash once per run."""
        if not self._ext_hash_checked:
            if self.repo_root is not None:
                try:
                    ext_fn = resolve_cert_util_attr("hash_extension_tcb", None)
                    if ext_fn is None:
                        raise RuntimeError("hash_extension_tcb is not available")
                    ext_hash = ext_fn(self.repo_root)
                    object.__setattr__(self, "computed_ext_hash", ext_hash)
                except Exception as ext_e:
                    object.__setattr__(self, "_ext_hash_error", ext_e)
            object.__setattr__(self, "_ext_hash_checked", True)
        return self.computed_ext_hash, self._ext_hash_error


def load_theorem_registries(
    manifest_path: str | None = None,
) -> tuple[list[str], list[str]]:
    """
    Load audited core and conjectural theorem name lists from proof_manifest.json.

    Lean 4 compile-time tag attributes (`@[ualbf_core_theorem]` and
    `@[ualbf_conjectural_theorem]`) are the authoritative source of truth;
    `auditor.py` queries compiled `.olean` files directly when Lean is available
    and refreshes `proof_manifest.json`. Reading the manifest here keeps
    `cert_lib.schema.CORE_THEOREMS` and `CONJECTURAL_THEOREMS` fast and
    importable in Lean-less environments (e.g., `dashboard/rendering.py` and
    unit tests).
    """
    resolved_path = manifest_path or os.path.join(_PROJECT_ROOT, "proof_manifest.json")
    if not os.path.isfile(resolved_path):
        return [], []
    try:
        with open(resolved_path, encoding="utf-8") as fh:
            data = json.load(fh)
    except (OSError, json.JSONDecodeError):
        return [], []
    if not isinstance(data, dict):
        return [], []
    theorems = data.get("theorems")
    if not isinstance(theorems, list):
        return [], []

    core: list[str] = []
    conjectural: list[str] = []
    seen_core: set[str] = set()
    seen_conjectural: set[str] = set()
    for entry in theorems:
        if not isinstance(entry, dict):
            continue
        name = entry.get("name")
        status = entry.get("status")
        if not isinstance(name, str) or not name:
            continue
        if status == "conjectural":
            if name not in seen_conjectural:
                seen_conjectural.add(name)
                conjectural.append(name)
        elif status != "axiom" and name not in seen_core:
            seen_core.add(name)
            core.append(name)
    return core, conjectural


CORE_THEOREMS, CONJECTURAL_THEOREMS = load_theorem_registries()

# No Lean axioms are whitelisted: any `axiom` reached by a core theorem fails the audit.
ALLOWED_AXIOMS: set[str] = set()


def format_duration(seconds: float, style: str = "short") -> str:
    """Unified duration formatting helper."""
    if seconds < 0:
        return "—"

    d, h, m, s = time_utils.decompose_duration(seconds)
    total_hours = d * 24 + h

    if style == "short":
        if total_hours > 0:
            return f"{total_hours + m / 60.0:.1f}h"
        elif m > 0:
            return f"{m + s / 60.0:.1f}m"
        else:
            return f"{s}s"
    elif style == "full":
        return f"{total_hours} hours, {m} minutes, {s} seconds"
    return str(seconds)


def verify_manifest_chain(
    manifest: dict,
    manifest_path: str,
    bounds_path: str,
    precomputed_manifest_hash: str | None = None,
    manifest_data: dict | None = None,
    verify_bounds: bool = True,
) -> None:
    """
    Validates proof manifest hashes and bounds manifest hashes in a single call.

    Raises CertificateValidationError if any part of the chain of trust fails validation.
    """
    if (
        precomputed_manifest_hash is None or manifest_data is None
    ) and not os.path.exists(manifest_path):
        raise CertificateValidationError(
            f"Proof manifest '{manifest_path}' not found, cannot verify chain of trust."
        )

    computed_manifest_hash = (
        precomputed_manifest_hash
        if precomputed_manifest_hash is not None
        else hash_util.hash_file_bounded(manifest_path)
    )
    expected_manifest_hash = manifest.get("manifest_hash")
    if expected_manifest_hash and computed_manifest_hash != expected_manifest_hash:
        raise CertificateValidationError(
            f"Manifest hash mismatch!\nExpected: {expected_manifest_hash}\nGot:      {computed_manifest_hash}"
        )

    resolved_manifest_data = (
        manifest_data
        if manifest_data is not None
        else BoundedJSONLoader().load_file(manifest_path)
    )
    expected_bounds_hash = resolved_manifest_data.get("bounds_manifest_hash")
    if not expected_bounds_hash:
        raise CertificateValidationError(
            "Proof manifest does not contain bounds_manifest_hash"
        )

    if verify_bounds:
        if not os.path.exists(bounds_path):
            raise CertificateValidationError(
                f"Bounds manifest '{bounds_path}' not found but hash is specified in proof manifest."
            )

        computed_bounds_hash = hash_util.hash_file_bounded(bounds_path)
        if computed_bounds_hash != expected_bounds_hash:
            raise CertificateValidationError(
                f"Bounds manifest hash mismatch!\nExpected: {expected_bounds_hash}\nGot:      {computed_bounds_hash}"
            )


def compute_theorem_checksum(
    thm: dict,
    manifest_path: str | None = None,
    allow_missing_sources: bool = False,
    file_hash_cache: Mapping[str, str] | None = None,
) -> str | None:
    """
    Compute the checksum for a single theorem entry.
    Uses the physical file content hash bounded by size limits when the file exists.
    If file_hash_cache contains thm["file"], returns the cached digest without reading disk.
    If the physical proof file is missing, returns None unless metadata fallback
    is explicitly enabled via allow_missing_sources or UALBF_ALLOW_MISSING_SOURCES=1.
    """
    if file_hash_cache is not None and thm["file"] in file_hash_cache:
        return file_hash_cache[thm["file"]]

    file_path = os.path.join(_PROJECT_ROOT, "lean4-proofs", thm["file"])

    if not os.path.exists(file_path) and manifest_path:
        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        file_path = os.path.join(manifest_dir, "lean4-proofs", thm["file"])
        if not os.path.exists(file_path):
            file_path = os.path.join(manifest_dir, thm["file"])

    if not os.path.exists(file_path):
        file_path = os.path.join("lean4-proofs", thm["file"])

    if os.path.exists(file_path):
        return hash_util.hash_file_bounded(file_path)

    explicit_fallback = allow_missing_sources or env_util.get_env_var(
        "UALBF_ALLOW_MISSING_SOURCES", False
    )
    if explicit_fallback:
        return hash_util.hash_theorem_metadata(thm["name"], thm["file"], thm["status"])
    return None


def verify_theorem_checksum(
    thm: dict,
    manifest_path: str | None = None,
    allow_missing_sources: bool = False,
    file_hash_cache: Mapping[str, str] | None = None,
) -> bool:
    """
    Compute and verify the checksum for a single theorem entry.
    The checksum is computed using the physical file content hash bounded by size limits.
    If the physical proof file is missing, returns False unless metadata fallback
    is explicitly enabled via allow_missing_sources parameter or UALBF_ALLOW_MISSING_SOURCES=1.
    """
    compute_fn = resolve_cert_util_attr(
        "compute_theorem_checksum", compute_theorem_checksum
    )
    computed = compute_fn(
        thm,
        manifest_path=manifest_path,
        allow_missing_sources=allow_missing_sources,
        file_hash_cache=file_hash_cache,
    )
    if computed is None:
        return False
    return computed == thm.get("checksum", "")
