import argparse
import collections
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from decimal import Decimal
from typing import Any

project_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if project_root not in sys.path:
    sys.path.insert(0, project_root)

import contextlib

import cert_util
import cli_util
import env_util


class IngestError(cli_util.CLIInputError):
    """Error raised when manifest, bounds, certificate, rendering, or compliance checks fail."""


def make_macro_name(s: str) -> str:
    # Replace digits and Lean identifier punctuation invalid in LaTeX macro names
    char_map = {
        "0": "Zero",
        "1": "One",
        "2": "Two",
        "3": "Three",
        "4": "Four",
        "5": "Five",
        "6": "Six",
        "7": "Seven",
        "8": "Eight",
        "9": "Nine",
        "?": "Opt",
        "'": "Prime",
        "!": "Bang",
    }
    for ch, word in char_map.items():
        s = s.replace(ch, word)
    parts = re.split(r"[^A-Za-z]+", s)
    res = "Hash"
    for p in parts:
        if not p:
            continue
        res += p[0].upper() + p[1:]
    return res


def _escape_latex(text: str) -> str:
    """Escape LaTeX special characters in plain-text certificate metadata."""
    replacements = {
        "\\": r"\textbackslash{}",
        "&": r"\&",
        "%": r"\%",
        "$": r"\$",
        "#": r"\#",
        "_": r"\_",
        "{": r"\{",
        "}": r"\}",
        "~": r"\textasciitilde{}",
        "^": r"\textasciicircum{}",
    }
    return "".join(replacements.get(ch, ch) for ch in text)


_LATEX_UNBREAKABLE_SEGMENT_LIMIT = 28
_CAMEL_CASE_BOUNDARY_RE = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])")


def _break_long_latex_segment(
    segment: str, limit: int = _LATEX_UNBREAKABLE_SEGMENT_LIMIT
) -> str:
    """Insert LaTeX \\allowbreak{} points into a single long identifier segment."""
    if len(segment) <= limit:
        return segment
    camel_parts = _CAMEL_CASE_BOUNDARY_RE.split(segment)
    chunked_parts: list[str] = []
    for part in camel_parts:
        if len(part) <= limit:
            chunked_parts.append(part)
        else:
            for idx in range(0, len(part), limit):
                chunked_parts.append(part[idx : idx + limit])
    return "\\allowbreak{}".join(chunked_parts)


def _format_theorem_name_latex(name: str) -> str:
    """Escape theorem name for LaTeX and allow clean line breaks after '.', '_', and long segments."""
    tokens = re.split(r"([._])", name)
    parts: list[str] = []
    for token in tokens:
        if token == "_":
            parts.append("\\_\\allowbreak{}")
        elif token == ".":
            parts.append(".\\allowbreak{}")
        elif token:
            parts.append(_break_long_latex_segment(token))
    return "".join(parts)


def _format_module_path_latex(mod_file: str, wrap_threshold: int = 40) -> str:
    """Escape Lean module path for LaTeX, adding break points when paths are long."""
    if len(mod_file) <= wrap_threshold:
        return mod_file.replace("_", "\\_")
    tokens = re.split(r"([/_])", mod_file)
    parts: list[str] = []
    for token in tokens:
        if token == "_":
            parts.append("\\_\\allowbreak{}")
        elif token == "/":
            parts.append("/\\allowbreak{}")
        elif token:
            parts.append(_break_long_latex_segment(token))
    return "".join(parts)


def _format_sha256_wrapped(checksum: str) -> str:
    """Split a 64-character SHA-256 hex digest into two 32-character monospace lines."""
    if len(checksum) == 64:
        return f"{checksum[:32]}\\newline {checksum[32:]}"
    return checksum


def _resolve_host_metadata(cert: dict, tel: dict) -> tuple[str, str]:
    """Extract certificate-sourced host hardware and memory metadata, escaped for LaTeX."""
    hw_raw = cert.get("hardware")
    hw_obj: dict = hw_raw if isinstance(hw_raw, dict) else {}
    raw_hardware = (
        cert.get("host_hardware")
        or tel.get("host_hardware")
        or hw_obj.get("host_hardware")
        or hw_obj.get("cpu")
    )
    raw_memory = (
        cert.get("host_memory")
        or tel.get("host_memory")
        or hw_obj.get("host_memory")
        or hw_obj.get("memory")
    )
    hardware = (
        _escape_latex(str(raw_hardware).strip())
        if isinstance(raw_hardware, str) and raw_hardware.strip()
        else "Not recorded in certificate"
    )
    memory = (
        _escape_latex(str(raw_memory).strip())
        if isinstance(raw_memory, str) and raw_memory.strip()
        else "Not recorded in certificate"
    )
    return hardware, memory


def check_deprecated_bypass() -> None:
    try:
        env_util.check_deprecated_env_vars()
    except (ValueError, OSError, json.JSONDecodeError) as exc:
        raise cli_util.CLIInputError(
            f"Error: Failed to check deprecated environment variables: {exc}",
            hint="Verify env_manifest.json and environment variable settings.",
        ) from exc


def _atomic_write_text(target_path: str, content: str) -> None:
    """Write text atomically to target_path via a same-directory temporary file."""
    abs_target = os.path.abspath(target_path)
    target_dir = os.path.dirname(abs_target) or "."
    tmp_path: str | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            dir=target_dir,
            prefix=f".{os.path.basename(abs_target)}.",
            suffix=".tmp",
            delete=False,
        ) as tmp_file:
            tmp_path = tmp_file.name
            tmp_file.write(content)
            tmp_file.flush()
        os.replace(tmp_path, abs_target)
        tmp_path = None
    finally:
        if tmp_path is not None:
            with contextlib.suppress(FileNotFoundError):
                os.unlink(tmp_path)


def _validate_rational_bound(obj: Any, label: str) -> tuple[int, int]:
    """Validate that a manifest rational bound has positive integer num and den."""
    if not isinstance(obj, dict):
        raise IngestError(
            f"Error: bounds_manifest.json field '{label}' must be a JSON object with 'num' and 'den'."
        )
    num = obj.get("num")
    den = obj.get("den")
    if (
        isinstance(num, bool)
        or not isinstance(num, int)
        or num <= 0
        or isinstance(den, bool)
        or not isinstance(den, int)
        or den <= 0
    ):
        raise IngestError(
            f"Error: bounds_manifest.json field '{label}' must define positive integers 'num' and 'den'."
        )
    return num, den


def _format_euler_ratio(num: int, den: int, decimals: int = 4) -> str:
    """Format an exact rational Euler ceiling as a fixed-decimal string."""
    return f"{Decimal(num) / Decimal(den):.{decimals}f}"


def _default_manifest_path() -> str:
    repo_root = os.path.dirname(project_root)
    unified = os.path.join(repo_root, "manifest.json")
    return unified


def load_bounds(bounds_path: str | None = None) -> dict:
    if bounds_path is None:
        unified = _default_manifest_path()
        legacy = os.path.join(project_root, "bounds_manifest.json")
        bounds_path = unified if os.path.exists(unified) else legacy
    if not os.path.exists(bounds_path):
        raise IngestError(f"Error: bounds manifest not found at {bounds_path}.")

    try:
        raw_bounds = cert_util.BoundedJSONLoader().load_file(bounds_path)
    except (
        cert_util.CertificateError,
        ValueError,
        json.JSONDecodeError,
        OSError,
    ) as e:
        raise IngestError(f"Error: {e}") from e

    if not isinstance(raw_bounds, dict):
        raise IngestError(
            f"Error: bounds manifest at {bounds_path} must be a JSON object."
        )

    if (
        "bounds" in raw_bounds
        and isinstance(raw_bounds["bounds"], dict)
        and "omega_bounds" not in raw_bounds
    ):
        bounds = raw_bounds["bounds"]
    else:
        bounds = raw_bounds

    # Enforce required keys
    required_keys = ["omega_bounds", "euler_ceiling", "search_bounds"]
    for k in required_keys:
        if k not in bounds:
            raise IngestError(
                f"Error: bounds_manifest.json missing required key '{k}'."
            )

    euler_ceiling = bounds["euler_ceiling"]
    _validate_rational_bound(euler_ceiling, "euler_ceiling")
    if "div_5_coprime_3" not in euler_ceiling:
        raise IngestError(
            "Error: bounds_manifest.json missing required key 'euler_ceiling.div_5_coprime_3'."
        )
    _validate_rational_bound(
        euler_ceiling["div_5_coprime_3"], "euler_ceiling.div_5_coprime_3"
    )
    if "div_3" not in euler_ceiling:
        raise IngestError(
            "Error: bounds_manifest.json missing required key 'euler_ceiling.div_3'."
        )
    _validate_rational_bound(euler_ceiling["div_3"], "euler_ceiling.div_3")

    return bounds


def check_manifest(manifest_path: str | None = None) -> tuple[dict, str]:
    if manifest_path is None:
        try:
            manifest_path = cli_util.get_env_var("UALBF_PROOF_MANIFEST")
        except cli_util.CLIInputError as e:
            raise IngestError(e.message, hint=e.hint) from e
    if not manifest_path or not os.path.exists(manifest_path):
        unified = _default_manifest_path()
        legacy = os.path.join(project_root, "proof_manifest.json")
        manifest_path = unified if os.path.exists(unified) else legacy
    if not os.path.exists(manifest_path):
        raise IngestError(f"Error: Proof manifest '{manifest_path}' not found.")

    try:
        manifest_data_macros = cert_util.BoundedJSONLoader().load_file(manifest_path)
    except (
        cert_util.CertificateError,
        ValueError,
        json.JSONDecodeError,
        OSError,
    ) as e:
        raise IngestError(f"Error: {e}") from e

    if not isinstance(manifest_data_macros, dict):
        raise IngestError(
            f"Error: Proof manifest '{manifest_path}' must be a JSON object."
        )

    # Enforce top-level manifest status gate
    if manifest_data_macros.get("status") in ["unverified", "error", "failed"]:
        raise IngestError(
            f"Error: Proof manifest status is '{manifest_data_macros.get('status')}'. Build halted."
        )

    theorems = manifest_data_macros.get("theorems", [])
    if not isinstance(theorems, list):
        raise IngestError(
            f"Error: Proof manifest '{manifest_path}' field 'theorems' must be a list."
        )

    allowed_axioms = cert_util.ALLOWED_AXIOMS
    # Enforce theorem status gate
    unproven_theorems = []
    for idx, thm in enumerate(theorems):
        if not isinstance(thm, dict):
            raise IngestError(
                f"Error: Proof manifest theorem entry #{idx} must be a JSON object."
            )
        thm_name = thm.get("name", "unknown")
        status = str(thm.get("status", "")).strip().lower()
        if status == "conjectural":
            hyp = thm.get("hypothesis_dependency")
            if not hyp or not str(hyp).strip():
                unproven_theorems.append(
                    (thm_name, "conjectural without hypothesis_dependency")
                )
        elif status not in ("proven", "verified") and not (
            status == "axiom" and thm_name in allowed_axioms
        ):
            unproven_theorems.append((thm_name, thm.get("status", "missing")))

    if unproven_theorems:
        lines = [
            f"Error: Theorem '{thm_name}' is unproven (status: '{status}')."
            for thm_name, status in unproven_theorems
        ]
        raise IngestError("\n".join(lines))

    macro_to_sources = collections.defaultdict(list)

    for idx, thm in enumerate(theorems):
        if "name" not in thm or not isinstance(thm["name"], str):
            raise IngestError(
                f"Error: Proof manifest theorem entry #{idx} is missing required string key 'name'."
            )
        thm_name = thm["name"]
        macro = make_macro_name(thm_name)
        macro_to_sources[macro].append(thm_name)
        wrapped_macro = f"{macro}Wrapped"
        macro_to_sources[wrapped_macro].append(f"{thm_name} (Wrapped)")
        status_macro = f"{macro}Status"
        macro_to_sources[status_macro].append(f"{thm_name} (Status)")

    collisions = {
        macro: sources
        for macro, sources in macro_to_sources.items()
        if len(sources) > 1
    }
    if collisions:
        lines = [
            f"Error: Duplicate LaTeX macro name '\\{macro}' generated from sources: {', '.join(sources)}"
            for macro, sources in collisions.items()
        ]
        raise IngestError("\n".join(lines))

    return manifest_data_macros, manifest_path


def _extract_bound_int(mapping: dict, key: str, default: int = 0) -> int:
    """Extract an integer bound from search_bounds (supporting {'value': int} or int)."""
    raw = mapping.get(key, default)
    if isinstance(raw, dict):
        raw = raw.get("value", default)
    if isinstance(raw, bool) or not isinstance(raw, int):
        return default
    return raw


def _compute_sieve_macros(bounds: dict) -> tuple[int, int, str]:
    """Derive (prefix_stop_threshold, effective_sieve_limit, sieve_limit_mode) from bounds_manifest.json.

    Matches rust-engine/src/sieve.rs::compute_effective_sieve_limit.
    """
    sb = bounds.get("search_bounds", {})
    if not isinstance(sb, dict):
        return 0, 0, "dynamic"

    configured_limit = _extract_bound_int(sb, "sieve_limit", 0)
    max_exponent = _extract_bound_int(sb, "max_exponent", 0)
    prefix_stop_threshold = _extract_bound_int(sb, "prefix_stop_threshold", 0)
    target_max_log10 = _extract_bound_int(sb, "target_max_log10", 0)

    if configured_limit == 0 and max_exponent == 0:
        sieve_mode = "dynamic"
    elif configured_limit > 0 and max_exponent > 0:
        sieve_mode = "static"
    else:
        sieve_mode = "hybrid"

    if configured_limit > 0:
        effective_limit = configured_limit
    else:
        target_bound = 10**target_max_log10 if target_max_log10 > 0 else 0
        if prefix_stop_threshold > 0 and target_bound > 0:
            effective_bound = min(prefix_stop_threshold, target_bound)
        else:
            effective_bound = prefix_stop_threshold or target_bound
        effective_limit = (
            max(math.isqrt(effective_bound), 3) if effective_bound > 0 else 0
        )

    return prefix_stop_threshold, effective_limit, sieve_mode


def write_telemetry_tex(
    cert_path: str | None = None,
    manifest_path: str | None = None,
    bounds_path: str | None = None,
    output_dir: str | None = None,
    publication_mode: bool = False,
) -> None:
    if bounds_path is None:
        unified = _default_manifest_path()
        legacy = os.path.join(project_root, "bounds_manifest.json")
        bounds_path = unified if os.path.exists(unified) else legacy
    bounds = load_bounds(bounds_path)
    manifest_data_macros, manifest_path = check_manifest(manifest_path)

    if cert_path is None:
        try:
            cert_path = cli_util.get_env_var("UALBF_CERT_PATH")
        except cli_util.CLIInputError as e:
            raise IngestError(e.message, hint=e.hint) from e

    if not cert_path and not publication_mode:
        local_cert = (
            os.path.join(output_dir, "formal_certificate.json")
            if output_dir
            else "formal_certificate.json"
        )
        engine_cert = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "rust-engine",
            "formal_certificate.json",
        )
        if os.path.exists(local_cert):
            cert_path = local_cert
        elif os.path.exists(engine_cert):
            cert_path = engine_cert
        else:
            raise IngestError(
                "Error: UALBF_CERT_PATH environment variable is required or formal_certificate.json not found.",
                hint="Pass --cert <path> or set UALBF_CERT_PATH to a valid formal certificate JSON file.",
            )

    if cert_path and not os.path.exists(cert_path):
        raise IngestError(f"Error: {cert_path} not found.")

    telemetry_tex_path = (
        os.path.join(output_dir, "telemetry.tex") if output_dir else "telemetry.tex"
    )
    verif_tex_path = (
        os.path.join(output_dir, "verification_manifest.tex")
        if output_dir
        else "verification_manifest.tex"
    )

    existing_commit_hash = None
    if os.path.exists(telemetry_tex_path):
        try:
            with open(telemetry_tex_path, encoding="utf-8") as tf:
                for line in tf:
                    m = re.match(
                        r"\\newcommand\{\\TelemetryCommitHash\}\{(.+?)\}",
                        line.strip(),
                    )
                    if m:
                        existing_commit_hash = m.group(1)
                        break
        except Exception:
            pass

    try:
        active_commit = subprocess.check_output(
            ["git", "rev-parse", "HEAD"],
            cwd=project_root,
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
    except (subprocess.SubprocessError, OSError):
        active_commit = ""

    # Phase 1: Validate certificate (when supplied) and manifest chain of trust before touching disk.
    cert: dict | None = None
    tel: dict | None = None
    if cert_path:
        try:
            cert_util.validate_file_size(cert_path)
            os.environ["UALBF_PROOF_MANIFEST"] = os.path.abspath(manifest_path)
            trusted_key = cli_util.get_env_var("UALBF_TRUSTED_PUBLIC_KEY")
            if not trusted_key:
                raw_cert = cli_util.load_json_file(
                    cert_path, description="certificate", require_object=True
                )
                trusted_key = raw_cert.get("public_key")
            cert = cert_util.load_and_validate_cert(
                cert_path, trusted_public_key=trusted_key
            )
        except cli_util.CLIInputError as e:
            raise IngestError(e.message, hint=e.hint) from e
        except (
            cert_util.CertificateError,
            ImportError,
            ValueError,
            KeyError,
            json.JSONDecodeError,
            OSError,
        ) as e:
            raise IngestError(
                f"Error: {e}",
                hint="Verify the certificate JSON, Ed25519 signature, and UALBF_TRUSTED_PUBLIC_KEY.",
            ) from e

        if not isinstance(cert, dict) or not isinstance(cert.get("telemetry"), dict):
            raise IngestError(
                "Error: Certificate is missing a valid 'telemetry' JSON object."
            )

        if "manifest_hash" not in cert or not isinstance(cert["manifest_hash"], str):
            raise IngestError(
                "Error: Certificate is missing required string field 'manifest_hash'."
            )

        tel = cert["telemetry"]

        if publication_mode and (
            cert.get("is_synthetic") is True or tel.get("is_synthetic") is True
        ):
            raise IngestError(
                "Error: Synthetic test certificates (is_synthetic=true) cannot be published in publication mode.",
                hint=(
                    "Omit --cert / UALBF_CERT_PATH for a manifest-only publication build, "
                    "or provide a real signed run certificate."
                ),
            )

        cert_commit = cert.get("commit_hash", "")
        if (
            cert_commit
            and cert_commit != "unknown"
            and active_commit
            and cert_commit != active_commit
        ):
            raise IngestError(
                f"Error: Certificate commit hash '{cert_commit}' does not match active build commit '{active_commit}'.",
                hint="Regenerate the certificate from the current commit before ingesting telemetry.",
            )

        cert_ts = cert.get("timestamp")
        if cert_ts is None:
            cert_ts = tel.get("timestamp")
        if cert_ts is not None:
            if not isinstance(cert_ts, (int, float)) or isinstance(cert_ts, bool):
                raise IngestError(
                    f"Error: Certificate timestamp must be numeric, got {type(cert_ts).__name__}."
                )
            if cert_ts > time.time() + 300:
                raise IngestError("Error: Certificate timestamp is in the future.")

        # Requirement 4: Explicit validation errors for missing required fields
        required_tel_keys = [
            "phase1_execution_time_ms",
            "phase2_execution_time_ms",
            "total_branches_searched",
            "abundance_pruned",
            "raycast_pruned",
            "target_min_log10",
            "target_max_log10",
        ]
        for k in required_tel_keys:
            if k not in tel:
                raise IngestError(f"Error: Required telemetry field '{k}' is missing.")

        bounds_exceeded = tel.get("bounds_exceeded", False)
        if bounds_exceeded:
            raise IngestError(
                "Error: bounds_exceeded is true; search space boundaries were exceeded during telemetry capture."
            )

        math_interruptions = tel.get("math_interruptions", 0)
        if math_interruptions > 0:
            raise IngestError(
                f"Error: Telemetry reported math_interruptions={math_interruptions}. Search is incomplete."
            )

        # Enforce recursive chain of trust before rendering or touching disk
        try:
            cert_util.verify_manifest_chain(cert, manifest_path, bounds_path)
        except (cert_util.CertificateError, ValueError, KeyError, OSError) as e:
            raise IngestError(
                f"Error: {e}",
                hint="Re-run the engine or auditor so certificate, proof_manifest.json, and bounds_manifest.json hashes match.",
            ) from e
    else:
        # Manifest-only publication mode: still enforce proof_manifest <-> bounds_manifest hash chain.
        try:
            cert_util.verify_manifest_chain({}, manifest_path, bounds_path)
        except (cert_util.CertificateError, ValueError, KeyError, OSError) as e:
            raise IngestError(
                f"Error: {e}",
                hint="Re-run auditor.py so proof_manifest.json and bounds_manifest.json hashes match.",
            ) from e

    # Phase 2: Render complete telemetry.tex and verification_manifest.tex in memory.
    try:
        ps_bound = (
            bounds["omega_bounds"]["prasad_sunitha"]["proof_bound"]
            + bounds["omega_bounds"]["prasad_sunitha"]["engine_justified_gap"]
        )
        hagis1982 = (
            bounds["omega_bounds"]["hagis1982"]["proof_bound"]
            + bounds["omega_bounds"]["hagis1982"]["engine_justified_gap"]
        )

        telemetry_lines: list[str] = ["\\newif\\ifTelemetryAvailable\n"]

        if cert is not None and tel is not None:
            time_ms = tel["phase2_execution_time_ms"]
            branches = tel["total_branches_searched"]

            # Requirement 1: Default to zero instead of branches
            pruned = tel.get("abundance_pruned", 0)
            raycast = tel.get("raycast_pruned", 0)
            total_pruned = pruned + raycast
            if total_pruned > 0:
                abundance_pct = (pruned / total_pruned) * 100.0
                raycast_pct = (raycast / total_pruned) * 100.0
            else:
                abundance_pct = 100.0
                raycast_pct = 0.0

            nodes_per_sec = branches / (time_ms / 1000.0) if time_ms > 0 else 0

            p1_time = tel.get("phase1_execution_time_ms", 0)
            total_time = tel.get("total_execution_time_ms", p1_time + time_ms)
            p1_pruned = tel.get("phase1_pruned", 0)

            max_log = tel["target_max_log10"]
            min_log = tel["target_min_log10"]

            commit_hash_val = (
                existing_commit_hash
                if existing_commit_hash
                else cert.get("commit_hash", "unknown")
            )
            host_hardware, host_memory = _resolve_host_metadata(cert, tel)

            telemetry_lines.extend(
                [
                    "\\TelemetryAvailabletrue\n",
                    f"\\newcommand{{\\TelemetryHostHardware}}{{{host_hardware}}}\n",
                    f"\\newcommand{{\\TelemetryHostMemory}}{{{host_memory}}}\n",
                    f"\\newcommand{{\\TelemetryPhaseTwoTime}}{{{time_ms / 1000:.2f}}}\n",
                    f"\\newcommand{{\\TelemetryPhaseTwoBranches}}{{{branches:,}}}\n",
                    f"\\newcommand{{\\TelemetryPruned}}{{{total_pruned:,}}}\n",
                    f"\\newcommand{{\\TelemetryMaxLog}}{{{max_log}}}\n",
                    f"\\newcommand{{\\TelemetryMinLog}}{{{min_log}}}\n",
                    f"\\newcommand{{\\TelemetryCertHash}}{{{cert['manifest_hash'][:12]}}}\n",
                    f"\\newcommand{{\\TelemetryPhaseOnePruned}}{{{p1_pruned:,}}}\n",
                    f"\\newcommand{{\\TelemetryTotalTime}}{{{cert_util.format_duration(total_time / 1000.0, style='full')}}}\n",
                    f"\\newcommand{{\\TelemetryPhaseOneTime}}{{{cert_util.format_duration(p1_time / 1000.0, style='full')}}}\n",
                    f"\\newcommand{{\\TelemetryNodesPerSec}}{{{int(nodes_per_sec):,}}}\n",
                    f"\\newcommand{{\\TelemetryAbundancePct}}{{{abundance_pct:.1f}}}\n",
                    f"\\newcommand{{\\TelemetryRaycastPct}}{{{raycast_pct:.1f}}}\n",
                    f"\\newcommand{{\\TelemetryEngineVersion}}{{{cert.get('engine_version', 'unknown')}}}\n",
                    f"\\newcommand{{\\TelemetryCommitHash}}{{{commit_hash_val}}}\n",
                    "\\newcommand{\\TelemetryBoundsEnforced}{True}\n",
                    f"\\newcommand{{\\TelemetryHagisBaselineMinPrimeFactors}}{{{hagis1982}}}\n",
                    f"\\newcommand{{\\TelemetryPrasadSunithaBound}}{{{ps_bound}}}\n",
                ]
            )
        else:
            sb = bounds.get("search_bounds", {})
            min_log = _extract_bound_int(sb, "target_min_log10", 37)
            max_log = _extract_bound_int(sb, "target_max_log10", 43)
            commit_hash_val = (
                existing_commit_hash
                if existing_commit_hash
                else (active_commit or "unknown")
            )
            telemetry_lines.extend(
                [
                    "\\TelemetryAvailablefalse\n",
                    f"\\newcommand{{\\TelemetryMaxLog}}{{{max_log}}}\n",
                    f"\\newcommand{{\\TelemetryMinLog}}{{{min_log}}}\n",
                    f"\\newcommand{{\\TelemetryCommitHash}}{{{commit_hash_val}}}\n",
                    "\\newcommand{\\TelemetryBoundsEnforced}{True}\n",
                    f"\\newcommand{{\\TelemetryHagisBaselineMinPrimeFactors}}{{{hagis1982}}}\n",
                    f"\\newcommand{{\\TelemetryPrasadSunithaBound}}{{{ps_bound}}}\n",
                ]
            )

        verified_bounds = bounds.get("verified_bounds", {})
        highest_verified_log10 = verified_bounds.get("highest_verified_log10")
        highest_verified_str = (
            str(highest_verified_log10)
            if highest_verified_log10 is not None
            else "pending"
        )
        if isinstance(highest_verified_log10, int) and not isinstance(
            highest_verified_log10, bool
        ):
            highest_verified_display = f"$10^{{{highest_verified_log10}}}$"
        else:
            highest_verified_display = "none (pending milestone verification)"
        milestones = verified_bounds.get("milestones", [])
        m1 = milestones[0] if len(milestones) > 0 else {}
        m2 = milestones[1] if len(milestones) > 1 else {}
        telemetry_lines.extend(
            [
                f"\\newcommand{{\\VerifiedBoundHighestLog}}{{{highest_verified_str}}}\n",
                f"\\newcommand{{\\VerifiedBoundHighestDisplay}}{{{highest_verified_display}}}\n",
                f"\\newcommand{{\\VerifiedMilestoneOneLog}}{{{m1.get('target_log10', 35)}}}\n",
                f"\\newcommand{{\\VerifiedMilestoneOneStatus}}{{{m1.get('status', 'pending')}}}\n",
                f"\\newcommand{{\\VerifiedMilestoneTwoLog}}{{{m2.get('target_log10', 45)}}}\n",
                f"\\newcommand{{\\VerifiedMilestoneTwoStatus}}{{{m2.get('status', 'pending')}}}\n",
            ]
        )

        all_thms = manifest_data_macros.get("theorems", [])
        proven_thms = [
            t
            for t in all_thms
            if str(t.get("status", "")).strip().lower() in ("proven", "verified")
        ]
        conjectural_thms = [
            t
            for t in all_thms
            if str(t.get("status", "")).strip().lower() == "conjectural"
        ]
        other_thms = [
            t
            for t in all_thms
            if str(t.get("status", "")).strip().lower()
            not in ("proven", "verified", "conjectural")
        ]

        module_counts: dict[str, dict[str, int]] = {}
        for thm in all_thms:
            mod_file = thm.get("file")
            if isinstance(mod_file, str) and mod_file.strip():
                mod_key = mod_file.strip()
                if mod_key not in module_counts:
                    module_counts[mod_key] = {"proven": 0, "conjectural": 0, "other": 0}
                st = str(thm.get("status", "")).strip().lower()
                if st in ("proven", "verified"):
                    module_counts[mod_key]["proven"] += 1
                elif st == "conjectural":
                    module_counts[mod_key]["conjectural"] += 1
                else:
                    module_counts[mod_key]["other"] += 1

        prefix_stop_threshold, effective_sieve_limit, sieve_limit_mode = (
            _compute_sieve_macros(bounds)
        )
        euler_ceiling = bounds["euler_ceiling"]
        euler_num, euler_den = _validate_rational_bound(euler_ceiling, "euler_ceiling")
        euler_div3_num, euler_div3_den = _validate_rational_bound(
            euler_ceiling["div_3"], "euler_ceiling.div_3"
        )
        euler_ratio = _format_euler_ratio(euler_num, euler_den)
        euler_div3_ratio = _format_euler_ratio(euler_div3_num, euler_div3_den)
        telemetry_lines.extend(
            [
                f"\\newcommand{{\\ManifestPrefixStopThreshold}}{{{prefix_stop_threshold:,}}}\n",
                f"\\newcommand{{\\ManifestEffectiveSieveLimit}}{{{effective_sieve_limit:,}}}\n",
                f"\\newcommand{{\\ManifestSieveLimitMode}}{{{sieve_limit_mode}}}\n",
                f"\\newcommand{{\\ManifestEulerCeilingNum}}{{{euler_num}}}\n",
                f"\\newcommand{{\\ManifestEulerCeilingDen}}{{{euler_den}}}\n",
                f"\\newcommand{{\\ManifestEulerCeilingRatio}}{{{euler_ratio}}}\n",
                f"\\newcommand{{\\ManifestEulerCeilingDivThreeNum}}{{{euler_div3_num}}}\n",
                f"\\newcommand{{\\ManifestEulerCeilingDivThreeDen}}{{{euler_div3_den}}}\n",
                f"\\newcommand{{\\ManifestEulerCeilingDivThreeRatio}}{{{euler_div3_ratio}}}\n",
                f"\\newcommand{{\\ManifestProvenTheoremCount}}{{{len(proven_thms)}}}\n",
                f"\\newcommand{{\\ManifestConjecturalTheoremCount}}{{{len(conjectural_thms)}}}\n",
                f"\\newcommand{{\\ManifestModuleCount}}{{{len(module_counts)}}}\n",
            ]
        )

        for thm in all_thms:
            name = thm["name"]
            status = thm["status"]
            checksum = thm["checksum"]
            macro_name = make_macro_name(name)
            telemetry_lines.append(f"\\newcommand{{\\{macro_name}}}{{{checksum}}}\n")
            telemetry_lines.append(
                f"\\newcommand{{\\{macro_name}Wrapped}}{{{_format_sha256_wrapped(checksum)}}}\n"
            )
            telemetry_lines.append(
                f"\\newcommand{{\\{macro_name}Status}}{{{status}}}\n"
            )

        verif_lines: list[str] = []
        if module_counts:
            verif_lines.extend(
                [
                    "{\\footnotesize\n",
                    "\\begin{longtable}{|>{\\raggedright\\arraybackslash}p{\\dimexpr0.66\\textwidth-2\\tabcolsep-1.5\\arrayrulewidth\\relax}|>{\\raggedleft\\arraybackslash}p{\\dimexpr0.14\\textwidth-2\\tabcolsep-1.25\\arrayrulewidth\\relax}|>{\\raggedleft\\arraybackslash}p{\\dimexpr0.20\\textwidth-2\\tabcolsep-1.25\\arrayrulewidth\\relax}|}\n",
                    "\\caption{Module-level Lean~4 theorem coverage synchronized with \\texttt{proof\\_manifest.json}.}\\label{tab:module_manifest} \\\\\n",
                    "\\hline\n",
                    "\\textbf{Lean~4 Module} & \\textbf{Proven} & \\textbf{Conjectural} \\\\\n",
                    "\\hline\n",
                    "\\endfirsthead\n",
                    "\\multicolumn{3}{c}{\\tablename\\ \\thetable{} -- continued from previous page} \\\\\n",
                    "\\hline\n",
                    "\\textbf{Lean~4 Module} & \\textbf{Proven} & \\textbf{Conjectural} \\\\\n",
                    "\\hline\n",
                    "\\endhead\n",
                    "\\hline\n",
                    "\\multicolumn{3}{|r|}{\\footnotesize\\textit{Continued on next page}} \\\\\n",
                    "\\hline\n",
                    "\\endfoot\n",
                    "\\hline\n",
                    "\\endlastfoot\n",
                ]
            )
            for mod_file in sorted(module_counts):
                mod_escaped = _format_module_path_latex(mod_file)
                counts = module_counts[mod_file]
                verif_lines.append(
                    f"\\texttt{{{mod_escaped}}} & {counts['proven']} & {counts['conjectural']} \\\\\n"
                )
            verif_lines.extend(
                [
                    "\\hline\n",
                    f"\\textbf{{Total ({len(module_counts)} modules)}} & \\textbf{{{len(proven_thms)}}} & \\textbf{{{len(conjectural_thms)}}} \\\\\n",
                    "\\end{longtable}\n",
                    "}\n\n",
                ]
            )

        verif_lines.extend(
            [
                "\\begin{longtable}{|>{\\raggedright\\arraybackslash\\footnotesize\\ttfamily}p{\\dimexpr0.51\\textwidth-2\\tabcolsep-1.5\\arrayrulewidth\\relax}|>{\\raggedright\\arraybackslash\\scriptsize\\ttfamily}p{\\dimexpr0.49\\textwidth-2\\tabcolsep-1.5\\arrayrulewidth\\relax}|}\n",
                "\\caption{Cryptographic manifest of formally verified components.}\\label{tab:verification_manifest} \\\\\n",
                "\\hline\n",
                "{\\normalfont\\small\\bfseries Component} & {\\normalfont\\small\\bfseries SHA-256 Certificate} \\\\\n",
                "\\hline\n",
                "\\endfirsthead\n",
                "\\multicolumn{2}{c}{\\tablename\\ \\thetable{} -- continued from previous page} \\\\\n",
                "\\hline\n",
                "{\\normalfont\\small\\bfseries Component} & {\\normalfont\\small\\bfseries SHA-256 Certificate} \\\\\n",
                "\\hline\n",
                "\\endhead\n",
                "\\hline\n",
                "\\multicolumn{2}{|r|}{\\footnotesize\\textit{Continued on next page}} \\\\\n",
                "\\hline\n",
                "\\endfoot\n",
                "\\hline\n",
                "\\endlastfoot\n",
            ]
        )

        if proven_thms or other_thms:
            verif_lines.append("\\multicolumn{2}{|c|}{\\textbf{Lean Theorems}} \\\\\n")
            verif_lines.append("\\hline\n")
            for thm in proven_thms + other_thms:
                name_formatted = _format_theorem_name_latex(thm["name"])
                macro_name = make_macro_name(thm["name"])
                verif_lines.append(f"{name_formatted} & \\{macro_name}Wrapped \\\\\n")
            verif_lines.append("\\hline\n")

        if conjectural_thms:
            verif_lines.append(
                "\\multicolumn{2}{|c|}{\\textbf{Conjectural Lean Theorems}} \\\\\n"
            )
            verif_lines.append("\\hline\n")
            for thm in conjectural_thms:
                name_formatted = _format_theorem_name_latex(thm["name"])
                macro_name = make_macro_name(thm["name"])
                verif_lines.append(f"{name_formatted} & \\{macro_name}Wrapped \\\\\n")
            verif_lines.append("\\hline\n")

        verif_lines.append("\\end{longtable}\n")

        telemetry_content = "".join(telemetry_lines)
        verif_content = "".join(verif_lines)
    except (KeyError, TypeError, ValueError) as e:
        raise IngestError(
            f"Error: Failed to render LaTeX telemetry from manifest/certificate data: {e}"
        ) from e

    # Phase 3: Atomically commit both rendered files to disk.
    try:
        _atomic_write_text(telemetry_tex_path, telemetry_content)
        _atomic_write_text(verif_tex_path, verif_content)
    except OSError as e:
        raise IngestError(f"Error: Failed to write LaTeX telemetry outputs: {e}") from e


def strip_latex_comment(line: str) -> str:
    r"""Strip LaTeX comments (% ...) while preserving escaped percent signs (\%)."""
    idx = 0
    while True:
        pos = line.find("%", idx)
        if pos == -1:
            return line
        if pos > 0 and line[pos - 1] == "\\":
            idx = pos + 1
            continue
        return line[:pos]


REMOVED_ARCHITECTURE_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("Rns512", re.compile(r"\bRns512\b")),
    ("RNS512", re.compile(r"\bRNS512\b")),
    ("Apple Metal", re.compile(r"\bApple\s+Metal\b")),
    ("Montgomery", re.compile(r"\bMontgomery\b")),
    (
        "ualbf_check_cdg_forced_kill",
        re.compile(
            r"(?<![A-Za-z0-9_])ualbf(?:\\_|_)(?:\\allowbreak\{\})?check(?:\\_|_)(?:\\allowbreak\{\})?cdg(?:\\_|_)(?:\\allowbreak\{\})?forced(?:\\_|_)(?:\\allowbreak\{\})?kill\b"
        ),
    ),
    (
        "check_cdg_forced_kill",
        re.compile(
            r"(?<![A-Za-z0-9_])check(?:\\_|_)(?:\\allowbreak\{\})?cdg(?:\\_|_)(?:\\allowbreak\{\})?forced(?:\\_|_)(?:\\allowbreak\{\})?kill\b"
        ),
    ),
    (
        "CDG forced-cascade",
        re.compile(r"\bCDG\s+(?:``|\"|')?forced[- ]cascade\b", re.IGNORECASE),
    ),
    (
        "cdg_forced_cascade",
        re.compile(
            r"(?<![A-Za-z0-9_])cdg(?:\\_|_)(?:\\allowbreak\{\})?forced(?:\\_|_)(?:\\allowbreak\{\})?cascade\b",
            re.IGNORECASE,
        ),
    ),
]

LEGACY_SIEVE_BOUND_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("250,000", re.compile(r"(?<![0-9])250(?:\{,\}|,)000(?![0-9])")),
    ("2e \\le 8", re.compile(r"2e\s*\\le\s*8(?![0-9])")),
    (
        "2e \\in \\{2, 4, 6, 8\\}",
        re.compile(r"2e\s*\\in\s*\\\{\s*2\s*,\s*4\s*,\s*6\s*,\s*8\s*\\\}"),
    ),
]

STALE_EULER_CEILING_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("2.0442", re.compile(r"(?<![0-9.])2\.0442(?![0-9])")),
    ("1.022", re.compile(r"(?<![0-9.])1\.022(?![0-9])")),
]

HISTORICAL_CITATION_DIRECTIVE = "allow-historical-citation"


def check_manuscript_compliance(
    base_dir: str | None = None,
    telemetry_tex_path: str | None = None,
    bounds_path: str | None = None,
    raise_on_error: bool = True,
) -> bool:
    if base_dir is None:
        base_dir = os.path.dirname(os.path.abspath(__file__))
    if telemetry_tex_path is None:
        telemetry_tex_path = (
            os.path.join(base_dir, "telemetry.tex")
            if os.path.exists(os.path.join(base_dir, "telemetry.tex"))
            else "telemetry.tex"
        )
    if bounds_path is None:
        unified = _default_manifest_path()
        legacy = os.path.join(project_root, "bounds_manifest.json")
        bounds_path = unified if os.path.exists(unified) else legacy

    target_exponent_bounds = set()
    hardcoded_euler_values: set[str] = set()
    dynamic_sieve_mode = False
    if os.path.exists(bounds_path):
        try:
            bdata = cert_util.BoundedJSONLoader().load_file(bounds_path)
            if (
                isinstance(bdata, dict)
                and isinstance(bdata.get("bounds"), dict)
                and "search_bounds" not in bdata
            ):
                bdata = bdata["bounds"]
            sb = bdata.get("search_bounds", {})
            if isinstance(sb, dict):
                has_sieve_cfg = "sieve_limit" in sb or "max_exponent" in sb
                if has_sieve_cfg:
                    sieve_lim = _extract_bound_int(sb, "sieve_limit", 0)
                    max_exp = _extract_bound_int(sb, "max_exponent", 0)
                    dynamic_sieve_mode = sieve_lim == 0 or max_exp == 0
                for k, v in sb.items():
                    if "log10" in k:
                        if isinstance(v, dict) and "value" in v:
                            target_exponent_bounds.add(str(v["value"]))
                        elif isinstance(v, (int, str)):
                            target_exponent_bounds.add(str(v))
            cb = bdata.get("conjectural_bounds", {})
            for k, v in cb.items():
                if "log10" in k:
                    if isinstance(v, dict) and "value" in v:
                        target_exponent_bounds.add(str(v["value"]))
                    elif isinstance(v, (int, str)):
                        target_exponent_bounds.add(str(v))
            ec = bdata.get("euler_ceiling")
            if isinstance(ec, dict):
                for entry in (ec, ec.get("div_3"), ec.get("div_5_coprime_3")):
                    if not isinstance(entry, dict):
                        continue
                    e_num = entry.get("num")
                    e_den = entry.get("den")
                    if (
                        isinstance(e_num, int)
                        and not isinstance(e_num, bool)
                        and e_num > 0
                        and isinstance(e_den, int)
                        and not isinstance(e_den, bool)
                        and e_den > 0
                    ):
                        hardcoded_euler_values.add(_format_euler_ratio(e_num, e_den))
                        if len(str(e_num)) >= 4:
                            hardcoded_euler_values.add(str(e_num))
        except Exception:
            pass

    telemetry_metrics = {}
    if os.path.exists(telemetry_tex_path):
        with open(telemetry_tex_path, encoding="utf-8") as tf:
            for line in tf:
                m = re.match(
                    r"\\newcommand\{\\Telemetry([A-Za-z0-9_]+)\}\{(.+?)\}", line.strip()
                )
                if m:
                    suffix, val = m.groups()
                    telemetry_metrics[suffix] = val
                    if "Log" in suffix and val.strip().isdigit():
                        target_exponent_bounds.add(val.strip())

    forbidden_hardcoded_values = set()
    for v in telemetry_metrics.values():
        v = v.strip()
        if len(v) > 3 and re.search(r"[0-9]", v):
            forbidden_hardcoded_values.add(v)
        if "," in v:
            forbidden_hardcoded_values.add(v)

    errors: list[str] = []
    for root_dir, _dirs, files in os.walk(base_dir):
        for file in sorted(files):
            if file.endswith(".tex") and file not in [
                "telemetry.tex",
                "verification_manifest.tex",
                "results_narrative.tex",
            ]:
                file_path = os.path.join(root_dir, file)
                rel_file_path = (
                    os.path.relpath(file_path, base_dir) if base_dir else file
                )
                with open(file_path, encoding="utf-8") as tf:
                    lines_tf = tf.readlines()
                in_historical_note = False
                for line_no, linetf in enumerate(lines_tf, 1):
                    code_line = strip_latex_comment(linetf)
                    if re.search(r"\\begin\{historicalnote\}", code_line):
                        in_historical_note = True
                    if re.search(r"\\end\{historicalnote\}", code_line):
                        in_historical_note = False
                        continue
                    if not code_line.strip():
                        continue

                    allow_historical = (
                        in_historical_note or HISTORICAL_CITATION_DIRECTIVE in linetf
                    )

                    # Requirement 3: Reject manual inline definitions or redefinitions
                    for m in re.finditer(
                        r"\\(?:newcommand|def|renewcommand|providecommand)\s*\{?\\(?:Claimed|Telemetry|Manifest)[A-Za-z0-9_]+\}?",
                        code_line,
                    ):
                        errors.append(
                            f"Error in {rel_file_path}:{line_no}: Manual definition of verification macros is strictly excluded. Found: {m.group(0)}"
                        )

                    # Requirement 2: Detect hardcoded exponent bound literals (e.g. 10^{40}, 10^{43})
                    for m in re.finditer(r"10\^\{?(\d+)\}?", code_line):
                        exp_val = m.group(1)
                        if exp_val in target_exponent_bounds:
                            errors.append(
                                f"Error in {rel_file_path}:{line_no}: Hardcoded scientific metric '10^{exp_val}' detected. Use '\\TelemetryMaxLog' or '\\TelemetryMinLog' macro instead."
                            )

                    # Requirement 2: Detect forbidden hardcoded telemetry values
                    for hv in forbidden_hardcoded_values:
                        if hv in code_line and re.search(
                            r"(?<![0-9a-zA-Z\.])"
                            + re.escape(hv)
                            + r"(?![0-9a-zA-Z\.])",
                            code_line,
                        ):
                            errors.append(
                                f"Error in {rel_file_path}:{line_no}: Hardcoded scientific metric '{hv}' detected. Use centralized manifest macros instead."
                            )

                    if not allow_historical:
                        for term_label, pattern in REMOVED_ARCHITECTURE_PATTERNS:
                            if pattern.search(code_line):
                                errors.append(
                                    f"Error in {rel_file_path}:{line_no}: Removed architecture term '{term_label}' detected. Document the active CPU-only bnum::types::U512 / BigUint architecture instead (or annotate a legitimate historical citation with '% {HISTORICAL_CITATION_DIRECTIVE}')."
                                )

                        for stale_label, pattern in STALE_EULER_CEILING_PATTERNS:
                            if pattern.search(code_line):
                                errors.append(
                                    f"Error in {rel_file_path}:{line_no}: Stale Euler ceiling literal '{stale_label}' detected. Use '\\ManifestEulerCeilingRatio', '\\ManifestEulerCeilingDivThreeRatio', and manifest-backed Euler ceiling macros instead (or annotate a legitimate historical citation with '% {HISTORICAL_CITATION_DIRECTIVE}')."
                                )

                        for euler_val in sorted(hardcoded_euler_values):
                            if euler_val in code_line and re.search(
                                r"(?<![0-9a-zA-Z\.])"
                                + re.escape(euler_val)
                                + r"(?!(?:[0-9a-zA-Z]|\.[0-9]))",
                                code_line,
                            ):
                                errors.append(
                                    f"Error in {rel_file_path}:{line_no}: Hardcoded Euler ceiling literal '{euler_val}' detected. Use '\\ManifestEulerCeiling*' macros from telemetry.tex instead (or annotate a legitimate historical citation with '% {HISTORICAL_CITATION_DIRECTIVE}')."
                                )

                        if dynamic_sieve_mode:
                            for bound_label, pattern in LEGACY_SIEVE_BOUND_PATTERNS:
                                if pattern.search(code_line):
                                    errors.append(
                                        f"Error in {rel_file_path}:{line_no}: Hardcoded legacy sieve bound '{bound_label}' detected while bounds_manifest.json is in dynamic mode. Use '\\ManifestEffectiveSieveLimit', '\\ManifestPrefixStopThreshold', and '\\ManifestSieveLimitMode' macros instead."
                                    )

    if errors:
        if raise_on_error:
            raise IngestError("\n".join(errors))
        for err in errors:
            print(err, file=sys.stderr)
        return False
    return True


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    """Parse CLI arguments for ingest_cert.py."""
    parser = argparse.ArgumentParser(
        description=(
            "Validate a formal certificate and proof manifest, atomically render "
            "telemetry.tex and verification_manifest.tex, and verify manuscript compliance."
        )
    )
    parser.add_argument(
        "--cert",
        default=None,
        help="Path to formal certificate JSON file (overrides UALBF_CERT_PATH and default lookup).",
    )
    parser.add_argument(
        "--manifest",
        default=None,
        help="Path to proof_manifest.json (overrides UALBF_PROOF_MANIFEST and default lookup).",
    )
    parser.add_argument(
        "--bounds",
        default=None,
        help="Path to bounds_manifest.json (overrides default lookup).",
    )
    parser.add_argument(
        "--output-dir",
        default=None,
        help="Directory where telemetry.tex and verification_manifest.tex are written.",
    )
    parser.add_argument(
        "--publication-mode",
        action="store_true",
        default=False,
        help=(
            "Ingest verified Lean 4 manifests without requiring a hardware run certificate. "
            "Rejects any certificate marked with is_synthetic=true."
        ),
    )
    return parser.parse_args(argv)


def _run_ingest(
    cert_path: str | None = None,
    manifest_path: str | None = None,
    bounds_path: str | None = None,
    output_dir: str | None = None,
    publication_mode: bool = False,
) -> None:
    try:
        check_deprecated_bypass()
        write_telemetry_tex(
            cert_path=cert_path,
            manifest_path=manifest_path,
            bounds_path=bounds_path,
            output_dir=output_dir,
            publication_mode=publication_mode,
        )
        check_manuscript_compliance(base_dir=output_dir)
    except (
        cert_util.CertificateError,
        ImportError,
        ValueError,
        KeyError,
        json.JSONDecodeError,
        OSError,
    ) as exc:
        raise cli_util.CLIInputError(f"Error: {exc}") from exc


def main(
    cert_path: str | None = None,
    manifest_path: str | None = None,
    bounds_path: str | None = None,
    output_dir: str | None = None,
    publication_mode: bool = False,
) -> None:
    cli_util.run_cli(
        lambda: _run_ingest(
            cert_path=cert_path,
            manifest_path=manifest_path,
            bounds_path=bounds_path,
            output_dir=output_dir,
            publication_mode=publication_mode,
        )
    )


def _cli_main(argv: list[str] | None = None) -> None:
    args = parse_args(argv)
    _run_ingest(
        cert_path=args.cert,
        manifest_path=args.manifest,
        bounds_path=args.bounds,
        output_dir=args.output_dir,
        publication_mode=args.publication_mode,
    )


if __name__ == "__main__":
    cli_util.run_cli(lambda: _cli_main(sys.argv[1:]))
