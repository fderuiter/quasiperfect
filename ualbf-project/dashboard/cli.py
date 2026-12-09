"""CLI argument parsing, engine metadata, and startup preflight validation."""

import argparse
import json
import os
import re
from typing import Any

try:
    import tomllib as _tomllib
except ImportError:
    _tomllib = None  # type: ignore[assignment]

from dashboard.config import (
    _MAX_EXP,
    _MAX_EXPONENT,
    _PREFIX_STOP,
    _PROJECT_ROOT,
    _SIEVE_LIMIT,
    MANIFEST_TARGET_MIN_EXP,
    VERIFIED_BASELINE_EXP,
)

_RUST_ENGINE_DIR = os.path.join(_PROJECT_ROOT, "rust-engine")


def _load_engine_metadata(script_dir: str | None = None) -> tuple[str, str]:
    """Read engine package name and version from Cargo.toml using stdlib only."""
    base_dir = _RUST_ENGINE_DIR if script_dir is None else script_dir
    cargo_toml = os.path.join(base_dir, "Cargo.toml")
    try:
        with open(cargo_toml, "rb") as f:
            raw = f.read()
        if _tomllib is not None:
            pkg: dict[str, Any] = _tomllib.loads(raw.decode("utf-8")).get("package", {})
            name = str(pkg.get("name", "ualbf_engine"))
            version = str(pkg.get("version", "0.1.0"))
            return name, version
        text = raw.decode("utf-8")
        m_pkg = re.search(r"(?ms)^\[package\]\s*(.*?)(?:^\[|\Z)", text)
        section = m_pkg.group(1) if m_pkg else text
        m_name = re.search(r'(?m)^name\s*=\s*"([^"]+)"', section)
        m_ver = re.search(r'(?m)^version\s*=\s*"([^"]+)"', section)
        return (
            m_name.group(1) if m_name else "ualbf_engine",
            m_ver.group(1) if m_ver else "0.1.0",
        )
    except Exception:
        return "ualbf_engine", "0.1.0"


_ENGINE_NAME, __version__ = _load_engine_metadata()


def get_dashboard_telemetry_interval(script_dir: str | None = None) -> int:
    """Read dashboard telemetry refresh interval (ms) from rust-engine/profile.json."""
    base_dir = _RUST_ENGINE_DIR if script_dir is None else script_dir
    profile_path = os.path.join(base_dir, "profile.json")
    try:
        with open(profile_path, encoding="utf-8") as f:
            p = json.load(f)
            return int(p.get("dashboard_telemetry_interval_ms", 250))
    except (OSError, json.JSONDecodeError, ValueError, TypeError):
        return 250


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(description="UALBF Engine Dashboard — Lean4 + Rust")
    p.add_argument(
        "--version",
        action="version",
        version=f"%(prog)s {__version__} ({_ENGINE_NAME})",
    )
    p.add_argument(
        "--min",
        type=int,
        default=VERIFIED_BASELINE_EXP,
        help=f"Lower bound exponent (default: {VERIFIED_BASELINE_EXP} → 10^{VERIFIED_BASELINE_EXP})",
    )
    p.add_argument(
        "--max",
        type=int,
        default=_MAX_EXP,
        help=f"Upper bound exponent (default: {_MAX_EXP} → 10^{_MAX_EXP})",
    )
    p.add_argument(
        "--sieve-limit",
        type=int,
        default=_SIEVE_LIMIT,
        help=f"Prime sieve upper limit (0 = dynamic; default: {_SIEVE_LIMIT})",
    )
    p.add_argument(
        "--max-exponent",
        type=int,
        default=_MAX_EXPONENT,
        help=f"Maximum even exponent for prime powers (0 = dynamic/unbounded; default: {_MAX_EXPONENT})",
    )
    p.add_argument(
        "--prefix-stop",
        type=int,
        default=_PREFIX_STOP,
        help=f"Prefix stop threshold (default: {_PREFIX_STOP})",
    )
    p.add_argument(
        "--auto-raise",
        action="store_true",
        help="Auto-increment bounds and re-run after success",
    )
    p.add_argument(
        "--raise-step",
        type=int,
        default=2,
        help="Exponent increment per auto-raise (default: 2)",
    )
    p.add_argument(
        "--skip-lean-build",
        action="store_true",
        help="Skip the Lean 4 lake build phase",
    )
    p.add_argument(
        "--debug", action="store_true", help="Run Rust engine without --release"
    )
    p.add_argument(
        "--headless",
        action="store_true",
        help="Run without curses GUI, outputting logs to stdout",
    )
    p.add_argument(
        "--checkpoint-path",
        type=str,
        default="checkpoint.json",
        help="Path to standalone checkpoint file (default: checkpoint.json)",
    )
    p.add_argument(
        "--checkpoint-interval-sec",
        type=int,
        default=30,
        help="Periodic checkpoint flush interval in seconds (default: 30)",
    )
    p.add_argument(
        "--no-resume",
        action="store_true",
        help="Disable automatic resume from an existing checkpoint and start fresh",
    )
    p.add_argument(
        "--threads",
        type=int,
        default=None,
        help="Maximum number of Rayon worker threads (default: all available cores)",
    )
    p.add_argument(
        "--signing-key-path",
        type=str,
        default=None,
        help="Path to Ed25519 signing key file (forwarded to Rust engine)",
    )
    p.add_argument(
        "--allow-ephemeral-signing-key",
        action="store_true",
        help="Allow generating an ephemeral Ed25519 signing key for local testing",
    )
    p.add_argument(
        "-F",
        "--filter",
        type=str,
        default="",
        help="Initial case-insensitive '|'-separated live filter for Event Stream logs",
    )
    args = p.parse_args(argv)
    if args.threads is not None and args.threads < 1:
        p.error("--threads must be at least 1")
    return args


def validate_bounds_against_manifest(
    args: argparse.Namespace,
    *,
    min_exp: int = MANIFEST_TARGET_MIN_EXP,
    max_exp: int = _MAX_EXP,
    sieve_limit: int = _SIEVE_LIMIT,
    max_exponent: int = _MAX_EXPONENT,
    prefix_stop: int = _PREFIX_STOP,
) -> list[str]:
    """Validate requested CLI bounds against ualbf-project/bounds_manifest.json ceilings."""
    errors: list[str] = []
    if args.max < args.min:
        errors.append(
            f"Empty search range: --max ({args.max}) is less than --min ({args.min})."
        )
    if args.min < min_exp:
        errors.append(
            f"--min ({args.min}) is below the bounds_manifest.json floor of {min_exp}."
        )
    if args.max > max_exp:
        errors.append(
            f"--max ({args.max}) exceeds the bounds_manifest.json ceiling of {max_exp}."
        )
    if args.prefix_stop < 0 or args.prefix_stop > prefix_stop:
        errors.append(
            f"--prefix-stop ({args.prefix_stop}) must be between 0 and the "
            f"bounds_manifest.json ceiling of {prefix_stop}."
        )
    if args.sieve_limit < 0:
        errors.append(f"--sieve-limit ({args.sieve_limit}) must be non-negative.")
    elif sieve_limit > 0 and args.sieve_limit > sieve_limit:
        errors.append(
            f"--sieve-limit ({args.sieve_limit}) exceeds the bounds_manifest.json "
            f"ceiling of {sieve_limit}."
        )
    if args.max_exponent < 0:
        errors.append(f"--max-exponent ({args.max_exponent}) must be non-negative.")
    elif max_exponent > 0 and args.max_exponent > max_exponent:
        errors.append(
            f"--max-exponent ({args.max_exponent}) exceeds the bounds_manifest.json "
            f"ceiling of {max_exponent}."
        )
    if getattr(args, "auto_raise", False) and getattr(args, "raise_step", 2) < 1:
        errors.append(
            f"--raise-step ({args.raise_step}) must be at least 1 when --auto-raise is set."
        )
    return errors


def validate_preflight(
    args: argparse.Namespace,
    env: dict[str, str] | None = None,
    *,
    bounds_errors: list[str] | None = None,
) -> list[str]:
    """Run startup bound and signing key preflight checks before Phase 0 lake build."""
    env_map = os.environ if env is None else env
    errors = (
        list(bounds_errors)
        if bounds_errors is not None
        else validate_bounds_against_manifest(args)
    )

    signing_key_path = getattr(args, "signing_key_path", None)
    if signing_key_path is not None:
        signing_key_path = signing_key_path.strip() or None
    env_key_path = env_map.get("UALBF_SIGNING_KEY_PATH", "").strip() or None
    effective_key_path = signing_key_path or env_key_path
    allow_ephemeral = bool(getattr(args, "allow_ephemeral_signing_key", False))

    key_source = "--signing-key-path" if signing_key_path else "UALBF_SIGNING_KEY_PATH"
    if effective_key_path and not os.path.isfile(effective_key_path):
        errors.append(
            f"{key_source} '{effective_key_path}' does not exist or is not a file."
        )

    skip_cert_env = env_map.get("UALBF_SKIP_CERT", "").strip().lower() in (
        "1",
        "true",
    )
    requires_cert = (
        args.min == MANIFEST_TARGET_MIN_EXP
        and args.max == _MAX_EXP
        and args.sieve_limit == 0
        and args.max_exponent == 0
        and not skip_cert_env
    )
    if requires_cert and not effective_key_path and not allow_ephemeral:
        errors.append(
            "No Ed25519 signing key configured for default certificate-producing bounds. "
            "Pass --signing-key-path <path> (or set UALBF_SIGNING_KEY_PATH), "
            "or pass --allow-ephemeral-signing-key for local testing."
        )
    return errors
