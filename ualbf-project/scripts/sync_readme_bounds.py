#!/usr/bin/env python3
"""
Deterministic synchronization and drift checker for the Verified Bounds table
in `README.md` and Lean file path citations in `README.md` and `ualbf-project/TCB.md`.

Reads the authoritative `manifest.json` emitted by `lake exe export-manifest` and either:
- Updates the block between `<!-- VERIFIED_BOUNDS_START -->` and
  `<!-- VERIFIED_BOUNDS_END -->` in `README.md` (default / `--write`).
- Verifies that `README.md` matches the rendered output byte-for-byte, contains no
  retired `bounds_manifest.json` or `proof_manifest.json` references, and that every
  Lean file path cited in `README.md` and `ualbf-project/TCB.md` exists on disk and
  appears in `manifest.json` `proof_files` (`--check`).
"""

from __future__ import annotations

import argparse
import difflib
import json
import re
import sys
from collections.abc import Sequence
from decimal import Decimal
from pathlib import Path
from typing import Any

_PROJECT_ROOT = Path(__file__).resolve().parent.parent
_REPO_ROOT = _PROJECT_ROOT.parent

START_MARKER = "<!-- VERIFIED_BOUNDS_START -->"
END_MARKER = "<!-- VERIFIED_BOUNDS_END -->"

RETIRED_MANIFEST_NAMES: tuple[str, ...] = (
    "bounds_manifest.json",
    "proof_manifest.json",
)

LEAN_FILE_RE = re.compile(
    r"\b((?:NumberTheory|Quasiperfect|QuasiperfectCerts|Search)/[A-Za-z0-9_/-]+\.lean)\b"
)


def parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    """Parse CLI arguments."""
    parser = argparse.ArgumentParser(
        description=(
            "Synchronize or verify README.md Verified Bounds table and Lean file "
            "citations against manifest.json."
        )
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        default=False,
        help="Verify README.md and TCB.md against manifest.json without modifying files.",
    )
    mode.add_argument(
        "--write",
        action="store_true",
        default=False,
        help="Regenerate the Verified Bounds block in README.md from manifest.json (default).",
    )
    parser.add_argument(
        "--manifest",
        type=Path,
        default=_REPO_ROOT / "manifest.json",
        help="Path to manifest.json.",
    )
    parser.add_argument(
        "--readme",
        type=Path,
        default=_REPO_ROOT / "README.md",
        help="Path to README.md.",
    )
    parser.add_argument(
        "--tcb",
        type=Path,
        default=_PROJECT_ROOT / "TCB.md",
        help="Path to ualbf-project/TCB.md.",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=_REPO_ROOT,
        help="Repository root directory for validating Lean file paths on disk.",
    )
    return parser.parse_args(argv)


def _format_scientific(exact_decimal: str, sig_digits: int = 6) -> str:
    """Format an exact integer decimal string in compact scientific notation."""
    digits = exact_decimal.strip()
    if not digits.isdigit():
        raise ValueError(
            f"Expected non-negative integer decimal string, got {exact_decimal!r}"
        )
    if len(digits) <= 6:
        return f"{int(digits):,}"
    exp = len(digits) - 1
    rounded = Decimal(f"{digits[0]}.{digits[1:]}").quantize(
        Decimal("1." + "0" * (sig_digits - 1))
    )
    mantissa = str(rounded).rstrip("0").rstrip(".")
    return f"{mantissa}e{exp}"


def _format_ratio(entry: dict[str, Any], places: int) -> str:
    """Format a `{num, den}` rational as a fixed-precision decimal string."""
    num = int(entry["num"])
    den = int(entry["den"])
    if den <= 0:
        raise ValueError(f"Invalid rational denominator: {den}")
    return f"{num / den:.{places}f}"


def _format_exact_int(entry: dict[str, Any]) -> str:
    """Format a bound entry holding either `value` or `value_exact` with commas."""
    if "value_exact" in entry and entry["value_exact"] is not None:
        return f"{int(str(entry['value_exact'])):,}"
    return f"{int(entry['value']):,}"


def _extract_proof_file_set(manifest: dict[str, Any]) -> set[str]:
    """Extract the set of audited relative Lean file paths from `manifest.json`."""
    proof_files = manifest.get("proof_files")
    if not isinstance(proof_files, list) or not proof_files:
        raise ValueError("manifest.json is missing a non-empty 'proof_files' list")
    files: set[str] = set()
    for item in proof_files:
        if isinstance(item, dict) and isinstance(item.get("file"), str):
            files.add(item["file"])
        elif isinstance(item, str):
            files.add(item)
    if not files:
        raise ValueError("manifest.json 'proof_files' contains no valid file paths")
    return files


def _theorem_file_map(manifest: dict[str, Any]) -> dict[str, str]:
    """Map fully-qualified theorem names to their Lean source file from `manifest.json`."""
    theorems = manifest.get("theorems")
    if not isinstance(theorems, list):
        return {}
    mapping: dict[str, str] = {}
    for entry in theorems:
        if (
            isinstance(entry, dict)
            and isinstance(entry.get("name"), str)
            and isinstance(entry.get("file"), str)
        ):
            mapping[entry["name"]] = entry["file"]
    return mapping


def _short_theorem_name(full_name: str) -> str:
    """Return the final identifier segment of a dotted Lean theorem name."""
    return full_name.rsplit(".", 1)[-1]


def render_verified_bounds_block(manifest: dict[str, Any]) -> str:
    """Deterministically render the README Verified Bounds Markdown block from `manifest.json`."""
    bounds = manifest.get("bounds")
    if not isinstance(bounds, dict):
        raise ValueError("manifest.json is missing required 'bounds' object")

    thm_files = _theorem_file_map(manifest)
    euler = bounds["euler_ceiling"]
    euler_div3 = euler["div_3"]
    euler_div33 = euler["div_33"]
    euler_cop105 = euler["coprime_105"]
    euler_cop3_div19 = euler["coprime_3_div_19"]
    omega_bounds = bounds["omega_bounds"]
    coprime_omega = bounds["coprime_partition_omega_bounds"]
    analytical_lb = bounds["analytical_lower_bounds"]
    prime_factors = bounds["prime_factor_bounds"]
    multiplicity = bounds["multiplicity_bounds"]
    divisor_count = bounds["divisor_count_bounds"]
    overflow = bounds["overflow_threshold"]
    search_bounds = bounds["search_bounds"]

    lb_uncond = analytical_lb["unconditional"]
    lb_sci = _format_scientific(str(lb_uncond["value_exact"]))
    lb_file = thm_files.get(
        str(lb_uncond["theorem"]), "QuasiperfectCerts/AnalyticalLowerBoundCert.lean"
    )
    lb_short = _short_theorem_name(str(lb_uncond["theorem"]))

    lpf_n = prime_factors["largest_prime_factor_n"]
    lpf_n2 = prime_factors["second_largest_prime_factor_n"]
    lpf_n3 = prime_factors["third_largest_prime_factor_n"]
    lpf_n4 = prime_factors["fourth_largest_prime_factor_n"]
    lpf_file = thm_files.get(
        str(lpf_n["theorem"]), "QuasiperfectCerts/LargestPrimeFactorCert.lean"
    )

    lpf_sigma = prime_factors["largest_prime_factor_sigma"]
    lpf_sigma_file = thm_files.get(
        str(lpf_sigma["theorem"]), "QuasiperfectCerts/SigmaSmoothness367Cert.lean"
    )

    big_omega = multiplicity["big_omega_n"]
    big_omega_file = thm_files.get(
        str(big_omega["theorem"]), "QuasiperfectCerts/MultiplicityBoundsCert.lean"
    )

    tau_n = divisor_count["tau_n"]
    tau_n_str = _format_exact_int(tau_n)
    tau_file = thm_files.get(
        str(tau_n["theorem"]), "QuasiperfectCerts/MultiplicityBoundsCert.lean"
    )

    hagis_bound = int(omega_bounds["hagis1982"]["proof_bound"])
    cop3_bound = int(omega_bounds["div_5_coprime_3"]["proof_bound"])
    cop15_bound = int(omega_bounds["prasad_sunitha"]["proof_bound"])
    cop21_bound = int(coprime_omega["coprime_21"]["value"])
    cop105_bound = int(coprime_omega["coprime_105"]["value"])
    cop1155_bound = int(coprime_omega["coprime_1155"]["value"])
    cop15015_bound = int(coprime_omega["coprime_15015"]["value"])
    cop105_file = thm_files.get(
        str(coprime_omega["coprime_105"]["theorem"]),
        "QuasiperfectCerts/Coprime105Omega28Cert.lean",
    )

    sieve_limit = int(search_bounds["sieve_limit"]["value"])
    max_exponent = int(search_bounds["max_exponent"]["value"])

    lines = [
        "All numerical bounds below are synchronized with `manifest.json` (`lake exe export-manifest`).",
        "",
        "| Result | Verified Value / Scope | Source / Status |",
        "| --- | --- | --- |",
        "| Odd perfect square | Every QPN is an odd square ($N = m^2$, $2 \\nmid N$) | Proven in Lean 4 (`Quasiperfect/BasicProperties.lean`) |",
        "| Modulo-8 obstruction | Odd primes $q \\mid \\sigma(N)$ satisfy $q \\equiv 1, 3 \\pmod 8$ | Proven in Lean 4 (`Quasiperfect/Obstruction.lean`) |",
        f"| Unconditional analytical lower bound | $N \\ge {lb_sci}$ ($N \\ge 10^{{{int(lb_uncond['log10_floor'])}}}$) | Proven in Lean 4 (`{lb_file}`, `{lb_short}`) |",
        f"| Largest prime factors of $N$ | $P^+(N) \\ge {int(lpf_n['value'])}$, $P_2^+(N) \\ge {int(lpf_n2['value'])}$, $P_3^+(N) \\ge {int(lpf_n3['value'])}$, $P_4^+(N) \\ge {int(lpf_n4['value'])}$ | Proven in Lean 4 (`{lpf_file}`) |",
        f"| Smoothness lower bound | $P^+(\\sigma(N)) = P^+(2N+1) \\ge {int(lpf_sigma['value'])}$ | Proven in Lean 4 (`{lpf_sigma_file}`) |",
        f"| Total prime multiplicity | $\\Omega(N) \\ge {int(big_omega['value'])}$ unconditionally | Proven in Lean 4 (`{big_omega_file}`) |",
        f"| Divisor count lower bound | $\\tau(N) \\ge {tau_n_str}$ unconditionally | Proven in Lean 4 (`{tau_file}`) |",
        f"| Hagis-Cohen factor bound | $\\omega(N) \\ge {hagis_bound}$ unconditionally for all QPNs | Proven in Lean 4 (`qpn_hagis1982_omega_bound`) |",
        f"| Coprime-3 factor bound | $\\omega(N) \\ge {cop3_bound}$ when $\\gcd(N, 3) = 1$ | Proven in Lean 4 by pure-kernel reduction (`QuasiperfectCerts/Coprime3Omega10Cert.lean`) |",
        f"| Coprime-15 factor bound | $\\omega(N) \\ge {cop15_bound}$ when $\\gcd(N, 15) = 1$ | Proven in Lean 4 by pure-kernel rfl reduction (`QuasiperfectCerts/Coprime15Omega16Cert.lean`, `Quasiperfect/PrasadSunitha.lean`) |",
        f"| Coprime-partition factor bounds | $\\gcd(N,21)=1: \\ge {cop21_bound}$; $\\gcd(N,105)=1: \\ge {cop105_bound}$; $\\gcd(N,1155)=1: \\ge {cop1155_bound}$; $\\gcd(N,15015)=1: \\ge {cop15015_bound}$ | Proven in Lean 4 (`{cop105_file}`) |",
        f"| Coprime-3 Euler ceiling | $N / \\varphi(N) < {_format_ratio(euler, 4)}$ ({int(euler['num'])}/{int(euler['den'])}) | Proven in Lean 4, synced in `manifest.json` |",
        f"| 3-divisible Euler ceiling | $N / \\varphi(N) < {_format_ratio(euler_div3, 4)}$ ({int(euler_div3['num'])}/{int(euler_div3['den'])}) | Proven in Lean 4, synced in `manifest.json` |",
        f"| Sub-partition Euler ceilings | $33 \\mid N: < {_format_ratio(euler_div33, 5)}$ ({int(euler_div33['num'])}/{int(euler_div33['den'])}); $\\gcd(N, 105) = 1: < {_format_ratio(euler_cop105, 5)}$ ({int(euler_cop105['num'])}/{int(euler_cop105['den'])}); $3 \\nmid N, 19 \\mid N: < {_format_ratio(euler_cop3_div19, 5)}$ ({int(euler_cop3_div19['num'])}/{int(euler_cop3_div19['den'])}) | Proven in Lean 4 (`Quasiperfect/AbundancyBound.lean`), synced in `manifest.json` |",
        f"| Overflow safety threshold | {int(overflow['num'])} / {int(overflow['den'])} | Synced in `manifest.json` |",
        "",
        f"**Search Target (Non-Proof):** Target window $10^{{37}} < N < 10^{{46}}$ (dynamic `sieve_limit = {sieve_limit}` and `max_exponent = {max_exponent}` in `manifest.json`; this is a search target only and establishes no lower bound on $N$).",
    ]
    return "\n".join(lines)


def replace_marked_block(readme_text: str, rendered_block: str) -> str:
    """Replace content between `START_MARKER` and `END_MARKER` in `readme_text`."""
    start_idx = readme_text.find(START_MARKER)
    end_idx = readme_text.find(END_MARKER)
    if start_idx == -1 or end_idx == -1 or end_idx < start_idx:
        raise ValueError(
            f"README.md must contain both {START_MARKER!r} and {END_MARKER!r} in order"
        )
    prefix = readme_text[: start_idx + len(START_MARKER)]
    suffix = readme_text[end_idx:]
    return f"{prefix}\n{rendered_block}\n{suffix}"


def validate_docs(
    *,
    docs: Sequence[Path],
    repo_root: Path,
    proof_files: set[str],
) -> list[str]:
    """Validate zero retired manifest filenames and valid Lean file paths across docs."""
    errors: list[str] = []
    for doc_path in docs:
        if not doc_path.is_file():
            errors.append(f"Documentation file does not exist: {doc_path}")
            continue
        text = doc_path.read_text(encoding="utf-8")
        for retired in RETIRED_MANIFEST_NAMES:
            if retired in text:
                errors.append(
                    f"{doc_path}: contains retired manifest reference '{retired}'; use 'manifest.json'"
                )
        for rel_lean in sorted(set(LEAN_FILE_RE.findall(text))):
            disk_path = repo_root / rel_lean
            if not disk_path.is_file():
                errors.append(
                    f"{doc_path}: cited Lean file does not exist on disk: {rel_lean}"
                )
            elif rel_lean not in proof_files:
                errors.append(
                    f"{doc_path}: cited Lean file is missing from manifest.json proof_files: {rel_lean}"
                )
    return errors


def sync_readme_bounds(
    *,
    manifest_path: Path,
    readme_path: Path,
    tcb_path: Path,
    repo_root: Path,
    check: bool = False,
) -> int:
    """Render or verify README.md Verified Bounds block and Lean file citations."""
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        proof_files = _extract_proof_file_set(manifest)
        rendered_block = render_verified_bounds_block(manifest)
    except (
        FileNotFoundError,
        OSError,
        json.JSONDecodeError,
        KeyError,
        ValueError,
    ) as exc:
        print(
            f"[ERROR] Failed to load or render {manifest_path}: {exc}",
            file=sys.stderr,
        )
        return 1

    if not readme_path.is_file():
        print(f"[ERROR] {readme_path} does not exist.", file=sys.stderr)
        return 1

    actual_readme = readme_path.read_text(encoding="utf-8")
    try:
        expected_readme = replace_marked_block(actual_readme, rendered_block)
    except ValueError as exc:
        print(f"[ERROR] {readme_path}: {exc}", file=sys.stderr)
        return 1

    if check:
        failed = False
        if actual_readme != expected_readme:
            diff = "".join(
                difflib.unified_diff(
                    actual_readme.splitlines(keepends=True),
                    expected_readme.splitlines(keepends=True),
                    fromfile=str(readme_path),
                    tofile="rendered(manifest.json)",
                )
            )
            print(
                f"[ERROR] {readme_path} Verified Bounds block is out of sync with {manifest_path}.",
                file=sys.stderr,
            )
            if diff:
                print(diff, file=sys.stderr, end="")
            print(
                "Run `make sync-readme-bounds` from ualbf-project/ to regenerate.",
                file=sys.stderr,
            )
            failed = True

        doc_errors = validate_docs(
            docs=[readme_path, tcb_path],
            repo_root=repo_root,
            proof_files=proof_files,
        )
        for err in doc_errors:
            print(f"[ERROR] {err}", file=sys.stderr)
            failed = True

        if failed:
            return 1

        print(
            f"[PASS] {readme_path} and {tcb_path} are synchronized with {manifest_path}."
        )
        return 0

    with readme_path.open("w", encoding="utf-8", newline="\n") as handle:
        handle.write(expected_readme)
    print(f"Updated {readme_path} Verified Bounds block from {manifest_path}.")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    args = parse_args(argv)
    return sync_readme_bounds(
        manifest_path=args.manifest,
        readme_path=args.readme,
        tcb_path=args.tcb,
        repo_root=args.repo_root,
        check=args.check,
    )


if __name__ == "__main__":
    sys.exit(main())
