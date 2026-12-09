#!/usr/bin/env python3
"""Verify that pure-kernel certificate soundness and Bound10Cert theorems depend only on standard Lean axioms."""

import pathlib
import re
import subprocess
import sys

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_TOKENS = ("Lean.ofReduceBool", "sorryAx", "native_decide")
CERT_MODULE = "UALBF.Certificate.Bound10Cert"
TYPE_CHECK_STMT = (
    "#check (UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10 : "
    "∀ N < 10 ^ 10, ¬ UALBF.IsQuasiperfect N)"
)
TARGET_THEOREMS = (
    "UALBF.Certificate.Soundness.checkCert_sound",
    "UALBF.Certificate.Soundness.checkShardedCert_sound",
    "UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10",
)


def build_lean_check_input() -> str:
    """Build the Lean stdin script that type-checks the bound theorem and prints axioms."""
    lines = [
        f"import {CERT_MODULE}",
        TYPE_CHECK_STMT,
        *(f"#print axioms {thm}" for thm in TARGET_THEOREMS),
    ]
    return "\n".join(lines) + "\n"


def validate_axiom_output(stdout: str) -> list[str]:
    """Validate `#print axioms` output and return a list of error messages (empty on success)."""
    errors: list[str] = []

    for token in FORBIDDEN_TOKENS:
        if token in stdout:
            errors.append(f"Forbidden token '{token}' detected in Lean axiom output.")

    axiom_lines = [
        line.strip() for line in stdout.splitlines() if "depends on axioms:" in line
    ]
    if len(axiom_lines) != len(TARGET_THEOREMS):
        errors.append(
            f"Expected {len(TARGET_THEOREMS)} axiom reports, got {len(axiom_lines)}."
        )
        return errors

    reported_theorems: set[str] = set()
    for line in axiom_lines:
        thm_match = re.match(r"^'([^']+)'\s+depends on axioms:\s*\[(.*)\]$", line)
        if not thm_match:
            errors.append(f"Could not parse axiom report line: {line}")
            continue
        thm_name = thm_match.group(1).strip()
        reported_theorems.add(thm_name)
        axioms = {a.strip() for a in thm_match.group(2).split(",") if a.strip()}
        unexpected = axioms - ALLOWED_AXIOMS
        if unexpected:
            errors.append(f"Unexpected axioms {sorted(unexpected)} in: {line}")

    missing = [thm for thm in TARGET_THEOREMS if thm not in reported_theorems]
    if missing:
        errors.append(f"Missing axiom reports for theorems: {missing}")

    return errors


def main() -> int:
    lean_dir = pathlib.Path(__file__).resolve().parent.parent / "lean4-proofs"
    lean_input = build_lean_check_input()
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=lean_input,
        text=True,
        capture_output=True,
        check=False,
        cwd=lean_dir,
    )
    if proc.returncode != 0:
        sys.stderr.write(proc.stderr)
        sys.stderr.write(proc.stdout)
        return proc.returncode

    print(proc.stdout.strip())
    errors = validate_axiom_output(proc.stdout)
    if errors:
        for err in errors:
            sys.stderr.write(f"ERROR: {err}\n")
        return 1

    print("Pure-kernel axiom check passed: only standard Lean axioms used.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
