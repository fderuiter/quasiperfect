#!/usr/bin/env python3
"""Verify that pure-kernel certificate soundness and Bound10Cert theorems depend only on standard Lean axioms."""

import pathlib
import re
import subprocess
import sys

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_TOKENS = ("Lean.ofReduceBool", "sorryAx", "native_decide")
CERT_MODULE = "UALBF.Certificate.Bound10Cert"
AUDIT_MODULES = (
    CERT_MODULE,
    "UALBF.QPN.Div3Omega8Verifier",
    "UALBF.QPN.SmoothnessBound",
    "UALBF.QPN.PrasadSunitha",
    "UALBF.QPN.AbundancyBound",
    "UALBF.QPN.Coprime3Omega9Cert",
)
TYPE_CHECK_STMT = (
    "#check (UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10 : "
    "∀ N < 10 ^ 10, ¬ UALBF.IsQuasiperfect N)"
)
TARGET_THEOREMS = (
    "UALBF.Certificate.Soundness.checkCert_sound",
    "UALBF.Certificate.Soundness.checkShardedCert_sound",
    "UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10",
    "UALBF.QPN.Div3Omega8.checkDiv3Omega8_sound",
    "UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_19",
    "UALBF.QPN.PrasadSunitha.qpn_omega7_minFac_eq_3",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3",
    "UALBF.QPN.AbundancyBound.abundancy_starvation_offset_fixed64_unconditional",
    "UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_9",
)


def build_lean_check_input() -> str:
    """Build the Lean stdin script that type-checks the bound theorem and prints axioms."""
    lines = [
        *(f"import {mod}" for mod in AUDIT_MODULES),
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

    matches = list(
        re.finditer(
            r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
            stdout,
            flags=re.MULTILINE,
        )
    )
    if len(matches) != len(TARGET_THEOREMS):
        errors.append(
            f"Expected {len(TARGET_THEOREMS)} axiom reports, got {len(matches)}."
        )
        return errors

    reported_theorems: set[str] = set()
    for thm_match in matches:
        thm_name = thm_match.group(1).strip()
        reported_theorems.add(thm_name)
        axioms = {a.strip() for a in thm_match.group(2).split(",") if a.strip()}
        unexpected = axioms - ALLOWED_AXIOMS
        if unexpected:
            errors.append(
                f"Unexpected axioms {sorted(unexpected)} in: '{thm_name}' depends on axioms: [{', '.join(sorted(axioms))}]"
            )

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
