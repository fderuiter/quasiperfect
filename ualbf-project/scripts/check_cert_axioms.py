#!/usr/bin/env python3
"""Verify that pure-kernel certificate soundness and Bound10_10 theorems depend only on standard Lean axioms."""

import pathlib
import re
import subprocess
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TARGET_THEOREMS = [
    "UALBF.Certificate.Soundness.checkCert_sound",
    "UALBF.Certificate.Soundness.checkShardedCert_sound",
    "UALBF.Certificate.Bound10_10.no_qpn_lt_10_10",
]


def main() -> int:
    lean_dir = pathlib.Path(__file__).resolve().parent.parent / "lean4-proofs"
    lean_input = (
        "import UALBF.Certificate.Bound10_10\n"
        + "\n".join(f"#print axioms {thm}" for thm in TARGET_THEOREMS)
        + "\n"
    )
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
    lines = [
        line.strip()
        for line in proc.stdout.splitlines()
        if "depends on axioms:" in line
    ]
    if len(lines) != len(TARGET_THEOREMS):
        sys.stderr.write(
            f"ERROR: Expected {len(TARGET_THEOREMS)} axiom reports, got {len(lines)}\n"
        )
        return 1

    for line in lines:
        match = re.search(r"\[(.*)\]", line)
        if not match:
            sys.stderr.write(f"ERROR: Could not parse axioms from: {line}\n")
            return 1
        axioms = {a.strip() for a in match.group(1).split(",") if a.strip()}
        unexpected = axioms - ALLOWED_AXIOMS
        if unexpected:
            sys.stderr.write(
                f"ERROR: Unexpected axioms {sorted(unexpected)} in: {line}\n"
            )
            return 1

    print("Pure-kernel axiom check passed: only standard Lean axioms used.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
