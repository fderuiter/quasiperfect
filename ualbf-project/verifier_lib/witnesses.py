"""Compositeness, primality, and LLL/Schmidt lattice witness verification."""

import json
import math
import os
import subprocess
import sys
import tempfile
from fractions import Fraction
from typing import Any

import cert_util
from matrix_utils import (
    compute_target_penalty,
    exact_det,
    mat_mul,
    verify_lll_conditions,
)
from verifier_lib import resolve_verify_cert_attr
from verifier_lib.proof_tree import _build_validator_env, find_lean_validator

_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def _run_lean_witness_validator(
    flag: str, payload: Any, label: str, validator_bin: str | None = None
) -> bool:
    """Delegate witness verification to the compiled Lean 4 validator binary.

    Returns True if the Lean 4 validator ran and accepted the payload.
    Returns False only if the validator binary was not found.
    Exits with code 1 if the validator binary ran and rejected the payload.
    """
    find_fn = resolve_verify_cert_attr("find_lean_validator", find_lean_validator)
    vbin = validator_bin or find_fn(_PROJECT_ROOT)
    if not vbin or not os.path.isfile(vbin):
        return False

    env = _build_validator_env(_PROJECT_ROOT)
    subproc_mod = resolve_verify_cert_attr("subprocess", subprocess)
    fd, tmp_path = tempfile.mkstemp(prefix="ualbf_witness_", suffix=".json")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            json.dump(payload, handle)
        proc = subproc_mod.run(
            [vbin, flag, tmp_path],
            env=env,
            capture_output=True,
            text=True,
        )
    finally:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)

    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout or "").strip()
        print(
            f"ERROR: Lean 4 validator rejected {label}: {detail}",
            file=sys.stderr,
        )
        sys.exit(1)
    return True


def verify_compositeness_witnesses(
    cert: dict[str, Any], manifest_path: str, validator_bin: str | None = None
) -> None:
    print("\n--- Verifying Compositeness Witness Certificates ---")
    compositeness_witnesses = cert.get("compositeness_witnesses")
    if compositeness_witnesses is None and cert.get("node_certificates"):
        compositeness_witnesses = []
        for node in cert["node_certificates"]:
            if node.get("compositeness_witnesses"):
                compositeness_witnesses.extend(node["compositeness_witnesses"])

    if not compositeness_witnesses:
        print("✓ No compositeness witness certificates to verify in certificate.")
        return

    parsed_witnesses: list[tuple[int, str, int]] = []
    has_high_bit = False

    for idx, witness_entry in enumerate(compositeness_witnesses):
        if not isinstance(witness_entry, dict):
            print(f"ERROR: Compositeness witness [{idx}] is not a valid JSON object.")
            sys.exit(1)

        candidate = witness_entry.get("candidate")
        witness_type = witness_entry.get("witness_type")
        witness = witness_entry.get("witness")

        if candidate is None or witness_type is None or witness is None:
            print(
                f"ERROR: Compositeness witness [{idx}] missing required fields (candidate, witness_type, witness)."
            )
            sys.exit(1)

        if isinstance(candidate, bool) or isinstance(witness, bool):
            print(
                f"ERROR: Compositeness witness [{idx}] candidate or witness must not be a boolean."
            )
            sys.exit(1)

        try:
            n = int(candidate)
            w = int(witness)
        except (ValueError, TypeError):
            print(
                f"ERROR: Compositeness witness [{idx}] candidate or witness is not a valid integer."
            )
            sys.exit(1)

        if n <= 1:
            print(f"ERROR: Compositeness witness [{idx}] candidate {n} must be > 1.")
            sys.exit(1)
        if n >= (1 << 64):
            has_high_bit = True
        parsed_witnesses.append((n, str(witness_type), w))

    # Prefer the formally verified Lean 4 validator binary for all compositeness witnesses,
    # and strictly require it whenever any candidate is >= 2^64.
    if _run_lean_witness_validator(
        "--compositeness-witness",
        compositeness_witnesses,
        "compositeness witness certificates",
        validator_bin=validator_bin,
    ):
        print(
            f"✓ Successfully verified {len(compositeness_witnesses)} compositeness witness certificates via Lean 4 validator."
        )
        return

    if has_high_bit:
        print(
            "ERROR: High-bit (>= 2^64) compositeness witnesses require the compiled Lean 4 validator binary "
            "(build with `make -C ualbf-project lean` or set UALBF_VALIDATOR_BIN).",
            file=sys.stderr,
        )
        sys.exit(1)

    for idx, (n, witness_type, w) in enumerate(parsed_witnesses):
        if witness_type == "divisor":
            if w <= 1 or w >= n:
                print(
                    f"ERROR: Compositeness witness [{idx}] divisor {w} must be in range (1, {n})."
                )
                sys.exit(1)
            if n % w != 0:
                print(
                    f"ERROR: Compositeness witness [{idx}] divisor {w} does not divide candidate {n}."
                )
                sys.exit(1)
        elif witness_type == "miller_rabin":
            if w <= 1 or w >= n:
                print(
                    f"ERROR: Compositeness witness [{idx}] Miller-Rabin base {w} must be in range (1, {n})."
                )
                sys.exit(1)

            d = n - 1
            s = 0
            while d % 2 == 0:
                d //= 2
                s += 1

            x = pow(w, d, n)
            if x == 1 or x == n - 1:
                print(
                    f"ERROR: Compositeness witness [{idx}] base {w} is not a valid Miller-Rabin witness for {n} (x_0 = {x})."
                )
                sys.exit(1)

            is_witness = True
            for _ in range(s - 1):
                x = pow(x, 2, n)
                if x == n - 1:
                    is_witness = False
                    break

            if not is_witness:
                print(
                    f"ERROR: Compositeness witness [{idx}] base {w} is not a valid Miller-Rabin witness for {n}."
                )
                sys.exit(1)
        else:
            print(
                f"ERROR: Compositeness witness [{idx}] unknown witness_type '{witness_type}'."
            )
            sys.exit(1)

    print(
        f"✓ Successfully verified {len(compositeness_witnesses)} compositeness witness certificates (all witnesses mathematically refute primality)."
    )


def verify_primality_witnesses(
    cert: dict[str, Any], validator_bin: str | None = None
) -> None:
    """Validate and delegate PrimalityCert witnesses strictly to the Lean 4 validator."""
    print("\n--- Verifying Primality Witness Certificates ---")
    primality_witnesses = cert.get("primality_witnesses")
    if not primality_witnesses:
        print("✓ No primality witness certificates to verify in certificate.")
        return

    if not isinstance(primality_witnesses, list):
        print(
            "ERROR: 'primality_witnesses' must be a JSON array.",
            file=sys.stderr,
        )
        sys.exit(1)

    for idx, entry in enumerate(primality_witnesses):
        try:
            cert_util.validate_primality_cert_schema(
                entry, f"$.primality_witnesses[{idx}]"
            )
        except cert_util.CertificateValidationError as e:
            print(
                f"ERROR: Primality witness schema validation failed: {e}",
                file=sys.stderr,
            )
            sys.exit(1)

    if not _run_lean_witness_validator(
        "--primality-witness",
        primality_witnesses,
        "primality witness certificates",
        validator_bin=validator_bin,
    ):
        print(
            "ERROR: Primality witness verification requires the compiled Lean 4 validator binary "
            "(build with `make -C ualbf-project lean` or set UALBF_VALIDATOR_BIN).",
            file=sys.stderr,
        )
        sys.exit(1)

    print(
        f"✓ Successfully verified {len(primality_witnesses)} primality witness certificates via Lean 4 validator."
    )


def verify_lattice_witnesses(cert: dict[str, Any], manifest_path: str) -> None:
    print("\n--- Verifying Lattice Pruning Witnesses ---")
    lattice_witnesses = cert.get("lattice_witnesses")
    if not lattice_witnesses:
        print("✓ No lattice pruning witnesses to verify in certificate.")
        return

    # Load bounds manifest to get limits and precision tolerance
    bounds_path = os.path.join(
        os.path.dirname(manifest_path) if os.path.dirname(manifest_path) else ".",
        "bounds_manifest.json",
    )
    if not os.path.exists(bounds_path):
        bounds_path = "bounds_manifest.json"
    if not os.path.exists(bounds_path):
        print("ERROR: Bounds manifest not found for lattice validation.")
        sys.exit(1)

    try:
        bounds_data = cert_util.BoundedJSONLoader().load_file(bounds_path)
    except Exception as e:
        print(f"ERROR: Failed to parse bounds manifest: {e}")
        sys.exit(1)

    # Scaled mathematical limit defined in the bounds manifest
    target_min_log10 = bounds_data["search_bounds"]["target_min_log10"]["value"]
    # Epsilon tolerance limit: ln(1 + 0.5 * 10^-target_min_log10) using log1p to avoid cancellation loss
    epsilon_manifest = math.log1p(0.5 * 10.0 ** (-target_min_log10))

    tolerance = bounds_data.get("lattice_precision_tolerance", 1e-9)
    base_penalty = bounds_data.get("lattice_target_penalty_base", 1000000000.0)

    print(
        f"Using bounds manifest target_min_log10 = {target_min_log10} (epsilon limit = {epsilon_manifest:.4e})"
    )
    print(f"Precision tolerance = {tolerance}")

    for idx, witness in enumerate(lattice_witnesses):
        dim = witness.get("dimension")
        w_str = witness.get("w")
        t_str = witness.get("t")
        u_str = witness.get("transformation_matrix")
        epsilon = witness.get("epsilon")

        if (
            dim is None
            or w_str is None
            or t_str is None
            or u_str is None
            or epsilon is None
        ):
            print(f"ERROR: Witness {idx} is missing mandatory fields.")
            sys.exit(1)

        m = dim - 1

        # Verify matrix dimensions
        if len(u_str) != dim or any(len(row) != dim for row in u_str):
            print(
                f"ERROR: Witness {idx} transformation matrix is not of size {dim}x{dim}."
            )
            sys.exit(1)

        # Convert entries to integers
        try:
            w = [int(x) for x in w_str]
            t = int(t_str)
            U = [[int(x) for x in row] for row in u_str]
        except ValueError as e:
            print(f"ERROR: Witness {idx} has non-integer entries: {e}")
            sys.exit(1)

        # 1. Verify unimodularity of U
        det = exact_det(U)
        if abs(det) != 1:
            print(
                f"ERROR: Witness {idx} transformation matrix is NOT unimodular (det = {det})."
            )
            sys.exit(1)

        # 2. Reconstruct B_initial
        B_init = [[0] * dim for _ in range(dim)]
        for i in range(m):
            B_init[i][i] = 1
            B_init[i][m] = w[i]
        B_init[m][m] = -t

        # 3. Compute B_reduced = U * B_initial
        B_reduced = mat_mul(U, B_init)

        # Gram-Schmidt Orthogonalization (GSO) and LLL Verification
        try:
            b_star, mu = verify_lll_conditions(B_reduced, dim)
        except ValueError as e:
            print(f"ERROR: Witness {idx} LLL verification failed: {e}")
            sys.exit(1)

        # 4. Compute shortest vector norm of b_0
        b0 = B_reduced[0]
        shortest_sq_norm = sum(x * x for x in b0)

        # 5. Compute Schmidt lower bound using exact rational representation
        diff_exact = Fraction(shortest_sq_norm, 1 << m) - Fraction(m)

        # 6. Check against scaled mathematical limits from the bounds manifest
        if epsilon > epsilon_manifest + 1e-9:
            print(
                f"ERROR: Witness {idx} epsilon {epsilon:.4e} exceeds manifest limit {epsilon_manifest:.4e}."
            )
            sys.exit(1)

        penalty = compute_target_penalty(m, base_penalty)
        r_exact = Fraction(dim, 2) + Fraction(int(penalty)) * Fraction(epsilon)
        r_sq_exact = r_exact * r_exact

        # Evaluate whether exact Schmidt bound meets the minimum required search radius without applying any positive tolerance offset
        if diff_exact <= 0 or diff_exact < r_sq_exact:
            diff_val = float(diff_exact)
            r_sq_val = float(r_sq_exact)
            print(
                f"ERROR: Witness {idx} Schmidt bound {diff_val:.4f} is invalid (required >= {r_sq_val:.4f})."
            )
            sys.exit(1)

    print(
        f"✓ Successfully verified {len(lattice_witnesses)} lattice pruning witnesses (unimodular & Schmidt bounds valid)."
    )
