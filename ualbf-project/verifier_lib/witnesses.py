"""Compositeness, GPU CRT/Bloom filter, and LLL/Schmidt lattice witness verification."""

from fractions import Fraction
import math
import os
import struct
import sys

import cert_util
import hash_util
from matrix_utils import (
    compute_target_penalty,
    exact_det,
    mat_mul,
    verify_lll_conditions,
)


def verify_compositeness_witnesses(cert, manifest_path):
    print("\n--- Verifying Compositeness Witness Certificates ---")
    compositeness_witnesses = cert.get("compositeness_witnesses")
    if compositeness_witnesses is None:
        if cert.get("node_certificates"):
            compositeness_witnesses = []
            for node in cert["node_certificates"]:
                if node.get("compositeness_witnesses"):
                    compositeness_witnesses.extend(node["compositeness_witnesses"])

    if not compositeness_witnesses:
        print("✓ No compositeness witness certificates to verify in certificate.")
        return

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

        try:
            n = int(candidate)
            w = int(witness)
        except (ValueError, TypeError):
            print(
                f"ERROR: Compositeness witness [{idx}] candidate or witness is not a valid integer."
            )
            sys.exit(1)

        if n <= 1 or n >= (1 << 64):
            print(
                f"ERROR: Compositeness witness [{idx}] candidate {n} is out of domain [2, 2^64-1]."
            )
            sys.exit(1)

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


def verify_gpu_witnesses(cert):
    print("\n--- Verifying GPU-Accelerated CRT & Bloom Filter Witnesses ---")
    gpu_witnesses = cert.get("gpu_witnesses")
    if not gpu_witnesses:
        print("✓ No GPU-accelerated witnesses to verify in certificate.")
        return

    # Deterministic hash function equivalent to the one in Rust
    def get_component_hashes(p: int, two_e: int) -> tuple[int, int]:
        data = struct.pack(">Q I", p, two_e)
        h = hash_util.raw_digest(data)
        hash1 = struct.unpack(">Q", h[0:8])[0]
        hash2 = struct.unpack(">Q", h[8:16])[0]
        return hash1, hash2

    # Inline ualbf_bloom_get_index equivalent
    def ualbf_bloom_get_index(hash1: int, hash2: int, num_bits: int, i: int) -> int:
        cur = hash1 + i * hash2 + (i * (i - 1)) // 2
        max_bits = 1 if num_bits == 0 else num_bits
        return cur % max_bits

    moduli = [3, 5, 7, 11]
    num_bits = 1048576
    num_hashes = 4

    print(
        f"Verifying {len(gpu_witnesses)} CRT Tensor & Bloom filter candidate generation records..."
    )

    for idx, witness in enumerate(gpu_witnesses):
        p = witness.get("p")
        two_e = witness.get("two_e")
        is_obstructed = witness.get("is_obstructed")
        obstructing_modulus = witness.get("obstructing_modulus")
        residues = witness.get("residues")
        bloom_indices = witness.get("bloom_indices")

        if (
            p is None
            or two_e is None
            or is_obstructed is None
            or obstructing_modulus is None
            or residues is None
            or bloom_indices is None
        ):
            print(f"ERROR: GPU Witness {idx} is missing mandatory fields.")
            sys.exit(1)

        if len(residues) != len(moduli):
            print(
                f"ERROR: GPU Witness {idx} has invalid residues count {len(residues)}."
            )
            sys.exit(1)

        # 1. Algebraic Verification of Term Sums Modulo 3, 5, 7, 11
        for m_idx, q in enumerate(moduli):
            # Compute exact divisor sum modulo q: \sum_{j=0}^{two_e} p^j \pmod q
            sum_val = 0
            term = 1
            p_mod = p % q
            for _ in range(two_e + 1):
                sum_val = (sum_val + term) % q
                term = (term * p_mod) % q

            if sum_val != residues[m_idx]:
                print(
                    f"ERROR: GPU Witness {idx} algebraic mismatch!\n"
                    f"Component: p={p}, two_e={two_e}\n"
                    f"Expected σ mod {q} = {sum_val}\n"
                    f"Witness reported = {residues[m_idx]}"
                )
                sys.exit(1)

        # 2. Verify Obstruction Logic
        has_zero_residue = any(r == 0 for r in residues)
        if is_obstructed:
            if not has_zero_residue:
                print(
                    f"ERROR: GPU Witness {idx} is marked as obstructed but has no zero residues."
                )
                sys.exit(1)
            # Find the first zero residue modulus
            expected_obstructing_mod = next(
                moduli[i] for i, r in enumerate(residues) if r == 0
            )
            if obstructing_modulus != expected_obstructing_mod:
                print(
                    f"ERROR: GPU Witness {idx} reported obstructing modulus {obstructing_modulus}, "
                    f"but expected {expected_obstructing_mod}."
                )
                sys.exit(1)
            if len(bloom_indices) > 0:
                print(
                    f"ERROR: GPU Witness {idx} is obstructed but contains Bloom filter indices."
                )
                sys.exit(1)
        else:
            if has_zero_residue:
                print(
                    f"ERROR: GPU Witness {idx} is marked as not obstructed but has a zero residue."
                )
                sys.exit(1)
            if obstructing_modulus != 0:
                print(
                    f"ERROR: GPU Witness {idx} is not obstructed but reported obstructing modulus {obstructing_modulus}."
                )
                sys.exit(1)

            # 3. Verify Bloom Filter Index Calculations
            hash1, hash2 = get_component_hashes(p, two_e)
            expected_indices = []
            for i in range(num_hashes):
                expected_indices.append(
                    ualbf_bloom_get_index(hash1, hash2, num_bits, i)
                )

            if len(bloom_indices) != num_hashes:
                print(
                    f"ERROR: GPU Witness {idx} has invalid bloom_indices count {len(bloom_indices)}, "
                    f"expected {num_hashes}."
                )
                sys.exit(1)

            for i in range(num_hashes):
                if bloom_indices[i] != expected_indices[i]:
                    print(
                        f"ERROR: GPU Witness {idx} Bloom filter index mismatch at hash {i}!\n"
                        f"Expected {expected_indices[i]}, witness reported {bloom_indices[i]}."
                    )
                    sys.exit(1)

    print(
        f"✓ All {len(gpu_witnesses)} GPU-accelerated mathematical witnesses verified successfully."
    )


def verify_lattice_witnesses(cert, manifest_path):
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
