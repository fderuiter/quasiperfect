#!/usr/bin/env python3
import argparse
import contextlib
import io
import json
import re
import sys
import os
import fnmatch
import struct
import subprocess
import sysconfig
import hash_util

import cert_util
from cert_util import VerifiedManifestContext
import cli_util
import lean_util
from matrix_utils import (
    exact_det,
    mat_mul,
    verify_lll_conditions,
    compute_target_penalty,
)

# Pinned trusted signer public key (resolved at verification time via env_util,
# kept as a module attribute for backwards-compatible test patching)
TRUSTED_PUBLIC_KEY: str | None = None


def _partition_sort_rank(partition):
    if partition == "divisible_by_3":
        return 0
    if partition == "coprime_to_3":
        return 1
    return 2


def _canonicalize_and_parse_trace(trace_path):
    """
    Reads a trace JSONL file once, parses each non-empty line once using a
    reused BoundedJSONLoader, sorts records deterministically by
    (partition_rank, work_unit_id, step_index, line), and computes the
    canonical content and SHA-256 digest in a single pass.

    Returns (canonical_content, digest, sorted_entries) where sorted_entries
    is a list of (line_str, parsed_record, parse_error) tuples.
    """
    if not os.path.exists(trace_path):
        return "", hash_util.hash_string(""), []
    with open(trace_path, "r", encoding="utf-8") as f:
        lines = f.readlines()

    loader = cert_util.BoundedJSONLoader()
    records = []
    for line in lines:
        line_str = line.strip()
        if not line_str:
            continue
        try:
            record = loader.loads(line_str)
            if isinstance(record, dict):
                partition_rank = _partition_sort_rank(record.get("partition"))
                work_unit_id = record.get("work_unit_id", 0)
                step_index = record.get("step_index", 0)
            else:
                partition_rank = 2
                work_unit_id = 0
                step_index = 0
            records.append(
                (partition_rank, work_unit_id, step_index, line_str, record, None)
            )
        except Exception as exc:
            records.append((2, 0, 0, line_str, None, exc))

    records.sort(key=lambda x: (x[0], x[1], x[2], x[3]))
    canonical_content = "".join(r[3] + "\n" for r in records)
    digest = hash_util.hash_string(canonical_content)
    sorted_entries = [(r[3], r[4], r[5]) for r in records]
    return canonical_content, digest, sorted_entries


def canonicalize_trace(trace_path):
    """
    Sorts parallel trace log lines deterministically by (partition_rank, work_unit_id, step_index, line).
    Matches Rust's `canonicalize_trace_file` in `rust-engine/src/trace.rs`.
    Returns sorted canonical content in memory without writing to disk.
    """
    canonical_content, _, _ = _canonicalize_and_parse_trace(trace_path)
    return canonical_content


NON_PRUNING_DIAGNOSTIC_REASONS = frozenset({"euler_ceiling", "raycast"})


def _strip_lean_comments(source: str) -> str:
    """Strip Lean 4 line (`--`) and nested block (`/- ... -/`) comments."""
    result: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False

    while i < n:
        if block_depth > 0:
            if source[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif source[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if source[i] == "\n":
                    result.append("\n")
                i += 1
        elif in_string:
            if source[i] == "\\" and i + 1 < n:
                result.append(source[i : i + 2])
                i += 2
            elif source[i] == '"':
                in_string = False
                result.append('"')
                i += 1
            else:
                result.append(source[i])
                i += 1
        else:
            if source[i : i + 2] == "--":
                while i < n and source[i] != "\n":
                    i += 1
            elif source[i : i + 2] == "/-":
                block_depth = 1
                i += 2
            elif source[i] == '"':
                in_string = True
                result.append('"')
                i += 1
            else:
                result.append(source[i])
                i += 1
    return "".join(result)


def _extract_proven_manifest_theorems(manifest):
    """Extract the set of theorem names marked 'proven' from a parsed manifest dict."""
    proven = set()
    for thm in manifest.get("theorems", []):
        if isinstance(thm, dict) and thm.get("status") == "proven":
            name = thm.get("name")
            if isinstance(name, str) and name.strip():
                proven.add(name.strip())
    return proven


def _load_proven_manifest_theorems(manifest_path):
    """Load the set of theorem names marked 'proven' in proof_manifest.json."""
    if not manifest_path or not os.path.exists(manifest_path):
        return None
    manifest = cert_util.BoundedJSONLoader().load_file(manifest_path)
    return _extract_proven_manifest_theorems(manifest)


def verify_trace_file(
    cert,
    trace_path,
    allow_conditional_traces=False,
    manifest_path=None,
    manifest_ctx=None,
    preloaded_trace=None,
):
    print("\n--- Verifying Trace ---")
    if not os.path.exists(trace_path):
        print(f"ERROR: Trace file '{trace_path}' not found.")
        sys.exit(1)

    try:
        cert_util.validate_file_size(trace_path)
    except cert_util.CertificateError as e:
        print(f"ERROR: {e}")
        sys.exit(1)

    if manifest_ctx is not None:
        proven_theorems = _extract_proven_manifest_theorems(manifest_ctx.manifest)
        effective_manifest_path = manifest_path or manifest_ctx.manifest_path
    else:
        proven_theorems = _load_proven_manifest_theorems(manifest_path)
        effective_manifest_path = manifest_path

    telemetry = cert.get("telemetry") if isinstance(cert, dict) else None
    expected_hash = telemetry.get("trace_hash") if isinstance(telemetry, dict) else None
    if not isinstance(expected_hash, str) or not expected_hash.strip():
        print("ERROR: Certificate telemetry.trace_hash is missing or empty.")
        sys.exit(1)

    if preloaded_trace is not None:
        computed_hash, sorted_entries = preloaded_trace
    else:
        _, computed_hash, sorted_entries = _canonicalize_and_parse_trace(trace_path)

    if computed_hash != expected_hash:
        print(
            f"ERROR: Trace hash mismatch!\nExpected: {expected_hash}\nGot:      {computed_hash}"
        )
        sys.exit(1)

    conditional_records = 0
    diagnostic_records = 0
    try:
        for line, record, parse_error in sorted_entries:
            if parse_error is not None:
                raise parse_error
            if not isinstance(record, dict):
                print(f"ERROR: Invalid trace record (expected JSON object): {line}")
                sys.exit(1)

            reason = record.get("reason")
            if not isinstance(reason, str) or not reason.strip():
                print(f"ERROR: Invalid trace record missing reason: {line}")
                sys.exit(1)

            if reason == "unconditional_starvation":
                if (
                    "max_allowed" not in record
                    or "static_best_remaining" not in record
                    or "lhs" not in record
                    or "rhs" not in record
                ):
                    print(f"ERROR: Trace record missing hypothesis variables: {line}")
                    sys.exit(1)

            if reason == "cdg_forced_cascade":
                # The CDG forced-cascade prune was unsound and has been removed
                # from the engine (#566): it treated primes dividing sigma(N)
                # as forced factors of N. Traces that rely on it do not certify
                # anything, however well-formed their topology manifest is.
                print(
                    f"ERROR: cdg_forced_cascade is not a sound prune reason (see #566): {line}"
                )
                sys.exit(1)

            status = record.get("verification_status")
            if not isinstance(status, str) or not status.strip():
                print(
                    f"ERROR: Trace record missing verification_status (reason='{reason}'): {line}"
                )
                sys.exit(1)
            status_stripped = status.strip()

            partition = record.get("partition")
            if partition == "coprime_to_3" and reason == "static_component_obstruction":
                static_reason = str(record.get("static_best_remaining", "")).lower()
                status_lower = status_stripped.lower()
                if (
                    static_reason in ("mod3", "mod9")
                    or "mod_3_soundness" in status_lower
                    or "sieve_soundness_mod_3" in status_lower
                    or "sieve_soundness_mod_9" in status_lower
                ):
                    print(
                        "ERROR: Unsound Mod-3/Mod-9 static component rejection found in "
                        f"'coprime_to_3' partition trace (requires 3 | N): {line}"
                    )
                    sys.exit(1)

            event_kind = record.get("event_kind")
            is_benign_diagnostic = (
                reason in NON_PRUNING_DIAGNOSTIC_REASONS
                and event_kind == "diagnostic"
                and status_stripped.startswith("diagnostic:")
                and bool(status_stripped[len("diagnostic:") :].strip())
            )

            if is_benign_diagnostic:
                diagnostic_records += 1
            elif (
                status_stripped.startswith("lean:")
                and status_stripped[len("lean:") :].strip()
            ):
                if proven_theorems is not None:
                    lean_tag = status_stripped[len("lean:") :].strip().split()[0]
                    if (
                        lean_tag.startswith("UALBF.")
                        and lean_tag not in proven_theorems
                    ):
                        print(
                            f"ERROR: Trace record cites Lean theorem '{lean_tag}' which is not "
                            f"a proven theorem in manifest '{effective_manifest_path}': {line}"
                        )
                        sys.exit(1)
            elif (
                allow_conditional_traces
                and status_stripped.startswith("conditional:")
                and status_stripped[len("conditional:") :].strip()
            ):
                conditional_records += 1
            else:
                print(
                    f"ERROR: Disallowed verification_status '{status_stripped}' "
                    f"for trace record (reason='{reason}'). "
                    "Strict auditing requires a 'lean:' theorem tag on all prune records."
                )
                sys.exit(1)
    except SystemExit:
        raise
    except Exception as e:
        print(f"ERROR: Trace format invalid: {e}")
        sys.exit(1)

    if conditional_records > 0:
        print("\n" + "!" * 80)
        print(
            f"! WARNING: Trace contains {conditional_records} conditional prune record(s)!"
        )
        print(
            "! Accepted ONLY because --allow-conditional-traces was explicitly enabled."
        )
        print("! This exploratory run is NOT an unconditional formal exhaustion proof.")
        print("!" * 80 + "\n")
    else:
        print(
            f"✓ Trace cryptographically bound to certificate and structurally valid "
            f"({len(sorted_entries)} records, {diagnostic_records} diagnostic)."
        )


def verify_meta_certificate_traces(
    leaf_certs, trace_paths, allow_conditional_traces=False
):
    """
    Validate that every leaf certificate in a meta-certificate has a non-empty
    telemetry.trace_hash and audit its matching trace file.
    """
    print("\n--- Verifying Meta-Certificate Leaf Traces ---")
    if not leaf_certs:
        print("ERROR: Meta-certificate contains no leaf certificates to audit.")
        sys.exit(1)

    if isinstance(trace_paths, str):
        trace_path_list = [trace_paths]
    else:
        trace_path_list = list(trace_paths or [])

    for idx, leaf in enumerate(leaf_certs):
        telemetry = leaf.get("telemetry") if isinstance(leaf, dict) else None
        expected_hash = (
            telemetry.get("trace_hash") if isinstance(telemetry, dict) else None
        )
        if not isinstance(expected_hash, str) or not expected_hash.strip():
            print(
                f"ERROR: Leaf certificate #{idx} telemetry.trace_hash is missing or empty."
            )
            sys.exit(1)

    candidate_files: list[str] = []
    seen_paths: set[str] = set()

    def _add_candidate(path: str) -> None:
        abs_p = os.path.abspath(path)
        if abs_p not in seen_paths:
            seen_paths.add(abs_p)
            candidate_files.append(path)

    for tp in trace_path_list:
        if os.path.isdir(tp):
            for entry in sorted(os.listdir(tp)):
                full_entry = os.path.join(tp, entry)
                if os.path.isfile(full_entry) and entry.endswith(".jsonl"):
                    _add_candidate(full_entry)
        elif os.path.isfile(tp):
            _add_candidate(tp)
        else:
            print(f"ERROR: Trace path '{tp}' not found.")
            sys.exit(1)

    for leaf in leaf_certs:
        leaf_trace_path = leaf.get("trace_path") if isinstance(leaf, dict) else None
        if isinstance(leaf_trace_path, str) and os.path.isfile(leaf_trace_path):
            _add_candidate(leaf_trace_path)

    if not candidate_files:
        print("ERROR: No trace files found for meta-certificate verification.")
        sys.exit(1)

    required_hashes = {leaf["telemetry"]["trace_hash"] for leaf in leaf_certs}
    hash_to_trace: dict[str, tuple[str, list]] = {}
    for candidate in candidate_files:
        try:
            cert_util.validate_file_size(candidate)
        except cert_util.CertificateError as e:
            print(f"ERROR: {e}")
            sys.exit(1)
        _, digest, sorted_entries = _canonicalize_and_parse_trace(candidate)
        if digest in required_hashes and digest not in hash_to_trace:
            hash_to_trace[digest] = (candidate, sorted_entries)

    audited_digests: set[str] = set()
    for idx, leaf in enumerate(leaf_certs):
        expected_hash = leaf["telemetry"]["trace_hash"]
        if expected_hash in audited_digests:
            continue
        matched = hash_to_trace.pop(expected_hash, None)
        if matched is None:
            print(
                f"ERROR: No trace file matches leaf certificate #{idx} "
                f"trace_hash '{expected_hash}'."
            )
            sys.exit(1)
        matched_trace, sorted_entries = matched
        verify_trace_file(
            leaf,
            matched_trace,
            allow_conditional_traces=allow_conditional_traces,
            preloaded_trace=(expected_hash, sorted_entries),
        )
        audited_digests.add(expected_hash)

    print(f"✓ All {len(leaf_certs)} meta-certificate leaf trace digest(s) verified.")


def find_lean_validator(base_dir=None):
    """Locate the compiled Lean 4 validator executable."""
    if base_dir is None:
        base_dir = os.path.dirname(os.path.abspath(__file__))
    candidates = [
        os.path.join(base_dir, "lean4-proofs", ".lake", "build", "bin", "validator"),
        os.path.join(
            os.path.dirname(base_dir),
            "lean4-proofs",
            ".lake",
            "build",
            "bin",
            "validator",
        ),
    ]
    for candidate in candidates:
        if os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return candidate
    return None


def _build_validator_env(base_dir):
    """Build subprocess environment so the compiled Lean validator resolves shared libs."""
    env = os.environ.copy()
    lib_dirs = [
        os.path.join(base_dir, "target", "release"),
        os.path.join(base_dir, "target", "debug"),
        os.path.join(base_dir, "verification-lib", "target", "release"),
        base_dir,
    ]
    existing_dirs = [d for d in lib_dirs if os.path.isdir(d)]
    lib_var = "DYLD_LIBRARY_PATH" if sys.platform == "darwin" else "LD_LIBRARY_PATH"
    prev = env.get(lib_var, "")
    env[lib_var] = ":".join(existing_dirs + ([prev] if prev else []))

    if sys.platform.startswith("linux"):
        search_dirs = [
            d
            for d in (
                sysconfig.get_config_var("LIBDIR"),
                sysconfig.get_config_var("LIBPL"),
            )
            if d
        ]
        lib_names = [
            n
            for n in (
                sysconfig.get_config_var("INSTSONAME"),
                sysconfig.get_config_var("LDLIBRARY"),
            )
            if n
        ]
        libpython = None
        for d in search_dirs:
            for name in lib_names:
                candidate = os.path.join(d, name)
                if os.path.isfile(candidate):
                    libpython = candidate
                    break
            if libpython:
                break
        if libpython:
            prev_preload = env.get("LD_PRELOAD", "")
            if libpython not in prev_preload.split(":"):
                env["LD_PRELOAD"] = (
                    f"{libpython}:{prev_preload}" if prev_preload else libpython
                )
    return env


def verify_proof_tree_file(proof_tree_path, validator_bin=None, timeout=300):
    """
    Verify a standalone proof-tree certificate using the formally verified Lean 4
    `validator --proof-tree` checker (`UALBF.Certificate.Checker.checkCert` /
    `UALBF.Certificate.Soundness.checkCert_sound`).
    """
    print("\n--- Verifying Proof-Tree Certificate (Lean 4 Checker) ---")
    if not os.path.exists(proof_tree_path):
        raise cli_util.CLIInputError(
            f"ERROR: Proof-tree certificate file '{proof_tree_path}' not found."
        )
    if os.path.isdir(proof_tree_path):
        raise cli_util.CLIInputError(
            f"ERROR: Proof-tree certificate path '{proof_tree_path}' is a directory, not a file."
        )
    if not os.path.isfile(proof_tree_path):
        raise cli_util.CLIInputError(
            f"ERROR: Proof-tree certificate path '{proof_tree_path}' is not a regular file."
        )

    base_dir = os.path.dirname(os.path.abspath(__file__))
    validator_path = validator_bin or find_lean_validator(base_dir)
    if not validator_path or not os.path.isfile(validator_path):
        raise cli_util.CLIInputError(
            "ERROR: Compiled Lean 4 validator binary not found.",
            hint="Build it with: cd ualbf-project && make lean",
        )

    env = _build_validator_env(base_dir)
    try:
        proc = subprocess.run(
            [validator_path, "--proof-tree", proof_tree_path],
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        raise cli_util.CLIInputError(
            f"ERROR: Lean 4 proof-tree checker timed out after {timeout}s while verifying '{proof_tree_path}'.",
            error_code="proof_tree_timeout",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        ) from exc
    except OSError as exc:
        raise cli_util.CLIInputError(
            f"ERROR: Failed to execute Lean 4 validator '{validator_path}': {exc}",
            error_code="proof_tree_exec_error",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        ) from exc

    if proc.stdout:
        print(proc.stdout.rstrip())
    if proc.returncode != 0:
        if proc.stderr:
            print(proc.stderr.rstrip(), file=sys.stderr)
        raise cli_util.CLIInputError(
            f"ERROR: Lean 4 proof-tree checker rejected '{proof_tree_path}' (exit code {proc.returncode}).",
            error_code="proof_tree_rejected",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
    return True


def verify_sidecar_file(cert, sidecar_path):
    print("\n--- Verifying Sidecar Log Digest & Schema ---")
    tel = cert.get("telemetry", {})
    expected_hash = (
        tel.get("sidecar_hash")
        or tel.get("sidecar_log_digest")
        or cert.get("sidecar_hash")
        or cert.get("sidecar_log_digest")
    )

    if not expected_hash:
        print("INFO: Certificate does not contain sidecar log digest.")
        return

    if not os.path.exists(sidecar_path):
        print(
            f"ERROR: Sidecar log file '{sidecar_path}' not found, but certificate requires sidecar digest ({expected_hash})."
        )
        sys.exit(1)

    computed_hash = hash_util.hash_file_bounded(sidecar_path)

    if computed_hash != expected_hash:
        print(
            f"ERROR: Sidecar log hash mismatch!\nExpected: {expected_hash}\nGot:      {computed_hash}"
        )
        sys.exit(1)

    try:
        cert_util.validate_sidecar_schema(sidecar_path)
    except cert_util.CertificateValidationError as e:
        print(f"ERROR: Sidecar log schema validation failed: {e}")
        sys.exit(1)

    print(f"✓ Sidecar log digest and schema verified ({computed_hash}).")


from fractions import Fraction
import math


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


def build_verified_manifest_context(
    manifest_path,
    allow_missing_sources=False,
    allow_logic_mismatch=False,
    repo_root=None,
) -> VerifiedManifestContext:
    """
    Executes all certificate-independent manifest, bounds, TCB, Lean proof source,
    and theorem checksum/status checks once per verification run and returns an
    immutable VerifiedManifestContext.

    Never cache or share the returned context across separate runs.
    """
    if not os.path.exists(manifest_path):
        print(f"Error: Manifest file '{manifest_path}' not found.")
        sys.exit(1)

    loader = cert_util.BoundedJSONLoader()
    try:
        raw_manifest_bytes = loader.read_file_bytes(manifest_path)
        manifest = loader.loads(raw_manifest_bytes)
    except Exception as e:
        print(f"ERROR: Failed to parse manifest JSON: {e}")
        sys.exit(1)

    manifest_hash = hash_util.hash_bytes(raw_manifest_bytes)

    if manifest.get("status") == "unverified":
        print(
            "ERROR: Manifest is tainted with 'unverified' status (Lean compiler was missing during generation)."
        )
        sys.exit(1)

    for thm in manifest.get("theorems", []):
        if thm.get("status") == "unverified":
            print(f"ERROR: Theorem '{thm['name']}' is unverified in manifest.")
            sys.exit(1)

    allow_missing = allow_missing_sources or cli_util.get_env_var(
        "UALBF_ALLOW_MISSING_SOURCES", False
    )
    if allow_missing:
        print("\n" + "!" * 80)
        print(
            "! WARNING: SOURCE-LESS VERIFICATION OVERRIDE ACTIVE (--allow-missing-sources) !"
        )
        print("! Physical proof source files and tactic checks will be bypassed.")
        print(
            "! Zero-trust guarantees are degraded; relying on manifest metadata checksums."
        )
        print("!" * 80 + "\n")

    bounds_manifest_hash = manifest.get("bounds_manifest_hash")
    if not bounds_manifest_hash:
        print("ERROR: Proof manifest does not contain bounds_manifest_hash")
        sys.exit(1)

    bounds_path = os.path.join(
        os.path.dirname(manifest_path) if os.path.dirname(manifest_path) else ".",
        "bounds_manifest.json",
    )
    if not os.path.exists(bounds_path):
        print(
            f"ERROR: Bounds manifest '{bounds_path}' not found but hash is specified in proof manifest."
        )
        sys.exit(1)

    try:
        computed_bounds_hash = hash_util.hash_file_bounded(bounds_path)
    except cert_util.CertificateError as e:
        print(f"ERROR: {e}")
        sys.exit(1)

    if computed_bounds_hash != bounds_manifest_hash:
        print(
            f"ERROR: Bounds manifest hash mismatch!\nExpected: {bounds_manifest_hash}\nGot:      {computed_bounds_hash}"
        )
        sys.exit(1)

    print("✓ Bounds manifest cryptographically bound to proof manifest.")

    # Compute core TCB logic hash once if rust-engine/src exists
    if repo_root is not None:
        rust_src_dir = os.path.join(repo_root, "rust-engine", "src")
    else:
        rust_src_dir = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "rust-engine",
            "src",
        )
        if not os.path.exists(rust_src_dir):
            rust_src_dir = os.path.join(
                os.path.dirname(os.path.abspath(__file__)), "rust-engine", "src"
            )

    resolved_repo_root: str | None = None
    computed_logic_hash: str | None = None
    if os.path.exists(rust_src_dir):
        resolved_repo_root = (
            repo_root
            if repo_root is not None
            else os.path.dirname(os.path.dirname(rust_src_dir))
        )
        try:
            computed_logic_hash = cert_util.hash_tcb(resolved_repo_root)
        except SystemExit:
            raise
        except Exception as e:
            print(f"ERROR: Failed to compute logic hash: {e}", file=sys.stderr)
            sys.exit(1)

    # Verify per-file checksums for all tracked proof files (1 read per file)
    print("\n--- Verifying Proof File Checksums ---")
    proof_files = manifest.get("proof_files", [])
    if not proof_files:
        print("ERROR: Manifest missing proof_files list.")
        sys.exit(1)

    has_physical_files = True
    base_dir = os.path.dirname(os.path.abspath(__file__))
    proof_dir = None
    if manifest_path:
        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        if os.path.exists(os.path.join(manifest_dir, "lean4-proofs")):
            proof_dir = os.path.join(manifest_dir, "lean4-proofs")
        elif any(
            os.path.exists(os.path.join(manifest_dir, pf.get("file", "")))
            for pf in proof_files
        ):
            proof_dir = manifest_dir
    if not proof_dir or not os.path.exists(proof_dir):
        proof_dir = os.path.join(base_dir, "lean4-proofs")

    missing_proof_files = []
    for pf in proof_files:
        file_path = os.path.join(proof_dir, pf["file"])
        if not os.path.exists(file_path):
            has_physical_files = False
            missing_proof_files.append(pf["file"])

    file_hashes: dict[str, str] = {}
    if not has_physical_files:
        if not allow_missing:
            print(
                f"ERROR: Missing required proof source file(s): {', '.join(missing_proof_files)}"
            )
            print(
                "ERROR: Cannot verify physical proof checksums. Use --allow-missing-sources to bypass."
            )
            sys.exit(1)
        else:
            print(
                "INFO: Physical source files are missing; skipping physical proof file content checksum validation and tactic checks (--allow-missing-sources enabled)."
            )
    else:
        # Check for unmanifested .lean proof files on disk
        disk_files = {rel_p for _, rel_p in lean_util.iter_lean_proof_files(proof_dir)}

        registered_files = {pf["file"] for pf in proof_files}
        for df in sorted(disk_files):
            if df not in registered_files:
                print(f"ERROR: Unmanifested proof source file found on disk: {df}")
                sys.exit(1)

        for pf in proof_files:
            file_path = os.path.join(proof_dir, pf["file"])
            content = loader.read_file_bytes(file_path)
            stripped_content = _strip_lean_comments(
                content.decode("utf-8", errors="replace")
            )
            if re.search(r"\b(sorry|admit)\b", stripped_content):
                print(
                    f"ERROR: Unverified tactic ('sorry' or 'admit') detected in {pf['file']}"
                )
                sys.exit(1)
            computed = hash_util.hash_bytes(content)
            if computed != pf["checksum"]:
                print(f"ERROR: Checksum mismatch for file '{pf['file']}'")
                print(f"Expected: {pf['checksum']}")
                print(f"Computed: {computed}")
                sys.exit(1)
            file_hashes[pf["file"]] = computed
        print(f"✓ All {len(proof_files)} proof file checksums verified.")

    # Verify per-theorem checksums using cached file hashes
    print("\n--- Verifying Theorem Checksums ---")
    theorems = manifest.get("theorems", [])
    for thm in theorems:
        if not cert_util.verify_theorem_checksum(
            thm,
            manifest_path,
            allow_missing_sources=allow_missing,
            file_hash_cache=file_hashes,
        ):
            print(
                f"ERROR: Checksum mismatch for theorem '{thm['name']}' in {thm['file']}"
            )
            print(f"Expected: {thm.get('checksum')}")
            computed_thm_checksum = cert_util.compute_theorem_checksum(
                thm,
                manifest_path=manifest_path,
                allow_missing_sources=True,
                file_hash_cache=file_hashes,
            )
            print(f"Computed: {computed_thm_checksum}")
            sys.exit(1)
    print(f"✓ All {len(theorems)} theorem checksums verified.")

    allowed_axioms = cert_util.ALLOWED_AXIOMS
    sorries = []
    conjectural_count = 0
    unconditional_proven_count = 0
    for thm in theorems:
        status = thm.get("status")
        if status == "conjectural":
            hyp = thm.get("hypothesis_dependency")
            if not hyp or not str(hyp).strip():
                sorries.append(thm)
            else:
                conjectural_count += 1
        elif status == "proven":
            unconditional_proven_count += 1
        elif status == "axiom" and thm.get("name") in allowed_axioms:
            unconditional_proven_count += 1
        else:
            sorries.append(thm)

    print("\n--- Manifest Summary ---")
    print(f"Total Theorems: {len(theorems)}")
    print(f"Unconditional Proven Theorems: {unconditional_proven_count}")
    print(f"Conjectural Theorems: {conjectural_count}")
    print(f"Incomplete/Axioms: {len(sorries)}")

    if sorries:
        print(
            "WARNING: The formal proof is incomplete! The following theorems contain 'sorry' or 'axiom' or 'unverified':"
        )
        for thm in sorries:
            print(f"  - {thm['name']} in {thm['file']} (Status: {thm['status']})")
        sys.exit(1)

    return VerifiedManifestContext(
        manifest_path=manifest_path,
        manifest_hash=manifest_hash,
        manifest=manifest,
        bounds_manifest_hash=bounds_manifest_hash,
        bounds_path=bounds_path,
        repo_root=resolved_repo_root,
        computed_logic_hash=computed_logic_hash,
        file_hashes=file_hashes,
        allow_missing_sources=bool(allow_missing),
        has_physical_files=has_physical_files,
        total_theorems=len(theorems),
        unconditional_proven_count=unconditional_proven_count,
        conjectural_count=conjectural_count,
        proof_files_count=len(proof_files),
    )


def verify_certificate(
    cert_path,
    manifest_path,
    allow_missing_sources=False,
    allow_logic_mismatch=None,
    manifest_ctx=None,
    cert_data=None,
):
    """
    Verify a formal exhaustion certificate against its manifest and local source artifacts.

    Performs these checks: both files exist; the manifest's SHA-256 hash matches the
    certificate's recorded hash; the certificate's embedded public key matches the pinned
    trusted key if one is configured; the Ed25519 signature over the reconstructed payload
    is valid (supporting both new 5-field and legacy 4-field payload formats); optionally
    computes and compares a verified-logic SHA-256 from local rust-engine/src files when
    present; inspects manifest theorem statuses to fail if any disallowed `sorry` or
    `axiom` entries are present; and validates per-theorem checksums to detect tampering.

    Parameters:
        cert_path (str | None): Path to the JSON certificate file (may be None if cert_data is provided).
        manifest_path (str): Path to the proof manifest file (JSON or raw text used to compute hash).
        allow_missing_sources (bool): Whether to allow verification without physical Lean source files.
        allow_logic_mismatch (bool, optional): Whether to allow logic or extension hash mismatch.
        manifest_ctx (VerifiedManifestContext, optional): Pre-built run-scoped manifest context.
        cert_data (dict, optional): In-memory certificate dictionary to validate without disk I/O.

    Returns:
        dict: The parsed certificate object loaded from `cert_path` or `cert_data`.

    Notes:
        On any verification failure the function prints an error message and exits the
        process with a non-zero status code via sys.exit(1).
    """
    if allow_logic_mismatch is None:
        allow_logic_mismatch = os.getenv("UALBF_ALLOW_LOGIC_MISMATCH", "").lower() in (
            "1",
            "true",
            "yes",
        )

    if manifest_ctx is None:
        manifest_ctx = build_verified_manifest_context(
            manifest_path,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
        )

    try:
        if cert_data is not None:
            cert_json_str = json.dumps(cert_data)
            cert = cert_util.validate_cert_json(
                cert_json_str,
                expected_manifest_hash=manifest_ctx.manifest_hash,
            )
        else:
            cert = cert_util.load_and_validate_cert(
                cert_path,
                expected_manifest_hash=manifest_ctx.manifest_hash,
            )
    except (cert_util.CertificateError, ImportError) as e:
        print(f"ERROR: {e}")
        sys.exit(1)

    is_conditional = cert.get("is_conditional", False)
    conjecture = cert.get("conjecture")
    if is_conditional or (
        conjecture
        and (conjecture.get("conditional", False) or conjecture.get("conjecture_name"))
    ):
        conjecture_name = "Unknown"
        if conjecture:
            conjecture_name = conjecture.get("conjecture_name", "Unknown Conjecture")
        print("\n" + "!" * 80)
        print("! WARNING: THIS CERTIFICATE WAS GENERATED IN CONJECTURAL MODE!")
        print(
            f"! Its validity is strictly conditional upon the unproven '{conjecture_name}'."
        )
        print("!" * 80 + "\n")

    try:
        cert_util.verify_manifest_chain(
            cert,
            manifest_path,
            manifest_ctx.bounds_path,
            precomputed_manifest_hash=manifest_ctx.manifest_hash,
            manifest_data=manifest_ctx.manifest,
            verify_bounds=False,
        )
    except cert_util.CertificateError as e:
        print(f"ERROR: {e}")
        sys.exit(1)

    # Verify the certificate's public key matches the pinned trusted key
    trusted_public_key = cli_util.get_env_var("UALBF_TRUSTED_PUBLIC_KEY")
    if not trusted_public_key or not trusted_public_key.strip():
        print(
            "ERROR: No trusted public key is pinned (UALBF_TRUSTED_PUBLIC_KEY not set).",
            file=sys.stderr,
        )
        sys.exit(1)

    if cert["public_key"] != trusted_public_key.strip():
        print(
            f"ERROR: Certificate public key does not match trusted signer key!\nCertificate key: {cert['public_key']}\nTrusted key: {trusted_public_key.strip()}",
            file=sys.stderr,
        )
        sys.exit(1)

    tel = cert["telemetry"]

    print("✓ Cryptographic signature is valid.")

    # Every branch the engine abandoned without a proven prune (arithmetic
    # overflow, a failed Lean identity check, an interrupted root computation)
    # is a coverage gap, so the certified range is not fully searched.
    coverage_gaps = tel.get("math_interruptions", 0)
    if coverage_gaps:
        print(
            f"ERROR: Search coverage is incomplete: {coverage_gaps} branch(es) were abandoned without a proven prune (math_interruptions).",
            file=sys.stderr,
        )
        sys.exit(1)
    assert coverage_gaps == 0, f"math_interruptions must be 0, got {coverage_gaps}"

    if tel.get("bounds_exceeded", False):
        print(
            "ERROR: Search coverage is incomplete: telemetry reports bounds_exceeded == true.",
            file=sys.stderr,
        )
        sys.exit(1)

    # Verify logic hash and optional extension hash against run-scoped context
    if manifest_ctx.computed_logic_hash is not None:
        computed_logic_hash = manifest_ctx.computed_logic_hash
        if computed_logic_hash != cert.get("verified_logic_hash"):
            if not allow_logic_mismatch:
                print(
                    f"ERROR: Manifest/Logic hash mismatch!\nExpected: {cert.get('verified_logic_hash')}\nGot:      {computed_logic_hash}",
                    file=sys.stderr,
                )
                sys.exit(1)
            else:
                print(
                    "WARNING: Manifest/Logic hash mismatch! (code/logic may have changed since certificate was generated)"
                )
                print(f"Expected: {cert.get('verified_logic_hash')}")
                print(f"Got:      {computed_logic_hash}")

        if cert.get("verified_extension_hash") is not None:
            computed_ext_hash, ext_err = manifest_ctx.get_or_compute_extension_hash()
            if ext_err is not None:
                print(
                    f"INFO: Skipping extension hash check (GPU files missing or inaccessible): {ext_err}"
                )
            elif computed_ext_hash is not None and computed_ext_hash != cert.get(
                "verified_extension_hash"
            ):
                if not allow_logic_mismatch:
                    print(
                        f"ERROR: Extension hash mismatch! GPU files may have been modified locally.\nExpected: {cert.get('verified_extension_hash')}\nGot:      {computed_ext_hash}",
                        file=sys.stderr,
                    )
                    sys.exit(1)
                else:
                    print(
                        "WARNING: Extension hash mismatch! GPU files may have been modified locally."
                    )
                    print(f"Expected: {cert.get('verified_extension_hash')}")
                    print(f"Got:      {computed_ext_hash}")

    print("\n✓ Manifest verified: 0 sorries, 0 axioms.")
    sieve_limit = tel.get("sieve_limit")
    max_exponent = tel.get("max_exponent")
    if sieve_limit == 0 and max_exponent == 0:
        print(
            f"✓ Complete interval bipartition search verified for "
            f"10^{tel['target_min_log10']} < N < 10^{tel['target_max_log10']} "
            "(dynamic prime-power exponents and exact ray-casting)."
        )
    else:
        print(
            f"✓ Search completed for 10^{tel['target_min_log10']} < N < 10^{tel['target_max_log10']}, "
            f"restricted to N whose prime powers p^(2e) all have p < {sieve_limit if sieve_limit is not None else '?'} "
            f"and e <= {max_exponent if max_exponent is not None else '?'}."
        )
        print(
            "! This is NOT an exhaustive lower bound on quasiperfect numbers: fixed sieve/exponent "
            "caps restricted the enumerated prime powers."
        )
    print("✓ Telemetry matches execution reality.")

    verify_lattice_witnesses(cert, manifest_path)
    verify_gpu_witnesses(cert)
    verify_compositeness_witnesses(cert, manifest_path)

    return cert


def verify_telemetry_paths(certs_list: list) -> None:
    """
    Passes certificate telemetry arrays containing inner path ranges to the Rust-backed validation core,
    asserts lexicographical continuity across all path boundaries, identifies missing intervals,
    and writes a formatted recovery file for any detected gaps.
    """
    print("\n--- Verifying Inner Telemetry Path Ranges ---")

    all_path_ranges = []
    for i, cert in enumerate(certs_list):
        tel = cert.get("telemetry", {})
        math_interruptions = tel.get("math_interruptions", 0)
        if math_interruptions > 0:
            print(
                f"ERROR: Search coverage is incomplete: certificate {i} has {math_interruptions} math interruption(s).",
                file=sys.stderr,
            )
            sys.exit(1)
        assert (
            math_interruptions == 0
        ), f"math_interruptions must be 0 in certificate {i}, got {math_interruptions}"
        if tel.get("bounds_exceeded", False):
            print(
                f"ERROR: Search coverage is incomplete: certificate {i} reports bounds_exceeded == true.",
                file=sys.stderr,
            )
            sys.exit(1)
        if (
            "path_ranges" not in tel
            and "inner_paths" not in tel
            and "explored_ranges" not in tel
        ):
            print(
                f"ERROR: Inner telemetry path ranges are missing from certificate {i}."
            )
            sys.exit(1)
        path_ranges = (
            tel.get("path_ranges")
            if "path_ranges" in tel
            else (
                tel.get("inner_paths")
                if "inner_paths" in tel
                else tel.get("explored_ranges")
            )
        )
        if not isinstance(path_ranges, list):
            print(
                f"ERROR: Inner telemetry path ranges in certificate {i} must be a list."
            )
            sys.exit(1)
        all_path_ranges.extend(path_ranges)

    # Pass to the Rust-backed validation core
    try:
        cert_util.require_verification_lib()
    except ImportError as e:
        print(f"ERROR: {e}")
        sys.exit(1)

    try:
        path_ranges_json = json.dumps(all_path_ranges)
        if cert_util.check_path_continuity is None:
            raise ImportError("check_path_continuity is not available in cert_util")
        result_json = cert_util.check_path_continuity(path_ranges_json)
        result = cert_util.BoundedJSONLoader().loads(result_json)
    except Exception as e:
        print(f"ERROR: Failed to verify path continuity via Rust core: {e}")
        sys.exit(1)

    is_continuous = result.get("is_continuous", False)
    gaps = result.get("gaps", [])

    if not is_continuous or gaps:
        print("ERROR: Telemetry path continuity validation failed!")
        if gaps:
            print(f"Detected {len(gaps)} missing interval(s) in the path chain:")
            for gap in gaps:
                part_prefix = (
                    f"[{gap.get('partition')}] " if gap.get("partition") else ""
                )
                print(
                    f"  Gap: {part_prefix}Start {gap.get('start_bound')} -> End {gap.get('end_bound')}"
                )

            # Write recovery file
            recovery_file = "recovery_work_units.json"
            try:
                with open(recovery_file, "w", encoding="utf-8") as f:
                    json.dump(gaps, f, indent=4)
                print(f"✓ Formatted recovery file written to: {recovery_file}")
            except Exception as e:
                print(f"ERROR: Failed to write recovery file: {e}")
        else:
            print("Detected continuity violation / overlap without explicit gaps.")

        sys.exit(1)

    print(
        f"✓ Lexicographical continuity verified across all {len(all_path_ranges)} path boundaries."
    )


def check_continuity(certs_list):
    """
    Sorts a list of certificates in place by their target_min_log10 boundary and
    asserts that they form a strict, continuous mathematical partition with no gaps or overlaps.
    """
    if not certs_list:
        return

    certs_list.sort(key=lambda c: c["telemetry"]["target_min_log10"])

    for i in range(1, len(certs_list)):
        prev = certs_list[i - 1]["telemetry"]
        curr = certs_list[i]["telemetry"]

        prev_max = prev["target_max_log10"]
        curr_min = curr["target_min_log10"]

        if curr_min > prev_max:
            print(f"ERROR: Gap detected between ranges: {prev_max} and {curr_min}")
            sys.exit(1)
        elif curr_min < prev_max:
            print(f"ERROR: Overlap detected between ranges: {prev_max} and {curr_min}")
            sys.exit(1)


MAX_RECURSION_DEPTH = 5


def verify_meta_certificate(
    meta_cert,
    manifest_path,
    current_depth=0,
    max_depth=MAX_RECURSION_DEPTH,
    allow_missing_sources=False,
    allow_logic_mismatch=None,
    manifest_ctx=None,
):
    """
    Recursively verifies a meta-certificate and its nested node certificates,
    tracking traversal depth and aborting if recursion depth exceeds max_depth (5 levels).
    """
    if current_depth > max_depth:
        msg = f"ERROR: Meta-certificate recursion depth ({current_depth}) exceeds maximum limit of {max_depth} levels."
        print(msg, file=sys.stderr)
        raise cert_util.CertificateValidationError(msg)

    if isinstance(meta_cert, str):
        try:
            cert_util.validate_file_size(meta_cert)
            meta_cert_data = cli_util.load_json_file(
                meta_cert, description="meta-certificate", require_object=True
            )
        except cert_util.CertificateError as e:
            print(f"ERROR: {e}", file=sys.stderr)
            sys.exit(1)
        except cli_util.CLIInputError as e:
            print(str(e), file=sys.stderr)
            sys.exit(1)
    elif isinstance(meta_cert, dict):
        meta_cert_data = meta_cert
    else:
        msg = "ERROR: Meta-certificate must be a file path string or JSON object."
        print(msg, file=sys.stderr)
        raise cert_util.CertificateValidationError(msg)

    if allow_logic_mismatch is None:
        allow_logic_mismatch = os.getenv("UALBF_ALLOW_LOGIC_MISMATCH", "").lower() in (
            "1",
            "true",
            "yes",
        )

    if manifest_ctx is None:
        manifest_ctx = build_verified_manifest_context(
            manifest_path,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
        )

    if "node_certificates" not in meta_cert_data:
        return verify_certificate(
            None,
            manifest_path,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
            manifest_ctx=manifest_ctx,
            cert_data=meta_cert_data,
        )

    print(f"\n=== Verifying Meta-Certificate (Depth {current_depth}) ===")
    loaded_certs = meta_cert_data["node_certificates"]
    if not isinstance(loaded_certs, list):
        msg = "ERROR: 'node_certificates' field in meta-certificate must be a list."
        print(msg, file=sys.stderr)
        raise cert_util.CertificateValidationError(msg)

    is_conditional = meta_cert_data.get("is_conditional", False) or any(
        isinstance(c, dict) and c.get("is_conditional", False) for c in loaded_certs
    )
    conjecture = meta_cert_data.get("conjecture")
    if not conjecture:
        for c in loaded_certs:
            if isinstance(c, dict) and c.get("conjecture"):
                conjecture = c.get("conjecture")
                break
    if is_conditional or conjecture:
        conjecture_name = "Unknown"
        if conjecture:
            conjecture_name = conjecture.get("conjecture_name", "Unknown Conjecture")
        print("\n" + "!" * 80)
        print("! WARNING: THIS META-CERTIFICATE CONTAINS CONJECTURAL CERTIFICATES!")
        print(
            f"! Its validity is strictly conditional upon the unproven '{conjecture_name}'."
        )
        print("!" * 80 + "\n")

    verified_leaf_certs = []
    for i, nc in enumerate(loaded_certs):
        if isinstance(nc, dict) and "node_certificates" in nc:
            res = verify_meta_certificate(
                nc,
                manifest_path,
                current_depth=current_depth + 1,
                max_depth=max_depth,
                allow_missing_sources=allow_missing_sources,
                allow_logic_mismatch=allow_logic_mismatch,
                manifest_ctx=manifest_ctx,
            )
            if isinstance(res, list):
                verified_leaf_certs.extend(res)
            elif isinstance(res, dict):
                verified_leaf_certs.append(res)
        elif isinstance(nc, str):
            try:
                cert_util.validate_file_size(nc)
                nc_data = cli_util.load_json_file(
                    nc, description="node certificate", require_object=True
                )
            except cert_util.CertificateError as e:
                print(f"ERROR: {e}", file=sys.stderr)
                sys.exit(1)
            except cli_util.CLIInputError as e:
                print(str(e), file=sys.stderr)
                sys.exit(1)
            if isinstance(nc_data, dict) and "node_certificates" in nc_data:
                res = verify_meta_certificate(
                    nc_data,
                    manifest_path,
                    current_depth=current_depth + 1,
                    max_depth=max_depth,
                    allow_missing_sources=allow_missing_sources,
                    allow_logic_mismatch=allow_logic_mismatch,
                    manifest_ctx=manifest_ctx,
                )
                if isinstance(res, list):
                    verified_leaf_certs.extend(res)
                elif isinstance(res, dict):
                    verified_leaf_certs.append(res)
            else:
                verified_leaf = verify_certificate(
                    nc,
                    manifest_path,
                    allow_missing_sources=allow_missing_sources,
                    allow_logic_mismatch=allow_logic_mismatch,
                    manifest_ctx=manifest_ctx,
                    cert_data=nc_data,
                )
                verified_leaf_certs.append(verified_leaf)
        elif isinstance(nc, dict):
            verified_leaf = verify_certificate(
                None,
                manifest_path,
                allow_missing_sources=allow_missing_sources,
                allow_logic_mismatch=allow_logic_mismatch,
                manifest_ctx=manifest_ctx,
                cert_data=nc,
            )
            verified_leaf_certs.append(verified_leaf)
        else:
            msg = f"ERROR: Invalid node certificate format at index {i}."
            print(msg, file=sys.stderr)
            raise cert_util.CertificateValidationError(msg)

    if current_depth == 0 and verified_leaf_certs:
        check_continuity(verified_leaf_certs)
        verify_telemetry_paths(verified_leaf_certs)

    cert_util.verify_meta_certificate_envelope(
        meta_cert_data,
        manifest_path,
        verified_leaf_certs,
        precomputed_manifest_hash=manifest_ctx.manifest_hash,
    )

    print("✓ Meta-certificate signature (composite) verified.")
    return verified_leaf_certs


def discover_candidate_certificates(search_dir="."):
    """
    Scans search_dir non-recursively for candidate JSON certificate files.
    Matches standard certificate naming patterns such as meta_certificate.json,
    certificate*.json, *_cert.json, or *_certificate.json. Excludes manifest files.
    """
    candidate_patterns = [
        "meta_certificate.json",
        "certificate*.json",
        "*_cert.json",
        "*_certificate.json",
    ]
    manifest_patterns = [
        "*manifest*.json",
    ]

    candidates = set()
    try:
        entries = os.listdir(search_dir)
    except Exception:
        return []

    for entry in entries:
        full_path = os.path.join(search_dir, entry)
        if os.path.isfile(full_path) and entry.endswith(".json"):
            if any(
                fnmatch.fnmatch(entry.lower(), m_pat) for m_pat in manifest_patterns
            ):
                continue

            for pat in candidate_patterns:
                if fnmatch.fnmatch(entry.lower(), pat):
                    candidates.add(entry)
                    break

    return sorted(list(candidates))


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Verify UALBF Formal Exhaustion Certificate"
    )
    parser.add_argument(
        "--version",
        action="version",
        version="%(prog)s 0.1.0",
    )
    parser.add_argument(
        "--cert",
        nargs="+",
        default=None,
        help="Path(s) to formal_certificate.json",
    )
    parser.add_argument(
        "--manifest", default="proof_manifest.json", help="Path to proof_manifest.json"
    )
    parser.add_argument(
        "--trace",
        nargs="+",
        default=["trace.jsonl"],
        help="Path(s) to trace.jsonl file(s) or a directory of *.jsonl traces",
    )
    parser.add_argument(
        "--allow-conditional-traces",
        action="store_true",
        help="Exploratory opt-in: allow 'conditional:' trace records with a warning (NOT an unconditional proof)",
    )
    parser.add_argument(
        "--sidecar", default="overflow_sidecar.log", help="Path to overflow_sidecar.log"
    )
    parser.add_argument(
        "--allow-missing-sources",
        action="store_true",
        help="Allow verification without local Lean 4 proof source files",
    )
    parser.add_argument(
        "--min-rigor",
        type=float,
        default=None,
        help="Minimum acceptable rigor level (e.g. 0.05 for 5%%)",
    )
    parser.add_argument(
        "--allow-logic-mismatch",
        action="store_true",
        help="Allow execution to proceed despite logic/manifest hash mismatch",
    )
    parser.add_argument(
        "--proof-tree",
        default=None,
        help="Path to a proof-tree certificate JSON to verify via the Lean 4 checker",
    )
    parser.add_argument(
        "--validator-bin",
        default=None,
        help="Optional path to the compiled Lean 4 validator executable",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        default=False,
        help="Emit a machine-readable JSON result envelope on stdout and exit with typed exit codes",
    )
    return parser


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    return build_arg_parser().parse_args(argv)


def _extract_diagnostics(
    stdout_text: str,
    stderr_text: str,
    exc: BaseException | None = None,
) -> list[str]:
    diagnostics: list[str] = []
    seen: set[str] = set()

    def _add(line: str) -> None:
        cleaned = line.strip()
        if cleaned and cleaned not in seen:
            seen.add(cleaned)
            diagnostics.append(cleaned)

    for raw_line in stderr_text.splitlines():
        _add(raw_line)

    for raw_line in stdout_text.splitlines():
        stripped = raw_line.strip()
        lower = stripped.lower()
        if lower.startswith(("error:", "warning:")) or (
            "mismatch" in lower and not stripped.startswith("✓")
        ):
            _add(stripped)

    if isinstance(exc, cli_util.CLIInputError):
        _add(exc.message)
        if exc.hint:
            _add(f"Hint: {exc.hint}")

    return diagnostics


def _classify_verify_cert_exit_code(
    diagnostics: list[str],
    exc: BaseException | None = None,
) -> int:
    if isinstance(exc, cli_util.CLIInputError):
        return exc.exit_code

    error_lines = [d for d in diagnostics if not d.lower().startswith("warning:")]
    target_lines = error_lines if error_lines else diagnostics
    joined = "\n".join(target_lines).lower()

    manifest_markers = (
        "manifest/logic hash mismatch",
        "extension hash mismatch",
        "bounds manifest hash mismatch",
        "manifest hash mismatch",
        "manifest_hash mismatch",
        "manifest file",
        "failed to parse manifest json",
        "manifest is tainted",
        "is unverified in manifest",
        "does not contain bounds_manifest_hash",
        "bounds manifest",
        "manifest missing proof_files",
        "missing required proof source file",
        "unmanifested proof source file",
        "unverified tactic ('sorry' or 'admit')",
        "checksum mismatch for file",
        "checksum mismatch for theorem",
        "the formal proof is incomplete",
    )
    if any(marker in joined for marker in manifest_markers):
        return cli_util.EXIT_MANIFEST_ERROR

    config_markers = (
        "no trusted public key is pinned",
        "ualbf_trusted_public_key",
        "default certificate",
        "expected exactly one --trace file",
        "no .json certificate files found",
        "malformed json in certificate",
        "certificate file not found",
    )
    if any(marker in joined for marker in config_markers):
        return cli_util.EXIT_CONFIG_ERROR

    return cli_util.EXIT_RUNTIME_IO_ERROR


def _execute_verify_cli(args: argparse.Namespace, run_state: dict) -> None:
    summary = run_state["summary"]

    if args.proof_tree and args.cert is None:
        run_state["mode"] = "proof_tree"
        summary["proof_tree_path"] = args.proof_tree
        verify_proof_tree_file(args.proof_tree, validator_bin=args.validator_bin)
        sys.exit(0)

    allow_logic_mismatch = args.allow_logic_mismatch or (
        os.getenv("UALBF_ALLOW_LOGIC_MISMATCH", "").lower() in ("1", "true", "yes")
    )

    min_rigor = args.min_rigor
    if min_rigor is None:
        min_rigor = cli_util.get_env_var("UALBF_MIN_RIGOR", 0.0)

    allow_missing_sources = args.allow_missing_sources or cli_util.get_env_var(
        "UALBF_ALLOW_MISSING_SOURCES", False
    )

    summary["allow_logic_mismatch"] = bool(allow_logic_mismatch)
    summary["allow_missing_sources"] = bool(allow_missing_sources)
    summary["min_rigor"] = min_rigor

    if args.cert is None:
        default_cert = "formal_certificate.json"
        if os.path.exists(default_cert):
            certs = [default_cert]
        else:
            candidates = discover_candidate_certificates(".")
            if len(candidates) == 1:
                candidate = candidates[0]
                print(
                    f"Notice: Default certificate '{default_cert}' not found. "
                    f"Auto-discovered candidate certificate: '{candidate}'"
                )
                certs = [candidate]
            elif len(candidates) > 1:
                print(
                    f"ERROR: Default certificate '{default_cert}' not found.\n"
                    f"Multiple candidate certificate files found in working directory:",
                    file=sys.stderr,
                )
                for cand in candidates:
                    print(f"  - {cand}", file=sys.stderr)
                print(
                    "\nUsage: python3 verify_cert.py --cert <path_to_cert>",
                    file=sys.stderr,
                )
                sys.exit(1)
            else:
                print(
                    f"ERROR: Default certificate '{default_cert}' not found and no candidate certificate files exist in working directory.\n"
                    "Usage: python3 verify_cert.py --cert <path_to_cert>\n"
                    "For CLI details, run: python3 verify_cert.py --help",
                    file=sys.stderr,
                )
                sys.exit(1)
    else:
        certs = args.cert if isinstance(args.cert, list) else [args.cert]

    summary["cert_paths"] = list(certs)

    # If the user passed a single meta-certificate
    if len(certs) == 1 and not os.path.isdir(certs[0]):
        try:
            content_json = cert_util.BoundedJSONLoader().load_file(certs[0])
        except cert_util.CertificateError as e:
            raise cli_util.CLIInputError(
                f"ERROR: Failed to load certificate '{certs[0]}': {e}"
            ) from e
        except FileNotFoundError as e:
            raise cli_util.CLIInputError(
                f"ERROR: Certificate file not found: '{certs[0]}'."
            ) from e
        except json.JSONDecodeError as e:
            raise cli_util.CLIInputError(
                f"ERROR: Malformed JSON in certificate '{certs[0]}' "
                f"(line {e.lineno}, column {e.colno}): {e.msg}"
            ) from e
        except (OSError, UnicodeDecodeError) as e:
            raise cli_util.CLIInputError(
                f"ERROR: Failed to read certificate '{certs[0]}': {e}"
            ) from e

        if isinstance(content_json, dict) and "node_certificates" in content_json:
            run_state["mode"] = "meta_certificate"
            try:
                verified_leaves = verify_meta_certificate(
                    content_json,
                    args.manifest,
                    current_depth=0,
                    allow_missing_sources=allow_missing_sources,
                    allow_logic_mismatch=allow_logic_mismatch,
                )
                summary["verified_leaves"] = len(verified_leaves)
                verify_meta_certificate_traces(
                    verified_leaves,
                    args.trace,
                    allow_conditional_traces=args.allow_conditional_traces,
                )
                proof_tree_path = args.proof_tree or content_json.get("proof_tree_path")
                if proof_tree_path:
                    summary["proof_tree_path"] = proof_tree_path
                    verify_proof_tree_file(
                        proof_tree_path, validator_bin=args.validator_bin
                    )
                sys.exit(0)
            except cert_util.CertificateError as e:
                print(f"ERROR: {e}", file=sys.stderr)
                sys.exit(1)

    # Normal individual cert verification or aggregation
    cert_files = []
    for c in certs:
        if os.path.isdir(c):
            dir_certs = [
                os.path.join(c, f) for f in sorted(os.listdir(c)) if f.endswith(".json")
            ]
            if not dir_certs:
                raise cli_util.CLIInputError(
                    f"ERROR: No .json certificate files found in directory '{c}'.",
                    hint="Provide a directory containing one or more *.json certificate files or pass a certificate file path directly.",
                )
            cert_files.extend(dir_certs)
        else:
            cert_files.append(c)

    if not cert_files:
        raise cli_util.CLIInputError(
            "ERROR: No .json certificate files found to verify."
        )

    summary["cert_paths"] = list(cert_files)

    if len(cert_files) == 1:
        run_state["mode"] = "single_certificate"
        manifest_ctx = build_verified_manifest_context(
            args.manifest,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
        )
        cert = verify_certificate(
            cert_files[0],
            args.manifest,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
            manifest_ctx=manifest_ctx,
        )
        verify_telemetry_paths([cert])
        tel = cert.get("telemetry", {})
        summary["target_min_log10"] = tel.get("target_min_log10")
        summary["target_max_log10"] = tel.get("target_max_log10")
    else:
        run_state["mode"] = "aggregate"
        print(
            f"\n--- Aggregating and Verifying {len(cert_files)} Node Certificates ---"
        )
        manifest_ctx = build_verified_manifest_context(
            args.manifest,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
        )
        loaded_certs = []
        for cf in cert_files:
            loaded_certs.append(
                verify_certificate(
                    cf,
                    args.manifest,
                    allow_missing_sources=allow_missing_sources,
                    allow_logic_mismatch=allow_logic_mismatch,
                    manifest_ctx=manifest_ctx,
                )
            )

        check_continuity(loaded_certs)
        verify_telemetry_paths(loaded_certs)

        agg_tel = loaded_certs[0]["telemetry"].copy()

        all_path_ranges: list = []
        for c in loaded_certs:
            path_ranges = (
                c["telemetry"].get("path_ranges")
                or c["telemetry"].get("inner_paths")
                or []
            )
            all_path_ranges.extend(path_ranges)
        if all_path_ranges:
            agg_tel["path_ranges"] = all_path_ranges

        agg_tel["target_min_log10"] = loaded_certs[0]["telemetry"]["target_min_log10"]
        agg_tel["target_max_log10"] = loaded_certs[-1]["telemetry"]["target_max_log10"]
        agg_tel["total_branches_searched"] = sum(
            c["telemetry"]["total_branches_searched"] for c in loaded_certs
        )
        agg_tel["abundance_pruned"] = sum(
            c["telemetry"]["abundance_pruned"] for c in loaded_certs
        )
        agg_tel["raycast_pruned"] = sum(
            c["telemetry"]["raycast_pruned"] for c in loaded_certs
        )
        agg_tel["phase2_execution_time_ms"] = sum(
            c["telemetry"]["phase2_execution_time_ms"] for c in loaded_certs
        )
        agg_tel["total_execution_time_ms"] = sum(
            c["telemetry"]["total_execution_time_ms"] for c in loaded_certs
        )
        agg_tel["math_interruptions"] = sum(
            c["telemetry"]["math_interruptions"] for c in loaded_certs
        )
        if agg_tel["math_interruptions"] > 0:
            print(
                f"ERROR: Aggregated certificate set contains {agg_tel['math_interruptions']} math interruption(s). Rejecting master certificate aggregation.",
                file=sys.stderr,
            )
            sys.exit(1)
        assert (
            agg_tel["math_interruptions"] == 0
        ), f"Aggregated math_interruptions must be 0, got {agg_tel['math_interruptions']}"
        agg_tel["bounds_exceeded"] = any(
            c["telemetry"].get("bounds_exceeded", False) for c in loaded_certs
        )
        if agg_tel["bounds_exceeded"]:
            print(
                "ERROR: Aggregated certificate set contains bounds_exceeded == true. Rejecting master certificate aggregation.",
                file=sys.stderr,
            )
            sys.exit(1)

        agg_sigs = [c["signature"] for c in loaded_certs]

        any_conditional = any(c.get("is_conditional", False) for c in loaded_certs)
        conjecture_info = None
        for c in loaded_certs:
            if c.get("conjecture"):
                conjecture_info = c.get("conjecture")
                break

        all_comp_witnesses = []
        for c in loaded_certs:
            if c.get("compositeness_witnesses"):
                all_comp_witnesses.extend(c["compositeness_witnesses"])

        master_cert = {
            "meta_manifest_hash": loaded_certs[0]["manifest_hash"],
            "aggregated_signatures": agg_sigs,
            "telemetry": agg_tel,
            "total_nodes": len(loaded_certs),
            "node_certificates": loaded_certs,
            "is_conditional": any_conditional,
            "conjecture": conjecture_info,
            "compositeness_witnesses": (
                all_comp_witnesses if all_comp_witnesses else None
            ),
        }

        with open("meta_certificate.json", "w", encoding="utf-8") as f:
            json.dump(master_cert, f, indent=4)
        print("=== Master Meta-Certificate Generated: meta_certificate.json ===")
        summary["total_nodes"] = len(loaded_certs)
        summary["target_min_log10"] = agg_tel["target_min_log10"]
        summary["target_max_log10"] = agg_tel["target_max_log10"]
        summary["output_path"] = "meta_certificate.json"
        if args.proof_tree:
            summary["proof_tree_path"] = args.proof_tree
            verify_proof_tree_file(args.proof_tree, validator_bin=args.validator_bin)
        sys.exit(0)

    profile = tel.get("verification_profile")
    if profile:
        sampling_rate = profile.get("sampling_rate", 1.0)
        seed = profile.get("deterministic_seed", "N/A")
        confidence = sampling_rate * 100.0
        risk = (1.0 - sampling_rate) * 100.0
        summary["sampling_rate"] = sampling_rate
        print("\n--- Statistical Verification Profile ---")
        print(f"Sampling Rate: {sampling_rate:.4f} ({confidence:.2f}% Coverage)")
        print(f"Sampling Risk: {risk:.2f}%")
        print(f"Deterministic Seed: {seed}")

        if min_rigor > 0.0 and sampling_rate < min_rigor:
            print(
                f"ERROR: Certificate rigor ({sampling_rate}) is below the required minimum threshold ({min_rigor})."
            )
            sys.exit(1)
    else:
        print("\n--- Statistical Verification Profile ---")
        print("Status: Unknown Rigor")
        if min_rigor > 0.0:
            print(
                f"ERROR: Certificate lacks a verification profile, but a minimum rigor of {min_rigor} is required."
            )
            sys.exit(1)

    trace_paths = args.trace if isinstance(args.trace, list) else [args.trace]
    summary["trace_paths"] = list(trace_paths)
    if len(trace_paths) != 1:
        print(
            f"ERROR: Expected exactly one --trace file for a single certificate, got {len(trace_paths)}."
        )
        sys.exit(1)
    verify_trace_file(
        cert,
        trace_paths[0],
        allow_conditional_traces=args.allow_conditional_traces,
        manifest_path=args.manifest,
        manifest_ctx=manifest_ctx,
    )

    verify_sidecar_file(cert, args.sidecar)

    proof_tree_path = args.proof_tree or cert.get("proof_tree_path")
    if proof_tree_path:
        summary["proof_tree_path"] = proof_tree_path
        verify_proof_tree_file(proof_tree_path, validator_bin=args.validator_bin)


def main(argv: list[str] | None = None) -> None:
    args = parse_args(argv)
    run_state: dict = {
        "mode": (
            "proof_tree"
            if (args.proof_tree and args.cert is None)
            else "single_certificate"
        ),
        "summary": {
            "manifest_path": args.manifest,
            "trace_paths": (
                list(args.trace) if isinstance(args.trace, list) else [args.trace]
            ),
            "sidecar_path": args.sidecar,
            "proof_tree_path": args.proof_tree,
        },
    }

    if not args.json:
        _execute_verify_cli(args, run_state)
        return

    json_out = sys.stdout
    stdout_buf = io.StringIO()
    stderr_buf = io.StringIO()
    exit_code = cli_util.EXIT_SUCCESS
    caught_exc: BaseException | None = None

    with contextlib.redirect_stdout(stdout_buf), contextlib.redirect_stderr(stderr_buf):
        try:
            _execute_verify_cli(args, run_state)
        except SystemExit as exc:
            if exc.code in (None, 0):
                exit_code = cli_util.EXIT_SUCCESS
            else:
                caught_exc = exc
                diagnostics = _extract_diagnostics(
                    stdout_buf.getvalue(), stderr_buf.getvalue()
                )
                exit_code = _classify_verify_cert_exit_code(diagnostics)
        except cli_util.CLIInputError as exc:
            caught_exc = exc
            diagnostics = _extract_diagnostics(
                stdout_buf.getvalue(), stderr_buf.getvalue(), exc
            )
            exit_code = _classify_verify_cert_exit_code(diagnostics, exc)

    diagnostics = _extract_diagnostics(
        stdout_buf.getvalue(), stderr_buf.getvalue(), caught_exc
    )
    payload = {
        "status": "ok" if exit_code == cli_util.EXIT_SUCCESS else "error",
        "tool": "verify_cert",
        "mode": run_state["mode"],
        "exit_code": exit_code,
        "summary": run_state["summary"],
        "diagnostics": diagnostics,
    }
    cli_util.emit_json_result(payload, stream=json_out)
    if exit_code != cli_util.EXIT_SUCCESS:
        sys.exit(exit_code)


if __name__ == "__main__":
    cli_util.run_cli(main)
