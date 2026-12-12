"""Trace canonicalization, strict trace auditing, and sidecar verification."""

import os
import re
import subprocess
import sys
from collections.abc import Sequence
from typing import Any

import cert_util
import hash_util
from cert_util import VerifiedManifestContext
from verifier_lib import resolve_verify_cert_attr
from verifier_lib.proof_tree import _build_validator_env, find_lean_validator

_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

NON_PRUNING_DIAGNOSTIC_REASONS = frozenset(
    {"euler_ceiling", "raycast", "omitted_tail_raycast"}
)


def _partition_sort_rank(partition: object) -> int:
    if partition == "divisible_by_3":
        return 0
    if partition == "coprime_to_3":
        return 1
    return 2


def _canonicalize_and_parse_trace(
    trace_path: str,
) -> tuple[str, str, list[tuple[str, Any, Exception | None]]]:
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
    with open(trace_path, encoding="utf-8") as f:
        lines = f.readlines()

    loader = cert_util.BoundedJSONLoader()
    records: list[tuple[int, Any, Any, str, Any, Exception | None]] = []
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


def canonicalize_trace(trace_path: str) -> str:
    """
    Sorts parallel trace log lines deterministically by (partition_rank, work_unit_id, step_index, line).
    Matches Rust's `canonicalize_trace_file` in `rust-engine/src/trace.rs`.
    Returns sorted canonical content in memory without writing to disk.
    """
    canonical_content, _, _ = _canonicalize_and_parse_trace(trace_path)
    return canonical_content


_LEAN_OUTSIDE_RE = re.compile(r'--[^\n]*|/\-|"(?:[^"\\]|\\[\s\S])*"?')
_LEAN_BLOCK_RE = re.compile(r"/\-|\-/")


def _strip_lean_comments(source: str) -> str:
    """Strip Lean 4 line (`--`) and nested block (`/- ... -/`) comments."""
    result: list[str] = []
    pos = 0
    n = len(source)
    block_depth = 0

    while pos < n:
        if block_depth == 0:
            match = _LEAN_OUTSIDE_RE.search(source, pos)
            if match is None:
                result.append(source[pos:])
                break
            start, end = match.span()
            if start > pos:
                result.append(source[pos:start])
            tok = match.group()
            if tok == "/-":
                block_depth = 1
            elif tok.startswith('"'):
                result.append(tok)
            pos = end
        else:
            match = _LEAN_BLOCK_RE.search(source, pos)
            if match is None:
                nl = source.count("\n", pos)
                if nl:
                    result.append("\n" * nl)
                break
            start, end = match.span()
            nl = source.count("\n", pos, start)
            if nl:
                result.append("\n" * nl)
            if match.group() == "/-":
                block_depth += 1
            else:
                block_depth -= 1
            pos = end
    return "".join(result)


def _extract_proven_manifest_theorems(manifest: dict[str, Any]) -> set[str]:
    """Extract the set of theorem names marked 'proven' from a parsed manifest dict."""
    proven = set()
    for thm in manifest.get("theorems", []):
        if isinstance(thm, dict) and thm.get("status") == "proven":
            name = thm.get("name")
            if isinstance(name, str) and name.strip():
                proven.add(name.strip())
    return proven


def _load_proven_manifest_theorems(manifest_path: str | None) -> set[str] | None:
    """Load the set of theorem names marked 'proven' in proof_manifest.json."""
    if not manifest_path or not os.path.exists(manifest_path):
        return None
    manifest = cert_util.BoundedJSONLoader().load_file(manifest_path)
    return _extract_proven_manifest_theorems(manifest)


def _validate_trace_record(
    line: str,
    record: Any,
    proven_theorems: set[str] | None,
    allow_conditional_traces: bool,
    manifest_path: str | None,
) -> tuple[bool, bool]:
    """Validate a single parsed trace JSONL record and return (is_diagnostic, is_conditional)."""
    if not isinstance(record, dict):
        print(f"ERROR: Invalid trace record (expected JSON object): {line}")
        sys.exit(1)

    reason = record.get("reason")
    if not isinstance(reason, str) or not reason.strip():
        print(f"ERROR: Invalid trace record missing reason: {line}")
        sys.exit(1)

    if reason == "unconditional_starvation" and (
        "max_allowed" not in record
        or "static_best_remaining" not in record
        or "lhs" not in record
        or "rhs" not in record
    ):
        print(f"ERROR: Trace record missing hypothesis variables: {line}")
        sys.exit(1)

    if reason == "omitted_tail_starvation" and (
        "lhs" not in record or "rhs" not in record or "k_tail" not in record
    ):
        print(
            f"ERROR: Trace record missing omitted_tail_starvation witness fields: {line}"
        )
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
        return True, False
    if status_stripped.startswith("lean:") and status_stripped[len("lean:") :].strip():
        if proven_theorems is not None:
            lean_tag = status_stripped[len("lean:") :].strip().split()[0]
            if lean_tag.startswith("UALBF.") and lean_tag not in proven_theorems:
                print(
                    f"ERROR: Trace record cites Lean theorem '{lean_tag}' which is not "
                    f"a proven theorem in manifest '{manifest_path}': {line}"
                )
                sys.exit(1)
        return False, False
    if (
        allow_conditional_traces
        and status_stripped.startswith("conditional:")
        and status_stripped[len("conditional:") :].strip()
    ):
        return False, True

    print(
        f"ERROR: Disallowed verification_status '{status_stripped}' "
        f"for trace record (reason='{reason}'). "
        "Strict auditing requires a 'lean:' theorem tag on all prune records."
    )
    sys.exit(1)


def verify_trace_file(
    cert: dict[str, Any],
    trace_path: str,
    allow_conditional_traces: bool = False,
    manifest_path: str | None = None,
    manifest_ctx: VerifiedManifestContext | None = None,
    preloaded_trace: tuple[str, list[tuple[str, Any, Exception | None]]] | None = None,
) -> None:
    print("\n--- Verifying Trace ---")
    if not os.path.exists(trace_path):
        print(f"ERROR: Trace file '{trace_path}' not found.")
        sys.exit(1)

    try:
        cert_util.validate_file_size(trace_path)
    except cert_util.CertificateError as e:
        print(f"ERROR: {e}")
        sys.exit(1)

    proven_theorems: set[str] | None
    effective_manifest_path: str | None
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
        canon_parse_fn = resolve_verify_cert_attr(
            "_canonicalize_and_parse_trace", _canonicalize_and_parse_trace
        )
        _, computed_hash, sorted_entries = canon_parse_fn(trace_path)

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
            is_diag, is_cond = _validate_trace_record(
                line,
                record,
                proven_theorems,
                allow_conditional_traces,
                effective_manifest_path,
            )
            if is_diag:
                diagnostic_records += 1
            elif is_cond:
                conditional_records += 1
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
    leaf_certs: Sequence[dict[str, Any]],
    trace_paths: str | Sequence[str] | None,
    allow_conditional_traces: bool = False,
    manifest_path: str | None = None,
    manifest_ctx: VerifiedManifestContext | None = None,
) -> None:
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

    canon_parse_fn = resolve_verify_cert_attr(
        "_canonicalize_and_parse_trace", _canonicalize_and_parse_trace
    )
    required_hashes = {leaf["telemetry"]["trace_hash"] for leaf in leaf_certs}
    hash_to_trace: dict[str, tuple[str, list]] = {}
    for candidate in candidate_files:
        try:
            cert_util.validate_file_size(candidate)
        except cert_util.CertificateError as e:
            print(f"ERROR: {e}")
            sys.exit(1)
        _, digest, sorted_entries = canon_parse_fn(candidate)
        if digest in required_hashes and digest not in hash_to_trace:
            hash_to_trace[digest] = (candidate, sorted_entries)

    verify_trace_fn = resolve_verify_cert_attr("verify_trace_file", verify_trace_file)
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
        verify_trace_fn(
            leaf,
            matched_trace,
            allow_conditional_traces=allow_conditional_traces,
            manifest_path=manifest_path,
            manifest_ctx=manifest_ctx,
            preloaded_trace=(expected_hash, sorted_entries),
        )
        audited_digests.add(expected_hash)

    print(f"✓ All {len(leaf_certs)} meta-certificate leaf trace digest(s) verified.")


def _extract_sidecar_hash(cert: Any) -> str | None:
    """Return the declared sidecar digest from a certificate or None if absent."""
    if not isinstance(cert, dict):
        return None
    tel = cert.get("telemetry")
    tel_dict = tel if isinstance(tel, dict) else {}
    raw = (
        tel_dict.get("sidecar_hash")
        or tel_dict.get("sidecar_log_digest")
        or cert.get("sidecar_hash")
        or cert.get("sidecar_log_digest")
    )
    if isinstance(raw, str) and raw.strip():
        return raw.strip()
    return None


def _extract_sidecar_resolution_hash(cert: dict[str, Any]) -> str | None:
    telemetry = cert.get("telemetry")
    tel_dict = telemetry if isinstance(telemetry, dict) else {}
    raw = tel_dict.get("sidecar_resolution_hash") or cert.get("sidecar_resolution_hash")
    if isinstance(raw, str) and raw.strip():
        return raw.strip()
    return None


def _extract_target_max_log10(cert: dict[str, Any]) -> int | None:
    telemetry = cert.get("telemetry")
    tel_dict = telemetry if isinstance(telemetry, dict) else {}
    raw = tel_dict.get("target_max_log10")
    if raw is None:
        raw = cert.get("target_max_log10")
    if isinstance(raw, int) and not isinstance(raw, bool) and raw >= 0:
        return raw
    return None


def _sidecar_has_records(sidecar_path: str) -> bool:
    with open(sidecar_path, encoding="utf-8") as f:
        for line in f:
            if line.strip():
                return True
    return False


def verify_sidecar_resolution_bundle(
    bundle_path: str,
    raw_sidecar_path: str | None = None,
    expected_sha256: str | None = None,
    validator_bin: str | None = None,
    target_max_log10: int | None = None,
    target_bound: int | None = None,
) -> None:
    """Verify a sidecar resolution witness bundle's digest, schema, and Lean 4 proofs."""
    print("\n--- Verifying Sidecar Resolution Witness Bundle ---")
    if (target_max_log10 is None) == (target_bound is None):
        print(
            "ERROR: Sidecar resolution bundle verification requires exactly one of "
            "target_max_log10 or target_bound.",
            file=sys.stderr,
        )
        sys.exit(1)

    if target_max_log10 is not None:
        if (
            not isinstance(target_max_log10, int)
            or isinstance(target_max_log10, bool)
            or target_max_log10 < 0
        ):
            print(
                f"ERROR: Invalid target_max_log10 for sidecar resolution verification: {target_max_log10!r}",
                file=sys.stderr,
            )
            sys.exit(1)
        effective_target_bound = 10**target_max_log10
    else:
        assert target_bound is not None
        if (
            not isinstance(target_bound, int)
            or isinstance(target_bound, bool)
            or target_bound < 0
        ):
            print(
                f"ERROR: Invalid target_bound for sidecar resolution verification: {target_bound!r}",
                file=sys.stderr,
            )
            sys.exit(1)
        effective_target_bound = target_bound

    if not os.path.exists(bundle_path):
        print(
            f"ERROR: Sidecar resolution bundle '{bundle_path}' not found.",
            file=sys.stderr,
        )
        sys.exit(1)

    try:
        cert_util.validate_file_size(bundle_path)
        computed_hash = hash_util.hash_file_bounded(bundle_path)
    except cert_util.CertificateError as e:
        print(f"ERROR: {e}", file=sys.stderr)
        sys.exit(1)

    if expected_sha256 and computed_hash != expected_sha256:
        print(
            f"ERROR: Sidecar resolution bundle hash mismatch!\n"
            f"Expected: {expected_sha256}\nGot:      {computed_hash}",
            file=sys.stderr,
        )
        sys.exit(1)

    try:
        cert_util.validate_sidecar_resolution_bundle_schema(
            bundle_path, min_target_bound=effective_target_bound
        )
    except cert_util.CertificateValidationError as e:
        print(
            f"ERROR: Sidecar resolution bundle schema validation failed: {e}",
            file=sys.stderr,
        )
        sys.exit(1)

    find_fn = resolve_verify_cert_attr("find_lean_validator", find_lean_validator)
    vbin = validator_bin or find_fn(_PROJECT_ROOT)
    if not vbin or not os.path.isfile(vbin):
        print(
            "ERROR: Sidecar resolution witness verification requires the compiled Lean 4 validator binary "
            "(build with `make -C ualbf-project lean` or set UALBF_VALIDATOR_BIN).",
            file=sys.stderr,
        )
        sys.exit(1)

    cmd = [vbin, "--sidecar-resolution", bundle_path]
    if target_max_log10 is not None:
        cmd.extend(["--target-max-log10", str(target_max_log10)])
    else:
        assert target_bound is not None
        cmd.extend(["--target-bound", str(target_bound)])
    if raw_sidecar_path:
        cmd.extend(["--raw-sidecar", raw_sidecar_path])
    if expected_sha256:
        cmd.extend(["--expected-sha256", expected_sha256])

    env = _build_validator_env(_PROJECT_ROOT)
    subproc_mod = resolve_verify_cert_attr("subprocess", subprocess)
    proc = subproc_mod.run(cmd, env=env, capture_output=True, text=True)
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout or "").strip()
        print(
            f"ERROR: Lean 4 validator rejected sidecar resolution bundle '{bundle_path}': {detail}",
            file=sys.stderr,
        )
        sys.exit(1)

    print(
        f"✓ Sidecar resolution witness bundle verified via Lean 4 validator ({computed_hash})."
    )


def verify_sidecar_file(
    cert: dict[str, Any], sidecar_path: str, require_sidecar: bool = False
) -> None:
    print("\n--- Verifying Sidecar Log Digest & Schema ---")
    expected_hash = _extract_sidecar_hash(cert)

    if not expected_hash:
        if require_sidecar:
            print(
                "ERROR: Certificate does not contain a sidecar log digest, "
                "but --require-sidecar is enabled.",
                file=sys.stderr,
            )
            sys.exit(1)
        print("INFO: Certificate does not contain sidecar log digest.")
        return

    if not os.path.exists(sidecar_path):
        print(
            f"ERROR: Sidecar log file '{sidecar_path}' not found, but certificate requires sidecar digest ({expected_hash}).",
            file=sys.stderr,
        )
        sys.exit(1)

    try:
        cert_util.validate_file_size(sidecar_path)
        computed_hash = hash_util.hash_file_bounded(sidecar_path)
    except cert_util.CertificateError as e:
        print(f"ERROR: {e}", file=sys.stderr)
        sys.exit(1)

    if computed_hash != expected_hash:
        print(
            f"ERROR: Sidecar log hash mismatch!\nExpected: {expected_hash}\nGot:      {computed_hash}",
            file=sys.stderr,
        )
        sys.exit(1)

    try:
        cert_util.validate_sidecar_schema(sidecar_path)
    except cert_util.CertificateValidationError as e:
        print(f"ERROR: Sidecar log schema validation failed: {e}", file=sys.stderr)
        sys.exit(1)

    print(f"✓ Sidecar log digest and schema verified ({computed_hash}).")

    expected_resolution_hash = _extract_sidecar_resolution_hash(cert)
    has_records = _sidecar_has_records(sidecar_path)
    if not expected_resolution_hash:
        if has_records or require_sidecar:
            print(
                "ERROR: Sidecar log requires Lean 4 witness resolution, but certificate "
                "does not contain 'sidecar_resolution_hash'.",
                file=sys.stderr,
            )
            sys.exit(1)
        return

    target_max_log10 = _extract_target_max_log10(cert)
    if target_max_log10 is None:
        print(
            "ERROR: Certificate is missing a valid non-negative integer 'target_max_log10' "
            "required to verify sidecar resolution overflow bounds.",
            file=sys.stderr,
        )
        sys.exit(1)

    resolution_path = f"{sidecar_path}.resolution.json"
    verify_sidecar_resolution_bundle(
        resolution_path,
        raw_sidecar_path=sidecar_path,
        expected_sha256=expected_resolution_hash,
        target_max_log10=target_max_log10,
    )


def verify_meta_certificate_sidecars(
    leaf_certs: Sequence[dict[str, Any]],
    sidecar_paths: str | Sequence[str] | None,
    require_sidecar: bool = False,
) -> None:
    """
    Match and validate sidecar log files by content hash for every certificate
    that declares a sidecar digest (or for every certificate when require_sidecar=True).
    """
    print("\n--- Verifying Meta-Certificate Leaf Sidecars ---")
    if not leaf_certs:
        print(
            "ERROR: Meta-certificate contains no leaf certificates to audit for sidecars.",
            file=sys.stderr,
        )
        sys.exit(1)

    leaves_requiring_sidecar: list[tuple[int, dict, str]] = []
    for idx, leaf in enumerate(leaf_certs):
        expected_hash = _extract_sidecar_hash(leaf)
        if not expected_hash:
            if require_sidecar:
                print(
                    f"ERROR: Leaf certificate #{idx} does not contain a sidecar log digest, "
                    "but --require-sidecar is enabled.",
                    file=sys.stderr,
                )
                sys.exit(1)
        else:
            leaves_requiring_sidecar.append((idx, leaf, expected_hash))

    if not leaves_requiring_sidecar:
        print("INFO: No certificates declare a sidecar log digest.")
        return

    if isinstance(sidecar_paths, str):
        sidecar_path_list = [sidecar_paths]
    else:
        sidecar_path_list = list(sidecar_paths or [])

    candidate_files: list[str] = []
    seen_paths: set[str] = set()

    def _add_candidate(path: str) -> None:
        abs_p = os.path.abspath(path)
        if abs_p not in seen_paths:
            seen_paths.add(abs_p)
            candidate_files.append(path)

    for sp in sidecar_path_list:
        if os.path.isdir(sp):
            for entry in sorted(os.listdir(sp)):
                full_entry = os.path.join(sp, entry)
                if os.path.isfile(full_entry) and not entry.endswith(".json"):
                    _add_candidate(full_entry)
        elif os.path.isfile(sp):
            _add_candidate(sp)
        else:
            print(
                f"ERROR: Sidecar path '{sp}' not found, but certificate(s) require sidecar digest(s).",
                file=sys.stderr,
            )
            sys.exit(1)

    for leaf in leaf_certs:
        leaf_sidecar_path = leaf.get("sidecar_path") if isinstance(leaf, dict) else None
        if isinstance(leaf_sidecar_path, str) and os.path.isfile(leaf_sidecar_path):
            _add_candidate(leaf_sidecar_path)

    if not candidate_files:
        print(
            "ERROR: No sidecar files found to match required certificate sidecar digest(s).",
            file=sys.stderr,
        )
        sys.exit(1)

    required_hashes = {h for _, _, h in leaves_requiring_sidecar}
    hash_to_sidecar: dict[str, str] = {}
    for candidate in candidate_files:
        try:
            cert_util.validate_file_size(candidate)
            digest = hash_util.hash_file_bounded(candidate)
        except cert_util.CertificateError as e:
            print(f"ERROR: {e}", file=sys.stderr)
            sys.exit(1)
        if digest in required_hashes and digest not in hash_to_sidecar:
            hash_to_sidecar[digest] = candidate

    verify_sidecar_fn = resolve_verify_cert_attr(
        "verify_sidecar_file", verify_sidecar_file
    )
    audited_digests: set[str] = set()
    for idx, leaf, expected_hash in leaves_requiring_sidecar:
        if expected_hash in audited_digests:
            continue
        matched_path = hash_to_sidecar.get(expected_hash)
        if matched_path is None:
            print(
                f"ERROR: No sidecar file matches leaf certificate #{idx} "
                f"sidecar digest '{expected_hash}'.",
                file=sys.stderr,
            )
            sys.exit(1)
        verify_sidecar_fn(leaf, matched_path, require_sidecar=require_sidecar)
        audited_digests.add(expected_hash)

    print(
        f"✓ All {len(leaves_requiring_sidecar)} certificate sidecar digest(s) verified."
    )
