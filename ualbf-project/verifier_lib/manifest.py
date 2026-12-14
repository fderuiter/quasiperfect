"""Run-scoped manifest, bounds, TCB logic hash, and Lean proof checksum verification."""

import os
import re
import sys
from collections.abc import Mapping
from typing import Any

import cert_util
import cli_util
import hash_util
import lean_util
from cert_util import VerifiedManifestContext
from verifier_lib.trace import _strip_lean_comments

_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def _load_and_check_manifest_status(
    manifest_path: str, loader: cert_util.BoundedJSONLoader
) -> tuple[dict[str, Any], str]:
    """Load manifest JSON, compute its hash, and reject unverified status."""
    if not os.path.exists(manifest_path):
        print(f"Error: Manifest file '{manifest_path}' not found.")
        sys.exit(1)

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

    return manifest, manifest_hash


def _verify_bounds_hash(
    manifest: dict[str, Any], manifest_path: str
) -> tuple[str, str]:
    """Verify that bounds_manifest.json exists and matches manifest['bounds_manifest_hash']."""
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
    return bounds_manifest_hash, bounds_path


def _compute_logic_hash(repo_root: str | None) -> tuple[str | None, str | None]:
    """Resolve rust-engine/src and compute the core TCB logic hash once if present."""
    if repo_root is not None:
        rust_src_dir = os.path.join(repo_root, "rust-engine", "src")
    else:
        rust_src_dir = os.path.join(
            os.path.dirname(_PROJECT_ROOT),
            "rust-engine",
            "src",
        )
        if not os.path.exists(rust_src_dir):
            rust_src_dir = os.path.join(_PROJECT_ROOT, "rust-engine", "src")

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

    return resolved_repo_root, computed_logic_hash


def _verify_proof_files(
    manifest: dict[str, Any],
    manifest_path: str,
    allow_missing: bool,
    loader: cert_util.BoundedJSONLoader,
) -> tuple[list[dict[str, Any]], bool, dict[str, str]]:
    """Verify physical Lean proof files, unmanifested files, tactics, and checksums."""
    print("\n--- Verifying Proof File Checksums ---")
    proof_files = manifest.get("proof_files", [])
    if not proof_files:
        print("ERROR: Manifest missing proof_files list.")
        sys.exit(1)

    has_physical_files = True
    proof_dir = None
    candidate_dirs: list[str] = []
    if manifest_path:
        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        candidate_dirs.extend(
            [
                manifest_dir,
                os.path.dirname(manifest_dir),
                os.path.join(manifest_dir, "lean4-proofs"),
            ]
        )
    candidate_dirs.extend(
        [
            os.path.dirname(_PROJECT_ROOT),
            os.path.join(_PROJECT_ROOT, "lean4-proofs"),
        ]
    )
    for cand in candidate_dirs:
        if os.path.isdir(cand) and any(
            os.path.exists(os.path.join(cand, pf.get("file", ""))) for pf in proof_files
        ):
            proof_dir = cand
            break
    if not proof_dir or not os.path.exists(proof_dir):
        if manifest_path:
            manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
            if os.path.isdir(os.path.join(manifest_dir, "lean4-proofs")):
                proof_dir = os.path.join(manifest_dir, "lean4-proofs")
            else:
                proof_dir = manifest_dir
        else:
            proof_dir = os.path.join(_PROJECT_ROOT, "lean4-proofs")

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
        print(
            "INFO: Physical source files are missing; skipping physical proof file content checksum validation and tactic checks (--allow-missing-sources enabled)."
        )
        return proof_files, has_physical_files, file_hashes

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
    return proof_files, has_physical_files, file_hashes


def _resolve_local_file_hash(
    rel_file: str,
    base_dir: str,
    file_hashes: Mapping[str, str],
    bounds_manifest_hash: str | None,
    checked_hashes: dict[str, str],
) -> str | None:
    """Return the local SHA-256 digest for rel_file if present, reusing cached hashes."""
    if rel_file in checked_hashes:
        return checked_hashes[rel_file]

    if rel_file == "bounds_manifest.json" and bounds_manifest_hash:
        checked_hashes[rel_file] = bounds_manifest_hash
        return bounds_manifest_hash

    if rel_file.startswith("lean4-proofs/"):
        lean_rel = rel_file[len("lean4-proofs/") :]
        if lean_rel in file_hashes:
            checked_hashes[rel_file] = file_hashes[lean_rel]
            return file_hashes[lean_rel]

    full_path = os.path.join(base_dir, rel_file)
    if not os.path.exists(full_path):
        return None

    computed = hash_util.hash_file_bounded(full_path)
    checked_hashes[rel_file] = computed
    return computed


def verify_tcb_files_against_disk(
    tcb_files: Any,
    base_dir: str | None,
    resolved_repo_root: str | None,
    file_hashes: Mapping[str, str],
    bounds_manifest_hash: str | None,
    allow_logic_mismatch: bool,
    *,
    checked_hashes: dict[str, str] | None = None,
    source_label: str = "TCB manifest",
) -> int:
    """Verify a list of {file, checksum} TCB file digests against on-disk sources."""
    if not isinstance(tcb_files, list) or not tcb_files:
        return 0
    if not base_dir or not os.path.isdir(base_dir):
        return 0

    effective_allow_logic_mismatch = bool(allow_logic_mismatch) or cli_util.get_env_var(
        "UALBF_ALLOW_LOGIC_MISMATCH", False
    )
    cache = checked_hashes if checked_hashes is not None else {}

    verified_tcb_files = 0
    for entry in tcb_files:
        if not isinstance(entry, dict):
            continue
        rel_file = entry.get("file")
        expected_checksum = entry.get("checksum")
        if not rel_file or not expected_checksum:
            continue
        computed = _resolve_local_file_hash(
            rel_file,
            base_dir,
            file_hashes,
            bounds_manifest_hash,
            cache,
        )
        if computed is None:
            if resolved_repo_root is not None:
                msg = f"TCB source file '{rel_file}' listed in {source_label} is missing on disk!"
                if not effective_allow_logic_mismatch:
                    print(f"ERROR: {msg}", file=sys.stderr)
                    sys.exit(1)
                print(f"WARNING: {msg}")
            continue
        verified_tcb_files += 1
        if computed != expected_checksum:
            msg = (
                f"TCB file checksum mismatch for '{rel_file}'!\n"
                f"Expected: {expected_checksum}\n"
                f"Computed: {computed}"
            )
            if not effective_allow_logic_mismatch:
                print(f"ERROR: {msg}", file=sys.stderr)
                sys.exit(1)
            print(f"WARNING: {msg}")

    if verified_tcb_files > 0:
        print(f"✓ Verified {verified_tcb_files} {source_label} file checksum(s).")
    return verified_tcb_files


def _verify_tcb_and_cross_language_files(
    manifest: dict[str, Any],
    manifest_path: str,
    resolved_repo_root: str | None,
    file_hashes: dict[str, str],
    bounds_manifest_hash: str | None,
    allow_logic_mismatch: bool,
) -> None:
    """Verify cross_language_bindings file_checksums and any legacy manifest tcb_files digests."""
    effective_allow_logic_mismatch = bool(allow_logic_mismatch) or cli_util.get_env_var(
        "UALBF_ALLOW_LOGIC_MISMATCH", False
    )

    base_dir = resolved_repo_root
    if base_dir is None and manifest_path:
        base_dir = os.path.dirname(os.path.abspath(manifest_path))
    if not base_dir or not os.path.isdir(base_dir):
        return

    checked_hashes: dict[str, str] = {}

    bindings = manifest.get("cross_language_bindings", [])
    verified_binding_files = 0
    for binding in bindings:
        if not isinstance(binding, dict):
            continue
        file_checksums = binding.get("file_checksums", {})
        if not isinstance(file_checksums, dict):
            continue
        for rel_file, expected_checksum in file_checksums.items():
            computed = _resolve_local_file_hash(
                rel_file,
                base_dir,
                file_hashes,
                bounds_manifest_hash,
                checked_hashes,
            )
            if computed is None:
                continue
            verified_binding_files += 1
            if computed != expected_checksum:
                msg = (
                    f"Cross-language binding file checksum mismatch for '{rel_file}'!\n"
                    f"Expected: {expected_checksum}\n"
                    f"Computed: {computed}"
                )
                if not effective_allow_logic_mismatch:
                    print(f"ERROR: {msg}", file=sys.stderr)
                    sys.exit(1)
                print(f"WARNING: {msg}")

    if verified_binding_files > 0:
        print(
            f"✓ Verified {verified_binding_files} cross-language binding file checksum(s)."
        )

    verify_tcb_files_against_disk(
        manifest.get("tcb_files", []),
        base_dir,
        resolved_repo_root,
        file_hashes,
        bounds_manifest_hash,
        effective_allow_logic_mismatch,
        checked_hashes=checked_hashes,
        source_label="TCB manifest",
    )


def _verify_theorem_checksums_and_summary(
    manifest: dict[str, Any],
    manifest_path: str,
    allow_missing: bool,
    file_hashes: dict[str, str],
) -> tuple[int, int, int]:
    """Verify per-theorem checksums and enforce zero sorries / disallowed axioms."""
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
        elif (
            status == "proven"
            or status == "axiom"
            and thm.get("name") in allowed_axioms
        ):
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

    return len(theorems), unconditional_proven_count, conjectural_count


def build_verified_manifest_context(
    manifest_path: str,
    allow_missing_sources: bool = False,
    allow_logic_mismatch: bool = False,
    repo_root: str | None = None,
) -> VerifiedManifestContext:
    """
    Executes all certificate-independent manifest, bounds, TCB, Lean proof source,
    and theorem checksum/status checks once per verification run and returns an
    immutable VerifiedManifestContext.

    Never cache or share the returned context across separate runs.
    """
    loader = cert_util.BoundedJSONLoader()
    manifest, manifest_hash = _load_and_check_manifest_status(manifest_path, loader)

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

    bounds_manifest_hash, bounds_path = _verify_bounds_hash(manifest, manifest_path)
    resolved_repo_root, computed_logic_hash = _compute_logic_hash(repo_root)
    proof_files, has_physical_files, file_hashes = _verify_proof_files(
        manifest, manifest_path, allow_missing, loader
    )
    _verify_tcb_and_cross_language_files(
        manifest,
        manifest_path,
        resolved_repo_root,
        file_hashes,
        bounds_manifest_hash,
        allow_logic_mismatch,
    )
    total_theorems, unconditional_proven_count, conjectural_count = (
        _verify_theorem_checksums_and_summary(
            manifest, manifest_path, allow_missing, file_hashes
        )
    )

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
        total_theorems=total_theorems,
        unconditional_proven_count=unconditional_proven_count,
        conjectural_count=conjectural_count,
        proof_files_count=len(proof_files),
    )
