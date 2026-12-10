#!/usr/bin/env python3
"""Refresh bindings, TCB file inventory, and TCB hashes in proof_manifest.json."""

from __future__ import annotations

import json
import sys
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from auditor_lib.manifest import (  # noqa: E402
    _compute_tcb_hashes,
    _populate_bindings,
    _populate_proof_files,
    _populate_tcb_files,
    _sync_theorem_checksums,
)


def main() -> int:
    manifest_path = PROJECT_ROOT / "proof_manifest.json"
    with manifest_path.open(encoding="utf-8") as handle:
        manifest = json.load(handle)

    failures: list[tuple[str, str | None]] = []
    _populate_bindings(
        manifest,
        str(PROJECT_ROOT),
        str(PROJECT_ROOT),
        lambda code, detail=None: failures.append((code, detail)),
    )
    if failures:
        raise RuntimeError(f"Binding refresh failed: {failures}")

    _populate_proof_files(manifest, str(PROJECT_ROOT))
    _sync_theorem_checksums(manifest)
    _populate_tcb_files(manifest, str(PROJECT_ROOT))
    manifest["verified_logic_hash"] = "0" * 64
    with manifest_path.open("w", encoding="utf-8") as handle:
        json.dump(manifest, handle, indent=2)
        handle.write("\n")

    _compute_tcb_hashes(manifest, str(PROJECT_ROOT))
    with manifest_path.open("w", encoding="utf-8") as handle:
        json.dump(manifest, handle, indent=2)
        handle.write("\n")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
