#!/usr/bin/env python3
"""Generate the untracked build-time tcb_manifest.json with live Rust TCB digests."""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from auditor_lib.manifest import (  # noqa: E402
    _compute_tcb_hashes,
    _populate_tcb_files,
)


def main() -> int:
    tcb_manifest_path = PROJECT_ROOT / "tcb_manifest.json"
    tcb_manifest: dict[str, Any] = {}

    _populate_tcb_files(tcb_manifest, str(PROJECT_ROOT))
    _compute_tcb_hashes(tcb_manifest, str(PROJECT_ROOT))

    if not tcb_manifest.get("verified_logic_hash"):
        raise RuntimeError(
            "Failed to compute verified_logic_hash for tcb_manifest.json"
        )

    with tcb_manifest_path.open("w", encoding="utf-8") as handle:
        json.dump(tcb_manifest, handle, indent=2)
        handle.write("\n")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
