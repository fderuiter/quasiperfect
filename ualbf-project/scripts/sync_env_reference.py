#!/usr/bin/env python3
"""
Deterministic synchronization and drift checker for `ualbf-project/ENV_REFERENCE.md`.

Validates `env_manifest.json` against `env_manifest.schema.json` and either:
- Writes the rendered Markdown table to `ualbf-project/ENV_REFERENCE.md` (default / `--write`).
- Verifies that `ualbf-project/ENV_REFERENCE.md` matches the rendered output byte-for-byte (`--check`).
"""

from __future__ import annotations

import argparse
import difflib
import json
import sys
from collections.abc import Sequence
from pathlib import Path

_PROJECT_ROOT = Path(__file__).resolve().parent.parent
_REPO_ROOT = _PROJECT_ROOT.parent
if str(_PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(_PROJECT_ROOT))

import env_util  # noqa: E402
import manifest_util  # noqa: E402


def parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    """Parse CLI arguments."""
    parser = argparse.ArgumentParser(
        description=(
            "Validate env_manifest.json and regenerate or check "
            "ualbf-project/ENV_REFERENCE.md."
        )
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        default=False,
        help="Verify ENV_REFERENCE.md matches rendered env_manifest.json without modifying files.",
    )
    mode.add_argument(
        "--write",
        action="store_true",
        default=False,
        help="Regenerate ENV_REFERENCE.md from env_manifest.json (default mode).",
    )
    parser.add_argument(
        "--manifest",
        type=Path,
        default=_REPO_ROOT / "env_manifest.json",
        help="Path to env_manifest.json.",
    )
    parser.add_argument(
        "--schema",
        type=Path,
        default=_REPO_ROOT / "env_manifest.schema.json",
        help="Path to env_manifest.schema.json.",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=_PROJECT_ROOT / "ENV_REFERENCE.md",
        help="Path to ENV_REFERENCE.md.",
    )
    return parser.parse_args(argv)


def sync_env_reference(
    *,
    manifest_path: Path,
    schema_path: Path,
    output_path: Path,
    check: bool = False,
) -> int:
    """Validate `env_manifest.json` and check or write `ENV_REFERENCE.md`."""
    try:
        manifest, _ = env_util.load_manifest_and_schema(
            str(manifest_path), str(schema_path)
        )
    except (FileNotFoundError, OSError, json.JSONDecodeError, ValueError) as exc:
        print(
            f"[ERROR] Failed to validate {manifest_path} against {schema_path}: {exc}",
            file=sys.stderr,
        )
        return 1

    expected = manifest_util.render_env_reference(manifest)

    if check:
        if not output_path.is_file():
            print(
                f"[ERROR] {output_path} does not exist. "
                "Run `make sync-env-reference` from ualbf-project/ to generate it.",
                file=sys.stderr,
            )
            return 1

        with output_path.open("r", encoding="utf-8", newline="") as handle:
            actual = handle.read()

        if actual != expected:
            diff = "".join(
                difflib.unified_diff(
                    actual.splitlines(keepends=True),
                    expected.splitlines(keepends=True),
                    fromfile=str(output_path),
                    tofile="rendered(env_manifest.json)",
                )
            )
            print(
                f"[ERROR] {output_path} is out of sync with {manifest_path}.",
                file=sys.stderr,
            )
            if diff:
                print(diff, file=sys.stderr, end="")
            print(
                "Run `make sync-env-reference` from ualbf-project/ to regenerate.",
                file=sys.stderr,
            )
            return 1

        print(f"[PASS] {output_path} is synchronized with {manifest_path}.")
        return 0

    output_path.parent.mkdir(parents=True, exist_ok=True)
    with output_path.open("w", encoding="utf-8", newline="\n") as handle:
        handle.write(expected)
    print(f"Wrote {output_path} from {manifest_path}.")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    args = parse_args(argv)
    return sync_env_reference(
        manifest_path=args.manifest,
        schema_path=args.schema,
        output_path=args.output,
        check=args.check,
    )


if __name__ == "__main__":
    sys.exit(main())
