"""
Unit tests for scripts/check_action_pins.py
===========================================

Covers:
  - Valid 40-character commit SHA pins (unquoted, quoted, with comments, sub-paths)
  - Local composite action references (./.github/actions/...) allowed
  - Mutable major/semver tags and branch refs rejected
  - Short, overlong, non-hexadecimal, missing-ref, and empty uses: lines rejected
  - Comment lines and YAML block scalars (run: |, script: |) ignored
  - End-to-end check on the actual repository passes with exit code 0
"""

import sys
from pathlib import Path

import pytest

project_root = Path(__file__).resolve().parent.parent
scripts_dir = project_root / "scripts"
if str(scripts_dir) not in sys.path:
    sys.path.insert(0, str(scripts_dir))

import check_action_pins  # noqa: E402

VALID_SHA = "3d3c42e5aac5ba805825da76410c181273ba90b1"


def _write_workflow(tmp_path: Path, rel_path: str, content: str) -> Path:
    target = tmp_path / rel_path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(content, encoding="utf-8")
    return target


def test_repo_passes_pin_check():
    rc = check_action_pins.main([])
    assert rc == 0


def test_valid_pins_and_local_actions_pass(tmp_path: Path):
    _write_workflow(
        tmp_path,
        ".github/workflows/ci.yml",
        f"""\
name: CI
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@{VALID_SHA} # v7.0.1
      - name: Quoted pin
        uses: "actions/upload-artifact@{VALID_SHA}" # v7.0.2
      - name: Single quoted sub-path pin
        uses: 'owner/repo/sub/action@{VALID_SHA}'
      - name: Local composite action
        uses: ./.github/actions/setup-nix
""",
    )
    _write_workflow(
        tmp_path,
        ".github/actions/setup-nix/action.yml",
        f"""\
name: Setup Nix
runs:
  using: composite
  steps:
    - uses: cachix/install-nix-action@{VALID_SHA} # v31.11.5
""",
    )

    rc = check_action_pins.main(["--repo-root", str(tmp_path)])
    assert rc == 0


@pytest.mark.parametrize(
    "bad_uses_line",
    [
        "uses: actions/checkout@v7",
        "uses: actions/checkout@v7.0.1",
        "uses: actions/checkout@main",
        "uses: actions/checkout@3d3c42e",
        f"uses: actions/checkout@{VALID_SHA[:39]}",
        f"uses: actions/checkout@{VALID_SHA}a",
        "uses: actions/checkout@zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz",
        "uses: actions/checkout",
        "uses: docker://alpine:3.20",
        "uses: ",
    ],
)
def test_unpinned_or_malformed_references_fail(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], bad_uses_line: str
):
    _write_workflow(
        tmp_path,
        ".github/workflows/bad.yml",
        f"""\
name: Bad Workflow
jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - {bad_uses_line}
""",
    )

    rc = check_action_pins.main(["--repo-root", str(tmp_path)])
    assert rc == 1
    captured = capsys.readouterr()
    assert "ERROR:" in captured.err


def test_comments_and_block_scalars_are_ignored(tmp_path: Path):
    _write_workflow(
        tmp_path,
        ".github/workflows/scripts.yml",
        f"""\
name: Scripts
jobs:
  run:
    runs-on: ubuntu-latest
    steps:
      # - uses: actions/checkout@v7
      - uses: actions/checkout@{VALID_SHA} # v7.0.1
      - name: Run inline script mentioning uses
        run: |
          echo "uses: actions/checkout@v7"

          uses: example/not-a-real-step@v1
      - name: Next step after block scalar
        uses: ./.github/actions/local-step
""",
    )

    rc = check_action_pins.main(["--repo-root", str(tmp_path)])
    assert rc == 0


def test_block_scalar_followed_by_unpinned_step_still_fails(tmp_path: Path):
    _write_workflow(
        tmp_path,
        ".github/workflows/after_block.yml",
        """\
name: After Block
jobs:
  run:
    runs-on: ubuntu-latest
    steps:
      - name: Run script
        run: |
          echo "hello"
      - name: Unpinned step
        uses: actions/checkout@v7
""",
    )

    rc = check_action_pins.main(["--repo-root", str(tmp_path)])
    assert rc == 1


def test_composite_action_unpinned_fails(tmp_path: Path):
    _write_workflow(
        tmp_path,
        ".github/actions/custom/action.yml",
        """\
name: Custom
runs:
  using: composite
  steps:
    - uses: Swatinem/rust-cache@v2
""",
    )

    rc = check_action_pins.main(["--repo-root", str(tmp_path)])
    assert rc == 1
