"""Unit tests for scripts/materialize_manifests.py."""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

import pytest

_PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(_PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(_PROJECT_ROOT))
_SCRIPTS_DIR = _PROJECT_ROOT / "scripts"
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

import materialize_manifests  # noqa: E402


def _make_sample_repo(tmp_path: Path) -> tuple[Path, Path, dict]:
    repo_root = tmp_path / "repo"
    (repo_root / "NumberTheory").mkdir(parents=True)
    (repo_root / "Search").mkdir(parents=True)
    (repo_root / "Quasiperfect").mkdir(parents=True)

    arith_file = repo_root / "NumberTheory" / "Arithmetic.lean"
    arith_file.write_text("-- arithmetic\n", encoding="utf-8")
    extra_file = repo_root / "Quasiperfect" / "Extra.lean"
    extra_file.write_text("-- extra\n", encoding="utf-8")

    theorems = [
        {
            "name": "UALBF.Pure.Arithmetic.lemma_pocklington_certificate",
            "file": "NumberTheory/Arithmetic.lean",
            "status": "proven",
        },
        {
            "name": "UALBF.QPN.ABCBridge.qpn_abc_example",
            "file": "Quasiperfect/Extra.lean",
            "status": "conjectural",
        },
    ]

    manifest = {
        "schema_version": "2.0",
        "toolchain": "leanprover/lean4:v4.30.0",
        "summary": {"total_theorems": len(theorems), "sorry_count": 0},
        "bounds": {"euler_bounds": {"coprime_3": {"num": 20067, "den": 10000}}},
        "theorems": theorems,
    }
    manifest_path = tmp_path / "manifest.json"
    manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
    return repo_root, manifest_path, manifest


def test_materialize_and_main_roundtrip(tmp_path: Path):
    repo_root, manifest_path, _ = _make_sample_repo(tmp_path)
    out_dir = tmp_path / "out"

    rc = materialize_manifests.main(
        [
            "--input",
            str(manifest_path),
            "--out-dir",
            str(out_dir),
            "--repo-root",
            str(repo_root),
        ]
    )
    assert rc == 0

    bounds_path = out_dir / "bounds_manifest.json"
    proof_path = out_dir / "proof_manifest.json"
    assert bounds_path.is_file()
    assert proof_path.is_file()

    bounds_text = bounds_path.read_text(encoding="utf-8")
    expected_bounds_hash = hashlib.sha256(bounds_text.encode("utf-8")).hexdigest()

    proof_data = json.loads(proof_path.read_text(encoding="utf-8"))
    assert proof_data["bounds_manifest_hash"] == expected_bounds_hash
    assert proof_data["ghost_pruning_bindings"] == {}
    assert proof_data["cross_language_bindings"] == []

    conjectural = [t for t in proof_data["theorems"] if t["status"] == "conjectural"]
    assert len(conjectural) == 1
    assert conjectural[0]["hypothesis_dependency"] == "ABCConjecture"

    proof_file_names = {pf["file"] for pf in proof_data["proof_files"]}
    assert "NumberTheory/Arithmetic.lean" in proof_file_names
    assert "Quasiperfect/Extra.lean" in proof_file_names


def test_materialize_rejects_invalid_inputs(tmp_path: Path):
    repo_root, _, _ = _make_sample_repo(tmp_path)
    out_dir = tmp_path / "out"

    bad_root = tmp_path / "bad_root.json"
    bad_root.write_text("[]", encoding="utf-8")
    with pytest.raises(ValueError, match="JSON object"):
        materialize_manifests.materialize(bad_root, out_dir, repo_root)

    missing_bounds = tmp_path / "no_bounds.json"
    missing_bounds.write_text(json.dumps({"theorems": []}), encoding="utf-8")
    with pytest.raises(ValueError, match="missing required 'bounds'"):
        materialize_manifests.materialize(missing_bounds, out_dir, repo_root)

    bad_theorems = tmp_path / "bad_theorems.json"
    bad_theorems.write_text(
        json.dumps({"bounds": {"a": 1}, "theorems": "not-a-list"}), encoding="utf-8"
    )
    with pytest.raises(ValueError, match="'theorems' field must be a list"):
        materialize_manifests.materialize(bad_theorems, out_dir, repo_root)
