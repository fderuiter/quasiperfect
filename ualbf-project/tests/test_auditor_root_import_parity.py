"""Unit tests for UALBF.lean root-import parity gate in auditor_lib/manifest.py."""

import io
import json
import os
import tempfile

import pytest

from auditor_lib import manifest as manifest_mod


def test_extract_root_ualbf_imports_parses_module_paths() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        with open(os.path.join(tmp_dir, "UALBF.lean"), "w", encoding="utf-8") as f:
            f.write(
                "-- comment\n"
                "import UALBF.Basic\n"
                "import UALBF.QPN.Div3Omega8Core\n"
                "import UALBF.QPN.Div3Omega8Verifier\n"
                "import Mathlib.Data.Nat.Prime\n"
            )
        imports = manifest_mod._extract_root_ualbf_imports(tmp_dir)
        assert imports == [
            "UALBF/Basic.lean",
            "UALBF/QPN/Div3Omega8Core.lean",
            "UALBF/QPN/Div3Omega8Verifier.lean",
        ]


def test_check_root_imports_parity_passes_when_all_registered() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        with open(os.path.join(tmp_dir, "UALBF.lean"), "w", encoding="utf-8") as f:
            f.write(
                "import UALBF.Basic\n"
                "import UALBF.QPN.Div3Omega8Core\n"
                "import UALBF.QPN.Div3Omega8Verifier\n"
            )
        registered = {
            "UALBF/Basic.lean",
            "UALBF/QPN/Div3Omega8Core.lean",
            "UALBF/QPN/Div3Omega8Verifier.lean",
        }
        old_manifest = {
            "proof_files": [{"file": p, "checksum": "0" * 64} for p in registered]
        }
        manifest_mod._check_root_imports_parity(tmp_dir, registered, old_manifest)


def test_check_root_imports_parity_fails_when_module_omitted_from_manifest(
    capsys: pytest.CaptureFixture[str],
) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        with open(os.path.join(tmp_dir, "UALBF.lean"), "w", encoding="utf-8") as f:
            f.write(
                "import UALBF.Basic\n"
                "import UALBF.QPN.Div3Omega8Core\n"
                "import UALBF.QPN.Div3Omega8Verifier\n"
            )
        registered = {"UALBF/Basic.lean", "UALBF/QPN/Div3Omega8Core.lean"}
        old_manifest = {
            "proof_files": [{"file": p, "checksum": "0" * 64} for p in registered]
        }

        with pytest.raises(SystemExit) as exc_info:
            manifest_mod._check_root_imports_parity(tmp_dir, registered, old_manifest)
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert "UALBF/QPN/Div3Omega8Verifier.lean" in captured.err

        json_buf = io.StringIO()
        with pytest.raises(SystemExit) as exc_json:
            manifest_mod._check_root_imports_parity(
                tmp_dir,
                registered,
                old_manifest,
                check_mode=True,
                json_mode=True,
                json_out=json_buf,
            )
        assert exc_json.value.code != 0
        payload = json.loads(json_buf.getvalue())
        assert (
            "UALBF/QPN/Div3Omega8Verifier.lean"
            in payload["failure_categories"]["unmanifested_root_import"]
        )
