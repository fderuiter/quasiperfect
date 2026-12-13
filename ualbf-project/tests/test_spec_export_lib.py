"""Targeted unit tests for spec_export_lib and scripts/export_lean_specs.py."""

import io
import os
import sys
from pathlib import Path
from unittest import mock

import pytest

import export_lean_specs
from spec_export_lib import (
    SPEC_FILES,
    c_gen,
    docs_sync,
    layout,
    lean_verus_gen,
    runner,
    rust_gen,
)

PROJECT_ROOT = Path(__file__).resolve().parent.parent
MONOREPO_ROOT = PROJECT_ROOT.parent


def test_map_rust_type_to_c_info_all_types():
    assert layout.map_rust_type_to_c_info("u8") == ("uint8_t", 1, 1)
    assert layout.map_rust_type_to_c_info("UInt8") == ("uint8_t", 1, 1)
    assert layout.map_rust_type_to_c_info("u16") == ("uint16_t", 2, 2)
    assert layout.map_rust_type_to_c_info("UInt16") == ("uint16_t", 2, 2)
    assert layout.map_rust_type_to_c_info("u32") == ("uint32_t", 4, 4)
    assert layout.map_rust_type_to_c_info("UInt32") == ("uint32_t", 4, 4)
    assert layout.map_rust_type_to_c_info("u64") == ("uint64_t", 8, 8)
    assert layout.map_rust_type_to_c_info("UInt64") == ("uint64_t", 8, 8)
    assert layout.map_rust_type_to_c_info("usize") == ("size_t", 8, 8)
    assert layout.map_rust_type_to_c_info("bool") == ("uint8_t", 1, 1)
    assert layout.map_rust_type_to_c_info("Bool") == ("uint8_t", 1, 1)
    assert layout.map_rust_type_to_c_info("i8") == ("int8_t", 1, 1)
    assert layout.map_rust_type_to_c_info("i16") == ("int16_t", 2, 2)
    assert layout.map_rust_type_to_c_info("i32") == ("int32_t", 4, 4)
    assert layout.map_rust_type_to_c_info("i64") == ("int64_t", 8, 8)
    assert layout.map_rust_type_to_c_info("isize") == ("intptr_t", 8, 8)
    assert layout.map_rust_type_to_c_info("CustomType") == ("uint64_t", 8, 8)


def test_map_type_lean_to_rust():
    assert layout.map_type("UInt8") == "u8"
    assert layout.map_type("UInt32") == "u32"
    assert layout.map_type("UInt64") == "u64"
    assert layout.map_type("Bool") == "u8"
    assert layout.map_type("U512") == "*mut crate::lean_ffi::lean_object"
    assert layout.map_type("String") == "*mut crate::lean_ffi::lean_object"
    assert layout.map_type("IO Unit") == "*mut crate::lean_ffi::lean_object"
    assert layout.map_type("Unit") == "()"
    assert layout.map_type("Float") == "UNKNOWN"


def test_compute_transport_layout_mixed_fields():
    schema = {"U512": {"bit_width": 512, "limb_width": 64}}
    fields = [
        {"name": "flag", "rust_type": "bool"},
        {"name": "big", "rust_type": "U512", "ffi_transport_type": "U512"},
        {"name": "arr", "rust_type": "Vec<U512>", "ffi_transport_type": "Array U512"},
        {"name": "count", "rust_type": "u32", "ffi_transport_type": "u32"},
        {"name": "items", "rust_type": "Vec<u32>"},
        {"name": "bits", "rust_type": "BitSet"},
        {"name": "tail", "rust_type": "u8"},
    ]
    computed, total_size = layout.compute_transport_layout(fields, schema)
    names = [entry[0] for entry in computed]
    assert names == [
        "flag",
        "big",
        "arr",
        "arr_len",
        "count",
        "items",
        "items_len",
        "bits",
        "bits_len",
        "tail",
    ]
    # Alignment padding: flag at 0 (size 1), big aligned to 8 (size 64 -> 72)
    assert computed[0] == ("flag", "uint8_t", 0)
    assert computed[1] == ("big", "U512Data", 8)
    assert total_size % 8 == 0


def test_parse_lean_exports_and_externs():
    content = """
@[export ualbf_test_fn]
def testFn (a : UInt64) (b : Bool) : UInt32 := 0

@[extern "ualbf_rust_cb"]
opaque rustCb (x : UInt8) : IO Unit
"""
    exports = lean_verus_gen.parse_lean_exports(content)
    assert exports == [("ualbf_test_fn", "(a : UInt64) (b : Bool)", "UInt32")]

    externs = lean_verus_gen.parse_lean_externs(content)
    assert externs == [("ualbf_rust_cb", "rustCb", "(x : UInt8) : IO Unit")]


def test_export_lean_specs_check_specs_in_process_on_real_repo():
    """Running check_specs in-process exercises the full export pipeline without mutating repo."""
    assert len(SPEC_FILES) > 0
    assert export_lean_specs.check_specs(str(PROJECT_ROOT)) is True


def test_export_lean_specs_cli_main_check_and_repo_root(tmp_path):
    parser = export_lean_specs.build_arg_parser()
    args = parser.parse_args(["--repo-root", str(MONOREPO_ROOT), "--check"])
    assert args.check is True
    assert runner._resolve_project_root(str(MONOREPO_ROOT)) == str(PROJECT_ROOT)
    assert runner._resolve_project_root(str(PROJECT_ROOT)) == str(PROJECT_ROOT)
    assert runner._resolve_project_root(None) == str(PROJECT_ROOT)

    # main --check succeeds on clean repo
    export_lean_specs.main(["--repo-root", str(MONOREPO_ROOT), "--check"])

    # main --check exits 1 when check_specs returns False
    with (
        mock.patch("spec_export_lib.runner.check_specs", return_value=False),
        pytest.raises(SystemExit) as exc_info,
    ):
        export_lean_specs.main(["--repo-root", str(PROJECT_ROOT), "--check"])
    assert exc_info.value.code == 1

    # main without --check invokes _run_export
    with mock.patch("spec_export_lib.runner._run_export") as run_export_mock:
        export_lean_specs.main(["--repo-root", str(PROJECT_ROOT)])
    run_export_mock.assert_called_once_with(str(PROJECT_ROOT))


def test_check_specs_detects_drift_in_staging(tmp_path):
    """When a staged artifact mismatches source, check_specs prints error and returns False."""
    with (
        mock.patch("spec_export_lib.runner._run_export"),
        mock.patch("sys.stderr", new_callable=io.StringIO) as err_buf,
    ):
        # _run_export is a no-op so staged generated files are absent vs source files present
        ok = runner.check_specs(str(PROJECT_ROOT))
    assert ok is False
    assert "Specification synchronization check failed" in err_buf.getvalue()


def test_run_export_missing_manifests_warns_gracefully(tmp_path, capsys):
    """_run_export handles missing schema_manifest.json and bounds_manifest.json gracefully."""
    (tmp_path / "lean4-proofs" / "include").mkdir(parents=True)
    runner._run_export(str(tmp_path))
    captured = capsys.readouterr()
    assert "schema_manifest.json not found" in captured.out
    assert "bounds_manifest.json not found" in captured.out


def test_format_rust_file_handles_failure_strict_and_non_strict(tmp_path):
    rs_file = tmp_path / "sample.rs"
    rs_file.write_text("fn main() {}\n", encoding="utf-8")

    with mock.patch("subprocess.run", side_effect=FileNotFoundError("rustfmt")):
        # Non-strict suppresses errors
        rust_gen._format_rust_file(str(rs_file), str(tmp_path), strict=False)
        # Strict re-raises
        with pytest.raises(FileNotFoundError):
            rust_gen._format_rust_file(str(rs_file), str(tmp_path), strict=True)


def test_generate_c_headers_missing_lib_rs_returns_early(tmp_path):
    c_gen.generate_c_headers(str(tmp_path))
    assert not (tmp_path / "lean4-proofs" / "include" / "verification_lib.h").exists()


def test_generate_c_headers_emits_c_declaration(tmp_path):
    lib_rs = tmp_path / "verification-lib" / "src" / "lib.rs"
    lib_rs.parent.mkdir(parents=True)
    lib_rs.write_text(
        '#[no_mangle]\npub extern "C" fn ualbf_check_crt_1155(x: u32) -> bool { true }\n',
        encoding="utf-8",
    )
    c_gen.generate_c_headers(str(tmp_path))
    header = (tmp_path / "lean4-proofs" / "include" / "verification_lib.h").read_text(
        encoding="utf-8"
    )
    assert "bool ualbf_check_crt_1155(uint32_t x);" in header


def test_sync_toolchain_docs_missing_toolchain_noop(tmp_path):
    docs_sync.sync_toolchain_docs(str(tmp_path))
    assert not (tmp_path / "README.md").exists()


def test_resolve_spec_path_parent_and_local():
    assert runner._resolve_spec_path(
        "../README.md", "/repo", "/repo/ualbf-project"
    ) == os.path.normpath("/repo/README.md")
    assert runner._resolve_spec_path(
        "TCB.md", "/repo", "/repo/ualbf-project"
    ) == os.path.join("/repo/ualbf-project", "TCB.md")


def test_export_lean_specs_facade_reexports():
    assert export_lean_specs.SPEC_FILES is SPEC_FILES
    assert export_lean_specs.map_type is layout.map_type
    assert export_lean_specs.generate_rust_types is rust_gen.generate_rust_types
    assert export_lean_specs.generate_c_headers is c_gen.generate_c_headers
    assert export_lean_specs.generate_lean_types is lean_verus_gen.generate_lean_types
    assert export_lean_specs.sync_env_docs is docs_sync.sync_env_docs
    assert (
        export_lean_specs.sync_proof_manifest_docs is docs_sync.sync_proof_manifest_docs
    )
    assert export_lean_specs.check_specs is runner.check_specs
    assert export_lean_specs.main is runner.main
    assert sys.modules["export_lean_specs"] is export_lean_specs


def test_sync_proof_manifest_docs_updates_readme_and_svgs_preserving_markers(
    tmp_path: Path,
):
    import json

    ualbf_dir = tmp_path / "ualbf-project"
    (ualbf_dir / "lean4-proofs").mkdir(parents=True)
    (ualbf_dir / "lean4-proofs" / "lean-toolchain").write_text(
        "leanprover/lean4:v4.31.0\n", encoding="utf-8"
    )
    (ualbf_dir / "proof_manifest.json").write_text(
        json.dumps(
            {
                "theorems": [{"name": f"P{i}", "status": "proven"} for i in range(12)]
                + [{"name": "C1", "status": "conjectural"}],
                "proof_files": [{"file": f"F{i}.lean"} for i in range(7)],
            }
        ),
        encoding="utf-8",
    )
    (ualbf_dir / "bounds_manifest.json").write_text(
        json.dumps(
            {
                "euler_ceiling": {
                    "num": 20067,
                    "den": 10000,
                    "div_3": {"num": 20092, "den": 10000},
                }
            }
        ),
        encoding="utf-8",
    )

    readme = tmp_path / "README.md"
    readme.write_text(
        '<img alt="UALBF interactive research site overview showing 180 proven Lean 4 theorems, 2 conjectural theorems, 62 proof files, and omega(N) >= 15">\n'
        "Lean 4 (<!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END -->)\n"
        '<img alt="Lean 4 proof registry showing 180 proven and 2 conjectural theorems across 62 tracked files">\n'
        "<p>The proof library tracks 180 proven theorems and 2 isolated conjectural theorems across 62 Lean files.</p>\n"
        "<!-- GENERATED_HASH: abcdef0123456789 -->\n",
        encoding="utf-8",
    )

    assets_dir = tmp_path / "docs" / "assets"
    assets_dir.mkdir(parents=True)
    hero_svg = assets_dir / "hero-mark.svg"
    hero_svg.write_text(
        "<svg><style>@media (prefers-color-scheme: dark) { :root { --bg: #0d1117; } }</style>"
        '<text id="hero-proven-theorems" class="pill-text">180 Proven Theorems</text></svg>\n',
        encoding="utf-8",
    )
    tcb_svg = assets_dir / "architecture-tcb.svg"
    tcb_svg.write_text(
        '<svg><text id="tcb-proof-counts">62 proof files, 180 proven, 2 conjectural</text>'
        '<text id="tcb-euler-ceilings">Euler ceilings: 2.0069 (coprime-3), 2.0094</text></svg>\n',
        encoding="utf-8",
    )
    social_svg = assets_dir / "social-preview.svg"
    social_svg.write_text(
        '<svg><text id="social-theorems-ratio">180 / 182</text>'
        '<text id="social-proof-files">across 62 proof files</text>'
        '<text id="social-euler-coprime3">2.0069</text>'
        '<text id="social-euler-div3">2.0094 for 3-divisible N</text>'
        '<text id="social-toolchain-footer">Lean 4 v4.30.0  |  Rust 512-bit Engine  |  Python Reference Search  |  Astro Site &amp; LaTeX Paper</text></svg>\n',
        encoding="utf-8",
    )
    terminal_svg = assets_dir / "terminal-demo.svg"
    terminal_original = "<svg><text>reference_search.py output</text></svg>\n"
    terminal_svg.write_text(terminal_original, encoding="utf-8")

    docs_sync.sync_proof_manifest_docs(ualbf_dir)

    updated_readme = readme.read_text(encoding="utf-8")
    assert (
        "showing 12 proven Lean 4 theorems, 1 conjectural theorems, 7 proof files"
        in updated_readme
    )
    assert (
        "showing 12 proven and 1 conjectural theorems across 7 tracked files"
        in updated_readme
    )
    assert (
        "tracks 12 proven theorems and 1 isolated conjectural theorems across 7 Lean files"
        in updated_readme
    )
    assert (
        "<!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END -->"
        in updated_readme
    )
    assert "<!-- GENERATED_HASH: abcdef0123456789 -->" in updated_readme

    updated_hero = hero_svg.read_text(encoding="utf-8")
    assert ">12 Proven Theorems</text>" in updated_hero
    assert "@media (prefers-color-scheme: dark)" in updated_hero

    updated_tcb = tcb_svg.read_text(encoding="utf-8")
    assert ">7 proof files, 12 proven, 1 conjectural</text>" in updated_tcb
    assert ">Euler ceilings: 2.0067 (coprime-3), 2.0092</text>" in updated_tcb

    updated_social = social_svg.read_text(encoding="utf-8")
    assert ">12 / 13</text>" in updated_social
    assert ">across 7 proof files</text>" in updated_social
    assert ">2.0067</text>" in updated_social
    assert ">2.0092 for 3-divisible N</text>" in updated_social
    assert "Lean 4 v4.31.0" in updated_social
    assert "&amp; LaTeX Paper" in updated_social

    assert terminal_svg.read_text(encoding="utf-8") == terminal_original

    # Missing XML id fails closed
    hero_svg.write_text("<svg><text>No ID</text></svg>\n", encoding="utf-8")
    with pytest.raises(ValueError, match="hero-proven-theorems"):
        docs_sync.sync_proof_manifest_docs(ualbf_dir)


def test_check_specs_detects_readme_and_svg_drift(isolated_workspace):
    import manifest_util

    ws_root = isolated_workspace.root
    ws_project = isolated_workspace.project_dir
    assert runner.check_specs(str(ws_project)) is True

    counts = manifest_util.load_proof_manifest_counts(ws_project)
    targets = [
        (
            ws_root / "README.md",
            f"{counts.proven} proven",
            f"{counts.proven + 99} proven",
        ),
        (
            ws_root / "docs" / "assets" / "hero-mark.svg",
            "Proven Theorems",
            "Stale Theorems",
        ),
        (
            ws_root / "docs" / "assets" / "architecture-tcb.svg",
            "proof files,",
            "stale files,",
        ),
        (
            ws_root / "docs" / "assets" / "social-preview.svg",
            "across ",
            "across 999 ",
        ),
    ]
    for target_path, needle, replacement in targets:
        original = target_path.read_text(encoding="utf-8")
        mutated = original.replace(needle, replacement, 1)
        assert mutated != original
        target_path.write_text(mutated, encoding="utf-8")
        try:
            with mock.patch("sys.stderr", new_callable=io.StringIO) as err_buf:
                assert runner.check_specs(str(ws_project)) is False
            assert "Specification synchronization check failed" in err_buf.getvalue()
            # --check must never mutate the tracked file
            assert target_path.read_text(encoding="utf-8") == mutated
        finally:
            target_path.write_text(original, encoding="utf-8")
