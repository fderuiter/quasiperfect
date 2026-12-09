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
    assert export_lean_specs.check_specs is runner.check_specs
    assert export_lean_specs.main is runner.main
    assert sys.modules["export_lean_specs"] is export_lean_specs
