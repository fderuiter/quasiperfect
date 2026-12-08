#!/usr/bin/env python3
"""CLI verification tool for paper LaTeX macro synchronization and unit tests compliance.

Verifies:
  1. Unit tests in paper/test_ingest_cert.py pass.
  2. LaTeX macros in paper/telemetry.tex and table entries in paper/verification_manifest.tex
     match proof_manifest.json.
"""

import argparse
import json
import os
import re
import sys
import tempfile
import unittest

script_dir = os.path.dirname(os.path.abspath(__file__))
project_root = os.path.dirname(script_dir)
paper_dir = os.path.join(project_root, "paper")

if project_root not in sys.path:
    sys.path.insert(0, project_root)
if script_dir not in sys.path:
    sys.path.insert(0, script_dir)
if paper_dir not in sys.path:
    sys.path.insert(0, paper_dir)

import cert_util
import cli_util
import ingest_cert
import validate_paper


def run_paper_unit_tests() -> bool:
    """Run unit tests in paper/test_ingest_cert.py."""
    print("=== Running Paper Ingest Unit Tests (paper/test_ingest_cert.py) ===")
    loader = unittest.TestLoader()
    suite = loader.discover(start_dir=paper_dir, pattern="test_ingest_cert.py")
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    return result.wasSuccessful()


def parse_tex_macros(content: str) -> dict[str, str]:
    """Parse \\newcommand{\\MacroName}{Value} entries from LaTeX content."""
    macros: dict[str, str] = {}
    for line in content.splitlines():
        line = line.strip()
        m = re.match(r"\\newcommand\{\\([A-Za-z0-9_]+)\}\{(.+?)\}", line)
        if m:
            name, val = m.groups()
            if name in macros and macros[name] != val:
                macros[name] = f"CONFLICT:{macros[name]} vs {val}"
            else:
                macros[name] = val
    return macros


def generate_paper_macros(
    manifest_path: str, bounds_path: str, target_dir: str
) -> None:
    """Generate telemetry.tex and verification_manifest.tex in target_dir."""
    with tempfile.TemporaryDirectory() as tmp_cert_dir:
        test_cert_path = os.path.join(tmp_cert_dir, "test_cert.json")
        cert_data, pub_hex = cert_util.create_signed_test_cert(
            manifest_path=manifest_path, bounds_path=bounds_path
        )
        with open(test_cert_path, "w", encoding="utf-8") as f:
            json.dump(cert_data, f)

        orig_trusted_key = os.environ.get("UALBF_TRUSTED_PUBLIC_KEY")
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex
        try:
            ingest_cert.write_telemetry_tex(
                cert_path=test_cert_path,
                manifest_path=manifest_path,
                bounds_path=bounds_path,
                output_dir=target_dir,
            )
        finally:
            if orig_trusted_key is None:
                os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)
            else:
                os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = orig_trusted_key


# Macros whose value depends on the commit being checked. A tracked file cannot
# contain its own commit hash, so these are left out of the comparison.
VOLATILE_MACROS = ("TelemetryCommitHash",)


def _strip_volatile_macros(tex: str) -> str:
    return "\n".join(
        line
        for line in tex.splitlines()
        if not any(f"\\newcommand{{\\{m}}}" in line for m in VOLATILE_MACROS)
    )


def verify_paper_macro_sync(
    manifest_path: str | None = None,
    bounds_path: str | None = None,
    paper_directory: str | None = None,
) -> bool:
    """Assert telemetry.tex and verification_manifest.tex match proof_manifest.json."""
    print("=== Verifying LaTeX Macro Synchronization against proof_manifest.json ===")
    if manifest_path is None:
        manifest_path = os.path.join(project_root, "proof_manifest.json")
    if bounds_path is None:
        bounds_path = os.path.join(project_root, "bounds_manifest.json")
    if paper_directory is None:
        paper_directory = paper_dir

    if not os.path.exists(manifest_path):
        print(
            f"Error: proof_manifest.json not found at {manifest_path}",
            file=sys.stderr,
        )
        return False
    if not os.path.exists(bounds_path):
        print(
            f"Error: bounds_manifest.json not found at {bounds_path}",
            file=sys.stderr,
        )
        return False

    telemetry_path = os.path.join(paper_directory, "telemetry.tex")
    verification_path = os.path.join(paper_directory, "verification_manifest.tex")

    if not os.path.exists(telemetry_path):
        print(
            f"Error: telemetry.tex not found at {telemetry_path}\n"
            "Hint: Re-run with 'python3 scripts/verify_paper_sync.py --update' to generate paper macros.",
            file=sys.stderr,
        )
        return False
    # verification_manifest.tex is a gitignored build output (the paper build
    # regenerates it), so a fresh checkout has none; it is compared only when present.
    verification_on_disk = os.path.exists(verification_path)

    # Validate manifests and generate expected macros in a temporary directory
    # to verify on-disk files without mutating workspace
    try:
        manifest_data = cli_util.load_json_file(
            manifest_path, description="proof manifest", require_object=True
        )
        cli_util.load_json_file(
            bounds_path, description="bounds manifest", require_object=True
        )
        with tempfile.TemporaryDirectory() as tmp_dir:
            generate_paper_macros(manifest_path, bounds_path, tmp_dir)
            with open(
                os.path.join(tmp_dir, "telemetry.tex"), "r", encoding="utf-8"
            ) as f:
                expected_telemetry = f.read()
            with open(
                os.path.join(tmp_dir, "verification_manifest.tex"),
                "r",
                encoding="utf-8",
            ) as f:
                expected_verification = f.read()

        # Read on-disk TeX macro files
        with open(telemetry_path, "r", encoding="utf-8") as f:
            on_disk_telemetry = f.read()

        if verification_on_disk:
            with open(verification_path, "r", encoding="utf-8") as f:
                on_disk_verification = f.read()
        else:
            print(
                f"Note: {verification_path} not present; checking the generated table instead."
            )
            on_disk_verification = expected_verification

        disk_macros = parse_tex_macros(on_disk_telemetry)
    except cli_util.CLIInputError as e:
        print(str(e), file=sys.stderr)
        return False
    except SystemExit as e:
        if e.code != 0:
            return False
        raise
    except (
        cert_util.CertificateError,
        ImportError,
        ValueError,
        KeyError,
        json.JSONDecodeError,
        OSError,
    ) as e:
        print(f"Error: {e}", file=sys.stderr)
        return False

    mismatches = []

    if _strip_volatile_macros(on_disk_telemetry) != _strip_volatile_macros(
        expected_telemetry
    ):
        mismatches.append(
            f"telemetry.tex at {telemetry_path} differs from expected macros generated from {manifest_path}."
        )
    if on_disk_verification != expected_verification:
        mismatches.append(
            f"verification_manifest.tex at {verification_path} differs from expected macros generated from {manifest_path}."
        )

    # Verify theorems
    theorems = manifest_data.get("theorems", [])
    if not isinstance(theorems, list):
        print(
            f"Error: Proof manifest '{manifest_path}' field 'theorems' must be a list.",
            file=sys.stderr,
        )
        return False

    for thm in theorems:
        if not isinstance(thm, dict):
            print(
                f"Error: Proof manifest '{manifest_path}' contains a non-object theorem entry.",
                file=sys.stderr,
            )
            return False
        try:
            name = thm["name"]
            checksum = thm["checksum"]
            status = thm["status"]
        except KeyError as e:
            print(
                f"Error: Proof manifest theorem entry missing required key {e}.",
                file=sys.stderr,
            )
            return False
        macro_name = ingest_cert.make_macro_name(name)
        status_macro_name = f"{macro_name}Status"
        table_entry = f"\\texttt{{\\{macro_name}}}"

        # Check checksum macro
        actual_checksum = disk_macros.get(macro_name)
        if actual_checksum is None:
            mismatches.append(
                f"Theorem '{name}' checksum macro '\\{macro_name}' missing from {telemetry_path}."
            )
        elif actual_checksum != checksum:
            mismatches.append(
                f"Theorem '{name}' checksum macro '\\{macro_name}' in {telemetry_path} is '{actual_checksum}', but expected '{checksum}' from {manifest_path}."
            )

        # Check status macro
        actual_status = disk_macros.get(status_macro_name)
        if actual_status is None:
            mismatches.append(
                f"Theorem '{name}' status macro '\\{status_macro_name}' missing from {telemetry_path}."
            )
        elif actual_status != status:
            mismatches.append(
                f"Theorem '{name}' status macro '\\{status_macro_name}' in {telemetry_path} is '{actual_status}', but expected '{status}' from {manifest_path}."
            )

        # Check verification table entry
        if table_entry not in on_disk_verification:
            mismatches.append(
                f"Theorem '{name}' macro '{table_entry}' missing from verification table in {verification_path}."
            )

    if mismatches:
        print(
            "Error: LaTeX paper macros are out of sync with proof_manifest.json!",
            file=sys.stderr,
        )
        for error_msg in mismatches:
            print(f"  - {error_msg}", file=sys.stderr)
        print(
            "Hint: Re-run with 'python3 scripts/verify_paper_sync.py --update' to regenerate paper macros.",
            file=sys.stderr,
        )
        return False

    print("LaTeX paper macros are synchronized with proof_manifest.json.")
    return True


def verify_manuscript_prose_compliance(
    paper_directory: str | None = None,
    bounds_path: str | None = None,
) -> bool:
    """Verify manuscript prose in paper/sections/ and paper/main.tex for bound compliance."""
    print("=== Verifying Manuscript Prose Compliance ===")
    if paper_directory is None:
        paper_directory = paper_dir
    if bounds_path is None:
        bounds_path = os.path.join(project_root, "bounds_manifest.json")

    telemetry_path = os.path.join(paper_directory, "telemetry.tex")
    return ingest_cert.check_manuscript_compliance(
        base_dir=paper_directory,
        telemetry_tex_path=telemetry_path,
        bounds_path=bounds_path,
        raise_on_error=False,
    )


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    """Parse CLI arguments for verify_paper_sync.py."""
    parser = argparse.ArgumentParser(
        description=(
            "Verify paper LaTeX macro synchronization against proof_manifest.json, "
            "run paper unit tests, and validate manuscript prose and source references."
        )
    )
    parser.add_argument(
        "--update",
        action="store_true",
        default=False,
        help="Regenerate paper/telemetry.tex and paper/verification_manifest.tex from manifests before verifying.",
    )
    return parser.parse_args(argv)


def _run_verify(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    try:
        if args.update:
            manifest_path = os.path.join(project_root, "proof_manifest.json")
            bounds_path = os.path.join(project_root, "bounds_manifest.json")
            print("Generating paper TeX macros on disk...")
            generate_paper_macros(manifest_path, bounds_path, paper_dir)
            print("Paper TeX macros generated successfully.")

        tests_ok = run_paper_unit_tests()
        if not tests_ok:
            print("\n[FAIL] Paper unit tests failed!", file=sys.stderr)
            return 1

        sync_ok = verify_paper_macro_sync()
        if not sync_ok:
            print("\n[FAIL] Paper LaTeX macro synchronization failed!", file=sys.stderr)
            return 1

        prose_ok = verify_manuscript_prose_compliance()
        if not prose_ok:
            print(
                "\n[FAIL] Manuscript prose compliance checks failed!",
                file=sys.stderr,
            )
            return 1

        repo_root = os.path.abspath(os.path.join(project_root, ".."))
        if not os.path.exists(os.path.join(repo_root, "docs_manifest.json")):
            repo_root = project_root

        paper_ok = validate_paper.validate_paper_sources(paper_dir, repo_root)
        if not paper_ok:
            print("\n[FAIL] Paper source validation failed!", file=sys.stderr)
            return 1
    except (
        cert_util.CertificateError,
        ImportError,
        ValueError,
        KeyError,
        json.JSONDecodeError,
        OSError,
    ) as exc:
        raise cli_util.CLIInputError(f"Error: {exc}") from exc

    print("\n[PASS] All paper sync and compliance checks passed successfully.")
    return 0


def main(argv: list[str] | None = None) -> None:
    """Main CLI entrypoint."""
    cli_util.run_cli(lambda: _run_verify(argv))


if __name__ == "__main__":
    main()
