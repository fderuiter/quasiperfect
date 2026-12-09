#!/usr/bin/env python3
"""
UALBF Centralized Python Quality Verification Wrapper
===================================================

Orchestrates Python code quality, style, typing, and verification passes:
1. Mandatory code literal checks (scripts/check_literals.py)
2. Mandatory metadata verification (verify_metadata.py)
3. Linter passes (ruff format --check, ruff check, mypy) resolved via importlib.util.find_spec
   with fallback to standalone binaries on PATH via shutil.which.
4. Mandatory documentation specification checks (scripts/validate_docs.py --check-specs)
5. Mandatory tuning guide validation (scripts/validate_tuning_guide.py)
6. Mandatory unit test execution with coverage enforcement (pytest tests paper)

By default, missing linters (ruff, mypy) or missing pytest_cov fail
closed with exit code 1 and remediation instructions on stderr. Outside CI,
passing --allow-missing-tools skips missing linters or coverage enforcement
with warnings while still executing the unit test suite (including the 12
test_verify_cert_*.py modules). Passing --skip-literals skips
scripts/check_literals.py when it has already been verified in an earlier CI
stage (e.g., Nix checks.rust-literals). Passing --skip-static-linters skips
ruff, mypy, scripts/validate_docs.py, and scripts/validate_tuning_guide.py when
they have already been verified in an earlier CI stage (e.g., verify-static-linters).
"""

import argparse
import importlib.util
import os
import shutil
import subprocess
import sys
from pathlib import Path

CI_TRUTHY_VALUES = frozenset({"1", "true", "yes"})


def is_ci_environment() -> bool:
    """Return True when the CI environment variable is set to a truthy value."""
    return os.environ.get("CI", "").strip().lower() in CI_TRUTHY_VALUES


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    """Parse command-line arguments."""
    parser = argparse.ArgumentParser(
        description="Run UALBF Python quality, lint, type, doc, and unit test checks."
    )
    parser.add_argument(
        "--allow-missing-tools",
        action="store_true",
        default=False,
        help=(
            "Local development escape hatch: warn and skip missing linters or "
            "pytest_cov instead of failing. Forbidden when CI is set."
        ),
    )
    parser.add_argument(
        "--skip-literals",
        action="store_true",
        default=False,
        help=(
            "Skip scripts/check_literals.py when it has already been verified "
            "in an earlier CI stage (e.g., Nix checks.rust-literals)."
        ),
    )
    parser.add_argument(
        "--skip-static-linters",
        action="store_true",
        default=False,
        help=(
            "Skip ruff, mypy, scripts/validate_docs.py, and "
            "scripts/validate_tuning_guide.py when they have already been "
            "verified in an earlier CI stage (e.g., verify-static-linters)."
        ),
    )
    return parser.parse_args(argv)


def resolve_project_root() -> Path:
    """Resolve the project root directory (ualbf-project)."""
    script_path = Path(__file__).resolve()
    # Script is located in <project_root>/scripts/check_python_quality.py
    project_root = script_path.parent.parent
    return project_root


def run_mandatory_script(cmd: list[str], description: str, cwd: Path) -> bool:
    """Run a mandatory Python script/command. Return True if successful."""
    print(f"==> [MANDATORY] Running {description}: {' '.join(cmd)}")
    res = subprocess.run(cmd, cwd=cwd)
    if res.returncode != 0:
        print(
            f"[ERROR] Mandatory check '{description}' failed with exit code {res.returncode}.",
            file=sys.stderr,
        )
        return False
    print(f"[PASS] {description}")
    return True


def run_optional_linter(
    module_name: str,
    args: list[str],
    cwd: Path,
    allow_missing_tools: bool = False,
) -> bool:
    """
    Resolve a linter via importlib.util.find_spec first, falling back to shutil.which.
    If present, run it and return False on non-zero exit code.
    If missing, fail closed with an [ERROR] on stderr unless allow_missing_tools is True,
    in which case emit a [WARNING] and return True.
    """
    spec = importlib.util.find_spec(module_name)
    if spec is not None:
        cmd = [sys.executable, "-m", module_name] + args
    else:
        tool_bin = shutil.which(module_name)
        if tool_bin is not None:
            cmd = [tool_bin] + args
        elif allow_missing_tools:
            print(
                f"[WARNING] Linter '{module_name}' is not installed in the active Python environment or on PATH."
            )
            print(
                f"          Skipping '{module_name}' check because --allow-missing-tools was specified. "
                f"To install: pip install {module_name}"
            )
            return True
        else:
            print(
                f"[ERROR] Required linter '{module_name}' is not installed in the active Python environment or on PATH.",
                file=sys.stderr,
            )
            print(
                f"        To install: pip install {module_name} (or run inside 'nix develop').",
                file=sys.stderr,
            )
            print(
                "        For local development without linters, pass --allow-missing-tools (not permitted in CI).",
                file=sys.stderr,
            )
            return False

    print(f"==> [LINTER] Running {module_name}: {' '.join(cmd)}")
    res = subprocess.run(cmd, cwd=cwd)
    if res.returncode != 0:
        print(
            f"[ERROR] Linter '{module_name}' reported violations (exit code {res.returncode}).",
            file=sys.stderr,
        )
        return False
    print(f"[PASS] {module_name}")
    return True


def run_unit_tests(cwd: Path, allow_missing_tools: bool = False) -> bool:
    """Run mandatory unit test suite via pytest with coverage enforcement."""
    description = "pytest unit test suite"
    print(f"==> [MANDATORY] Running {description}")

    pytest_spec = importlib.util.find_spec("pytest")
    pytest_cov_spec = importlib.util.find_spec("pytest_cov")

    cmd: list[str] = []
    if pytest_spec is not None:
        cmd = [sys.executable, "-m", "pytest"]
    else:
        pytest_bin = shutil.which("pytest")
        if pytest_bin:
            cmd = [pytest_bin]
        else:
            print(
                "[ERROR] Mandatory check 'pytest' is not installed or found in PATH.",
                file=sys.stderr,
            )
            print("        To install pytest, run: pip install pytest", file=sys.stderr)
            return False

    if pytest_cov_spec is None:
        if not allow_missing_tools:
            print(
                "[ERROR] Required coverage plugin 'pytest_cov' (pytest-cov) is not installed in the active Python environment.",
                file=sys.stderr,
            )
            print(
                "        To install: pip install pytest-cov (or run inside 'nix develop').",
                file=sys.stderr,
            )
            print(
                "        For local development without coverage enforcement, pass --allow-missing-tools (not permitted in CI).",
                file=sys.stderr,
            )
            return False

        print(
            "[WARNING] Coverage plugin 'pytest_cov' (pytest-cov) is not installed; "
            "skipping coverage enforcement because --allow-missing-tools was specified."
        )
        cmd.extend(["-o", "addopts="])
    else:
        cov_config = (cwd.parent / "pyproject.toml").resolve()
        cmd.extend(
            [
                "--cov",
                "--cov-report=term-missing",
                "--cov-report=xml:coverage.xml",
                f"--cov-config={cov_config}",
            ]
        )

    cmd.extend(["tests", "paper"])

    print(f"Executing: {' '.join(cmd)}")
    res = subprocess.run(cmd, cwd=cwd)
    if res.returncode != 0:
        print(
            f"[ERROR] Unit tests failed with exit code {res.returncode}.",
            file=sys.stderr,
        )
        return False

    if pytest_cov_spec is not None and not run_mandatory_script(
        [
            sys.executable,
            "scripts/check_coverage_gates.py",
            "--python-xml",
            "coverage.xml",
        ],
        "Tiered Python Coverage Gate",
        cwd,
    ):
        return False

    print(f"[PASS] {description}")
    return True


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)

    if args.allow_missing_tools and is_ci_environment():
        print(
            "[ERROR] '--allow-missing-tools' is forbidden when running in CI "
            "(CI environment variable is set).",
            file=sys.stderr,
        )
        return 1

    project_root = resolve_project_root()

    # Ensure PATH contains ~/.local/bin if present
    user_local_bin = Path.home() / ".local" / "bin"
    if user_local_bin.exists() and str(user_local_bin) not in os.environ.get(
        "PATH", ""
    ):
        os.environ["PATH"] = f"{user_local_bin}:{os.environ.get('PATH', '')}"

    failures = 0

    # 1. Mandatory: Check hardcoded literals (opt-in skip when already verified in CI Stage 1)
    if args.skip_literals:
        print(
            "==> [SKIPPED] Check Literals (--skip-literals specified; "
            "already verified in earlier CI stage)"
        )
    elif not run_mandatory_script(
        [sys.executable, "scripts/check_literals.py"], "Check Literals", project_root
    ):
        failures += 1

    # 2. Mandatory: Verify metadata
    if not run_mandatory_script(
        [sys.executable, "verify_metadata.py"], "Verify Metadata", project_root
    ):
        failures += 1

    # 3-5. Static linters & doc validators (opt-in skip when already verified in CI Stage 1)
    if args.skip_static_linters:
        print(
            "==> [SKIPPED] Static Linters & Doc Validators "
            "(--skip-static-linters specified; already verified in earlier CI stage)"
        )
    else:
        # 3. Linters: ruff (format + check), mypy
        linters = [
            ("ruff", ["format", "--check", "."]),
            ("ruff", ["check", "."]),
            ("mypy", ["."]),
        ]

        for module_name, linter_args in linters:
            if not run_optional_linter(
                module_name,
                linter_args,
                project_root,
                allow_missing_tools=args.allow_missing_tools,
            ):
                failures += 1

        # 4. Mandatory: Validate docs & specs
        if not run_mandatory_script(
            [sys.executable, "scripts/validate_docs.py", "--check-specs"],
            "Validate Docs Specs",
            project_root,
        ):
            failures += 1

        # 5. Mandatory: Validate tuning guide
        if not run_mandatory_script(
            [sys.executable, "scripts/validate_tuning_guide.py"],
            "Validate Tuning Guide",
            project_root,
        ):
            failures += 1

    # 6. Mandatory: Run unit tests
    if not run_unit_tests(project_root, allow_missing_tools=args.allow_missing_tools):
        failures += 1

    if failures > 0:
        print(
            f"\n[FAILURE] Python quality check failed with {failures} error(s).",
            file=sys.stderr,
        )
        return 1

    print("\n[SUCCESS] All Python quality checks passed successfully!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
