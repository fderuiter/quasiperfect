"""Environment manifest, AST environment variable scanning, bounds and docs alignment checks."""

import ast
import importlib
import json
import os
import re
import sys

import manifest_util

STANDARD_ENV_VARS: set[str] = {
    "PATH",
    "PYTHONPATH",
    "CPATH",
    "LIBRARY_PATH",
    "LD_LIBRARY_PATH",
    "DYLD_LIBRARY_PATH",
    "HOME",
    "USER",
    "SHELL",
    "TERM",
    "LANG",
    "LC_ALL",
    "LC_CTYPE",
    "TMPDIR",
    "TEMP",
    "TMP",
    "CI",
    "GITHUB_ACTIONS",
    "GITHUB_REPOSITORY",
    "GITHUB_EVENT_PATH",
    "GITHUB_TOKEN",
    "GH_TOKEN",
    "GITHUB_REF",
    "GITHUB_SHA",
    "GITHUB_WORKFLOW",
    "GITHUB_RUN_ID",
    "GITHUB_WORKSPACE",
    "REPO",
    "ISSUE_NUMBER",
    "PR_NUMBER",
    "SSL_CERT_FILE",
    "GIT_SSL_CAINFO",
    "NIX_ARCH",
    "PYTHONUNBUFFERED",
    "PWD",
}


class EnvVarASTVisitor(ast.NodeVisitor):
    """AST visitor collecting environment variable names referenced in Python source."""

    def __init__(self, filename: str) -> None:
        self.filename = filename
        self.env_vars: list[tuple[int, str]] = []

    def visit_Subscript(self, node: ast.Subscript) -> None:
        if (
            isinstance(node.value, ast.Attribute)
            and isinstance(node.value.value, ast.Name)
            and node.value.value.id == "os"
            and node.value.attr == "environ"
            and isinstance(node.slice, ast.Constant)
            and isinstance(node.slice.value, str)
        ):
            self.env_vars.append((node.lineno, node.slice.value))
        self.generic_visit(node)

    def visit_Call(self, node: ast.Call) -> None:
        func = node.func
        if isinstance(func, ast.Attribute):
            if (
                isinstance(func.value, ast.Name)
                and func.value.id == "os"
                and func.attr == "getenv"
            ):
                if (
                    node.args
                    and isinstance(node.args[0], ast.Constant)
                    and isinstance(node.args[0].value, str)
                ):
                    self.env_vars.append((node.lineno, node.args[0].value))
            elif isinstance(func.value, ast.Attribute) and isinstance(
                func.value.value, ast.Name
            ):
                if (
                    func.value.value.id == "os"
                    and func.value.attr == "environ"
                    and func.attr in ("get", "pop", "setdefault")
                ) and (
                    node.args
                    and isinstance(node.args[0], ast.Constant)
                    and isinstance(node.args[0].value, str)
                ):
                    self.env_vars.append((node.lineno, node.args[0].value))
            elif (
                isinstance(func.value, ast.Name)
                and func.value.id == "env_util"
                and func.attr in ("get_env_var", "require_env_var")
            ) and (
                node.args
                and isinstance(node.args[0], ast.Constant)
                and isinstance(node.args[0].value, str)
            ):
                self.env_vars.append((node.lineno, node.args[0].value))
        elif (
            isinstance(func, ast.Name)
            and func.id
            in (
                "get_env_var",
                "require_env_var",
            )
            and (
                node.args
                and isinstance(node.args[0], ast.Constant)
                and isinstance(node.args[0].value, str)
            )
        ):
            self.env_vars.append((node.lineno, node.args[0].value))

        self.generic_visit(node)

    def visit_Compare(self, node: ast.Compare) -> None:
        if (
            len(node.ops) == 1
            and isinstance(node.ops[0], (ast.In, ast.NotIn))
            and isinstance(node.left, ast.Constant)
            and isinstance(node.left.value, str)
        ):
            comp = node.comparators[0]
            if (
                isinstance(comp, ast.Attribute)
                and isinstance(comp.value, ast.Name)
                and comp.value.id == "os"
                and comp.attr == "environ"
            ):
                self.env_vars.append((node.lineno, node.left.value))
        self.generic_visit(node)


def validate_env_manifest(repo_root: str) -> bool:
    """Validate structure of env_manifest.json against env_manifest.schema.json."""
    try:
        env_util = importlib.import_module("env_util")
    except ImportError:
        print("Error: Could not import env_util.", file=sys.stderr)
        return False

    manifest_path = os.path.join(repo_root, "env_manifest.json")
    schema_path = os.path.join(repo_root, "env_manifest.schema.json")

    if not os.path.exists(manifest_path):
        real_root = env_util.find_repo_root()
        manifest_path = os.path.join(real_root, "env_manifest.json")
        schema_path = os.path.join(real_root, "env_manifest.schema.json")

    if not os.path.exists(manifest_path) or not os.path.exists(schema_path):
        return True

    try:
        env_util.load_manifest_and_schema(manifest_path, schema_path)
    except Exception as e:
        print(
            f"Error validating env_manifest.json against schema: {e}", file=sys.stderr
        )
        return False

    return True


def validate_env_vars(repo_root: str) -> bool:
    """Static analysis stage: Scan Python files for os.environ, os.getenv, and env_util calls to verify registration in env_manifest.json."""
    manifest = manifest_util.load_env_manifest(repo_root)
    if manifest is None:
        return True

    registered_vars = set(manifest.keys())

    exclude_dirs = {
        "tests",
        "target",
        "node_modules",
        "build",
        "dist",
        "lean-built",
        "test-env",
        "test_env",
        "env",
        "venv",
        "virtualenv",
        "virtualenvs",
        "lake-packages",
        "lake-manifest",
        "site-packages",
        ".git",
    }

    unregistered_findings: list[tuple[str, int, str]] = []

    for root_dir, dirs, files in os.walk(repo_root):
        dirs[:] = [d for d in dirs if d not in exclude_dirs and not d.startswith(".")]

        for file in files:
            if not file.endswith(".py"):
                continue
            if (
                file.startswith("test_")
                or file.endswith("_test.py")
                or file in ("env_util.py",)
            ):
                continue

            rel_file = os.path.relpath(os.path.join(root_dir, file), repo_root)
            if any(
                part in exclude_dirs or part == "tests"
                for part in rel_file.split(os.sep)
            ):
                continue

            full_path = os.path.join(root_dir, file)
            try:
                with open(full_path, encoding="utf-8") as pf:
                    code = pf.read()
                tree = ast.parse(code, filename=rel_file)
                visitor = EnvVarASTVisitor(rel_file)
                visitor.visit(tree)

                for line_no, var_name in visitor.env_vars:
                    if (
                        var_name not in registered_vars
                        and var_name not in STANDARD_ENV_VARS
                    ):
                        unregistered_findings.append((rel_file, line_no, var_name))
            except Exception:
                pass

    rust_src_candidates = [
        os.path.join(repo_root, "ualbf-project", "rust-engine", "src"),
        os.path.join(repo_root, "rust-engine", "src"),
    ]
    rust_src_dir = next((p for p in rust_src_candidates if os.path.isdir(p)), None)
    rust_env_pattern = re.compile(r'"(UALBF_[A-Z0-9_]+)"')
    if rust_src_dir is not None:
        for root_dir, dirs, files in os.walk(rust_src_dir):
            dirs[:] = [
                d for d in dirs if d not in exclude_dirs and not d.startswith(".")
            ]
            for file in files:
                if not file.endswith(".rs"):
                    continue
                full_path = os.path.join(root_dir, file)
                rel_file = os.path.relpath(full_path, repo_root)
                try:
                    with open(full_path, encoding="utf-8") as rf:
                        for line_no, line in enumerate(rf, start=1):
                            if line.lstrip().startswith("//"):
                                continue
                            for match in rust_env_pattern.finditer(line):
                                var_name = match.group(1)
                                if var_name not in registered_vars:
                                    unregistered_findings.append(
                                        (rel_file, line_no, var_name)
                                    )
                except Exception:
                    pass

    if unregistered_findings:
        print(
            "Error: Static scan detected unregistered environment variable references:",
            file=sys.stderr,
        )
        for rel_f, line_no, var_name in unregistered_findings:
            print(
                f"  - {rel_f}:{line_no}: Unregistered environment variable '{var_name}'",
                file=sys.stderr,
            )
        print(
            "\nRemedy: Register missing environment variables in env_manifest.json and document active ones in TCB.md / README.md.",
            file=sys.stderr,
        )
        return False

    return True


def validate_env_bounds_alignment(repo_root: str) -> bool:
    """Verify that env_manifest.json search bound defaults match bounds_manifest.json."""
    manifest = manifest_util.load_env_manifest(repo_root)
    if manifest is None:
        return True

    bounds_candidates = [
        os.path.join(repo_root, "ualbf-project", "bounds_manifest.json"),
        os.path.join(repo_root, "bounds_manifest.json"),
    ]
    bounds_path = next((p for p in bounds_candidates if os.path.exists(p)), None)
    if bounds_path is None:
        return True

    with open(bounds_path, encoding="utf-8") as bf:
        bounds_data = json.load(bf)
    cfg = manifest_util.unpack_bounds_manifest(bounds_data)

    expected_defaults = {
        "UALBF_TARGET_MIN_LOG10": cfg.target_min_log10,
        "UALBF_TARGET_MAX_LOG10": cfg.target_max_log10,
        "UALBF_SIEVE_LIMIT": cfg.sieve_limit,
        "UALBF_MAX_EXPONENT": cfg.max_exponent,
        "UALBF_PREFIX_STOP_THRESHOLD": cfg.prefix_stop_threshold,
        "UALBF_TRIAL_DIVISION_LIMIT": cfg.trial_division_limit,
    }

    mismatches: list[str] = []
    for env_key, expected_val in expected_defaults.items():
        if env_key not in manifest:
            mismatches.append(
                f"{env_key}: missing from env_manifest.json (expected default {expected_val})"
            )
            continue
        actual_val = manifest[env_key].get("default")
        if actual_val != expected_val:
            mismatches.append(
                f"{env_key}: env_manifest.json default is {actual_val!r}, "
                f"expected {expected_val!r} from bounds_manifest.json"
            )

    if mismatches:
        print(
            "Error: Environment manifest defaults diverge from bounds_manifest.json:",
            file=sys.stderr,
        )
        for m in mismatches:
            print(f"  - {m}", file=sys.stderr)
        print(
            "\nRemedy: Update env_manifest.json defaults to match bounds_manifest.json and run 'make verify-sync'.",
            file=sys.stderr,
        )
        return False

    return True


def validate_env_docs_alignment(repo_root: str) -> bool:
    """Verify active env vars are documented and ualbf-project/ENV_REFERENCE.md matches env_manifest.json."""
    root_str = os.fspath(repo_root)
    monorepo_root, ualbf_project_dir = manifest_util._resolve_repo_layout(root_str)
    if os.path.basename(root_str) == "ualbf-project":
        monorepo_root = os.path.dirname(root_str)
        ualbf_project_dir = root_str

    manifest = None
    for cand in (monorepo_root, ualbf_project_dir):
        if os.path.exists(os.path.join(cand, "env_manifest.json")):
            manifest = manifest_util.load_env_manifest(cand)
            break
    if manifest is None:
        return True

    active_vars = [k for k, v in manifest.items() if v.get("status") == "active"]

    env_ref_path = os.path.join(ualbf_project_dir, "ENV_REFERENCE.md")
    if not os.path.exists(env_ref_path):
        print(
            "Error: Environment variable documentation alignment check failed!\n"
            f"Generated reference file not found: {env_ref_path}\n"
            "\nRemedy: Run 'make verify-sync' or 'python3 ualbf-project/scripts/export_lean_specs.py' to generate ualbf-project/ENV_REFERENCE.md.",
            file=sys.stderr,
        )
        return False

    with open(env_ref_path, encoding="utf-8") as df:
        content = df.read()

    missing_vars = [v for v in active_vars if v not in content]
    if missing_vars:
        print(
            "Error: Environment variable documentation alignment check failed!\n"
            "The following active environment variables are not documented in ualbf-project/ENV_REFERENCE.md:",
            file=sys.stderr,
        )
        for mv in missing_vars:
            print(f"  - {mv}", file=sys.stderr)
        return False

    expected_content = manifest_util.render_env_reference(manifest)
    if content != expected_content:
        rel_p = os.path.relpath(env_ref_path, root_str).replace("\\", "/")
        print(
            "Error: Environment variable table synchronization check failed!\n"
            f"  - {rel_p}: generated ENV_REFERENCE.md is out of sync with env_manifest.json\n"
            "\nRemedy: Run 'make verify-sync' or 'python3 ualbf-project/scripts/export_lean_specs.py' to update documentation.",
            file=sys.stderr,
        )
        return False

    return True
