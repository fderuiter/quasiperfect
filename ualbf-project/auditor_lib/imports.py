"""Static AST import policy guardrails for the UALBF Python TCB."""

import ast
import os
import sys


def check_imports(repo_root: str) -> bool:
    errors = []
    exclude_dirs = {
        ".lake",
        "target",
        ".git",
        "build",
        ".pytest_cache",
        "node_modules",
        "venv",
        ".venv",
        ".direnv",
        "lean-built",
        "result",
        ".mypy_cache",
        "test-env",
        "test_env",
        "env",
        ".env",
    }
    for root, dirs, files in os.walk(repo_root):
        dirs[:] = [d for d in dirs if d not in exclude_dirs]
        if (
            "lean4-proofs" in root
            or "verification-lib" in root
            or "rust-engine" in root
            or "tests" in root
            or "scripts" in root
            or "prototypes" in root
            or "experimental" in root
            or "paper" in root
        ):
            continue
        for file in files:
            if not file.endswith(".py"):
                continue
            path = os.path.join(root, file)
            with open(path, encoding="utf-8") as f:
                content = f.read()
            try:
                tree = ast.parse(content, filename=path)
            except SyntaxError:
                continue

            for node in ast.walk(tree):
                for child in ast.iter_child_nodes(node):
                    child.parent = node  # type: ignore[attr-defined]

            for node in ast.walk(tree):
                if isinstance(node, (ast.Import, ast.ImportFrom)):
                    is_verif = False
                    if isinstance(node, ast.Import):
                        for alias in node.names:
                            if alias.name == "verification_lib":
                                is_verif = True
                    elif (
                        isinstance(node, ast.ImportFrom)
                        and node.module == "verification_lib"
                    ):
                        is_verif = True
                    if is_verif and not path.endswith("cert_util.py"):
                        errors.append(
                            f"[IMPORT ERROR] {os.path.relpath(path, repo_root)}:{node.lineno} - Direct import of verification_lib is forbidden outside of cert_util.py"
                        )

                    curr = getattr(node, "parent", None)
                    is_nested = False
                    while curr is not None:
                        if isinstance(
                            curr, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
                        ):
                            is_nested = True
                            break
                        curr = getattr(curr, "parent", None)
                    if is_nested:
                        errors.append(
                            f"[IMPORT ERROR] {os.path.relpath(path, repo_root)}:{node.lineno} - Non-top-level import detected"
                        )

    if errors:
        for e in errors:
            print(e, file=sys.stderr)
        return False
    return True
