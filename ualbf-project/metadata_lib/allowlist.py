"""Static and dynamic documentation allowlist builders and repository path indexing."""

import json
import os
import tomllib
from pathlib import Path

DOC_ALLOWLIST_FILENAME = "doc_allowlist.json"


def get_all_repo_paths(repo_root: str) -> set[str]:
    """Return all non-excluded relative paths, directory names, and file basenames under repo_root."""
    paths: set[str] = set()
    exclude_dirs = {
        ".git",
        ".lake",
        "target",
        "node_modules",
        "build",
        "venv",
        ".venv",
        ".direnv",
        "lean-built",
        "result",
        ".mypy_cache",
        ".pytest_cache",
        "test-env",
        "test_env",
        "env",
        ".env",
    }
    for root, dirs, files in os.walk(repo_root):
        is_rust_engine = os.path.basename(root) == "rust-engine"
        dirs[:] = [
            d
            for d in dirs
            if d not in exclude_dirs or (is_rust_engine and d == "build")
        ]
        rel_dir = os.path.relpath(root, repo_root)
        if rel_dir != ".":
            paths.add(rel_dir)
            paths.add(os.path.basename(rel_dir))
        for file in files:
            path = os.path.join(root, file)
            rel_file = os.path.relpath(path, repo_root)
            paths.add(rel_file)
            paths.add(file)
    return paths


def load_static_doc_allowlist(
    allowlist_path: str | Path | None = None,
) -> frozenset[str]:
    """Load static prose allowlist terms from `ualbf-project/doc_allowlist.json`."""
    if allowlist_path is None:
        resolved = Path(__file__).resolve().parent.parent / DOC_ALLOWLIST_FILENAME
    else:
        resolved = Path(allowlist_path)
    if not resolved.exists():
        return frozenset()
    with resolved.open("r", encoding="utf-8") as handle:
        data = json.load(handle)
    if not isinstance(data, list) or not all(isinstance(x, str) for x in data):
        raise ValueError(
            f"Invalid schema in {resolved}: expected a JSON array of strings."
        )
    return frozenset(term.lower() for term in data)


def _collect_json_keys(obj: object, out: set[str]) -> None:
    """Recursively collect lowercase string keys from nested JSON objects."""
    if isinstance(obj, dict):
        for key, value in obj.items():
            if isinstance(key, str):
                out.add(key.lower())
            _collect_json_keys(value, out)
    elif isinstance(obj, list):
        for item in obj:
            _collect_json_keys(item, out)


def build_dynamic_allowlist(repo_root: str | Path) -> set[str]:
    """
    Derive allowlist terms dynamically from repository filenames, JSON manifests,
    and Cargo.toml package/dependency declarations.
    """
    root_str = os.fspath(repo_root)
    base_dir = (
        os.path.join(root_str, "ualbf-project")
        if os.path.isdir(os.path.join(root_str, "ualbf-project"))
        else root_str
    )
    dynamic_terms: set[str] = set()

    if os.path.isdir(root_str):
        for rel_path in get_all_repo_paths(root_str):
            base = os.path.basename(rel_path)
            if "." in base:
                dynamic_terms.add(rel_path.lower())
                dynamic_terms.add(base.lower())

    manifest_candidates = [
        os.path.join(root_str, "env_manifest.json"),
        os.path.join(base_dir, "bounds_manifest.json"),
        os.path.join(base_dir, "schema_manifest.json"),
    ]
    for manifest_path in manifest_candidates:
        if os.path.isfile(manifest_path):
            try:
                with open(manifest_path, encoding="utf-8") as handle:
                    _collect_json_keys(json.load(handle), dynamic_terms)
            except (OSError, json.JSONDecodeError):
                pass

    if os.path.isdir(base_dir):
        for root, dirs, files in os.walk(base_dir):
            dirs[:] = [d for d in dirs if d not in {"target", ".lake", "build", ".git"}]
            if "Cargo.toml" not in files:
                continue
            cargo_path = os.path.join(root, "Cargo.toml")
            try:
                with open(cargo_path, "rb") as handle:
                    cargo_data = tomllib.load(handle)
            except (OSError, tomllib.TOMLDecodeError):
                continue

            pkg = cargo_data.get("package", {})
            if isinstance(pkg, dict) and isinstance(pkg.get("name"), str):
                pkg_name = pkg["name"].lower()
                dynamic_terms.update(
                    {pkg_name, pkg_name.replace("-", "_"), pkg_name.replace("_", "-")}
                )
            for section in ("dependencies", "dev-dependencies", "build-dependencies"):
                deps = cargo_data.get(section, {})
                if isinstance(deps, dict):
                    for dep_name in deps:
                        if isinstance(dep_name, str):
                            dl = dep_name.lower()
                            dynamic_terms.update(
                                {dl, dl.replace("-", "_"), dl.replace("_", "-")}
                            )
            ws_deps = cargo_data.get("workspace", {}).get("dependencies", {})
            if isinstance(ws_deps, dict):
                for dep_name in ws_deps:
                    if isinstance(dep_name, str):
                        dl = dep_name.lower()
                        dynamic_terms.update(
                            {dl, dl.replace("-", "_"), dl.replace("_", "-")}
                        )

    return dynamic_terms


def _build_default_safe_common_words() -> set[str]:
    project_dir = Path(__file__).resolve().parent.parent
    repo_root = project_dir.parent
    return set(load_static_doc_allowlist(project_dir / DOC_ALLOWLIST_FILENAME)) | (
        build_dynamic_allowlist(repo_root)
    )


SAFE_COMMON_WORDS: set[str] = _build_default_safe_common_words()
