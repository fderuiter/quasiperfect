"""Documentation synchronization helpers for environment reference and Lean toolchain markers."""

import os

import manifest_util


def sync_env_docs(repo_root: str | os.PathLike[str]) -> None:
    """Regenerate ualbf-project/ENV_REFERENCE.md from env_manifest.json when out of sync."""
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
        return

    rendered = manifest_util.render_env_reference(manifest)
    target_path = os.path.join(ualbf_project_dir, "ENV_REFERENCE.md")
    os.makedirs(os.path.dirname(target_path), exist_ok=True)

    existing_content: str | None = None
    if os.path.exists(target_path):
        with open(target_path, encoding="utf-8") as f:
            existing_content = f.read()

    if existing_content != rendered:
        with open(target_path, "w", encoding="utf-8") as f:
            f.write(rendered)
        print(f"Updated environment variable reference in {target_path}")


def sync_toolchain_docs(repo_root: str | os.PathLike[str]) -> None:
    """Update Lean toolchain version and environment markers in registered docs."""
    root_str = os.fspath(repo_root)
    toolchain = manifest_util.load_lean_toolchain(root_str)
    if toolchain is None:
        toolchain_path = os.path.join(
            root_str, "ualbf-project", "lean4-proofs", "lean-toolchain"
        )
        print(f"Warning: {toolchain_path} not found.")
        return

    version_str, env_str = toolchain
    target_files = manifest_util.load_docs_manifest_paths(root_str)

    for target_path in target_files:
        if not os.path.exists(target_path):
            continue

        with open(target_path, encoding="utf-8") as f:
            content = f.read()

        new_content = manifest_util.TOOLCHAIN_VERSION_PATTERN.sub(
            r"\g<1>" + version_str + r"\g<3>", content
        )
        new_content = manifest_util.TOOLCHAIN_ENV_PATTERN.sub(
            r"\g<1>" + env_str + r"\g<3>", new_content
        )

        if new_content != content:
            with open(target_path, "w", encoding="utf-8") as f:
                f.write(new_content)
            print(f"Updated toolchain markers in {target_path}")
