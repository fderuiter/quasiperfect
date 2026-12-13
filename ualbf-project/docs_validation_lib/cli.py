"""CLI argument parsing and documentation validation orchestration."""

import glob
import importlib
import json
import os
import sys

import manifest_util
from docs_validation_lib import resolve_validate_docs_attr
from docs_validation_lib.alignment import (
    validate_active_file_indices,
    validate_agents_guide_parity,
    validate_auditor_doc_checks,
    validate_dashboard_cli_flags,
    validate_doc_drift,
    validate_nix_checks_alignment,
    validate_removed_identifiers,
    validate_toolchain_sync,
)
from docs_validation_lib.env_checks import (
    validate_env_bounds_alignment,
    validate_env_docs_alignment,
    validate_env_manifest,
    validate_env_vars,
)
from docs_validation_lib.links import (
    GENERATED_TEX_NAMES,
    discover_web_content_files,
    validate_markdown_links,
    validate_site_internal_links,
)
from docs_validation_lib.pr_classify import classify_pr_files, validate_spec_sync

EXCLUDE_EXACT_DIRS: set[str] = {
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
}


def parse_cli_args(args: list[str]) -> tuple[bool, bool, str | None]:
    """Parse CLI flags (--check-specs, --classify-only) and optional PR files path."""
    check_specs = False
    classify_only = False
    pr_files_path: str | None = None

    filtered_args: list[str] = []
    for arg in args:
        if arg == "--check-specs":
            check_specs = True
        elif arg == "--classify-only":
            classify_only = True
        else:
            filtered_args.append(arg)

    if filtered_args:
        pr_files_path = os.path.abspath(filtered_args[0])

    return check_specs, classify_only, pr_files_path


def _resolve_repo_and_manifest(script_file: str) -> tuple[str, str]:
    """Locate the repository root and docs_manifest.json path."""
    cwd_root = os.getcwd()
    if os.path.exists(os.path.join(cwd_root, "docs_manifest.json")):
        repo_root = cwd_root
        manifest_path = os.path.join(repo_root, "docs_manifest.json")
        return repo_root, manifest_path

    repo_root = os.path.abspath(os.path.join(os.path.dirname(script_file), "..", ".."))
    manifest_path = os.path.join(repo_root, "docs_manifest.json")
    if not os.path.exists(manifest_path):
        repo_root = os.path.abspath(os.path.join(os.path.dirname(script_file), ".."))
        manifest_path = os.path.join(repo_root, "docs_manifest.json")
    return repo_root, manifest_path


def _discover_markdown_files(
    repo_root: str, docs_manifest: manifest_util.DocsManifest
) -> list[str]:
    """Walk repo_root for .md files while pruning excluded directories and honoring allowed dot-prefixes."""
    allowed_dot_prefixes_set: set[str] = {".jules/skills/"}
    allowed_dot_ancestors: set[str] = {".jules", ".jules/skills"}
    for prefix in docs_manifest.prefix_rules:
        if prefix.startswith("."):
            allowed_dot_prefixes_set.add(prefix)
            parts = prefix.rstrip("/").split("/")
            for idx in range(1, len(parts) + 1):
                allowed_dot_ancestors.add("/".join(parts[:idx]))
    allowed_dot_prefixes = tuple(sorted(allowed_dot_prefixes_set))

    filtered_md_files: list[str] = []
    for root_dir, dirs, files in os.walk(repo_root):
        rel_root = os.path.relpath(root_dir, repo_root)
        norm_rel_root = "" if rel_root == "." else rel_root.replace("\\", "/")

        pruned_dirs: list[str] = []
        for d in dirs:
            if (
                d in EXCLUDE_EXACT_DIRS
                or d.startswith("result")
                or d.startswith("lake-")
            ):
                continue
            if d.startswith("."):
                candidate_rel = f"{norm_rel_root}/{d}" if norm_rel_root else d
                if candidate_rel in allowed_dot_ancestors or candidate_rel.startswith(
                    allowed_dot_prefixes
                ):
                    pruned_dirs.append(d)
            else:
                pruned_dirs.append(d)
        dirs[:] = pruned_dirs

        for filename in files:
            if filename.endswith(".md"):
                rel_path = os.path.relpath(
                    os.path.join(root_dir, filename), repo_root
                ).replace("\\", "/")
                filtered_md_files.append(rel_path)

    return filtered_md_files


def _check_manifest_registrations(
    repo_root: str,
    docs_manifest: manifest_util.DocsManifest,
    filtered_md_files: list[str],
) -> None:
    """Ensure all registered exact entries exist and all .md, .tex, and web files are registered."""
    missing_registered = [
        rel_path
        for rel_path in docs_manifest.exact_entries
        if not os.path.exists(os.path.join(repo_root, rel_path))
    ]
    if missing_registered:
        print(
            "Error: The following registered files in docs_manifest.json do not exist on disk:",
            file=sys.stderr,
        )
        for missing_path in missing_registered:
            print(f"  - {missing_path}", file=sys.stderr)
        sys.exit(1)

    unregistered = [
        md_file
        for md_file in filtered_md_files
        if manifest_util.classify_doc_path(md_file, docs_manifest) is None
        and manifest_util.classify_doc_path(f"ualbf-project/{md_file}", docs_manifest)
        is None
    ]
    if unregistered:
        print(
            "Error: The following documentation files are not registered in docs_manifest.json:",
            file=sys.stderr,
        )
        for doc_path in unregistered:
            print(f"  - {doc_path}", file=sys.stderr)
        print(
            "\nPlease add them to docs_manifest.json with their authority level ('authoritative' or 'informal').",
            file=sys.stderr,
        )
        sys.exit(1)

    all_tex_files = [
        os.path.relpath(p, repo_root)
        for p in glob.glob(os.path.join(repo_root, "**", "*.tex"), recursive=True)
    ]
    filtered_tex_files: list[str] = []
    for tex_file in all_tex_files:
        parts = tex_file.split(os.sep)
        if not any(
            part.startswith(".")
            or part.startswith("_")
            or part.startswith("result")
            or part.startswith("lake-")
            or part in EXCLUDE_EXACT_DIRS
            for part in parts
        ):
            if os.path.basename(tex_file) in GENERATED_TEX_NAMES:
                continue
            filtered_tex_files.append(tex_file.replace("\\", "/"))

    unregistered_tex = [
        tex_file
        for tex_file in filtered_tex_files
        if manifest_util.classify_doc_path(tex_file, docs_manifest) is None
    ]
    if unregistered_tex:
        print(
            "Error: The following LaTeX paper files are not registered in docs_manifest.json:",
            file=sys.stderr,
        )
        for tex_path in unregistered_tex:
            print(f"  - {tex_path}", file=sys.stderr)
        print(
            "\nPlease add them to docs_manifest.json with their authority level ('authoritative' or 'informal').",
            file=sys.stderr,
        )
        sys.exit(1)

    discover_web_fn = resolve_validate_docs_attr(
        "discover_web_content_files", discover_web_content_files
    )
    unregistered_web = [
        web_file
        for web_file in discover_web_fn(repo_root)
        if manifest_util.classify_doc_path(web_file, docs_manifest) is None
    ]
    if unregistered_web:
        print(
            "Error: The following web content files are not registered in docs_manifest.json:",
            file=sys.stderr,
        )
        for web_path in unregistered_web:
            print(f"  - {web_path}", file=sys.stderr)
        print(
            "\nPlease add them to docs_manifest.json with their authority level ('authoritative' or 'informal').",
            file=sys.stderr,
        )
        sys.exit(1)

    if (
        os.path.isfile(os.path.join(repo_root, "LICENSE"))
        and manifest_util.classify_doc_path("LICENSE", docs_manifest) is None
    ):
        print(
            "Error: Root governance file 'LICENSE' is not registered in docs_manifest.json.\n"
            "\nPlease add 'LICENSE' to docs_manifest.json with its authority level ('authoritative' or 'informal').",
            file=sys.stderr,
        )
        sys.exit(1)

    docs_assets_dir = os.path.join(repo_root, "docs", "assets")
    if os.path.isdir(docs_assets_dir):
        svg_files = sorted(
            os.path.relpath(p, repo_root).replace("\\", "/")
            for p in glob.glob(os.path.join(docs_assets_dir, "*.svg"))
            if os.path.isfile(p)
        )
        unregistered_svgs = [
            svg_file
            for svg_file in svg_files
            if manifest_util.classify_doc_path(svg_file, docs_manifest) is None
        ]
        if unregistered_svgs:
            print(
                "Error: The following SVG asset files under docs/assets/ are not registered in docs_manifest.json:",
                file=sys.stderr,
            )
            for svg_path in unregistered_svgs:
                print(f"  - {svg_path}", file=sys.stderr)
            print(
                "\nPlease add them to docs_manifest.json with their authority level ('authoritative' or 'informal').",
                file=sys.stderr,
            )
            sys.exit(1)


def main(argv: list[str] | None = None) -> None:
    """Main CLI orchestration entrypoint for documentation validation."""
    args = sys.argv[1:] if argv is None else argv
    check_specs, classify_only, pr_files_path = parse_cli_args(args)

    script_file = str(resolve_validate_docs_attr("__file__", __file__))
    repo_root, manifest_path = _resolve_repo_and_manifest(script_file)

    if not os.path.exists(manifest_path):
        print(
            f"Error: docs_manifest.json not found at {manifest_path}.", file=sys.stderr
        )
        sys.exit(1)

    with open(manifest_path, encoding="utf-8") as f:
        try:
            raw_manifest = json.load(f)
        except json.JSONDecodeError as e:
            print(f"Error: Invalid JSON in docs_manifest.json - {e}", file=sys.stderr)
            sys.exit(1)

    try:
        docs_manifest = manifest_util.parse_docs_manifest(raw_manifest)
    except ValueError as e:
        print(f"Error: Invalid schema in docs_manifest.json - {e}", file=sys.stderr)
        sys.exit(1)

    classify_fn = resolve_validate_docs_attr("classify_pr_files", classify_pr_files)
    if classify_only:
        if not pr_files_path or not os.path.exists(pr_files_path):
            print(
                "Error: --classify-only requires an existing PR files list path.",
                file=sys.stderr,
            )
            sys.exit(1)
        classify_fn(docs_manifest, pr_files_path)
        return

    filtered_md_files = _discover_markdown_files(repo_root, docs_manifest)
    _check_manifest_registrations(repo_root, docs_manifest, filtered_md_files)

    site_links_fn = resolve_validate_docs_attr(
        "validate_site_internal_links", validate_site_internal_links
    )
    if not site_links_fn(repo_root):
        print("Static site internal link validation failed.", file=sys.stderr)
        sys.exit(1)

    registered_files = sorted(
        set(docs_manifest.exact_entries.keys()) | set(filtered_md_files)
    )
    md_links_fn = resolve_validate_docs_attr(
        "validate_markdown_links", validate_markdown_links
    )
    if not md_links_fn(repo_root, registered_files):
        print("Documentation link/anchor validation failed.", file=sys.stderr)
        sys.exit(1)

    auditor_docs_fn = resolve_validate_docs_attr(
        "validate_auditor_doc_checks", validate_auditor_doc_checks
    )
    if not auditor_docs_fn(repo_root):
        print("Auditor documentation verification failed.", file=sys.stderr)
        sys.exit(1)

    scripts_dir = os.path.dirname(os.path.abspath(script_file))
    if os.path.basename(scripts_dir) != "scripts":
        scripts_dir = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "scripts"
        )
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)

    validate_paper = importlib.import_module("validate_paper")
    paper_dir = os.path.join(repo_root, "ualbf-project", "paper")
    if os.path.exists(paper_dir) and not validate_paper.validate_paper_sources(
        paper_dir, repo_root
    ):
        print("Error: Paper validation failed.", file=sys.stderr)
        sys.exit(1)

    validate_tuning_guide_mod = importlib.import_module("validate_tuning_guide")
    ualbf_project_dir = os.path.join(repo_root, "ualbf-project")
    if not os.path.exists(ualbf_project_dir):
        ualbf_project_dir = repo_root
    if not validate_tuning_guide_mod.validate_tuning_guide(ualbf_project_dir):
        sys.exit(1)

    check_hooks = [
        ("validate_toolchain_sync", validate_toolchain_sync),
        ("validate_env_manifest", validate_env_manifest),
        ("validate_env_bounds_alignment", validate_env_bounds_alignment),
        ("validate_env_vars", validate_env_vars),
        ("validate_env_docs_alignment", validate_env_docs_alignment),
        ("validate_doc_drift", validate_doc_drift),
        ("validate_removed_identifiers", validate_removed_identifiers),
        ("validate_nix_checks_alignment", validate_nix_checks_alignment),
        ("validate_agents_guide_parity", validate_agents_guide_parity),
        ("validate_dashboard_cli_flags", validate_dashboard_cli_flags),
        ("validate_active_file_indices", validate_active_file_indices),
    ]
    for hook_name, default_fn in check_hooks:
        fn = resolve_validate_docs_attr(hook_name, default_fn)
        if not fn(repo_root):
            sys.exit(1)

    spec_sync_fn = resolve_validate_docs_attr("validate_spec_sync", validate_spec_sync)
    if (check_specs or pr_files_path is None) and not spec_sync_fn(repo_root):
        sys.exit(1)

    if pr_files_path and os.path.exists(pr_files_path):
        classify_fn(docs_manifest, pr_files_path)
