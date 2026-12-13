"""PR file classification and specification synchronization checks."""

import os
import subprocess
import sys

import manifest_util
from docs_validation_lib.links import GENERATED_TEX_NAMES, WEB_CONTENT_EXTENSIONS


def validate_spec_sync(repo_root: str) -> bool:
    """Verify that generated specification artifacts match schema_manifest.json and bounds_manifest.json."""
    if os.path.exists(os.path.join(repo_root, "ualbf-project")):
        ualbf_project_dir = os.path.join(repo_root, "ualbf-project")
    else:
        ualbf_project_dir = repo_root

    spec_export_script = os.path.join(
        ualbf_project_dir, "scripts", "export_lean_specs.py"
    )

    if not os.path.exists(spec_export_script):
        print(
            f"Error: export_lean_specs.py not found at {spec_export_script}.",
            file=sys.stderr,
        )
        return False

    res = subprocess.run(
        [
            sys.executable,
            spec_export_script,
            "--repo-root",
            ualbf_project_dir,
            "--check",
        ],
        cwd=ualbf_project_dir,
        capture_output=True,
        text=True,
    )

    if res.returncode != 0:
        if res.stderr:
            print(res.stderr, end="", file=sys.stderr)
        else:
            print(
                f"Error executing export_lean_specs.py --check (exit {res.returncode}).",
                file=sys.stderr,
            )
        return False

    return True


def classify_pr_files(manifest: object, pr_files_path: str) -> None:
    """Classify modified PR files against docs_manifest.json for authoritative or unregistered docs."""
    if isinstance(manifest, manifest_util.DocsManifest):
        docs_manifest = manifest
    else:
        docs_manifest = manifest_util.parse_docs_manifest(manifest)

    with open(pr_files_path, encoding="utf-8") as fh:
        pr_files = [line.strip() for line in fh if line.strip()]

    authoritative_touched = False
    for pr_file in pr_files:
        normalized = manifest_util.normalize_repo_path(pr_file)
        if normalized is None:
            print(
                f"Error: PR contains invalid or traversal path '{pr_file}'; failing closed.",
                file=sys.stderr,
            )
            sys.exit(1)

        classification = manifest_util.classify_doc_path(normalized, docs_manifest)
        if classification == "authoritative":
            print(f"Authoritative document modified: {pr_file}")
            authoritative_touched = True
        elif classification is None and (
            normalized.endswith(".md") or normalized.endswith(".tex")
        ):
            if os.path.basename(normalized) in GENERATED_TEX_NAMES:
                continue
            print(
                f"Error: PR introduces a documentation file '{pr_file}' not registered in docs_manifest.json.",
                file=sys.stderr,
            )
            print(
                "Please add it to docs_manifest.json with its authority level.",
                file=sys.stderr,
            )
            sys.exit(1)
        elif (
            classification is None
            and normalized.startswith("site/src/")
            and normalized.endswith(WEB_CONTENT_EXTENSIONS)
        ):
            print(
                f"Error: PR introduces a web content file '{pr_file}' not registered in docs_manifest.json.",
                file=sys.stderr,
            )
            print(
                "Please add it to docs_manifest.json with its authority level.",
                file=sys.stderr,
            )
            sys.exit(1)
        elif classification is None and (
            normalized == "LICENSE"
            or (normalized.startswith("docs/assets/") and normalized.endswith(".svg"))
        ):
            print(
                f"Error: PR introduces a governance or SVG asset file '{pr_file}' not registered in docs_manifest.json.",
                file=sys.stderr,
            )
            print(
                "Please add it to docs_manifest.json with its authority level.",
                file=sys.stderr,
            )
            sys.exit(1)

    if authoritative_touched:
        print("AUTHORITATIVE_TOUCHED=1")
