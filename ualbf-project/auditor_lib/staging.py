"""Staging workspace setup and transactional manifest generation entry point."""

import contextlib
import os
import shutil
import uuid
from collections.abc import Sequence

import cli_util
import env_util
from auditor_lib import resolve_auditor_attr
from auditor_lib.env import (
    _PROJECT_ROOT,
    TOP_LEVEL_MANIFESTS,
    _atomic_copy_file,
    _find_root_file,
    get_repo_root,
)
from auditor_lib.manifest import _generate_manifest_impl as _default_manifest_impl


def _setup_staging_workspace(
    host_dir: str | os.PathLike[str], staging_dir: str | os.PathLike[str]
) -> None:
    os.makedirs(staging_dir, exist_ok=True)

    def ignore_patterns(path: str, names: list[str]) -> list[str]:
        ignored = {
            ".git",
            ".pytest_cache",
            "__pycache__",
            ".mypy_cache",
            ".venv",
            "venv",
            ".direnv",
            "node_modules",
            "dist",
            ".astro",
            "target",
        }
        if os.path.basename(path) != "rust-engine":
            ignored.add("build")
        if ".lake" in names:
            ignored.add(".lake")
        return list(ignored)

    for item in os.listdir(host_dir):
        if item in (
            "target",
            "build",
            ".git",
            "__pycache__",
            ".pytest_cache",
            ".mypy_cache",
            ".venv",
            "venv",
        ):
            continue
        src_item = os.path.join(host_dir, item)
        dst_item = os.path.join(staging_dir, item)
        if os.path.islink(src_item):
            link_target = os.readlink(src_item)
            os.symlink(link_target, dst_item)
        elif os.path.isdir(src_item):
            shutil.copytree(src_item, dst_item, symlinks=True, ignore=ignore_patterns)
        else:
            shutil.copy2(src_item, dst_item)

    host_lake = os.path.join(host_dir, "lean4-proofs", ".lake")
    staging_lake = os.path.join(staging_dir, "lean4-proofs", ".lake")
    if os.path.exists(host_lake) and not os.path.exists(staging_lake):
        with contextlib.suppress(Exception):
            os.symlink(host_lake, staging_lake)

    for rel_sub in ["target/release", "verification-lib/target/release"]:
        h_sub = os.path.join(host_dir, rel_sub)
        s_sub = os.path.join(staging_dir, rel_sub)
        if os.path.exists(h_sub):
            os.makedirs(s_sub, exist_ok=True)
            for f in os.listdir(h_sub):
                if f.startswith("verification_cli") or f.startswith(
                    "libverification_lib"
                ):
                    h_f = os.path.join(h_sub, f)
                    s_f = os.path.join(s_sub, f)
                    if os.path.isfile(h_f) and not os.path.exists(s_f):
                        try:
                            os.symlink(h_f, s_f)
                        except Exception:
                            shutil.copy2(h_f, s_f)

    find_root_fn = resolve_auditor_attr("_find_root_file", _find_root_file)
    for parent_item in TOP_LEVEL_MANIFESTS + (
        ".jules",
        ".github",
        "site",
        "site-audit",
        "NumberTheory",
        "Quasiperfect",
        "QuasiperfectCerts",
        "Search",
        "lakefile.toml",
        "lean-toolchain",
    ):
        parent_path = find_root_fn(host_dir, parent_item)
        staging_target = os.path.join(staging_dir, parent_item)
        if os.path.exists(parent_path):
            if os.path.islink(staging_target) and not os.path.exists(staging_target):
                with contextlib.suppress(Exception):
                    os.unlink(staging_target)
            if not os.path.exists(staging_target):
                try:
                    if os.path.isdir(parent_path):
                        shutil.copytree(
                            parent_path,
                            staging_target,
                            symlinks=True,
                            ignore=ignore_patterns,
                        )
                    else:
                        shutil.copy2(parent_path, staging_target)
                except Exception:
                    pass

    parent_report = os.path.abspath(
        os.path.join(host_dir, "..", "semantic_verification_report.md")
    )
    if not os.path.exists(parent_report):
        parent_report = os.path.abspath(
            os.path.join(host_dir, "semantic_verification_report.md")
        )
    if os.path.exists(parent_report):
        staging_report = os.path.join(staging_dir, "semantic_verification_report.md")
        if os.path.islink(staging_report) and not os.path.exists(staging_report):
            with contextlib.suppress(Exception):
                os.unlink(staging_report)
        if not os.path.exists(staging_report):
            with contextlib.suppress(Exception):
                shutil.copy2(parent_report, staging_report)

    staging_dsts = [staging_dir]
    ualbf_sub = os.path.join(staging_dir, "ualbf-project")
    if os.path.isdir(ualbf_sub):
        staging_dsts.append(ualbf_sub)

    for manifest_file in TOP_LEVEL_MANIFESTS:
        parent_manifest = find_root_fn(host_dir, manifest_file)
        if os.path.exists(parent_manifest):
            for dst_d in staging_dsts:
                dst_p = os.path.join(dst_d, manifest_file)
                if os.path.islink(dst_p) and not os.path.exists(dst_p):
                    with contextlib.suppress(Exception):
                        os.unlink(dst_p)
                if not os.path.exists(dst_p):
                    with contextlib.suppress(Exception):
                        shutil.copy2(parent_manifest, dst_p)


def generate_manifest(
    check: bool = False,
    json_mode: bool = False,
    repo_root: str | None = None,
    theorems: Sequence[str] | None = None,
    files: Sequence[str] | None = None,
) -> None:
    impl_fn = resolve_auditor_attr("_generate_manifest_impl", _default_manifest_impl)
    is_targeted = bool(theorems) or bool(files)
    if is_targeted:
        if check:
            raise cli_util.CLIInputError(
                "ERROR: '--check' cannot be combined with '--theorem' or '--file'.",
                hint=(
                    "Targeted audit mode is always read-only and never modifies proof_manifest.json; "
                    "omit '--check' for targeted runs or omit filters for full manifest drift checks."
                ),
                error_code="config_error",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
            )

        if repo_root is not None:
            host_dir = os.path.abspath(repo_root)
        else:
            host_dir = resolve_auditor_attr("get_repo_root", get_repo_root)()
            if not (
                os.path.exists(os.path.join(host_dir, "proof_manifest.json"))
                or os.path.exists(os.path.join(host_dir, "bounds_manifest.json"))
                or os.path.exists(os.path.join(host_dir, "lean4-proofs"))
            ) and os.path.exists(os.path.join(_PROJECT_ROOT, "proof_manifest.json")):
                host_dir = _PROJECT_ROOT

        return impl_fn(
            check_mode=False,
            json_mode=json_mode,
            repo_root=host_dir,
            theorems=list(theorems or []),
            files=list(files or []),
        )

    if env_util.get_env_var("UALBF_IN_STAGING_WORKSPACE"):
        if repo_root is not None:
            return impl_fn(check_mode=check, json_mode=json_mode, repo_root=repo_root)
        return impl_fn(check_mode=check, json_mode=json_mode)

    if repo_root is not None:
        host_dir = os.path.abspath(repo_root)
    else:
        host_dir = resolve_auditor_attr("get_repo_root", get_repo_root)()
        if not (
            os.path.exists(os.path.join(host_dir, "proof_manifest.json"))
            or os.path.exists(os.path.join(host_dir, "bounds_manifest.json"))
            or os.path.exists(os.path.join(host_dir, "lean4-proofs"))
        ) and os.path.exists(os.path.join(_PROJECT_ROOT, "proof_manifest.json")):
            host_dir = _PROJECT_ROOT

    audit_id = uuid.uuid4().hex
    staging_dir = f"/tmp/ualbf_audit_{audit_id}"

    old_env_staging = os.environ.get("UALBF_IN_STAGING_WORKSPACE")
    host_manifest = os.path.join(host_dir, "proof_manifest.json")
    commit_state = {"finalized": False}

    setup_fn = resolve_auditor_attr(
        "_setup_staging_workspace", _setup_staging_workspace
    )
    atomic_copy_fn = resolve_auditor_attr("_atomic_copy_file", _atomic_copy_file)

    try:
        setup_fn(host_dir, staging_dir)

        os.environ["UALBF_IN_STAGING_WORKSPACE"] = "1"

        try:
            return impl_fn(
                check_mode=check,
                host_manifest_path=host_manifest,
                commit_state=commit_state,
                json_mode=json_mode,
                repo_root=staging_dir,
            )
        finally:
            staging_manifest = os.path.join(staging_dir, "proof_manifest.json")
            if (
                not check
                and commit_state["finalized"]
                and os.path.exists(staging_manifest)
            ):
                atomic_copy_fn(staging_manifest, host_manifest)
    finally:
        if old_env_staging is None:
            os.environ.pop("UALBF_IN_STAGING_WORKSPACE", None)
        else:
            os.environ["UALBF_IN_STAGING_WORKSPACE"] = old_env_staging

        if os.path.exists(staging_dir):
            shutil.rmtree(staging_dir, ignore_errors=True)
