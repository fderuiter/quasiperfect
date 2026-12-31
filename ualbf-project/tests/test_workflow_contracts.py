"""Contract tests for GitHub Actions workflow security, checksums, and provenance."""

import hashlib
import json
import os
import re
import shlex
import subprocess
import textwrap
from pathlib import Path
from typing import Any

import pytest
import yaml

import classify_ci_paths

REPO_ROOT = Path(__file__).resolve().parents[2]
WORKFLOWS_DIR = REPO_ROOT / ".github" / "workflows"
GHA_EXPR_RE = re.compile(r"\$\{\{\s*(.*?)\s*\}\}")

APP_TOKEN_ACTION_RE = re.compile(
    r"uses: actions/create-github-app-token@[0-9a-f]{40} # v\d"
)


def _workflow_paths() -> list[Path]:
    """Return all workflow YAML files under .github/workflows/."""
    paths = sorted(WORKFLOWS_DIR.glob("*.yml"))
    assert paths, f"Expected workflow YAML files in {WORKFLOWS_DIR}"
    return paths


def _load_workflow_yaml(workflow_path: Path) -> dict[Any, Any]:
    """Load and parse a GitHub Actions workflow YAML file with yaml.safe_load."""
    data = yaml.safe_load(workflow_path.read_text(encoding="utf-8"))
    assert isinstance(data, dict), (
        f"Expected top-level YAML mapping in {workflow_path.name}"
    )
    return data


def _workflow_on_trigger(doc: dict[Any, Any]) -> Any:
    """Read the workflow `on:` trigger, accounting for YAML 1.1 parsing `on` as `True`."""
    if "on" in doc:
        return doc["on"]
    return doc.get(True)


def _is_false_condition(value: Any) -> bool:
    """Return True when a job `if:` condition is unconditionally false."""
    if value is False:
        return True
    if isinstance(value, str):
        normalized = value.strip()
        lowered = normalized.lower()
        if lowered == "false":
            return True
        if (
            lowered.startswith("false && ")
            and len(_split_top_level(normalized, "||")) == 1
        ):
            return True
    return False


def _is_closed_pr_cancellation_workflow(doc: dict[Any, Any]) -> bool:
    """Return True if a workflow triggers solely on `pull_request` `types: [closed]`."""
    on_trigger = _workflow_on_trigger(doc)
    if not isinstance(on_trigger, dict):
        return False
    pr_trigger = on_trigger.get("pull_request")
    if not isinstance(pr_trigger, dict):
        return False
    return pr_trigger.get("types") == ["closed"]


def _split_top_level(expr: str, delimiter: str) -> list[str]:
    """Split an expression by delimiter outside single-quoted strings and parentheses."""
    parts: list[str] = []
    current: list[str] = []
    depth = 0
    in_quote = False
    i = 0
    delim_len = len(delimiter)
    while i < len(expr):
        ch = expr[i]
        if ch == "'":
            in_quote = not in_quote
            current.append(ch)
            i += 1
        elif not in_quote and ch == "(":
            depth += 1
            current.append(ch)
            i += 1
        elif not in_quote and ch == ")":
            depth -= 1
            current.append(ch)
            i += 1
        elif not in_quote and depth == 0 and expr[i : i + delim_len] == delimiter:
            parts.append("".join(current).strip())
            current = []
            i += delim_len
        else:
            current.append(ch)
            i += 1
    parts.append("".join(current).strip())
    return parts


def _is_gha_truthy(value: Any) -> bool:
    """Evaluate GitHub Actions expression truthiness."""
    if value is None or value is False:
        return False
    if isinstance(value, int) and not isinstance(value, bool):
        return value != 0
    if isinstance(value, str):
        return value != ""
    return bool(value)


def _eval_gha_expr(expr: str, context: dict[str, Any]) -> Any:
    """Evaluate a subset of GitHub Actions expressions used in concurrency groups."""
    expr = expr.strip()
    while expr.startswith("(") and expr.endswith(")"):
        depth = 0
        in_quote = False
        closes_outer = True
        for idx, ch in enumerate(expr):
            if ch == "'":
                in_quote = not in_quote
            elif not in_quote:
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0 and idx < len(expr) - 1:
                        closes_outer = False
                        break
        if not closes_outer:
            break
        expr = expr[1:-1].strip()

    or_parts = _split_top_level(expr, "||")
    if len(or_parts) > 1:
        result: Any = ""
        for part in or_parts:
            result = _eval_gha_expr(part, context)
            if _is_gha_truthy(result):
                return result
        return result

    and_parts = _split_top_level(expr, "&&")
    if len(and_parts) > 1:
        result = True
        for part in and_parts:
            result = _eval_gha_expr(part, context)
            if not _is_gha_truthy(result):
                return result
        return result

    for op in ("==", "!="):
        cmp_parts = _split_top_level(expr, op)
        if len(cmp_parts) == 2:
            left = _eval_gha_expr(cmp_parts[0], context)
            right = _eval_gha_expr(cmp_parts[1], context)
            return (left == right) if op == "==" else (left != right)

    if expr.startswith("!"):
        return not _is_gha_truthy(_eval_gha_expr(expr[1:], context))

    if expr.startswith("format(") and expr.endswith(")"):
        inner = expr[len("format(") : -1]
        args = [_eval_gha_expr(arg, context) for arg in _split_top_level(inner, ",")]
        template = str(args[0])
        for idx, val in enumerate(args[1:]):
            template = template.replace(f"{{{idx}}}", "" if val is None else str(val))
        return template

    if len(expr) >= 2 and expr[0] == "'" and expr[-1] == "'":
        return expr[1:-1]

    lowered = expr.lower()
    if lowered == "true":
        return True
    if lowered == "false":
        return False

    if expr in context:
        return context[expr]

    if lowered in context:
        return context[lowered]

    raise AssertionError(f"Unsupported GitHub Actions expression token: {expr!r}")


def _eval_concurrency_group(
    group_expr: str,
    *,
    workflow_name: str,
    event_name: str,
    pr_number: int | None,
    ref: str,
    run_id: str = "999999",
) -> str:
    """Evaluate a workflow `concurrency.group` string in a simulated GitHub Actions context."""
    context: dict[str, Any] = {
        "github.workflow": workflow_name,
        "github.event_name": event_name,
        "github.event.pull_request.number": pr_number,
        "github.ref": ref,
        "github.run_id": run_id,
    }

    def _replace(match: re.Match[str]) -> str:
        val = _eval_gha_expr(match.group(1), context)
        return "" if val is None else str(val)

    return GHA_EXPR_RE.sub(_replace, group_expr)


def _validate_closed_pr_cancellation_workflow(
    workflow_label: str,
    doc: dict[Any, Any],
    expected_pr_groups_by_pr: dict[int, set[str]],
) -> None:
    """Assert a closed-PR cancellation workflow has cancel-in-progress, if: false jobs, and synced PR group."""
    concurrency = doc.get("concurrency")
    assert isinstance(concurrency, dict), (
        f"{workflow_label}: missing top-level concurrency mapping"
    )
    assert concurrency.get("cancel-in-progress") is True, (
        f"{workflow_label}: closed-PR cancellation workflow must set cancel-in-progress: true"
    )
    group_expr = concurrency.get("group")
    assert isinstance(group_expr, str) and group_expr.strip(), (
        f"{workflow_label}: missing non-empty concurrency.group"
    )

    jobs = doc.get("jobs")
    assert isinstance(jobs, dict) and jobs, (
        f"{workflow_label}: expected non-empty jobs mapping"
    )
    for job_id, job_cfg in jobs.items():
        assert isinstance(job_cfg, dict), (
            f"{workflow_label}.{job_id}: expected job mapping"
        )
        assert _is_false_condition(job_cfg.get("if")), (
            f"{workflow_label}.{job_id}: closed-PR cancellation job must set `if: false`"
        )

    workflow_name = str(doc.get("name", workflow_label))
    for pr_number, expected_groups in expected_pr_groups_by_pr.items():
        evaluated = _eval_concurrency_group(
            group_expr,
            workflow_name=workflow_name,
            event_name="pull_request",
            pr_number=pr_number,
            ref=f"refs/pull/{pr_number}/merge",
        )
        assert evaluated in expected_groups, (
            f"{workflow_label}: PR #{pr_number} concurrency group {evaluated!r} does not match "
            f"any target workflow PR group ({sorted(expected_groups)})"
        )


def _validate_job_timeout(
    workflow_label: str, job_id: str, job_cfg: dict[str, Any]
) -> bool:
    """Validate explicit bounded integer `timeout-minutes` for a non-reusable job.

    Returns True if a non-reusable job timeout was validated, False if skipped (reusable or
    `if: false` stub without explicit timeout).
    """
    if "uses" in job_cfg:
        return False

    is_stub = _is_false_condition(job_cfg.get("if"))
    if "timeout-minutes" not in job_cfg:
        if is_stub:
            return False
        raise AssertionError(
            f"{workflow_label}.{job_id}: non-reusable job is missing explicit `timeout-minutes`"
        )

    timeout = job_cfg["timeout-minutes"]
    assert type(timeout) is int, (
        f"{workflow_label}.{job_id}: `timeout-minutes` must be an int (not bool/str), got {timeout!r}"
    )
    max_timeout = (
        240 if (workflow_label == "ci.yml" and job_id == "lean-certs") else 120
    )
    assert 1 <= timeout <= max_timeout, (
        f"{workflow_label}.{job_id}: `timeout-minutes` must satisfy 1 <= timeout <= {max_timeout}, got {timeout}"
    )
    return True


def _assert_app_token_contract(job_block: str) -> None:
    """Assert a job keeps GITHUB_TOKEN read-only and writes through a fail-closed GitHub App token."""
    perm_match = re.search(
        r"^    permissions:\n((?:      [^\n]+\n)+)", job_block, flags=re.MULTILINE
    )
    assert perm_match is not None
    assert perm_match.group(1) == "      contents: read\n"
    assert "secrets.GITHUB_TOKEN" not in job_block
    assert APP_TOKEN_ACTION_RE.search(job_block) is not None
    assert "id: app-token" in job_block
    assert "client-id: ${{ secrets.AUTOMATION_APP_CLIENT_ID }}" in job_block
    assert "private-key: ${{ secrets.AUTOMATION_APP_PRIVATE_KEY }}" in job_block
    assert "permission-contents: write" in job_block
    assert "permission-pull-requests: write" in job_block
    assert "GH_TOKEN: ${{ steps.app-token.outputs.token }}" in job_block

    # Credentials are checked before the token is minted or anything is written.
    require_idx = job_block.index("- name: Require GitHub App Credentials")
    mint_idx = job_block.index("id: app-token")
    assert require_idx < mint_idx
    assert '[ -z "${APP_CLIENT_ID}" ] || [ -z "${APP_PRIVATE_KEY}" ]' in job_block


def test_auto_merge_workflow_split_and_core_file_rules() -> None:
    """Verify auto-merge.yml splits read-only classify and checkout-free write-only merge jobs."""
    repo_root = Path(__file__).resolve().parents[2]
    workflow_path = repo_root / ".github" / "workflows" / "auto-merge.yml"
    content = workflow_path.read_text(encoding="utf-8")
    doc = _load_workflow_yaml(workflow_path)

    # Trigger must target main only while preserving all pull_request event types
    on_trigger = _workflow_on_trigger(doc)
    assert isinstance(on_trigger, dict)
    pr_trigger = on_trigger.get("pull_request")
    assert isinstance(pr_trigger, dict)
    assert pr_trigger.get("branches") == ["main"]
    assert pr_trigger.get("types") == [
        "opened",
        "synchronize",
        "reopened",
        "ready_for_review",
    ]

    # Top-level permissions must be read-only (contents: read only)
    top_perm_match = re.search(
        r"^permissions:\n((?:  [^\n]+\n)+)", content, flags=re.MULTILINE
    )
    assert top_perm_match is not None
    top_perm_block = top_perm_match.group(1)
    assert "contents: read" in top_perm_block
    assert "write" not in top_perm_block

    # Top-level concurrency must be scoped per PR with cancel-in-progress: true
    top_concurrency_match = re.search(
        r"^concurrency:\n((?:  [^\n]+\n)+)", content, flags=re.MULTILINE
    )
    assert top_concurrency_match is not None
    top_concurrency_block = top_concurrency_match.group(1)
    assert "github.event.pull_request.number" in top_concurrency_block
    assert "cancel-in-progress: true" in top_concurrency_block

    # Split into classify and auto-approve-merge job blocks
    classify_idx = content.index("\n  classify:\n")
    merge_idx = content.index("\n  auto-approve-merge:\n")
    assert classify_idx < merge_idx
    classify_block = content[classify_idx:merge_idx]
    merge_block = content[merge_idx:]

    fork_guard = "github.event.pull_request.head.repo.full_name == github.repository"
    base_main_guard = "github.event.pull_request.base.ref == 'main'"

    jobs = doc.get("jobs")
    assert isinstance(jobs, dict)
    classify_job = jobs["classify"]
    merge_job = jobs["auto-approve-merge"]
    assert isinstance(classify_job, dict)
    assert isinstance(merge_job, dict)

    # classify job: read-only permissions, main base-branch guard, fork guard,
    # checks out base.ref, pre/post pagination live SHA & base.ref checks,
    # validated 40-hex head_sha output, and fail-closed allowlist policy
    assert "github.event.pull_request.draft == false" in str(classify_job.get("if", ""))
    assert base_main_guard in str(classify_job.get("if", ""))
    assert fork_guard in str(classify_job.get("if", ""))
    assert "contents: read" in classify_block
    assert "pull-requests: read" in classify_block
    assert "write" not in classify_block
    assert "AUTOMATION_APP_" not in classify_block
    assert "create-github-app-token" not in classify_block
    assert "ref: ${{ github.event.pull_request.base.ref }}" in classify_block
    assert "gh api --paginate" in classify_block
    assert "gh pr view" not in classify_block
    assert "auto_merge_policy.py pr_files.txt" in classify_block
    assert "git fetch" not in classify_block
    assert "is_core_file()" not in classify_block

    classify_outputs = classify_job.get("outputs")
    assert isinstance(classify_outputs, dict)
    assert classify_outputs.get("eligible") == "${{ steps.check.outputs.eligible }}"
    assert classify_outputs.get("head_sha") == "${{ steps.check.outputs.head_sha }}"

    # Verify live PR base.ref/head.sha is queried BOTH before and after files pagination
    pr_query_token = 'gh api "repos/${REPO}/pulls/${PR_NUMBER}"'
    files_query_token = '"repos/${REPO}/pulls/${PR_NUMBER}/files?per_page=100"'
    first_pr_query_idx = classify_block.index(pr_query_token)
    files_query_idx = classify_block.index(files_query_token)
    second_pr_query_idx = classify_block.index(pr_query_token, files_query_idx)
    assert first_pr_query_idx < files_query_idx < second_pr_query_idx
    assert "^[0-9a-fA-F]{40}$" in classify_block
    assert 'PRE_BASE_REF}" != "main"' in classify_block
    assert 'POST_BASE_REF}" != "main"' in classify_block
    assert 'PRE_HEAD_SHA}" != "${EXPECTED_HEAD_SHA}"' in classify_block
    assert 'POST_HEAD_SHA}" != "${EXPECTED_HEAD_SHA}"' in classify_block

    # auto-approve-merge job: depends on classify, gated on eligible == 'true',
    # main base-branch guard, fork guard, and head_sha match; read-only GITHUB_TOKEN
    # with writes via a SHA-pinned GitHub App token, no checkout, live SHA/base re-check,
    # slurped review pagination, commit-pinned REST review, and --match-head-commit merge
    assert "needs: classify" in merge_block
    merge_if = str(merge_job.get("if", ""))
    assert "needs.classify.outputs.eligible == 'true'" in merge_if
    assert base_main_guard in merge_if
    assert fork_guard in merge_if
    assert (
        "needs.classify.outputs.head_sha == github.event.pull_request.head.sha"
        in merge_if
    )
    _assert_app_token_contract(merge_block)
    assert "actions/checkout" not in merge_block
    assert "github-actions[bot]" not in merge_block
    assert "BOT_LOGIN: ${{ steps.app-token.outputs.app-slug }}[bot]" in merge_block
    assert "CLASSIFIED_HEAD_SHA: ${{ needs.classify.outputs.head_sha }}" in merge_block
    assert "EVENT_HEAD_SHA: ${{ github.event.pull_request.head.sha }}" in merge_block
    assert "^[0-9a-fA-F]{40}$" in merge_block
    assert pr_query_token in merge_block
    assert 'LIVE_BASE_REF}" != "main"' in merge_block
    assert 'LIVE_HEAD_SHA}" != "${HEAD_SHA}"' in merge_block
    assert (
        'jq --arg bot_login "${BOT_LOGIN}" --arg head_sha "${HEAD_SHA}"' in merge_block
    )
    assert "select(.user.login == $bot_login" in merge_block
    assert "gh api --paginate --slurp" in merge_block
    assert "/reviews?per_page=100" in merge_block
    assert "(add // [])[]" in merge_block
    assert "gh pr review" not in merge_block
    assert 'gh api "repos/${REPO}/pulls/${PR_NUMBER}/reviews"' in merge_block
    assert "--method POST" in merge_block
    assert "-f event=APPROVE" in merge_block
    assert '-f commit_id="${HEAD_SHA}"' in merge_block
    assert "gh pr merge" in merge_block
    assert '--auto --squash --match-head-commit "${HEAD_SHA}"' in merge_block


def test_zero_nix_across_workflows_and_actions() -> None:
    """Verify zero Nix references remain across .github/workflows/, .github/actions/, and repo root."""
    repo_root = Path(__file__).resolve().parents[2]
    assert not (repo_root / "flake.nix").exists()
    assert not (repo_root / "flake.lock").exists()
    assert not (repo_root / ".github" / "actions" / "setup-nix").exists()
    assert not (repo_root / ".github" / "actions" / "setup-rust-cache").exists()

    expected_actions = {
        "setup-lean",
        "setup-node",
        "setup-python",
    }
    actual_actions = {
        p.name
        for p in (repo_root / ".github" / "actions").iterdir()
        if p.is_dir() and (p / "action.yml").is_file()
    }
    assert actual_actions == expected_actions

    yaml_files = sorted((repo_root / ".github" / "workflows").glob("*.yml")) + sorted(
        (repo_root / ".github" / "actions").glob("*/action.yml")
    )
    assert yaml_files
    nix_pattern = re.compile(
        r"\b(setup-nix|install-nix-action|cache-nix-action|nix develop|nix build|nix eval|flake\.nix|flake\.lock|NIX_ARCH|siteNpmDepsHash)\b"
    )
    for yaml_path in yaml_files:
        text = yaml_path.read_text(encoding="utf-8")
        assert nix_pattern.search(text) is None, (
            f"Unexpected Nix reference in {yaml_path.relative_to(repo_root)}"
        )


def test_zero_rust_code_across_repository() -> None:
    """Verify zero Rust source files, Cargo manifests, or Rust CI actions remain in the repository."""
    repo_root = Path(__file__).resolve().parents[2]
    assert not (repo_root / "Cargo.toml").exists()
    assert not (repo_root / "Cargo.lock").exists()
    assert not (repo_root / "ualbf-project" / "rust-engine").exists()
    assert not (repo_root / "ualbf-project" / "verification-lib").exists()

    excluded_dirs = {".git", ".lake", "node_modules", "dist", ".astro", "__pycache__"}
    rust_files: list[str] = []
    for root, dirs, files in os.walk(repo_root):
        dirs[:] = [d for d in dirs if d not in excluded_dirs]
        for fname in files:
            if fname.endswith(".rs") or fname in ("Cargo.toml", "Cargo.lock"):
                rust_files.append(str((Path(root) / fname).relative_to(repo_root)))
    assert rust_files == [], f"Unexpected Rust/Cargo files found: {rust_files}"

    yaml_files = sorted((repo_root / ".github" / "workflows").glob("*.yml")) + sorted(
        (repo_root / ".github" / "actions").glob("*/action.yml")
    )
    rust_ci_pattern = re.compile(
        r"\b(cargo|rustc|rustup|clippy|rustfmt|setup-rust|rust-cache|rust-engine|verification-lib)\b",
        re.IGNORECASE,
    )
    for yaml_path in yaml_files:
        text = yaml_path.read_text(encoding="utf-8")
        assert rust_ci_pattern.search(text) is None, (
            f"Unexpected Rust reference in {yaml_path.relative_to(repo_root)}"
        )


def test_pages_workflow_checksums_and_provenance() -> None:
    """Verify pages.yml chains off workflow_run, verifies artifacts, generates SHA256SUMS, and attests provenance with least privilege."""
    repo_root = Path(__file__).resolve().parents[2]
    workflow_path = repo_root / ".github" / "workflows" / "pages.yml"
    content = workflow_path.read_text(encoding="utf-8")

    # Top-level permissions must remain read-only (contents: read only)
    top_perm_match = re.search(
        r"^permissions:\n((?:  [^\n]+\n)+)", content, flags=re.MULTILINE
    )
    assert top_perm_match is not None
    top_perm_block = top_perm_match.group(1)
    assert "contents: read" in top_perm_block
    assert "write" not in top_perm_block

    # Triggered via workflow_run on Unified Publication & Verification Build (main, completed) + workflow_dispatch
    assert "workflow_run:" in content
    assert "- Unified Publication & Verification Build" in content
    assert "- main" in content
    assert "- completed" in content
    assert "workflow_dispatch:" in content
    assert "\n  push:\n" not in content

    build_idx = content.index("\n  build:\n")
    deploy_idx = content.index("\n  deploy:\n")
    assert build_idx < deploy_idx
    build_block = content[build_idx:deploy_idx]
    deploy_block = content[deploy_idx:]

    # build job must gate workflow_dispatch on refs/heads/main and workflow_run on completed (success|failure) non-PR/non-schedule main runs from this repo
    dispatch_main_guard = (
        "github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/main'"
    )
    assert dispatch_main_guard in build_block
    assert (
        "(github.event.workflow_run.conclusion == 'success' || github.event.workflow_run.conclusion == 'failure')"
        in build_block
    )
    assert "github.event.workflow_run.event != 'pull_request'" in build_block
    assert "github.event.workflow_run.event != 'pull_request_target'" in build_block
    assert "github.event.workflow_run.event != 'schedule'" in build_block
    assert "github.event.workflow_run.head_branch == 'main'" in build_block
    assert (
        "github.event.workflow_run.head_repository.full_name == github.repository"
        in build_block
    )

    # Semantically verify both build.if and deploy.if for workflow_dispatch and workflow_run edge cases
    pages_doc = _load_workflow_yaml(workflow_path)
    build_if = str(pages_doc["jobs"]["build"]["if"])
    deploy_if = str(pages_doc["jobs"]["deploy"]["if"])
    base_dispatch_ctx: dict[str, Any] = {
        "github.event_name": "workflow_dispatch",
        "github.repository": "fderuiter/quasiperfect",
        "github.event.workflow_run.conclusion": "",
        "github.event.workflow_run.event": "",
        "github.event.workflow_run.head_branch": "",
        "github.event.workflow_run.head_repository.full_name": "",
        "needs.build.outputs.should_deploy": "true",
    }
    assert (
        _eval_gha_expr(build_if, {**base_dispatch_ctx, "github.ref": "refs/heads/main"})
        is True
    )
    assert (
        _eval_gha_expr(
            build_if, {**base_dispatch_ctx, "github.ref": "refs/heads/feature-branch"}
        )
        is False
    )
    assert (
        _eval_gha_expr(
            deploy_if, {**base_dispatch_ctx, "github.ref": "refs/heads/main"}
        )
        is True
    )
    assert (
        _eval_gha_expr(
            deploy_if, {**base_dispatch_ctx, "github.ref": "refs/heads/feature-branch"}
        )
        is False
    )

    base_wf_run_ctx: dict[str, Any] = {
        "github.event_name": "workflow_run",
        "github.ref": "refs/heads/main",
        "github.repository": "fderuiter/quasiperfect",
        "github.event.workflow_run.conclusion": "success",
        "github.event.workflow_run.event": "push",
        "github.event.workflow_run.head_branch": "main",
        "github.event.workflow_run.head_repository.full_name": "fderuiter/quasiperfect",
        "needs.build.outputs.should_deploy": "true",
    }
    for allowed_conclusion in ("success", "failure"):
        ctx = {
            **base_wf_run_ctx,
            "github.event.workflow_run.conclusion": allowed_conclusion,
        }
        assert _eval_gha_expr(build_if, ctx) is True
        assert _eval_gha_expr(deploy_if, ctx) is True
    for blocked_conclusion in ("cancelled", "timed_out", "skipped", "neutral"):
        ctx = {
            **base_wf_run_ctx,
            "github.event.workflow_run.conclusion": blocked_conclusion,
        }
        assert _eval_gha_expr(build_if, ctx) is False
        assert _eval_gha_expr(deploy_if, ctx) is False
    for blocked_event in ("schedule", "pull_request", "pull_request_target"):
        ctx = {**base_wf_run_ctx, "github.event.workflow_run.event": blocked_event}
        assert _eval_gha_expr(build_if, ctx) is False
        assert _eval_gha_expr(deploy_if, ctx) is False
    assert (
        _eval_gha_expr(
            build_if,
            {**base_wf_run_ctx, "github.event.workflow_run.head_branch": "feature"},
        )
        is False
    )
    assert (
        _eval_gha_expr(
            build_if,
            {
                **base_wf_run_ctx,
                "github.event.workflow_run.head_repository.full_name": "attacker/quasiperfect",
            },
        )
        is False
    )
    assert (
        _eval_gha_expr(
            deploy_if,
            {**base_wf_run_ctx, "needs.build.outputs.should_deploy": "false"},
        )
        is False
    )

    # build job must declare least-privilege job-scoped permissions for attestation and artifact download
    build_perm_match = re.search(
        r"^    permissions:\n((?:      [^\n]+\n)+)", build_block, flags=re.MULTILINE
    )
    assert build_perm_match is not None
    build_perm_block = build_perm_match.group(1)
    assert "actions: read" in build_perm_block
    assert "contents: read" in build_perm_block
    assert "deployments: read" in build_perm_block
    assert "attestations: write" in build_perm_block
    assert "id-token: write" in build_perm_block
    assert "contents: write" not in build_perm_block
    assert "pages: write" not in build_perm_block
    assert "actions: write" not in build_perm_block
    assert "deployments: write" not in build_perm_block

    # Freshness guard runs before check-artifacts on workflow_run without checking out the repository
    assert "outputs:\n      should_deploy:" in build_block
    assert (
        "steps.check-freshness.outputs.is_fresh == 'true' && steps.check-artifacts.outputs.has_artifacts == 'true'"
        in build_block
    )
    freshness_idx = build_block.index("- name: Skip Stale Workflow Run\n")
    check_artifacts_idx = build_block.index("- name: Check Upstream CI Artifacts\n")
    checkout_idx = build_block.index("- name: Checkout Repository\n")
    assert freshness_idx < check_artifacts_idx < checkout_idx
    wf_run_segment = build_block[:checkout_idx]
    assert "actions/checkout" not in wf_run_segment
    assert "id: check-freshness\n" in build_block
    assert (
        "gh api \"repos/${REPO}/git/ref/heads/main\" --jq '.object.sha'" in build_block
    )
    assert 'echo "is_fresh=false" >> "$GITHUB_OUTPUT"' in build_block
    assert 'echo "is_fresh=true" >> "$GITHUB_OUTPUT"' in build_block

    # workflow_run path verifies publication-gate via paginated jobs API, resolves counterpart artifacts,
    # downloads static-site and compiled-paper via SHA-pinned action using resolved run IDs, and verifies checksums
    assert "id: check-artifacts\n" in build_block
    assert (
        "if: github.event_name == 'workflow_run' && steps.check-freshness.outputs.is_fresh == 'true'"
        in build_block
    )
    assert "RUN_SHA: ${{ github.event.workflow_run.head_sha }}" in build_block
    assert "WORKFLOW_ID: ${{ github.event.workflow_run.workflow_id }}" in build_block
    assert (
        'gh api --paginate --slurp "repos/${REPO}/actions/runs/${target_run_id}/jobs?per_page=100"'
        in build_block
    )
    assert '(.name == "Publication Gate" or .name == "publication-gate")' in build_block
    assert (
        '(.name == "Attest Static Site Provenance" or .name == "attest-site")'
        in build_block
    )
    assert (
        '(.name == "Attest Compiled Paper Provenance" or .name == "attest-paper")'
        in build_block
    )
    assert 'select(.name == "static-site" and .expired == false)' in build_block
    assert 'select(.name == "compiled-paper" and .expired == false)' in build_block
    assert 'echo "has_artifacts=false" >> "$GITHUB_OUTPUT"' in build_block
    assert 'echo "site_run_id=${SITE_RUN_ID}"' in build_block
    assert 'echo "paper_run_id=${PAPER_RUN_ID}"' in build_block
    assert 'echo "site_sha=${SITE_SHA}"' in build_block
    assert 'echo "paper_sha=${PAPER_SHA}"' in build_block
    assert (
        "actions/workflows/${WORKFLOW_ID}/runs?branch=main&status=completed&per_page=100"
        in build_block
    )
    assert "deployments?environment=github-pages&per_page=100" in wf_run_segment
    assert "deployments/${dep_id}/statuses?per_page=100" in wf_run_segment
    assert "repos/${REPO}/compare/${base_sha}...${head_sha}" in wf_run_segment
    assert 'and .name == "Unified Publication & Verification Build"' in build_block
    assert 'and (.conclusion == "success" or .conclusion == "failure")' in build_block
    assert 'and .event != "pull_request"' in build_block
    assert 'and .event != "pull_request_target"' in build_block
    assert 'and .event != "schedule"' in build_block
    assert 'and .head_branch == "main"' in build_block
    assert 'and (.head_repository.full_name // "") == $repo' in build_block
    assert "GITHUB_STEP_SUMMARY" in build_block
    assert "workflow_dispatch" in build_block
    assert (
        len(re.findall(r"uses: actions/download-artifact@[0-9a-f]{40}", build_block))
        == 2
    )
    assert (
        "if: github.event_name == 'workflow_run' && steps.check-freshness.outputs.is_fresh == 'true' && steps.check-artifacts.outputs.has_artifacts == 'true'"
        in build_block
    )
    assert "name: static-site" in build_block
    assert "name: compiled-paper" in build_block
    assert "run-id: ${{ steps.check-artifacts.outputs.site_run_id }}" in build_block
    assert "run-id: ${{ steps.check-artifacts.outputs.paper_run_id }}" in build_block
    assert "SITE_SHA: ${{ steps.check-artifacts.outputs.site_sha }}" in build_block
    assert "PAPER_SHA: ${{ steps.check-artifacts.outputs.paper_sha }}" in build_block
    assert "gh attestation verify" in build_block
    assert '--signer-workflow "${REPO}/.github/workflows/ci.yml"' in build_block
    assert (
        'verify_attestation "artifacts/compiled-paper/main.pdf" "${PAPER_SHA}"'
        in build_block
    )
    assert (
        'verify_attestation "artifacts/compiled-paper/results-narrative.sha256" "${PAPER_SHA}"'
        in build_block
    )
    assert (
        'verify_attestation "artifacts/static-site/site.sha256" "${SITE_SHA}"'
        in build_block
    )
    assert (
        'verify_attestation "artifacts/static-site/dist/data/verified-manifests.json" "${SITE_SHA}"'
        in build_block
    )
    assert (
        'verify_attestation "artifacts/static-site/results-narrative.sha256" "${SITE_SHA}"'
        in build_block
    )
    assert build_block.index("gh attestation verify") < build_block.index(
        "sha256sum -c main.pdf.sha256"
    )
    assert "sha256sum -c main.pdf.sha256" in build_block
    assert "sha256sum -c --quiet ../site.sha256" in build_block
    assert "cp artifacts/compiled-paper/main.pdf _site/main.pdf" in build_block

    # Native fallback build & verification steps must be gated strictly on workflow_dispatch (never run on workflow_run)
    for step_pattern in (
        r"- name: Checkout Repository\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Run Lean Formatting & Code Quality Checks\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Setup Node\.js\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Setup Lean 4 & Export Build-Time Manifest\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Build Lean 4 Proof Libraries & Executables \(Warnings as Errors\)\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Smoke-Test Lean 4 CLI Executables\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Export Build-Time Manifest & Enforce Pure-Kernel Axiom Gate\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Verify Social Preview SVG Against Build-Time Manifest\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Install Biome\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Build and Check Static Site\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Run Site-Audit Biome Formatting & Linting\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Cache Playwright Browsers\n        id: playwright-cache\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Install Locked Frontend Audit Dependencies\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Run Playwright WCAG 2\.1 AA, Keyboard & Reduced-Motion Audits\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Run Lighthouse CI Budgets \(3 runs / median\)\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Setup Python\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Run Paper Sync & Compliance Checks\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Generate Publication-Mode Telemetry Macros\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Build Compiled LaTeX Paper\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Verify LaTeX Logs and Bundle main\.pdf\n        if: github\.event_name == 'workflow_dispatch'",
    ):
        assert re.search(step_pattern, build_block) is not None

    # Lean 4 libraries, executables, smoke tests (including exit code 2 invalid-flag checks), formatting/quality, and pure-kernel axiom gate
    assert "ualbf-project/scripts/check_lean_fmt.sh" in build_block
    assert "ualbf-project/scripts/check-code-quality.sh" in build_block
    assert (
        "lake build NumberTheory Quasiperfect QuasiperfectCerts Search" in build_block
    )
    assert "lake build export-manifest zsqrt2-hunter cert-emitter" in build_block
    assert "lake exe zsqrt2-hunter --help" in build_block
    assert "lake exe zsqrt2-hunter --prefix 7 --bound 2 --json" in build_block
    assert "lake exe cert-emitter --help" in build_block
    assert "lake exe cert-emitter | python3 -I -c" in build_block
    assert "lake exe zsqrt2-hunter --invalid-flag" in build_block
    assert "lake exe cert-emitter --invalid-flag" in build_block
    assert len(re.findall(r'if \[ "\$status" -ne 2 \]; then', build_block)) == 2
    assert "lake exe export-manifest --output manifest.json" in build_block

    # Frontend verification: social preview SVG check, SHA-pinned Biome, lint, typecheck, build, check, check:static,
    # plus Playwright browser cache, a11y, and Lighthouse parity on workflow_dispatch
    assert "uses: ./.github/actions/setup-node" in build_block
    assert "site-audit/package-lock.json" in build_block
    assert "node scripts/capture-readme-assets.ts --check-svg-only" in build_block
    assert re.search(r"uses: taiki-e/install-action@[0-9a-f]{40}", build_block)
    assert "tool: biome@2.5.0" in build_block
    for site_cmd in (
        "npm ci",
        "npm run lint",
        "npm run typecheck",
        "npm run build",
        "npm run check",
        "npm run check:static",
        "npm run test:a11y",
        "npm run test:lighthouse",
    ):
        assert site_cmd in build_block
    assert "path: ~/.cache/ms-playwright" in build_block
    assert "npx playwright install --with-deps chromium" in build_block
    assert "npx playwright install-deps chromium" in build_block

    # Paper verification: Python dev dependencies, make check-paper, and validate_paper.py before ingest_cert.py and latex-action
    assert "uses: ./.github/actions/setup-python" in build_block
    assert 'install-dev: "true"' in build_block
    assert 'install-dev: "false"' not in build_block
    assert "make check-paper" in build_block
    assert "python3 scripts/validate_paper.py" in build_block
    assert "ingest_cert.py --publication-mode" in build_block
    assert re.search(r"uses: xu-cheng/latex-action@[0-9a-f]{40}", build_block)
    assert "parse_latex_log.py" in build_block

    # Paper sync/validation must run before publication-mode macros and LaTeX compilation
    check_paper_idx = build_block.index("make check-paper")
    validate_paper_idx = build_block.index("python3 scripts/validate_paper.py")
    ingest_idx = build_block.index("ingest_cert.py --publication-mode")
    latex_idx = build_block.index("uses: xu-cheng/latex-action@")
    assert check_paper_idx < ingest_idx < latex_idx
    assert validate_paper_idx < ingest_idx < latex_idx

    # Playwright/Lighthouse, assembling/bundling main.pdf, SHA256SUMS, attestation, and Pages upload ordering
    assemble_idx = build_block.index(
        "cp artifacts/compiled-paper/main.pdf _site/main.pdf"
    )
    a11y_idx = build_block.index("npm run test:a11y")
    lighthouse_idx = build_block.index("npm run test:lighthouse")
    copy_pdf_idx = build_block.index("cp ualbf-project/paper/main.pdf _site/main.pdf")
    checksum_idx = build_block.index("SHA256SUMS")
    upload_idx = build_block.index("actions/upload-pages-artifact@")
    assert (
        assemble_idx
        < a11y_idx
        < lighthouse_idx
        < copy_pdf_idx
        < checksum_idx
        < upload_idx
    )

    # Deterministic sorted checksum generation excluding SHA256SUMS itself, gated on dispatch or fresh workflow_run
    assert "LC_ALL=C sort" in build_block
    assert "! -path './SHA256SUMS'" in build_block
    assert "sha256sum" in build_block
    assert "> SHA256SUMS" in build_block

    # workflow_run verifies _site/SHA256SUMS digest binding after checksum generation and before dispatch-only attestation
    binding_idx = build_block.index("- name: Verify _site/SHA256SUMS Digest Binding\n")
    assert checksum_idx < binding_idx < upload_idx

    # SHA-pinned provenance attestation restricted strictly to workflow_dispatch (never re-sign workflow_run artifacts)
    attest_match = re.search(
        r"- name:[^\n]*Attest[^\n]*\n"
        r"        if: github\.event_name == 'workflow_dispatch'\n"
        r"        uses: actions/attest-build-provenance@[0-9a-f]{40}",
        build_block,
    )
    assert attest_match is not None
    assert binding_idx < attest_match.start() < upload_idx
    attest_block = build_block[attest_match.start() : upload_idx]
    assert "_site/main.pdf" in attest_block
    assert "_site/data/verified-manifests.json" in attest_block
    assert "_site/SHA256SUMS" in attest_block

    # deploy job preserves existing behavior with least-privilege permissions, main-only dispatch guard, and skips cleanly when no artifacts exist
    assert "needs: build" in deploy_block
    assert "needs.build.outputs.should_deploy == 'true'" in deploy_block
    assert dispatch_main_guard in deploy_block
    assert (
        "(github.event.workflow_run.conclusion == 'success' || github.event.workflow_run.conclusion == 'failure')"
        in deploy_block
    )
    assert "github.event.workflow_run.event != 'schedule'" in deploy_block
    assert (
        "github.event.workflow_run.head_repository.full_name == github.repository"
        in deploy_block
    )
    assert "pages: write" in deploy_block
    assert "id-token: write" in deploy_block
    assert "contents: write" not in deploy_block
    assert "actions/deploy-pages@" in deploy_block


def _extract_pages_step_script(step_id: str) -> str:
    """Extract the embedded bash script from a step in pages.yml's build job."""
    doc = _load_workflow_yaml(WORKFLOWS_DIR / "pages.yml")
    steps = doc["jobs"]["build"]["steps"]
    for step in steps:
        if isinstance(step, dict) and step.get("id") == step_id:
            run_script = step.get("run")
            assert isinstance(run_script, str)
            return run_script
    raise AssertionError(f"Could not locate {step_id} step in pages.yml")


def test_pages_workflow_check_freshness_script(tmp_path: Path) -> None:
    """Verify Skip Stale Workflow Run handles fresh main tip, stale main tip, invalid SHA, and API errors."""
    script = _extract_pages_step_script("check-freshness")
    repo = "fderuiter/quasiperfect"
    sha_a = "a" * 40
    sha_b = "b" * 40

    def run_freshness(
        *,
        case_name: str,
        workflow_run_sha: str,
        mock_stdout: str,
        mock_returncode: int = 0,
    ) -> tuple[subprocess.CompletedProcess[str], dict[str, str], str]:
        case_dir = tmp_path / case_name
        case_dir.mkdir(parents=True, exist_ok=True)
        bin_dir = case_dir / "bin"
        bin_dir.mkdir(exist_ok=True)
        github_output = case_dir / "github_output.txt"
        github_summary = case_dir / "github_summary.md"
        github_output.write_text("", encoding="utf-8")
        github_summary.write_text("", encoding="utf-8")

        mock_gh = bin_dir / "gh"
        mock_gh.write_text(
            textwrap.dedent(
                f"""\
                #!/usr/bin/env python3
                import sys
                args = sys.argv[1:]
                assert args[0] == "api", f"unexpected gh command: {{args}}"
                assert "repos/{repo}/git/ref/heads/main" in args, f"unexpected endpoint: {{args}}"
                if {mock_returncode} != 0:
                    print("API error", file=sys.stderr)
                    sys.exit({mock_returncode})
                print({mock_stdout!r})
                """
            ),
            encoding="utf-8",
        )
        mock_gh.chmod(0o755)

        env = {
            "PATH": f"{bin_dir}:/usr/bin:/bin",
            "GH_TOKEN": "test-token",
            "REPO": repo,
            "WORKFLOW_RUN_SHA": workflow_run_sha,
            "GITHUB_OUTPUT": str(github_output),
            "GITHUB_STEP_SUMMARY": str(github_summary),
        }
        proc = subprocess.run(
            ["bash", "-c", script],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        outputs: dict[str, str] = {}
        for line in github_output.read_text(encoding="utf-8").splitlines():
            if "=" in line:
                k, v = line.split("=", 1)
                outputs[k] = v
        summary = github_summary.read_text(encoding="utf-8")
        return proc, outputs, summary

    # 1. Fresh main tip: workflow_run.head_sha matches refs/heads/main
    proc, outputs, summary = run_freshness(
        case_name="fresh",
        workflow_run_sha=sha_a,
        mock_stdout=sha_a,
    )
    assert proc.returncode == 0, proc.stderr
    assert outputs == {"is_fresh": "true"}
    assert summary == ""

    # 2. Stale main tip: main has advanced past workflow_run.head_sha
    proc, outputs, summary = run_freshness(
        case_name="stale",
        workflow_run_sha=sha_a,
        mock_stdout=sha_b,
    )
    assert proc.returncode == 0, proc.stderr
    assert outputs == {"is_fresh": "false"}
    assert "Stale Run" in summary
    assert sha_a in summary and sha_b in summary

    # 3. API error: fails closed with non-zero exit
    proc, outputs, _ = run_freshness(
        case_name="api_error",
        workflow_run_sha=sha_a,
        mock_stdout="",
        mock_returncode=1,
    )
    assert proc.returncode != 0
    assert outputs.get("is_fresh") != "true"

    # 4. Invalid SHA returned by API: fails closed with non-zero exit
    proc, outputs, _ = run_freshness(
        case_name="invalid_sha",
        workflow_run_sha=sha_a,
        mock_stdout="not-a-sha",
    )
    assert proc.returncode != 0
    assert outputs.get("is_fresh") != "true"


def test_pages_workflow_artifact_resolution_paths(tmp_path: Path) -> None:
    """Verify Check Upstream CI Artifacts enforces publication-gate and attestation job gates, handles dual-artifact, single-surface fallback, zero-artifact skip, and fail-closed errors."""
    script = _extract_pages_step_script("check-artifacts")
    repo = "fderuiter/quasiperfect"
    workflow_id = "424242"

    def make_sha(prefix: str, suffix: str) -> str:
        return (prefix * 40)[: 40 - len(suffix)] + suffix

    def passing_gate_jobs(
        *,
        site_attest_conclusion: str = "success",
        paper_attest_conclusion: str = "success",
    ) -> list[list[dict[str, Any]]]:
        return [
            [
                {
                    "name": "Verify Lean 4 Proofs & Axioms",
                    "status": "completed",
                    "conclusion": "success",
                }
            ],
            [
                {
                    "name": "Publication Gate",
                    "status": "completed",
                    "conclusion": "success",
                },
                {
                    "name": "Attest Static Site Provenance",
                    "status": "completed",
                    "conclusion": site_attest_conclusion,
                },
                {
                    "name": "Attest Compiled Paper Provenance",
                    "status": "completed",
                    "conclusion": paper_attest_conclusion,
                },
            ],
        ]

    def failing_gate_jobs() -> list[list[dict[str, Any]]]:
        return [
            [
                {
                    "name": "Publication Gate",
                    "status": "completed",
                    "conclusion": "failure",
                }
            ],
        ]

    def run_check(
        *,
        case_name: str,
        run_id: str,
        run_sha: str,
        artifacts_by_run: dict[str, list[dict[str, Any]]],
        jobs_pages_by_run: dict[str, list[list[dict[str, Any]]]] | None = None,
        jobs_error_runs: set[str] | None = None,
        workflow_runs_pages: dict[int, list[dict[str, Any]]] | None = None,
        deployments_pages: dict[int, list[dict[str, Any]]] | None = None,
        deployments_error: bool = False,
        deployment_statuses_by_id: dict[str, list[dict[str, Any]]] | None = None,
        deployment_statuses_error_ids: set[str] | None = None,
        compare_statuses: dict[str, str] | None = None,
        compare_error_pairs: set[str] | None = None,
    ) -> tuple[subprocess.CompletedProcess[str], dict[str, str], str, list[str]]:
        case_dir = tmp_path / case_name
        case_dir.mkdir(parents=True, exist_ok=True)
        bin_dir = case_dir / "bin"
        bin_dir.mkdir(exist_ok=True)
        gh_log = case_dir / "gh_calls.log"
        gh_state = case_dir / "gh_state.json"
        github_output = case_dir / "github_output.txt"
        github_summary = case_dir / "github_summary.md"
        github_output.write_text("", encoding="utf-8")
        github_summary.write_text("", encoding="utf-8")

        default_jobs = {rid: passing_gate_jobs() for rid in artifacts_by_run}
        if jobs_pages_by_run is not None:
            default_jobs.update(jobs_pages_by_run)

        gh_state.write_text(
            json.dumps(
                {
                    "artifacts_by_run": artifacts_by_run,
                    "jobs_pages_by_run": default_jobs,
                    "jobs_error_runs": sorted(jobs_error_runs or set()),
                    "workflow_runs_pages": {
                        str(k): v for k, v in (workflow_runs_pages or {}).items()
                    },
                    "deployments_pages": {
                        str(k): v for k, v in (deployments_pages or {}).items()
                    },
                    "deployments_error": deployments_error,
                    "deployment_statuses_by_id": deployment_statuses_by_id or {},
                    "deployment_statuses_error_ids": sorted(
                        deployment_statuses_error_ids or set()
                    ),
                    "compare_statuses": compare_statuses or {},
                    "compare_error_pairs": sorted(compare_error_pairs or set()),
                }
            ),
            encoding="utf-8",
        )

        mock_gh = bin_dir / "gh"
        mock_gh.write_text(
            textwrap.dedent(
                """\
                #!/usr/bin/env python3
                import json
                import os
                import re
                import sys
                from pathlib import Path
                from urllib.parse import parse_qs, urlparse

                args = sys.argv[1:]
                log_path = Path(os.environ["MOCK_GH_LOG"])
                with log_path.open("a", encoding="utf-8") as fh:
                    fh.write(" ".join(args) + "\\n")

                state = json.loads(Path(os.environ["MOCK_GH_STATE"]).read_text(encoding="utf-8"))
                endpoint = args[-1]
                slurp = "--slurp" in args
                parsed = urlparse(endpoint)
                qs = parse_qs(parsed.query)

                m_jobs = re.fullmatch(r"repos/[^/]+/[^/]+/actions/runs/([^/]+)/jobs", parsed.path)
                if m_jobs:
                    rid = m_jobs.group(1)
                    if rid in state["jobs_error_runs"]:
                        print("simulated jobs API error", file=sys.stderr)
                        sys.exit(1)
                    pages = state["jobs_pages_by_run"].get(rid, [[]])
                    payloads = [{"jobs": page_jobs} for page_jobs in pages]
                    print(json.dumps(payloads if slurp else payloads[0]))
                    sys.exit(0)

                m_art = re.fullmatch(r"repos/[^/]+/[^/]+/actions/runs/([^/]+)/artifacts", parsed.path)
                if m_art:
                    rid = m_art.group(1)
                    payload = {"artifacts": state["artifacts_by_run"].get(rid, [])}
                    print(json.dumps([payload] if slurp else payload))
                    sys.exit(0)

                m_runs = re.fullmatch(r"repos/[^/]+/[^/]+/actions/workflows/([^/]+)/runs", parsed.path)
                if m_runs:
                    page = qs.get("page", ["1"])[0]
                    assert qs.get("branch") == ["main"], f"unexpected branch filter: {qs}"
                    assert qs.get("status") == ["completed"], f"unexpected status filter: {qs}"
                    payload = {"workflow_runs": state["workflow_runs_pages"].get(page, [])}
                    print(json.dumps(payload))
                    sys.exit(0)

                m_deps = re.fullmatch(r"repos/[^/]+/[^/]+/deployments", parsed.path)
                if m_deps:
                    assert qs.get("environment") == ["github-pages"], f"unexpected environment filter: {qs}"
                    if state["deployments_error"]:
                        print("simulated deployments API error", file=sys.stderr)
                        sys.exit(1)
                    page = qs.get("page", ["1"])[0]
                    print(json.dumps(state["deployments_pages"].get(page, [])))
                    sys.exit(0)

                m_dep_statuses = re.fullmatch(r"repos/[^/]+/[^/]+/deployments/([^/]+)/statuses", parsed.path)
                if m_dep_statuses:
                    dep_id = m_dep_statuses.group(1)
                    if dep_id in state["deployment_statuses_error_ids"]:
                        print("simulated deployment statuses API error", file=sys.stderr)
                        sys.exit(1)
                    statuses = state["deployment_statuses_by_id"].get(dep_id, [])
                    print(json.dumps([statuses] if slurp else statuses))
                    sys.exit(0)

                m_compare = re.fullmatch(r"repos/[^/]+/[^/]+/compare/([^/]+)", parsed.path)
                if m_compare:
                    pair = m_compare.group(1)
                    if pair in state["compare_error_pairs"]:
                        print("simulated compare API error", file=sys.stderr)
                        sys.exit(1)
                    if pair not in state["compare_statuses"]:
                        print(f"unmocked compare pair: {pair}", file=sys.stderr)
                        sys.exit(1)
                    print(json.dumps({"status": state["compare_statuses"][pair]}))
                    sys.exit(0)

                print(f"Unexpected mock gh invocation: {args}", file=sys.stderr)
                sys.exit(2)
                """
            ),
            encoding="utf-8",
        )
        mock_gh.chmod(0o755)

        env = {
            "PATH": f"{bin_dir}:/usr/bin:/bin",
            "GH_TOKEN": "test-token",
            "REPO": repo,
            "RUN_ID": run_id,
            "RUN_SHA": run_sha,
            "WORKFLOW_ID": workflow_id,
            "GITHUB_OUTPUT": str(github_output),
            "GITHUB_STEP_SUMMARY": str(github_summary),
            "MOCK_GH_LOG": str(gh_log),
            "MOCK_GH_STATE": str(gh_state),
        }
        proc = subprocess.run(
            ["bash", "-c", script],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        outputs: dict[str, str] = {}
        for line in github_output.read_text(encoding="utf-8").splitlines():
            if "=" in line:
                k, v = line.split("=", 1)
                outputs[k] = v
        summary = github_summary.read_text(encoding="utf-8")
        calls = (
            gh_log.read_text(encoding="utf-8").splitlines() if gh_log.exists() else []
        )
        return proc, outputs, summary, calls

    def make_run(
        run_id: int,
        sha: str,
        *,
        name: str = "Unified Publication & Verification Build",
        conclusion: str = "success",
        event: str = "push",
        head_branch: str = "main",
        full_name: str = repo,
    ) -> dict[str, Any]:
        return {
            "id": run_id,
            "name": name,
            "conclusion": conclusion,
            "event": event,
            "head_branch": head_branch,
            "head_sha": sha,
            "head_repository": {"full_name": full_name},
        }

    # 1. Dual-artifact triggering run with paginated passing publication-gate & attestation jobs: uses triggering run for both surfaces
    sha_200 = make_sha("a", "200")
    proc, outputs, summary, calls = run_check(
        case_name="dual_artifact",
        run_id="200",
        run_sha=sha_200,
        artifacts_by_run={
            "200": [
                {"name": "static-site", "expired": False},
                {"name": "compiled-paper", "expired": False},
            ]
        },
    )
    assert proc.returncode == 0, proc.stderr
    assert outputs == {
        "has_artifacts": "true",
        "site_run_id": "200",
        "paper_run_id": "200",
        "site_sha": sha_200,
        "paper_sha": sha_200,
    }
    assert "200" in summary and sha_200 in summary
    assert any("/runs/200/jobs" in c and "--paginate" in c for c in calls)
    assert all("/workflows/" not in c for c in calls)

    # 1b. Triggering run whose publication-gate failed: skips cleanly without querying artifacts
    sha_201 = make_sha("a", "201")
    proc, outputs, summary, calls = run_check(
        case_name="trigger_gate_failed",
        run_id="201",
        run_sha=sha_201,
        artifacts_by_run={
            "201": [
                {"name": "static-site", "expired": False},
                {"name": "compiled-paper", "expired": False},
            ]
        },
        jobs_pages_by_run={"201": failing_gate_jobs()},
    )
    assert proc.returncode == 0, proc.stderr
    assert outputs == {"has_artifacts": "false"}
    assert "GitHub Pages Deployment Skipped" in summary
    assert all("/runs/201/artifacts" not in c for c in calls)

    # 1c. Triggering run where jobs API fails: fails closed with non-zero exit
    sha_202 = make_sha("a", "202")
    proc, outputs, summary, calls = run_check(
        case_name="trigger_jobs_api_error",
        run_id="202",
        run_sha=sha_202,
        artifacts_by_run={"202": [{"name": "static-site", "expired": False}]},
        jobs_error_runs={"202"},
    )
    assert proc.returncode != 0
    assert outputs.get("has_artifacts") != "true"
    assert "GitHub Pages Deployment Failed" in summary
    assert all("/runs/202/artifacts" not in c for c in calls)

    # 1d. Triggering run where both upstream attestation jobs were skipped (live incident regression): fails closed with recovery guidance
    sha_203 = make_sha("a", "203")
    proc, outputs, summary, calls = run_check(
        case_name="trigger_both_attest_skipped",
        run_id="203",
        run_sha=sha_203,
        artifacts_by_run={
            "203": [
                {"name": "static-site", "expired": False},
                {"name": "compiled-paper", "expired": False},
            ]
        },
        jobs_pages_by_run={
            "203": passing_gate_jobs(
                site_attest_conclusion="skipped",
                paper_attest_conclusion="skipped",
            )
        },
    )
    assert proc.returncode != 0
    assert outputs.get("has_artifacts") != "true"
    assert "GitHub Pages Deployment Failed" in summary
    assert "203" in summary and sha_203 in summary
    assert "Attest Static Site Provenance" in summary
    assert "Attest Compiled Paper Provenance" in summary
    assert "workflow_dispatch" in summary
    assert all("/workflows/" not in c for c in calls)

    # 1e. Triggering run where attest-site failed: fails closed
    sha_204 = make_sha("a", "204")
    proc, outputs, summary, _ = run_check(
        case_name="trigger_site_attest_failed",
        run_id="204",
        run_sha=sha_204,
        artifacts_by_run={"204": [{"name": "static-site", "expired": False}]},
        jobs_pages_by_run={
            "204": passing_gate_jobs(
                site_attest_conclusion="failure",
                paper_attest_conclusion="skipped",
            )
        },
    )
    assert proc.returncode != 0
    assert outputs.get("has_artifacts") != "true"
    assert "GitHub Pages Deployment Failed" in summary
    assert "204" in summary and "Attest Static Site Provenance" in summary
    assert "workflow_dispatch" in summary

    # 1f. Triggering run where attest-paper failed: fails closed
    sha_205 = make_sha("a", "205")
    proc, outputs, summary, _ = run_check(
        case_name="trigger_paper_attest_failed",
        run_id="205",
        run_sha=sha_205,
        artifacts_by_run={"205": [{"name": "compiled-paper", "expired": False}]},
        jobs_pages_by_run={
            "205": passing_gate_jobs(
                site_attest_conclusion="skipped",
                paper_attest_conclusion="failure",
            )
        },
    )
    assert proc.returncode != 0
    assert outputs.get("has_artifacts") != "true"
    assert "GitHub Pages Deployment Failed" in summary
    assert "205" in summary and "Attest Compiled Paper Provenance" in summary
    assert "workflow_dispatch" in summary

    # 1g. Invalid non-40-hex RUN_SHA fails closed
    proc, outputs, summary, _ = run_check(
        case_name="invalid_run_sha",
        run_id="206",
        run_sha="not-a-40-hex-sha",
        artifacts_by_run={
            "206": [
                {"name": "static-site", "expired": False},
                {"name": "compiled-paper", "expired": False},
            ]
        },
    )
    assert proc.returncode != 0
    assert outputs.get("has_artifacts") != "true"
    assert "GitHub Pages Deployment Failed" in summary

    # 2. Single-surface site-only push: ignores untrusted/schedule/cancelled/failed-gate/unattested/expired runs and reuses newest valid attested compiled-paper (even from a run whose lint/python failed if publication-gate and attest-paper passed)
    sha_300 = make_sha("b", "300")
    sha_290 = make_sha("b", "290")
    proc, outputs, summary, calls = run_check(
        case_name="site_only_fallback",
        run_id="300",
        run_sha=sha_300,
        artifacts_by_run={
            "300": [{"name": "static-site", "expired": False}],
            "299": [{"name": "compiled-paper", "expired": False}],  # fork
            "298": [{"name": "compiled-paper", "expired": False}],  # PR event
            "297": [
                {"name": "compiled-paper", "expired": False}
            ],  # pull_request_target
            "296": [{"name": "compiled-paper", "expired": False}],  # non-main
            "295": [{"name": "compiled-paper", "expired": False}],  # cancelled
            "294": [{"name": "compiled-paper", "expired": False}],  # schedule
            "293": [{"name": "compiled-paper", "expired": False}],  # gate failed
            "2925": [
                {"name": "compiled-paper", "expired": False}
            ],  # attest-paper skipped
            "2924": [
                {"name": "compiled-paper", "expired": False}
            ],  # attest-paper failed
            "292": [{"name": "compiled-paper", "expired": True}],  # expired
            "291": [{"name": "static-site", "expired": False}],  # site only
            "290": [
                {"name": "compiled-paper", "expired": False}
            ],  # valid (lint failed, publication-gate & attest-paper passed)
            "289": [{"name": "compiled-paper", "expired": False}],  # older valid prior
        },
        jobs_pages_by_run={
            "300": passing_gate_jobs(
                site_attest_conclusion="success",
                paper_attest_conclusion="skipped",
            ),
            "293": failing_gate_jobs(),
            "2925": passing_gate_jobs(paper_attest_conclusion="skipped"),
            "2924": passing_gate_jobs(paper_attest_conclusion="failure"),
        },
        workflow_runs_pages={
            1: [
                make_run(300, sha_300),
                make_run(299, make_sha("f", "299"), full_name="attacker/quasiperfect"),
                make_run(298, make_sha("f", "298"), event="pull_request"),
                make_run(297, make_sha("f", "297"), event="pull_request_target"),
                make_run(296, make_sha("f", "296"), head_branch="feature"),
                make_run(295, make_sha("f", "295"), conclusion="cancelled"),
                make_run(294, make_sha("f", "294"), event="schedule"),
                make_run(293, make_sha("f", "293"), conclusion="failure"),
                make_run(2925, make_sha("f", "2925")),
                make_run(2924, make_sha("f", "2924"), conclusion="failure"),
                make_run(292, make_sha("e", "292")),
                make_run(291, make_sha("d", "291")),
                make_run(290, sha_290, conclusion="failure"),
                make_run(289, make_sha("b", "289")),
            ]
        },
    )
    assert proc.returncode == 0, proc.stderr
    assert outputs == {
        "has_artifacts": "true",
        "site_run_id": "300",
        "paper_run_id": "290",
        "site_sha": sha_300,
        "paper_sha": sha_290,
    }
    assert "300" in summary and sha_300 in summary
    assert "290" in summary and sha_290 in summary
    # Untrusted, schedule, cancelled, failed-gate, and unattested runs must never have their artifacts queried
    for blocked_id in ("299", "298", "297", "296", "295", "294", "293", "2925", "2924"):
        assert all(f"/runs/{blocked_id}/artifacts" not in c for c in calls)

    # 3. Single-surface paper-only push: skips prior runs with skipped/failed attest-site and reuses newest valid attested static-site
    sha_400 = make_sha("c", "400")
    sha_398 = make_sha("c", "398")
    proc, outputs, summary, calls = run_check(
        case_name="paper_only_fallback",
        run_id="400",
        run_sha=sha_400,
        artifacts_by_run={
            "400": [{"name": "compiled-paper", "expired": False}],
            "3995": [{"name": "static-site", "expired": False}],  # attest-site skipped
            "3994": [{"name": "static-site", "expired": False}],  # attest-site failed
            "399": [{"name": "compiled-paper", "expired": False}],
            "398": [{"name": "static-site", "expired": False}],
        },
        jobs_pages_by_run={
            "400": passing_gate_jobs(
                site_attest_conclusion="skipped",
                paper_attest_conclusion="success",
            ),
            "3995": passing_gate_jobs(site_attest_conclusion="skipped"),
            "3994": passing_gate_jobs(site_attest_conclusion="failure"),
        },
        workflow_runs_pages={
            1: [
                make_run(400, sha_400),
                make_run(3995, make_sha("c", "3995")),
                make_run(3994, make_sha("c", "3994"), conclusion="failure"),
                make_run(399, make_sha("c", "399")),
                make_run(398, sha_398),
            ]
        },
    )
    assert proc.returncode == 0, proc.stderr
    assert outputs == {
        "has_artifacts": "true",
        "site_run_id": "398",
        "paper_run_id": "400",
        "site_sha": sha_398,
        "paper_sha": sha_400,
    }
    assert "398" in summary and sha_398 in summary
    assert "400" in summary and sha_400 in summary
    for blocked_id in ("3995", "3994"):
        assert all(f"/runs/{blocked_id}/artifacts" not in c for c in calls)

    # 4a. Trailing zero-artifact push (e.g. docs/assets/*.png) when live github-pages is already up to date: skips cleanly with exit 0
    sha_500 = make_sha("d", "500")
    sha_499 = make_sha("d", "499")
    sha_498 = make_sha("d", "498")
    proc, outputs, summary, calls = run_check(
        case_name="zero_artifacts_skip_up_to_date",
        run_id="500",
        run_sha=sha_500,
        artifacts_by_run={
            "500": [{"name": "lean-manifest", "expired": False}],
            "499": [
                {"name": "static-site", "expired": False},
                {"name": "compiled-paper", "expired": False},
            ],
        },
        workflow_runs_pages={
            1: [make_run(500, sha_500), make_run(499, sha_499)],
        },
        deployments_pages={
            1: [
                {"id": 9002, "ref": "main", "sha": sha_499},
                {"id": 9001, "ref": "main", "sha": sha_498},
            ],
        },
        deployment_statuses_by_id={
            "9002": [{"state": "success"}, {"state": "in_progress"}],
        },
        compare_statuses={
            f"{sha_499}...{sha_500}": "ahead",
            f"{sha_499}...{sha_499}": "identical",
        },
    )
    assert proc.returncode == 0, proc.stderr
    assert outputs == {"has_artifacts": "false"}
    assert "GitHub Pages Deployment Skipped" in summary
    assert "already up to date" in summary
    assert sha_499 in summary and "499" in summary
    assert any("deployments?environment=github-pages" in c for c in calls)

    # 4b. Trailing zero-artifact tip run recovering an earlier undeployed release (Dec 24 c8c1e9b2 -> 99c4b392 / Dec 25 67779839 -> 8a9370a1 scenario)
    sha_dec25_old_deploy = make_sha("1", "0001")
    sha_dec25_site_paper = "67779839a1a4fba3367af1a78b7c8a444ce8546e"
    sha_dec25_trailing_png = "8a9370a1f33ab48877d5a5a03e5f1c0b8d38955c"
    proc, outputs, summary, calls = run_check(
        case_name="zero_artifacts_recover_undeployed_release",
        run_id="51824483736",
        run_sha=sha_dec25_trailing_png,
        artifacts_by_run={
            "51824483736": [{"name": "lean-manifest", "expired": False}],
            "51824476262": [
                {"name": "static-site", "expired": False},
                {"name": "compiled-paper", "expired": False},
            ],
        },
        workflow_runs_pages={
            1: [
                make_run(51824483736, sha_dec25_trailing_png),
                make_run(51824476262, sha_dec25_site_paper),
            ],
        },
        deployments_pages={
            1: [
                # Failed deployment and non-main deployment must be skipped to find last successful main deployment
                {"id": 9103, "ref": "feature", "sha": sha_dec25_trailing_png},
                {"id": 9102, "ref": "main", "sha": sha_dec25_site_paper},
                {"id": 9101, "ref": "main", "sha": sha_dec25_old_deploy},
            ],
        },
        deployment_statuses_by_id={
            "9102": [{"state": "failure"}, {"state": "in_progress"}],
            "9101": [{"state": "success"}, {"state": "in_progress"}],
        },
        compare_statuses={
            f"{sha_dec25_site_paper}...{sha_dec25_trailing_png}": "ahead",
            f"{sha_dec25_old_deploy}...{sha_dec25_trailing_png}": "ahead",
            f"{sha_dec25_old_deploy}...{sha_dec25_site_paper}": "ahead",
        },
    )
    assert proc.returncode == 0, proc.stderr
    assert outputs == {
        "has_artifacts": "true",
        "site_run_id": "51824476262",
        "paper_run_id": "51824476262",
        "site_sha": sha_dec25_site_paper,
        "paper_sha": sha_dec25_site_paper,
    }
    assert sha_dec25_old_deploy in summary
    assert "51824476262" in summary and sha_dec25_site_paper in summary
    assert all("/deployments/9103/statuses" not in c for c in calls)

    # 4c. Single-surface update ahead of DEPLOYED_SHA (site ahead, paper behind watermark) still deploys both surfaces
    sha_520_paper = make_sha("2", "520")
    sha_521_deployed = make_sha("2", "521")
    sha_522_site = make_sha("2", "522")
    sha_523_png = make_sha("2", "523")
    proc, outputs, summary, _ = run_check(
        case_name="zero_artifacts_single_surface_ahead",
        run_id="523",
        run_sha=sha_523_png,
        artifacts_by_run={
            "523": [],
            "522": [{"name": "static-site", "expired": False}],
            "520": [{"name": "compiled-paper", "expired": False}],
        },
        jobs_pages_by_run={
            "522": passing_gate_jobs(
                site_attest_conclusion="success",
                paper_attest_conclusion="skipped",
            ),
            "520": passing_gate_jobs(
                site_attest_conclusion="skipped",
                paper_attest_conclusion="success",
            ),
        },
        workflow_runs_pages={
            1: [
                make_run(523, sha_523_png),
                make_run(522, sha_522_site),
                make_run(520, sha_520_paper),
            ],
        },
        deployments_pages={
            1: [{"id": 9201, "ref": "refs/heads/main", "sha": sha_521_deployed}],
        },
        deployment_statuses_by_id={
            "9201": [{"state": "inactive"}, {"state": "success"}],
        },
        compare_statuses={
            f"{sha_522_site}...{sha_523_png}": "ahead",
            f"{sha_520_paper}...{sha_523_png}": "ahead",
            f"{sha_521_deployed}...{sha_523_png}": "ahead",
            f"{sha_521_deployed}...{sha_522_site}": "ahead",
            f"{sha_521_deployed}...{sha_520_paper}": "behind",
        },
    )
    assert proc.returncode == 0, proc.stderr
    assert outputs == {
        "has_artifacts": "true",
        "site_run_id": "522",
        "paper_run_id": "520",
        "site_sha": sha_522_site,
        "paper_sha": sha_520_paper,
    }
    assert sha_521_deployed in summary
    assert "522" in summary and "520" in summary

    # 4d. Initial bootstrap (no prior successful github-pages deployment): treats attested main artifacts as ahead and deploys
    sha_530_build = make_sha("3", "530")
    sha_531_png = make_sha("3", "531")
    proc, outputs, summary, _ = run_check(
        case_name="zero_artifacts_initial_bootstrap",
        run_id="531",
        run_sha=sha_531_png,
        artifacts_by_run={
            "531": [],
            "530": [
                {"name": "static-site", "expired": False},
                {"name": "compiled-paper", "expired": False},
            ],
        },
        workflow_runs_pages={
            1: [make_run(531, sha_531_png), make_run(530, sha_530_build)],
        },
        deployments_pages={1: []},
        compare_statuses={
            f"{sha_530_build}...{sha_531_png}": "ahead",
        },
    )
    assert proc.returncode == 0, proc.stderr
    assert outputs == {
        "has_artifacts": "true",
        "site_run_id": "530",
        "paper_run_id": "530",
        "site_sha": sha_530_build,
        "paper_sha": sha_530_build,
    }
    assert "initial bootstrap" in summary
    assert "530" in summary and sha_530_build in summary

    # 4e. Fail closed on Deployments API failure
    sha_540 = make_sha("4", "540")
    proc, outputs, summary, _ = run_check(
        case_name="zero_artifacts_deployments_api_error",
        run_id="540",
        run_sha=sha_540,
        artifacts_by_run={"540": []},
        deployments_error=True,
    )
    assert proc.returncode != 0
    assert outputs.get("has_artifacts") != "true"
    assert "GitHub Pages Deployment Failed" in summary
    assert "workflow_dispatch" in summary

    # 4f. Fail closed on Deployment statuses API failure
    sha_541 = make_sha("4", "541")
    proc, outputs, summary, _ = run_check(
        case_name="zero_artifacts_deployment_statuses_api_error",
        run_id="541",
        run_sha=sha_541,
        artifacts_by_run={"541": []},
        deployments_pages={
            1: [{"id": 9401, "ref": "main", "sha": make_sha("4", "540")}]
        },
        deployment_statuses_error_ids={"9401"},
    )
    assert proc.returncode != 0
    assert outputs.get("has_artifacts") != "true"
    assert "GitHub Pages Deployment Failed" in summary
    assert "workflow_dispatch" in summary

    # 4g. Fail closed on Compare API failure
    sha_550_build = make_sha("5", "550")
    sha_551_png = make_sha("5", "551")
    proc, outputs, summary, _ = run_check(
        case_name="zero_artifacts_compare_api_error",
        run_id="551",
        run_sha=sha_551_png,
        artifacts_by_run={
            "551": [],
            "550": [
                {"name": "static-site", "expired": False},
                {"name": "compiled-paper", "expired": False},
            ],
        },
        workflow_runs_pages={
            1: [make_run(551, sha_551_png), make_run(550, sha_550_build)],
        },
        deployments_pages={1: [{"id": 9501, "ref": "main", "sha": sha_550_build}]},
        deployment_statuses_by_id={"9501": [{"state": "success"}]},
        compare_error_pairs={f"{sha_550_build}...{sha_551_png}"},
    )
    assert proc.returncode != 0
    assert outputs.get("has_artifacts") != "true"
    assert "GitHub Pages Deployment Failed" in summary
    assert "workflow_dispatch" in summary

    # 4h. Fail closed when DEPLOYED_SHA is not an ancestor of RUN_SHA
    sha_560_build = make_sha("6", "560")
    sha_561_png = make_sha("6", "561")
    sha_562_diverged_deploy = make_sha("6", "562")
    proc, outputs, summary, _ = run_check(
        case_name="zero_artifacts_non_ancestor_deployed_sha",
        run_id="561",
        run_sha=sha_561_png,
        artifacts_by_run={
            "561": [],
            "560": [
                {"name": "static-site", "expired": False},
                {"name": "compiled-paper", "expired": False},
            ],
        },
        workflow_runs_pages={
            1: [make_run(561, sha_561_png), make_run(560, sha_560_build)],
        },
        deployments_pages={
            1: [{"id": 9601, "ref": "main", "sha": sha_562_diverged_deploy}],
        },
        deployment_statuses_by_id={"9601": [{"state": "success"}]},
        compare_statuses={
            f"{sha_560_build}...{sha_561_png}": "ahead",
            f"{sha_562_diverged_deploy}...{sha_561_png}": "diverged",
        },
    )
    assert proc.returncode != 0
    assert outputs.get("has_artifacts") != "true"
    assert "GitHub Pages Deployment Failed" in summary
    assert "not an ancestor" in summary
    assert "workflow_dispatch" in summary

    # 4i. Fail closed when required attested artifact is expired/missing during zero-artifact lookback
    sha_570_old_deploy = make_sha("7", "570")
    sha_571_expired = make_sha("7", "571")
    sha_572_png = make_sha("7", "572")
    proc, outputs, summary, _ = run_check(
        case_name="zero_artifacts_expired_artifact",
        run_id="572",
        run_sha=sha_572_png,
        artifacts_by_run={
            "572": [],
            "571": [
                {"name": "static-site", "expired": False},
                {"name": "compiled-paper", "expired": True},
            ],
        },
        workflow_runs_pages={
            1: [make_run(572, sha_572_png), make_run(571, sha_571_expired)],
        },
        deployments_pages={
            1: [{"id": 9701, "ref": "main", "sha": sha_570_old_deploy}],
        },
        deployment_statuses_by_id={"9701": [{"state": "success"}]},
    )
    assert proc.returncode != 0
    assert outputs.get("has_artifacts") != "true"
    assert "GitHub Pages Deployment Failed" in summary
    assert "compiled-paper" in summary
    assert "workflow_dispatch" in summary

    # 5a. Missing/expired/unattested counterpart on site-only push: fails closed with recovery guidance
    sha_600 = make_sha("e", "600")
    proc, outputs, summary, _ = run_check(
        case_name="missing_paper_counterpart",
        run_id="600",
        run_sha=sha_600,
        artifacts_by_run={
            "600": [{"name": "static-site", "expired": False}],
            "599": [{"name": "compiled-paper", "expired": True}],
        },
        workflow_runs_pages={
            1: [make_run(600, sha_600), make_run(599, make_sha("e", "599"))]
        },
    )
    assert proc.returncode != 0
    assert outputs.get("has_artifacts") != "true"
    assert "GitHub Pages Deployment Failed" in summary
    assert "workflow_dispatch" in summary

    # 5b. Missing/expired counterpart on paper-only push: fails closed with recovery guidance
    sha_700 = make_sha("f", "700")
    proc, outputs, summary, _ = run_check(
        case_name="missing_site_counterpart",
        run_id="700",
        run_sha=sha_700,
        artifacts_by_run={
            "700": [{"name": "compiled-paper", "expired": False}],
        },
        workflow_runs_pages={1: [make_run(700, sha_700)]},
    )
    assert proc.returncode != 0
    assert outputs.get("has_artifacts") != "true"
    assert "GitHub Pages Deployment Failed" in summary
    assert "workflow_dispatch" in summary


def test_pages_workflow_verify_and_assemble_script(tmp_path: Path) -> None:
    """Verify Verify Downloaded Artifacts and Assemble _site runs gh attestation verify pinned to ci.yml and commit SHAs, then verifies sha256sum and assembles _site."""
    script = _extract_pages_step_script("verify-and-assemble")
    repo = "fderuiter/quasiperfect"
    site_sha = "1" * 40
    paper_sha = "2" * 40
    wrong_sha = "9" * 40

    def run_verify_step(
        *,
        case_name: str,
        cert_sha_by_artifact: dict[str, str],
        cert_ref: str = "refs/heads/main",
        fail_verify_for: set[str] | None = None,
        corrupt_site_file: bool = False,
        site_narrative_content: str | None = None,
        paper_narrative_content: str | None = None,
        omit_site_narrative: bool = False,
        omit_paper_narrative: bool = False,
    ) -> tuple[subprocess.CompletedProcess[str], list[str], Path]:
        case_dir = tmp_path / case_name
        case_dir.mkdir(parents=True, exist_ok=True)
        bin_dir = case_dir / "bin"
        bin_dir.mkdir(exist_ok=True)
        gh_log = case_dir / "gh_verify.log"
        gh_state = case_dir / "gh_verify_state.json"

        # Create fixture artifacts matching CI layout
        paper_dir = case_dir / "artifacts" / "compiled-paper"
        site_dist = case_dir / "artifacts" / "static-site" / "dist"
        (site_dist / "data").mkdir(parents=True, exist_ok=True)
        paper_dir.mkdir(parents=True, exist_ok=True)

        default_narrative_digest = hashlib.sha256(
            b"\\section{Verified Results Narrative}\n"
        ).hexdigest()
        default_narrative_line = f"{default_narrative_digest}  results_narrative.tex\n"

        pdf_bytes = b"%PDF-1.4 verified paper\n"
        (paper_dir / "main.pdf").write_bytes(pdf_bytes)
        (paper_dir / "main.pdf.sha256").write_text(
            f"{hashlib.sha256(pdf_bytes).hexdigest()}  main.pdf\n", encoding="utf-8"
        )
        if not omit_paper_narrative:
            (paper_dir / "results-narrative.sha256").write_text(
                default_narrative_line
                if paper_narrative_content is None
                else paper_narrative_content,
                encoding="utf-8",
            )

        index_bytes = b"<html>verified site</html>\n"
        manifest_bytes = b'{"verified": true}\n'
        (site_dist / "index.html").write_bytes(index_bytes)
        (site_dist / "data" / "verified-manifests.json").write_bytes(manifest_bytes)
        site_sha256_lines = [
            f"{hashlib.sha256(manifest_bytes).hexdigest()}  data/verified-manifests.json",
            f"{hashlib.sha256(index_bytes).hexdigest()}  index.html",
        ]
        (case_dir / "artifacts" / "static-site" / "site.sha256").write_text(
            "\n".join(site_sha256_lines) + "\n", encoding="utf-8"
        )
        if not omit_site_narrative:
            (
                case_dir / "artifacts" / "static-site" / "results-narrative.sha256"
            ).write_text(
                default_narrative_line
                if site_narrative_content is None
                else site_narrative_content,
                encoding="utf-8",
            )
        if corrupt_site_file:
            (site_dist / "index.html").write_bytes(b"<html>tampered</html>\n")

        gh_state.write_text(
            json.dumps(
                {
                    "cert_sha_by_artifact": cert_sha_by_artifact,
                    "cert_ref": cert_ref,
                    "fail_verify_for": sorted(fail_verify_for or set()),
                }
            ),
            encoding="utf-8",
        )

        mock_gh = bin_dir / "gh"
        mock_gh.write_text(
            textwrap.dedent(
                f"""\
                #!/usr/bin/env python3
                import json
                import os
                import sys
                from pathlib import Path

                args = sys.argv[1:]
                with Path(os.environ["MOCK_GH_LOG"]).open("a", encoding="utf-8") as fh:
                    fh.write(" ".join(args) + "\\n")

                assert args[:2] == ["attestation", "verify"], f"unexpected gh args: {{args}}"
                artifact_path = args[2]
                assert "--repo" in args and args[args.index("--repo") + 1] == {repo!r}
                assert "--signer-workflow" in args and args[args.index("--signer-workflow") + 1] == "{repo}/.github/workflows/ci.yml"
                assert "--predicate-type" in args and args[args.index("--predicate-type") + 1] == "https://slsa.dev/provenance/v1"
                assert "--format" in args and args[args.index("--format") + 1] == "json"

                state = json.loads(Path(os.environ["MOCK_GH_STATE"]).read_text(encoding="utf-8"))
                if artifact_path in state["fail_verify_for"]:
                    print("simulated attestation verification failure", file=sys.stderr)
                    sys.exit(1)

                sha = state["cert_sha_by_artifact"][artifact_path]
                payload = [
                    {{
                        "verificationResult": {{
                            "signature": {{
                                "certificate": {{
                                    "sourceRepositoryDigest": sha,
                                    "sourceRepositoryRef": state["cert_ref"],
                                }}
                            }}
                        }}
                    }}
                ]
                print(json.dumps(payload))
                """
            ),
            encoding="utf-8",
        )
        mock_gh.chmod(0o755)

        env = {
            "PATH": f"{bin_dir}:/usr/bin:/bin",
            "GH_TOKEN": "test-token",
            "REPO": repo,
            "SITE_SHA": site_sha,
            "PAPER_SHA": paper_sha,
            "MOCK_GH_LOG": str(gh_log),
            "MOCK_GH_STATE": str(gh_state),
        }
        proc = subprocess.run(
            ["bash", "-c", script],
            cwd=case_dir,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        calls = (
            gh_log.read_text(encoding="utf-8").splitlines() if gh_log.exists() else []
        )
        return proc, calls, case_dir

    valid_map = {
        "artifacts/compiled-paper/main.pdf": paper_sha,
        "artifacts/compiled-paper/results-narrative.sha256": paper_sha,
        "artifacts/static-site/site.sha256": site_sha,
        "artifacts/static-site/dist/data/verified-manifests.json": site_sha,
        "artifacts/static-site/results-narrative.sha256": site_sha,
    }

    # 1. Happy path: verifies all 5 subjects, checks narrative digest match, runs sha256sum -c, and assembles _site
    proc, calls, case_dir = run_verify_step(
        case_name="happy_path", cert_sha_by_artifact=valid_map
    )
    assert proc.returncode == 0, proc.stderr
    assert len(calls) == 5
    assert (case_dir / "_site" / "main.pdf").exists()
    assert (case_dir / "_site" / "index.html").exists()
    assert (case_dir / "_site" / ".nojekyll").exists()

    # 2. Commit SHA mismatch on paper attestation: fails closed before assembling _site
    proc, _, case_dir = run_verify_step(
        case_name="sha_mismatch",
        cert_sha_by_artifact={
            **valid_map,
            "artifacts/compiled-paper/main.pdf": wrong_sha,
        },
    )
    assert proc.returncode != 0
    assert not (case_dir / "_site").exists()

    # 3. Wrong source ref (not refs/heads/main): fails closed
    proc, _, case_dir = run_verify_step(
        case_name="wrong_ref",
        cert_sha_by_artifact=valid_map,
        cert_ref="refs/heads/feature",
    )
    assert proc.returncode != 0
    assert not (case_dir / "_site").exists()

    # 4. gh attestation verify returns non-zero exit: fails closed
    proc, _, case_dir = run_verify_step(
        case_name="gh_verify_failure",
        cert_sha_by_artifact=valid_map,
        fail_verify_for={"artifacts/static-site/site.sha256"},
    )
    assert proc.returncode != 0
    assert not (case_dir / "_site").exists()

    # 5. Tampered site file fails sha256sum -c after attestation verification: fails closed
    proc, _, case_dir = run_verify_step(
        case_name="corrupt_site_file",
        cert_sha_by_artifact=valid_map,
        corrupt_site_file=True,
    )
    assert proc.returncode != 0
    assert not (case_dir / "_site").exists()

    # 6. Mismatched attested results-narrative.sha256 digests between static-site and compiled-paper: fails closed
    other_digest = hashlib.sha256(b"\\section{Stale Narrative}\n").hexdigest()
    proc, _, case_dir = run_verify_step(
        case_name="narrative_digest_mismatch",
        cert_sha_by_artifact=valid_map,
        paper_narrative_content=f"{other_digest}  results_narrative.tex\n",
    )
    assert proc.returncode != 0
    assert "narrative digest mismatch" in proc.stdout.lower()
    assert not (case_dir / "_site").exists()

    # 7. Missing results-narrative.sha256 in either artifact: fails closed
    proc, _, case_dir = run_verify_step(
        case_name="missing_paper_narrative",
        cert_sha_by_artifact=valid_map,
        omit_paper_narrative=True,
    )
    assert proc.returncode != 0
    assert "Missing required narrative digest file" in proc.stdout
    assert not (case_dir / "_site").exists()

    proc, _, case_dir = run_verify_step(
        case_name="missing_site_narrative",
        cert_sha_by_artifact=valid_map,
        omit_site_narrative=True,
    )
    assert proc.returncode != 0
    assert "Missing required narrative digest file" in proc.stdout
    assert not (case_dir / "_site").exists()

    # 8. Unattested results-narrative.sha256 fails closed
    proc, _, case_dir = run_verify_step(
        case_name="unattested_narrative_digest",
        cert_sha_by_artifact=valid_map,
        fail_verify_for={"artifacts/compiled-paper/results-narrative.sha256"},
    )
    assert proc.returncode != 0
    assert not (case_dir / "_site").exists()

    # 9. Malformed results-narrative.sha256 content fails closed
    proc, _, case_dir = run_verify_step(
        case_name="malformed_narrative_digest",
        cert_sha_by_artifact=valid_map,
        site_narrative_content="not-a-valid-sha256  results_narrative.tex\n",
    )
    assert proc.returncode != 0
    assert "Malformed narrative digest entry" in proc.stderr
    assert not (case_dir / "_site").exists()


def test_pages_workflow_checksum_binding_script(tmp_path: Path) -> None:
    """Verify Verify _site/SHA256SUMS Digest Binding ensures every _site entry matches verified upstream digests or .nojekyll and records SHAs in summary."""
    script = _extract_pages_step_script("verify-checksum-binding")
    site_sha = "3" * 40
    paper_sha = "4" * 40

    def run_binding(
        *,
        case_name: str,
        extra_entry: tuple[str, str] | None = None,
        tamper_key: str | None = None,
        drop_key: str | None = None,
    ) -> tuple[subprocess.CompletedProcess[str], str]:
        case_dir = tmp_path / case_name
        case_dir.mkdir(parents=True, exist_ok=True)
        paper_dir = case_dir / "artifacts" / "compiled-paper"
        site_dir = case_dir / "artifacts" / "static-site"
        out_dir = case_dir / "_site"
        paper_dir.mkdir(parents=True, exist_ok=True)
        site_dir.mkdir(parents=True, exist_ok=True)
        out_dir.mkdir(parents=True, exist_ok=True)

        pdf_bytes = b"%PDF-1.4 paper\n"
        pdf_digest = hashlib.sha256(pdf_bytes).hexdigest()
        (paper_dir / "main.pdf").write_bytes(pdf_bytes)
        (paper_dir / "main.pdf.sha256").write_text(
            f"{pdf_digest}  main.pdf\n", encoding="utf-8"
        )

        index_digest = hashlib.sha256(b"<html>ok</html>").hexdigest()
        manifest_digest = hashlib.sha256(b"{}").hexdigest()
        empty_digest = hashlib.sha256(b"").hexdigest()

        (site_dir / "site.sha256").write_text(
            f"{manifest_digest}  data/verified-manifests.json\n{index_digest}  index.html\n",
            encoding="utf-8",
        )

        sums: dict[str, str] = {
            ".nojekyll": empty_digest,
            "data/verified-manifests.json": manifest_digest,
            "index.html": index_digest,
            "main.pdf": pdf_digest,
        }
        if extra_entry is not None:
            sums[extra_entry[0]] = extra_entry[1]
        if tamper_key is not None:
            sums[tamper_key] = "0" * 64
        if drop_key is not None:
            sums.pop(drop_key, None)

        (out_dir / "SHA256SUMS").write_text(
            "\n".join(f"{digest}  {path}" for path, digest in sorted(sums.items()))
            + "\n",
            encoding="utf-8",
        )
        summary_file = case_dir / "summary.md"
        summary_file.write_text("", encoding="utf-8")

        env = {
            "PATH": "/usr/bin:/bin",
            "SITE_RUN_ID": "901",
            "PAPER_RUN_ID": "902",
            "SITE_SHA": site_sha,
            "PAPER_SHA": paper_sha,
            "GITHUB_STEP_SUMMARY": str(summary_file),
        }
        proc = subprocess.run(
            ["bash", "-c", script],
            cwd=case_dir,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        return proc, summary_file.read_text(encoding="utf-8")

    # 1. Exact digest binding succeeds and records both verified SHAs in summary
    proc, summary = run_binding(case_name="valid_binding")
    assert proc.returncode == 0, proc.stderr
    assert site_sha in summary
    assert paper_sha in summary
    assert "901" in summary and "902" in summary

    # 2. Extra unattested file in _site/SHA256SUMS fails closed
    proc, _ = run_binding(
        case_name="extra_file",
        extra_entry=("injected.js", hashlib.sha256(b"alert(1)").hexdigest()),
    )
    assert proc.returncode != 0
    assert "injected.js" in proc.stderr

    # 3. Tampered digest fails closed
    proc, _ = run_binding(case_name="tampered_digest", tamper_key="index.html")
    assert proc.returncode != 0
    assert "index.html" in proc.stderr

    # 4. Missing file fails closed
    proc, _ = run_binding(case_name="missing_file", drop_key="main.pdf")
    assert proc.returncode != 0
    assert "main.pdf" in proc.stderr


def test_readme_maintenance_workflow_is_dispatch_only_and_native() -> None:
    """Verify readme-maintenance.yml chains off workflow_run, reuses CI artifacts with SHA-256 verification, and isolates App token publishing."""
    repo_root = Path(__file__).resolve().parents[2]
    workflow_path = repo_root / ".github" / "workflows" / "readme-maintenance.yml"
    content = workflow_path.read_text(encoding="utf-8")

    # Triggered via workflow_run on Unified Publication & Verification Build (main, completed) + workflow_dispatch only
    assert "workflow_run:" in content
    assert "- Unified Publication & Verification Build" in content
    assert "- main" in content
    assert "- completed" in content
    assert "workflow_dispatch:" in content
    assert "\n  pull_request:" not in content
    assert "\n  push:" not in content
    assert "\n  readme-lint:" not in content

    capture_idx = content.index("\n  capture-readme-assets:\n")
    publish_idx = content.index("\n  publish-readme-assets:\n")
    assert capture_idx < publish_idx
    capture_block = content[capture_idx:publish_idx]
    publish_block = content[publish_idx:]

    # Capture job guards workflow_run on successful non-PR main runs from this repo
    assert "github.event.workflow_run.conclusion == 'success'" in capture_block
    assert "github.event.workflow_run.event != 'pull_request'" in capture_block
    assert "github.event.workflow_run.head_branch == 'main'" in capture_block
    assert (
        "github.event.workflow_run.head_repository.full_name == github.repository"
        in capture_block
    )

    # Capture job is strictly read-only (actions: read + contents: read) with credential persistence disabled
    assert "actions: read" in capture_block
    assert "contents: read" in capture_block
    assert "write" not in capture_block
    assert "persist-credentials: false" in capture_block
    assert "outputs:\n      artifacts_ready:" in capture_block

    # Upstream artifact check queries lean-manifest and static-site and skips cleanly with summary when absent
    assert "- name: Check Upstream CI Artifacts\n" in capture_block
    assert 'select(.name == "lean-manifest" and .expired == false)' in capture_block
    assert 'select(.name == "static-site" and .expired == false)' in capture_block
    assert 'echo "has_artifacts=false" >> "$GITHUB_OUTPUT"' in capture_block
    assert "GITHUB_STEP_SUMMARY" in capture_block

    # workflow_run path downloads lean-manifest and static-site, verifies site.sha256, and passes env paths to capture script
    assert (
        len(re.findall(r"uses: actions/download-artifact@[0-9a-f]{40}", capture_block))
        == 2
    )
    assert "name: lean-manifest" in capture_block
    assert "name: static-site" in capture_block
    assert "run-id: ${{ github.event.workflow_run.id }}" in capture_block
    assert "sha256sum -c --quiet ../site.sha256" in capture_block
    assert "SITE_DIST_DIR:" in capture_block
    assert "UALBF_MANIFEST_PATH:" in capture_block
    assert "artifacts/lean-manifest/manifest.json" in capture_block

    # Fallback Lean 4 and Astro build steps are strictly gated on workflow_dispatch
    for step_pattern in (
        r"- name: Setup Lean 4\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Export Build-Time Manifest\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Build Static Site\n        if: github\.event_name == 'workflow_dispatch'",
    ):
        assert re.search(step_pattern, capture_block) is not None

    assert "uses: ./.github/actions/setup-node" in capture_block
    assert "assets.sha256" in capture_block
    assert "name: readme-assets" in capture_block
    assert re.search(r"uses: actions/upload-artifact@[0-9a-f]{40}", capture_block)

    # Publish job is restricted to main on workflow_dispatch or workflow_run when artifacts were captured, never runs npm/node, and verifies checksums
    assert "needs: [capture-readme-assets]" in publish_block
    assert (
        "needs.capture-readme-assets.outputs.artifacts_ready == 'true'" in publish_block
    )
    assert (
        "github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/main'"
        in publish_block
    )
    assert "github.event_name == 'workflow_run'" in publish_block
    assert "github.event.workflow_run.conclusion == 'success'" in publish_block
    assert "github.event.workflow_run.event != 'pull_request'" in publish_block
    assert "github.event.workflow_run.head_branch == 'main'" in publish_block
    assert (
        "github.event.workflow_run.head_repository.full_name == github.repository"
        in publish_block
    )
    _assert_app_token_contract(publish_block)
    assert "ref: main" in publish_block
    assert "persist-credentials: false" in publish_block
    assert re.search(r"uses: actions/download-artifact@[0-9a-f]{40}", publish_block)
    assert "sha256sum -c --quiet ../assets.sha256" in publish_block
    assert "npm " not in publish_block
    assert "node " not in publish_block

    # The capture job never sees the App secrets
    assert "AUTOMATION_APP_" not in capture_block
    assert "create-github-app-token" not in capture_block

    # One deterministic refresh branch, reused when its pull request is already open
    assert "BRANCH: chore/refresh-readme-assets\n" in publish_block
    assert "GITHUB_RUN_ID" not in publish_block
    assert "github-actions[bot]" not in publish_block
    assert "x-access-token:${GH_TOKEN}@" not in publish_block
    assert 'export GIT_ASKPASS="$ASKPASS_SCRIPT"' in publish_block
    assert (
        'gh pr list --repo "${GITHUB_REPOSITORY}" --head "$BRANCH" --base main --state open'
        in publish_block
    )
    assert '--force-with-lease="refs/heads/${BRANCH}:${REMOTE_SHA}"' in publish_block
    list_idx = publish_block.index("gh pr list")
    push_idx = publish_block.index("--force-with-lease")
    create_idx = publish_block.index("gh pr create")
    assert list_idx < push_idx < create_idx

    # A failed gh pr create deletes the remote branch and fails the job
    assert "if ! gh pr create" in publish_block
    cleanup_block = publish_block[create_idx:]
    assert 'git push "$REMOTE" --delete "refs/heads/${BRANCH}"' in cleanup_block
    assert "exit 1" in cleanup_block

    # Publish job skips stale workflow_run events whose head_sha is behind main
    assert "- name: Skip Stale Workflow Run\n" in publish_block
    assert (
        "WORKFLOW_RUN_SHA: ${{ github.event.workflow_run.head_sha }}" in publish_block
    )
    assert 'echo "is_fresh=false" >> "$GITHUB_OUTPUT"' in publish_block
    assert "steps.check-freshness.outputs.is_fresh == 'true'" in publish_block


def test_setup_python_action_uses_hash_locked_requirements_and_cache_glob() -> None:
    """Verify setup-python installs hash-verified lockfiles and keys uv cache to them."""
    repo_root = Path(__file__).resolve().parents[2]
    action_dir = repo_root / ".github" / "actions" / "setup-python"
    action_content = (action_dir / "action.yml").read_text(encoding="utf-8")

    assert (
        'cache-dependency-glob: ".github/actions/setup-python/requirements-*.txt"'
        in action_content
    )
    assert "--require-hashes" in action_content
    assert "requirements-dev.txt" in action_content
    assert "requirements-runtime.txt" in action_content

    for lock_name in ("requirements-runtime.txt", "requirements-dev.txt"):
        lock_path = action_dir / lock_name
        assert lock_path.is_file(), f"Missing committed lockfile: {lock_path}"
        lock_text = lock_path.read_text(encoding="utf-8")
        assert "--hash=sha256:" in lock_text, (
            f"Lockfile {lock_name} missing SHA-256 hashes"
        )


def test_ci_workflow_native_pipeline_structure_and_gating() -> None:
    """Verify ci.yml native jobs, daily schedule, cross-trigger coverage, and static-site upload."""
    repo_root = Path(__file__).resolve().parents[2]
    workflow_path = repo_root / ".github" / "workflows" / "ci.yml"
    content = workflow_path.read_text(encoding="utf-8")

    # Triggers: push(main), pull_request, merge_group, daily schedule cron, workflow_dispatch
    on_match = re.search(r"^on:\n((?:  [^\n]+\n)+)", content, flags=re.MULTILINE)
    assert on_match is not None
    on_block = on_match.group(1)
    assert "\n  push:\n" in f"\n{on_block}"
    assert "\n  pull_request:\n" in f"\n{on_block}"
    assert "\n  merge_group:\n" in f"\n{on_block}"
    assert "\n  schedule:\n" in f"\n{on_block}"
    assert 'cron: "0 0 * * *"' in on_block
    assert "\n  workflow_dispatch:\n" in f"\n{on_block}"

    # detect-changes outputs core, lean_core, lean_certs, python, paper, frontend_lint, frontend_static, frontend_full
    detect_idx = content.index("\n  detect-changes:\n")
    lint_idx = content.index("\n  lint:\n")
    py_idx = content.index("\n  python:\n")
    fe_lint_idx = content.index("\n  frontend-lint:\n")
    lean_core_idx = content.index("\n  lean-core:\n")
    lean_certs_shards_idx = content.index("\n  lean-certs-shards:\n")
    lean_certs_idx = content.index("\n  lean-certs:\n")
    fe_static_idx = content.index("\n  frontend-static:\n")
    fe_full_idx = content.index("\n  frontend-full:\n")
    paper_idx = content.index("\n  paper:\n")
    gate_idx = content.index("\n  ci-gate:\n")
    pub_gate_idx = content.index("\n  publication-gate:\n")
    attest_idx = content.index("\n  attest-paper:\n")
    attest_site_idx = content.index("\n  attest-site:\n")
    assert (
        detect_idx
        < lint_idx
        < py_idx
        < fe_lint_idx
        < lean_core_idx
        < lean_certs_shards_idx
        < lean_certs_idx
        < fe_static_idx
        < fe_full_idx
        < paper_idx
        < gate_idx
        < pub_gate_idx
        < attest_idx
        < attest_site_idx
    )

    detect_block = content[detect_idx:lint_idx]
    for output_name in (
        "core",
        "lean_core",
        "lean_certs",
        "python",
        "paper",
        "frontend_lint",
        "frontend_static",
        "frontend_full",
    ):
        assert (
            f"{output_name}: ${{{{ steps.changes.outputs.{output_name} }}}}"
            in detect_block
        )
    assert "site_lockfile_without_flake" not in detect_block
    assert "actions: read" in detect_block
    assert "contents: read" in detect_block
    assert "pull-requests: read" in detect_block
    assert "write" not in detect_block
    assert "if: github.event_name == 'pull_request'" in detect_block
    assert "ref: ${{ github.event.pull_request.base.ref }}" in detect_block
    assert "if: github.event_name == 'push'" in detect_block
    assert "fetch-depth: 0" in detect_block
    assert "CURRENT_RUN_ID: ${{ github.run_id }}" in detect_block
    assert "PUSH_BEFORE: ${{ github.event.before }}" in detect_block
    assert "PUSH_SHA: ${{ github.sha }}" in detect_block
    assert "PUSH_FORCED: ${{ github.event.forced }}" in detect_block
    assert (
        "repos/${REPO}/actions/workflows/ci.yml/runs?branch=main&event=push&status=success&per_page=20"
        in detect_block
    )
    assert '(.conclusion == "success")' in detect_block
    assert '(.head_branch == "main")' in detect_block
    assert "(.head_repository.full_name" in detect_block
    assert "git cat-file -e" in detect_block
    assert (
        'git merge-base --is-ancestor "${candidate_sha}" "${PUSH_BEFORE}"'
        in detect_block
    )
    assert (
        'git merge-base --is-ancestor "${candidate_sha}" "${PUSH_SHA}"' in detect_block
    )
    assert (
        'git -c core.quotepath=false diff --no-renames --name-only "${DIFF_BASE}" "${PUSH_SHA}"'
        in detect_block
    )
    assert "classify_ci_paths.py" in detect_block
    assert "enable_full_verification" in detect_block

    # lint job runs unconditionally after detect-changes with native setup-python and absorbs readme-lint
    lint_block = content[lint_idx:py_idx]
    assert "needs: [detect-changes]" in lint_block
    assert "permissions:" not in lint_block
    assert "uses: ./.github/actions/setup-python" in lint_block
    assert "uses: ./.github/actions/setup-node" in lint_block
    assert ".github/tools/markdownlint/package-lock.json" in lint_block
    assert "npm_config_ignore_scripts" in lint_block
    assert "--ignore-scripts" in lint_block
    assert "npx --yes" not in lint_block
    for expected_check in (
        "check_action_pins.py",
        "shellcheck ualbf-project/scripts/*.sh",
        "actionlint",
        "yamllint",
        "scripts/sync_env_reference.py --check",
        "ruff format --check .",
        "ruff check .",
        "mypy .",
        "scripts/check_readme_humanization.py",
        "ualbf-project/scripts/check_lean_fmt.sh",
        "ualbf-project/scripts/check-code-quality.sh",
        "markdownlint-cli2",
    ):
        assert expected_check in lint_block
    # Paper/site/literal checks live in dedicated jobs, not lint
    assert "scripts/validate_paper.py" not in lint_block
    assert "check_literals.py" not in lint_block
    assert "capture-readme-assets.ts" not in lint_block
    assert "if [ -f manifest.json ]" not in lint_block

    # python job runs in Stage 1 without waiting for Lean or downloading lean-manifest
    py_block = content[py_idx:fe_lint_idx]
    assert "needs: [detect-changes]" in py_block
    assert "if: needs.detect-changes.outputs.python == 'true'" in py_block
    assert "uses: ./.github/actions/setup-python" in py_block
    assert "name: lean-manifest" not in py_block
    assert "make check-python SKIP_STATIC_LINTERS=1" in py_block
    assert "SKIP_LITERALS_CHECK" not in py_block
    assert "SKIP_LITERALS_CHECK" not in content
    assert "check_literals.py" not in content

    # frontend-lint runs fast Biome and Astro/TypeScript checks in Stage 1 without waiting for Lean
    fe_lint_block = content[fe_lint_idx:lean_core_idx]
    assert "needs: [detect-changes]" in fe_lint_block
    assert "needs.detect-changes.outputs.frontend_lint == 'true'" in fe_lint_block
    assert "uses: ./.github/actions/setup-node" in fe_lint_block
    assert "tool: biome@2.5.0" in fe_lint_block
    assert "working-directory: site" in fe_lint_block
    assert "working-directory: site-audit" in fe_lint_block
    assert "npm run lint" in fe_lint_block
    assert "npm run typecheck" in fe_lint_block

    # lean-core builds core libraries + standalone executables, runs smoke-tests, ExportManifest tests, and --core-only MetaM gate
    lean_core_block = content[lean_core_idx:lean_certs_shards_idx]
    assert "needs: [detect-changes]" in lean_core_block
    assert "needs.detect-changes.outputs.lean_core == 'true'" in lean_core_block
    assert "check_lean_fmt.sh" not in lean_core_block
    assert "check-code-quality.sh" not in lean_core_block
    assert "uses: ./.github/actions/setup-lean" in lean_core_block
    assert "lake build NumberTheory Quasiperfect Search" in lean_core_block
    assert "lake build export-manifest zsqrt2-hunter cert-emitter" in lean_core_block
    tests_cmd = "lake env lean -DwarningAsError=true Search/ExportManifest/Tests.lean"
    core_only_cmd = (
        "lake exe export-manifest --core-only --core-audit-out core-audit.json"
    )
    assert tests_cmd in lean_core_block
    assert core_only_cmd in lean_core_block
    assert lean_core_block.index(tests_cmd) < lean_core_block.index(core_only_cmd)
    assert "name: lean-core-audit" in lean_core_block

    # lean-certs-shards pre-builds disjoint QuasiperfectCerts lanes in parallel
    lean_certs_shards_block = content[lean_certs_shards_idx:lean_certs_idx]
    assert "needs: [detect-changes, lean-core]" in lean_certs_shards_block
    assert (
        "needs.detect-changes.outputs.lean_certs == 'true'" in lean_certs_shards_block
    )
    assert "fail-fast: false" in lean_certs_shards_block
    assert "uses: ./.github/actions/setup-lean" in lean_certs_shards_block
    assert "name: lean-certs-lane-${{ matrix.lane }}" in lean_certs_shards_block

    # lean-certs verifies QuasiperfectCerts, consumes lean-core-audit when lean-core ran, and uploads lean-manifest
    lean_certs_block = content[lean_certs_idx:fe_static_idx]
    assert "needs: [detect-changes, lean-core, lean-certs-shards]" in lean_certs_block
    assert "needs.detect-changes.outputs.lean_certs == 'true'" in lean_certs_block
    assert "check_lean_fmt.sh" not in lean_certs_block
    assert "check-code-quality.sh" not in lean_certs_block
    assert "uses: ./.github/actions/setup-lean" in lean_certs_block
    assert "lake build QuasiperfectCerts" in lean_certs_block
    assert (
        "lake build NumberTheory Quasiperfect QuasiperfectCerts Search"
        not in lean_certs_block
    )
    assert (
        "lake build export-manifest zsqrt2-hunter cert-emitter" not in lean_certs_block
    )
    assert "name: lean-core-audit" in lean_certs_block
    assert (
        "lake exe export-manifest --from-core-audit core-audit.json --output manifest.json"
        in lean_certs_block
    )
    assert "lake exe export-manifest --output manifest.json" in lean_certs_block
    assert "Literal Gates" in lean_certs_block
    export_manifest_files = [
        REPO_ROOT / "Search" / "ExportManifest.lean",
        *sorted((REPO_ROOT / "Search" / "ExportManifest").glob("*.lean")),
    ]
    export_manifest_src = "\n".join(
        p.read_text(encoding="utf-8") for p in export_manifest_files
    )
    assert '"literal_gate_passed"' in export_manifest_src
    for p in export_manifest_files:
        loc = len(p.read_text(encoding="utf-8").splitlines())
        assert loc < 500, f"{p.relative_to(REPO_ROOT)} has {loc} LOC (must be < 500)"

    # All three workflows that run export-manifest must build all standalone executables first
    for wf_name in ("ci.yml", "pages.yml", "readme-maintenance.yml"):
        wf_text = (REPO_ROOT / ".github" / "workflows" / wf_name).read_text(
            encoding="utf-8"
        )
        build_cmd = "lake build export-manifest zsqrt2-hunter cert-emitter"
        export_cmd = "lake exe export-manifest --output manifest.json"
        assert build_cmd in wf_text, (
            f"{wf_name} must build all standalone executables before export-manifest"
        )
        assert wf_text.index(build_cmd) < wf_text.index(export_cmd), (
            f"{wf_name} must run `{build_cmd}` before `{export_cmd}`"
        )

    # frontend-static builds Astro site, verifies static checks, and uploads static-site on both PR and non-PR runs
    fe_static_block = content[fe_static_idx:fe_full_idx]
    assert "needs: [detect-changes, frontend-lint, lean-certs]" in fe_static_block
    assert (
        "needs.detect-changes.outputs.frontend_static == 'true' || "
        "needs.detect-changes.outputs.frontend_full == 'true'"
    ) in fe_static_block
    assert "uses: ./.github/actions/setup-node" in fe_static_block
    assert "node scripts/capture-readme-assets.ts --check-svg-only" in fe_static_block
    assert "npm run build" in fe_static_block
    assert "npm run check" in fe_static_block
    assert "npm run check:static" in fe_static_block
    assert "if: github.event_name != 'pull_request'" not in fe_static_block
    assert "LC_ALL=C sort -z" in fe_static_block
    assert "../site.sha256" in fe_static_block
    assert "name: static-site" in fe_static_block
    assert (
        "retention-days: ${{ github.event_name == 'pull_request' && 1 || 7 }}"
        in fe_static_block
    )

    # frontend-full reuses static-site artifact with checksum verification and zero duplicate site/ builds
    fe_full_block = content[fe_full_idx:paper_idx]
    assert "needs: [detect-changes, frontend-static]" in fe_full_block
    assert (
        "if: always() && !cancelled() && needs.detect-changes.result == 'success' "
        "&& needs.frontend-static.result == 'success' "
        "&& needs.detect-changes.outputs.frontend_full == 'true'"
    ) in fe_full_block
    assert "name: static-site" in fe_full_block
    assert "sha256sum -c --quiet ../site.sha256" in fe_full_block
    assert "SITE_DIST_DIR: ${{ runner.temp }}/static-site/dist" in fe_full_block
    assert "working-directory: site\n" not in fe_full_block
    assert "npm run build" not in fe_full_block
    assert "name: lean-manifest" not in fe_full_block
    assert "uses: ./.github/actions/setup-node" in fe_full_block
    assert "npm run test:a11y" in fe_full_block
    assert "npm run test:lighthouse" in fe_full_block

    # paper job runs check-paper + validate_paper.py + latex-action + parse_latex_log.py and uploads compiled-paper
    paper_block = content[paper_idx:gate_idx]
    assert "needs: [detect-changes, lean-certs]" in paper_block
    assert (
        "if: always() && !cancelled() && needs.detect-changes.result == 'success' "
        "&& needs.lean-certs.result == 'success' "
        "&& needs.detect-changes.outputs.paper == 'true'"
    ) in paper_block
    assert "uses: ./.github/actions/setup-python" in paper_block
    assert "make check-paper" in paper_block
    assert "python3 scripts/validate_paper.py" in paper_block
    assert re.search(r"uses: xu-cheng/latex-action@[0-9a-f]{40}", paper_block)
    assert "parse_latex_log.py" in paper_block
    assert "sha256sum main.pdf > main.pdf.sha256" in paper_block
    assert "name: compiled-paper" in paper_block


def test_ci_workflow_paper_checksums_and_provenance() -> None:
    """Verify ci.yml computes checksums in read-only jobs and attests paper & static-site via publication-gate."""
    repo_root = Path(__file__).resolve().parents[2]
    workflow_path = repo_root / ".github" / "workflows" / "ci.yml"
    content = workflow_path.read_text(encoding="utf-8")

    # Top-level permissions must remain read-only (contents: read only)
    top_perm_match = re.search(
        r"^permissions:\n((?:  [^\n]+\n)+)", content, flags=re.MULTILINE
    )
    assert top_perm_match is not None
    top_perm_block = top_perm_match.group(1)
    assert "contents: read" in top_perm_block
    assert "write" not in top_perm_block

    frontend_static_idx = content.index("\n  frontend-static:\n")
    frontend_full_idx = content.index("\n  frontend-full:\n")
    paper_idx = content.index("\n  paper:\n")
    gate_idx = content.index("\n  ci-gate:\n")
    pub_gate_idx = content.index("\n  publication-gate:\n")
    attest_idx = content.index("\n  attest-paper:\n")
    attest_site_idx = content.index("\n  attest-site:\n")
    assert (
        frontend_static_idx
        < frontend_full_idx
        < paper_idx
        < gate_idx
        < pub_gate_idx
        < attest_idx
        < attest_site_idx
    )
    frontend_static_block = content[frontend_static_idx:frontend_full_idx]
    paper_block = content[paper_idx:gate_idx]
    attest_block = content[attest_idx:attest_site_idx]
    attest_site_block = content[attest_site_idx:]

    # frontend-static emits deterministic results-narrative.sha256 into static-site
    assert "node site/scripts/export-results-latex.mjs" in frontend_static_block
    assert "sha256sum results_narrative.tex" in frontend_static_block
    assert "results-narrative.sha256" in frontend_static_block

    # paper remains read-only and computes + uploads main.pdf, main.pdf.sha256, and results-narrative.sha256
    assert "permissions:" not in paper_block
    assert "write" not in paper_block
    assert "sha256sum main.pdf > main.pdf.sha256" in paper_block
    assert "sha256sum results_narrative.tex" in paper_block
    assert "name: compiled-paper" in paper_block
    assert "main.pdf" in paper_block
    assert "main.pdf.sha256" in paper_block
    assert "results-narrative.sha256" in paper_block

    # attest-paper depends on paper and publication-gate (not ci-gate), skips pull requests, and has least-privilege permissions
    workflow_doc = _load_workflow_yaml(workflow_path)
    jobs = workflow_doc.get("jobs")
    assert isinstance(jobs, dict)
    attest_job = jobs.get("attest-paper")
    assert isinstance(attest_job, dict)
    attest_needs = attest_job.get("needs")
    assert isinstance(attest_needs, list)
    assert "paper" in attest_needs
    assert "publication-gate" in attest_needs
    assert "ci-gate" not in attest_needs
    assert (
        "if: always() && !cancelled() && github.event_name != 'pull_request' "
        "&& needs.paper.result == 'success' "
        "&& needs.publication-gate.result == 'success'"
    ) in attest_block
    attest_perm_match = re.search(
        r"^    permissions:\n((?:      [^\n]+\n)+)", attest_block, flags=re.MULTILINE
    )
    assert attest_perm_match is not None
    attest_perm_block = attest_perm_match.group(1)
    assert "contents: read" in attest_perm_block
    assert "attestations: write" in attest_perm_block
    assert "id-token: write" in attest_perm_block
    assert "contents: write" not in attest_perm_block
    assert "pages: write" not in attest_perm_block

    # attest-paper avoids checkout, downloads compiled-paper, verifies checksums, and attests main.pdf + results-narrative.sha256
    assert "actions/checkout" not in attest_block
    assert re.search(r"uses: actions/download-artifact@[0-9a-f]{40}", attest_block)
    assert "name: compiled-paper" in attest_block
    assert "sha256sum -c main.pdf.sha256" in attest_block
    assert re.search(
        r"uses: actions/attest-build-provenance@[0-9a-f]{40}", attest_block
    )
    assert "main.pdf" in attest_block
    assert "results-narrative.sha256" in attest_block
    attest_paper_steps = attest_job.get("steps")
    assert isinstance(attest_paper_steps, list)
    attest_paper_subjects = attest_paper_steps[-1]["with"]["subject-path"]
    assert "main.pdf" in attest_paper_subjects
    assert "results-narrative.sha256" in attest_paper_subjects

    # attest-site depends on frontend-static and publication-gate (not ci-gate), skips pull requests,
    # has least-privilege permissions, avoids checkout, verifies site.sha256, and attests static-site
    attest_site_job = jobs.get("attest-site")
    assert isinstance(attest_site_job, dict)
    assert attest_site_job.get("timeout-minutes") == 10
    attest_site_needs = attest_site_job.get("needs")
    assert isinstance(attest_site_needs, list)
    assert "frontend-static" in attest_site_needs
    assert "publication-gate" in attest_site_needs
    assert "ci-gate" not in attest_site_needs
    assert (
        "if: always() && !cancelled() && github.event_name != 'pull_request' "
        "&& needs.frontend-static.result == 'success' "
        "&& needs.publication-gate.result == 'success'"
    ) in attest_site_block
    site_perm_match = re.search(
        r"^    permissions:\n((?:      [^\n]+\n)+)",
        attest_site_block,
        flags=re.MULTILINE,
    )
    assert site_perm_match is not None
    site_perm_block = site_perm_match.group(1)
    assert "contents: read" in site_perm_block
    assert "attestations: write" in site_perm_block
    assert "id-token: write" in site_perm_block
    assert "contents: write" not in site_perm_block
    assert "pages: write" not in site_perm_block
    assert "actions/checkout" not in attest_site_block
    assert re.search(r"uses: actions/download-artifact@[0-9a-f]{40}", attest_site_block)
    assert "name: static-site" in attest_site_block
    assert "sha256sum -c --quiet ../site.sha256" in attest_site_block
    assert re.search(
        r"uses: actions/attest-build-provenance@[0-9a-f]{40}", attest_site_block
    )
    assert "dist/data/verified-manifests.json" in attest_site_block
    assert "site.sha256" in attest_site_block
    assert "results-narrative.sha256" in attest_site_block
    attest_site_steps = attest_site_job.get("steps")
    assert isinstance(attest_site_steps, list)
    attest_site_subjects = attest_site_steps[-1]["with"]["subject-path"]
    assert "dist/data/verified-manifests.json" in attest_site_subjects
    assert "site.sha256" in attest_site_subjects
    assert "results-narrative.sha256" in attest_site_subjects

    # site/package.json exposes local test:narrative entry point matching frontend-lint
    site_pkg = json.loads(
        (repo_root / "site" / "package.json").read_text(encoding="utf-8")
    )
    assert (
        site_pkg["scripts"]["test:narrative"]
        == "node scripts/test-results-narrative.mjs"
    )


def _extract_ci_gate_script(ci_gate_block: str) -> str:
    """Extract and dedent the bash `run: |` script from the ci-gate job block."""
    match = re.search(r"        run: \|\n((?:          [^\n]*\n|\n)+)", ci_gate_block)
    assert match is not None, "Expected `run: |` block inside ci-gate job"
    return textwrap.dedent(match.group(1))


def test_ci_workflow_merge_group_and_verification_gate() -> None:
    """Verify ci.yml defines merge_group trigger and fail-closed unconditional ci-gate job."""
    repo_root = Path(__file__).resolve().parents[2]
    workflow_path = repo_root / ".github" / "workflows" / "ci.yml"
    content = workflow_path.read_text(encoding="utf-8")

    # on: trigger block must include merge_group so GitHub Merge Queue runs CI
    on_match = re.search(r"^on:\n((?:  [^\n]+\n)+)", content, flags=re.MULTILINE)
    assert on_match is not None
    on_block = on_match.group(1)
    assert "\n  merge_group:\n" in f"\n{on_block}"

    # detect-changes remains fail-closed on non-PR/non-push events (including merge_group)
    detect_idx = content.index("\n  detect-changes:\n")
    lint_idx = content.index("\n  lint:\n")
    detect_block = content[detect_idx:lint_idx]
    assert 'if [ "${EVENT_NAME}" = "pull_request" ]; then' in detect_block
    assert 'elif [ "${EVENT_NAME}" = "push" ]; then' in detect_block
    assert "enable_full_verification" in detect_block

    # ci-gate job exists after paper, named Verification Gate, read-only, no checkout
    paper_idx = content.index("\n  paper:\n")
    gate_idx = content.index("\n  ci-gate:\n")
    pub_gate_idx = content.index("\n  publication-gate:\n")
    attest_idx = content.index("\n  attest-paper:\n")
    assert paper_idx < gate_idx < pub_gate_idx < attest_idx
    gate_block = content[gate_idx:pub_gate_idx]
    pub_gate_block = content[pub_gate_idx:attest_idx]

    assert "    name: Verification Gate\n" in gate_block
    assert "    runs-on: ubuntu-latest\n" in gate_block
    assert "    if: always() && !cancelled()\n" in gate_block
    assert "actions/checkout" not in gate_block
    assert "permissions:" not in gate_block
    assert "write" not in gate_block

    # ci-gate must depend on all 9 upstream verification jobs
    expected_needs = [
        "detect-changes",
        "lint",
        "python",
        "frontend-lint",
        "lean-core",
        "lean-certs",
        "frontend-static",
        "frontend-full",
        "paper",
    ]
    needs_match = re.search(
        r"^    needs:\n((?:      - [^\n]+\n)+)", gate_block, flags=re.MULTILINE
    )
    assert needs_match is not None
    actual_needs = re.findall(r"^\s+- ([A-Za-z0-9_-]+)$", needs_match.group(1), re.M)
    assert actual_needs == expected_needs

    # All upstream job results and detect-changes outputs must be passed via env:
    for job_name in expected_needs:
        assert f"${{{{ needs.{job_name}.result }}}}" in gate_block
    for output_name in (
        "core",
        "lean_core",
        "lean_certs",
        "python",
        "paper",
        "frontend_lint",
        "frontend_static",
        "frontend_full",
    ):
        assert f"${{{{ needs.detect-changes.outputs.{output_name} }}}}" in gate_block

    # Behavioral verification of the embedded fail-closed bash script
    script = _extract_ci_gate_script(gate_block)

    def run_gate(overrides: dict[str, str]) -> subprocess.CompletedProcess[str]:
        base_env = {
            "PATH": "/usr/bin:/bin",
            "DETECT_CHANGES_RESULT": "success",
            "LINT_RESULT": "success",
            "PYTHON_RESULT": "success",
            "FRONTEND_LINT_RESULT": "success",
            "LEAN_CORE_RESULT": "success",
            "LEAN_CERTS_RESULT": "success",
            "FRONTEND_STATIC_RESULT": "success",
            "FRONTEND_FULL_RESULT": "success",
            "PAPER_RESULT": "success",
            "OUT_CORE": "true",
            "OUT_LEAN_CORE": "true",
            "OUT_LEAN_CERTS": "true",
            "OUT_PYTHON": "true",
            "OUT_PAPER": "true",
            "OUT_FRONTEND_LINT": "true",
            "OUT_FRONTEND_STATIC": "true",
            "OUT_FRONTEND_FULL": "true",
        }
        base_env.update(overrides)
        return subprocess.run(
            ["bash", "-c", script],
            env=base_env,
            capture_output=True,
            text=True,
            check=False,
        )

    # 1. Full pipeline pass (e.g. merge_group or core+frontend PR)
    assert run_gate({}).returncode == 0

    # 2. Docs-only PR: all optional flags false, optional jobs skipped
    docs_only = {
        "OUT_CORE": "false",
        "OUT_LEAN_CORE": "false",
        "OUT_LEAN_CERTS": "false",
        "OUT_PYTHON": "false",
        "OUT_PAPER": "false",
        "OUT_FRONTEND_LINT": "false",
        "OUT_FRONTEND_STATIC": "false",
        "OUT_FRONTEND_FULL": "false",
        "PYTHON_RESULT": "skipped",
        "FRONTEND_LINT_RESULT": "skipped",
        "LEAN_CORE_RESULT": "skipped",
        "LEAN_CERTS_RESULT": "skipped",
        "FRONTEND_STATIC_RESULT": "skipped",
        "FRONTEND_FULL_RESULT": "skipped",
        "PAPER_RESULT": "skipped",
    }
    assert run_gate(docs_only).returncode == 0

    # 2b. Python-only PR: Stage 1 python succeeds while both Lean lanes stay skipped
    assert (
        run_gate(
            {
                **docs_only,
                "OUT_PYTHON": "true",
                "PYTHON_RESULT": "success",
            }
        ).returncode
        == 0
    )

    # 3. Paper-only PR: lean-certs + paper + python succeed, lean-core & frontend skipped
    assert (
        run_gate(
            {
                **docs_only,
                "OUT_PAPER": "true",
                "OUT_PYTHON": "true",
                "LEAN_CERTS_RESULT": "success",
                "PAPER_RESULT": "success",
                "PYTHON_RESULT": "success",
            }
        ).returncode
        == 0
    )

    # 4. Shared Lean PR: lean-core + lean-certs + python + paper + frontend-static succeed
    assert (
        run_gate(
            {
                **docs_only,
                "OUT_CORE": "true",
                "OUT_LEAN_CORE": "true",
                "OUT_LEAN_CERTS": "true",
                "OUT_PYTHON": "true",
                "OUT_PAPER": "true",
                "OUT_FRONTEND_STATIC": "true",
                "LEAN_CORE_RESULT": "success",
                "LEAN_CERTS_RESULT": "success",
                "PYTHON_RESULT": "success",
                "PAPER_RESULT": "success",
                "FRONTEND_STATIC_RESULT": "success",
            }
        ).returncode
        == 0
    )

    # 4b. Cert-only PR: lean-core skipped while lean-certs + python + paper + frontend-static succeed
    assert (
        run_gate(
            {
                **docs_only,
                "OUT_CORE": "true",
                "OUT_LEAN_CORE": "false",
                "OUT_LEAN_CERTS": "true",
                "OUT_PYTHON": "true",
                "OUT_PAPER": "true",
                "OUT_FRONTEND_STATIC": "true",
                "LEAN_CERTS_RESULT": "success",
                "PYTHON_RESULT": "success",
                "PAPER_RESULT": "success",
                "FRONTEND_STATIC_RESULT": "success",
            }
        ).returncode
        == 0
    )

    # 4c. PR-transition safety: base-branch main omits new outputs (empty strings) -> falls back to legacy flags
    assert (
        run_gate(
            {
                "OUT_LEAN_CORE": "",
                "OUT_LEAN_CERTS": "",
                "OUT_FRONTEND_LINT": "",
            }
        ).returncode
        == 0
    )
    assert (
        run_gate(
            {
                **docs_only,
                "OUT_LEAN_CORE": "",
                "OUT_LEAN_CERTS": "",
                "OUT_FRONTEND_LINT": "",
            }
        ).returncode
        == 0
    )
    # Non-boolean values in new flags still fail closed
    assert run_gate({"OUT_LEAN_CORE": "yes"}).returncode != 0
    assert run_gate({"OUT_LEAN_CERTS": "1"}).returncode != 0
    assert run_gate({"OUT_FRONTEND_LINT": "invalid"}).returncode != 0

    # 5. Fail if detect-changes fails
    assert (
        run_gate(
            {
                **docs_only,
                "DETECT_CHANGES_RESULT": "failure",
                "OUT_CORE": "",
                "OUT_LEAN_CORE": "",
                "OUT_LEAN_CERTS": "",
                "OUT_PYTHON": "",
                "OUT_PAPER": "",
                "OUT_FRONTEND_LINT": "",
                "OUT_FRONTEND_STATIC": "",
                "OUT_FRONTEND_FULL": "",
            }
        ).returncode
        != 0
    )

    # 6. Fail if lint fails, is skipped, or is missing
    assert run_gate({"LINT_RESULT": "failure"}).returncode != 0
    assert run_gate({"LINT_RESULT": "skipped"}).returncode != 0
    assert run_gate({"LINT_RESULT": ""}).returncode != 0

    # 7. Fail if any upstream job fails or is cancelled
    assert run_gate({"LEAN_CORE_RESULT": "failure"}).returncode != 0
    assert run_gate({"LEAN_CERTS_RESULT": "failure"}).returncode != 0
    assert run_gate({"FRONTEND_LINT_RESULT": "failure"}).returncode != 0
    assert run_gate({"FRONTEND_STATIC_RESULT": "cancelled"}).returncode != 0
    assert run_gate({"FRONTEND_FULL_RESULT": "cancelled"}).returncode != 0
    assert (
        run_gate({**docs_only, "FRONTEND_STATIC_RESULT": "cancelled"}).returncode != 0
    )
    assert run_gate({**docs_only, "FRONTEND_FULL_RESULT": "cancelled"}).returncode != 0

    # 8. Fail if an enabled pipeline job is unexpectedly skipped or missing (empty)
    assert run_gate({"LEAN_CORE_RESULT": "skipped"}).returncode != 0
    assert run_gate({"LEAN_CORE_RESULT": ""}).returncode != 0
    assert run_gate({"LEAN_CERTS_RESULT": "skipped"}).returncode != 0
    assert run_gate({"LEAN_CERTS_RESULT": ""}).returncode != 0
    assert run_gate({"FRONTEND_LINT_RESULT": "skipped"}).returncode != 0
    assert run_gate({"PYTHON_RESULT": "skipped"}).returncode != 0
    assert run_gate({"PAPER_RESULT": "skipped"}).returncode != 0
    assert run_gate({"PAPER_RESULT": ""}).returncode != 0
    assert run_gate({"FRONTEND_STATIC_RESULT": "skipped"}).returncode != 0
    assert run_gate({"FRONTEND_FULL_RESULT": "skipped"}).returncode != 0
    assert (
        run_gate(
            {
                **docs_only,
                "OUT_PAPER": "true",
                "LEAN_CERTS_RESULT": "skipped",
                "PAPER_RESULT": "success",
            }
        ).returncode
        != 0
    )

    # publication-gate evaluates only publication-critical jobs (excluding lint and python)
    assert "    name: Publication Gate\n" in pub_gate_block
    assert "    runs-on: ubuntu-latest\n" in pub_gate_block
    assert "    if: always() && !cancelled()\n" in pub_gate_block
    assert "actions/checkout" not in pub_gate_block
    assert "permissions:" not in pub_gate_block
    assert "write" not in pub_gate_block

    expected_pub_needs = [
        "detect-changes",
        "frontend-lint",
        "lean-core",
        "lean-certs",
        "frontend-static",
        "frontend-full",
        "paper",
    ]
    pub_needs_match = re.search(
        r"^    needs:\n((?:      - [^\n]+\n)+)", pub_gate_block, flags=re.MULTILINE
    )
    assert pub_needs_match is not None
    actual_pub_needs = re.findall(
        r"^\s+- ([A-Za-z0-9_-]+)$", pub_needs_match.group(1), re.M
    )
    assert actual_pub_needs == expected_pub_needs
    assert "lint" not in actual_pub_needs
    assert "python" not in actual_pub_needs

    pub_script = _extract_ci_gate_script(pub_gate_block)

    def run_pub_gate(overrides: dict[str, str]) -> subprocess.CompletedProcess[str]:
        base_env = {
            "PATH": "/usr/bin:/bin",
            "DETECT_CHANGES_RESULT": "success",
            "FRONTEND_LINT_RESULT": "success",
            "LEAN_CORE_RESULT": "success",
            "LEAN_CERTS_RESULT": "success",
            "FRONTEND_STATIC_RESULT": "success",
            "FRONTEND_FULL_RESULT": "success",
            "PAPER_RESULT": "success",
            "OUT_CORE": "true",
            "OUT_LEAN_CORE": "true",
            "OUT_LEAN_CERTS": "true",
            "OUT_PAPER": "true",
            "OUT_FRONTEND_LINT": "true",
            "OUT_FRONTEND_STATIC": "true",
            "OUT_FRONTEND_FULL": "true",
        }
        base_env.update(overrides)
        return subprocess.run(
            ["bash", "-c", pub_script],
            env=base_env,
            capture_output=True,
            text=True,
            check=False,
        )

    assert run_pub_gate({}).returncode == 0
    pub_docs_only = {
        "OUT_CORE": "false",
        "OUT_LEAN_CORE": "false",
        "OUT_LEAN_CERTS": "false",
        "OUT_PAPER": "false",
        "OUT_FRONTEND_LINT": "false",
        "OUT_FRONTEND_STATIC": "false",
        "OUT_FRONTEND_FULL": "false",
        "FRONTEND_LINT_RESULT": "skipped",
        "LEAN_CORE_RESULT": "skipped",
        "LEAN_CERTS_RESULT": "skipped",
        "FRONTEND_STATIC_RESULT": "skipped",
        "FRONTEND_FULL_RESULT": "skipped",
        "PAPER_RESULT": "skipped",
    }
    assert run_pub_gate(pub_docs_only).returncode == 0
    assert (
        run_pub_gate(
            {
                **pub_docs_only,
                "OUT_PAPER": "true",
                "LEAN_CERTS_RESULT": "success",
                "PAPER_RESULT": "success",
            }
        ).returncode
        == 0
    )
    # PR-transition safety on publication-gate
    assert (
        run_pub_gate(
            {
                "OUT_LEAN_CORE": "",
                "OUT_LEAN_CERTS": "",
                "OUT_FRONTEND_LINT": "",
            }
        ).returncode
        == 0
    )
    assert run_pub_gate({"OUT_LEAN_CORE": "bogus"}).returncode != 0
    assert run_pub_gate({"DETECT_CHANGES_RESULT": "failure"}).returncode != 0
    assert run_pub_gate({"FRONTEND_LINT_RESULT": "failure"}).returncode != 0
    assert run_pub_gate({"LEAN_CORE_RESULT": "failure"}).returncode != 0
    assert run_pub_gate({"LEAN_CERTS_RESULT": "failure"}).returncode != 0
    assert run_pub_gate({"PAPER_RESULT": "failure"}).returncode != 0
    assert run_pub_gate({"FRONTEND_STATIC_RESULT": "failure"}).returncode != 0
    assert run_pub_gate({"FRONTEND_FULL_RESULT": "failure"}).returncode != 0
    assert run_pub_gate({"FRONTEND_LINT_RESULT": "skipped"}).returncode != 0
    assert run_pub_gate({"LEAN_CORE_RESULT": "skipped"}).returncode != 0
    assert run_pub_gate({"LEAN_CERTS_RESULT": "skipped"}).returncode != 0
    assert run_pub_gate({"PAPER_RESULT": "skipped"}).returncode != 0
    assert run_pub_gate({"FRONTEND_STATIC_RESULT": "skipped"}).returncode != 0
    assert run_pub_gate({"FRONTEND_FULL_RESULT": "skipped"}).returncode != 0
    assert (
        run_pub_gate(
            {
                **pub_docs_only,
                "OUT_FRONTEND_STATIC": "true",
                "LEAN_CERTS_RESULT": "skipped",
                "FRONTEND_STATIC_RESULT": "success",
            }
        ).returncode
        != 0
    )


def _discover_expected_dependabot_targets() -> set[tuple[str, str]]:
    """Discover expected Dependabot (ecosystem, directory) pairs from tracked lockfiles."""
    output = subprocess.check_output(
        ["git", "ls-files"],
        cwd=REPO_ROOT,
        text=True,
    )
    expected_targets: set[tuple[str, str]] = {("github-actions", "/")}

    for raw_path in output.splitlines():
        rel_str = raw_path.strip()
        if not rel_str or not (REPO_ROOT / rel_str).exists():
            continue
        rel_path = Path(rel_str)
        filename = rel_path.name
        if filename == "package-lock.json":
            ecosystem = "npm"
        elif filename.startswith("requirements-") and filename.endswith(".txt"):
            ecosystem = "pip"
        else:
            continue

        relative_dir = rel_path.parent
        directory = "/" if relative_dir == Path(".") else "/" + relative_dir.as_posix()
        expected_targets.add((ecosystem, directory))

    return expected_targets


def test_dependabot_github_actions_cooldown_and_grouping_contract() -> None:
    """Verify .github/dependabot.yml covers GitHub Actions and all tracked npm/pip lockfile directories with monthly grouped updates and a >=7-day cooldown."""
    dependabot_path = REPO_ROOT / ".github" / "dependabot.yml"
    data = yaml.safe_load(dependabot_path.read_text(encoding="utf-8"))

    assert isinstance(data, dict), "Expected top-level YAML mapping in dependabot.yml"
    assert data.get("version") == 2

    updates = data.get("updates")
    assert isinstance(updates, list) and updates, (
        "Expected non-empty `updates` list in dependabot.yml"
    )

    expected_targets = _discover_expected_dependabot_targets()
    assert any(eco == "npm" for eco, _ in expected_targets), (
        "Expected git ls-files to discover at least one tracked npm package-lock.json"
    )
    assert any(eco == "pip" for eco, _ in expected_targets), (
        "Expected git ls-files to discover at least one tracked pip requirements-*.txt"
    )
    found_targets: set[tuple[str, str]] = set()

    for entry in updates:
        assert isinstance(entry, dict)
        ecosystem = entry.get("package-ecosystem")
        directory = entry.get("directory")
        assert isinstance(ecosystem, str) and ecosystem
        assert isinstance(directory, str) and directory

        target = (ecosystem, directory)
        assert target not in found_targets, f"Duplicate Dependabot entry for {target}"
        found_targets.add(target)

        schedule = entry.get("schedule")
        assert isinstance(schedule, dict), f"Missing schedule mapping for {target}"
        assert schedule.get("interval") == "monthly", (
            f"Expected monthly schedule for {target}, got {schedule.get('interval')!r}"
        )

        cooldown = entry.get("cooldown")
        assert isinstance(cooldown, dict), f"Missing cooldown mapping for {target}"
        default_days = cooldown.get("default-days")
        assert isinstance(default_days, int) and not isinstance(default_days, bool), (
            f"Expected integer cooldown.default-days for {target}, got {default_days!r}"
        )
        assert default_days >= 7, (
            f"Expected cooldown.default-days >= 7 for {target}, got {default_days}"
        )

        groups = entry.get("groups")
        assert isinstance(groups, dict) and groups, (
            f"Missing groups mapping for {target}"
        )
        has_wildcard_group = any(
            isinstance(group_cfg, dict) and group_cfg.get("patterns") == ["*"]
            for group_cfg in groups.values()
        )
        assert has_wildcard_group, (
            f"Expected a wildcard ['*'] group for {target}, got {groups!r}"
        )

    assert expected_targets.issubset(found_targets), (
        f"Missing Dependabot targets: {sorted(expected_targets - found_targets)}"
    )


def test_closed_pr_cancellation_workflows_match_target_concurrency_and_guardrails() -> (
    None
):
    """Verify zero-runner closed-PR cancellation workflows stay synchronized with ci.yml and auto-merge.yml."""
    pairs = [
        ("ci.yml", "cancel-closed-pr-ci.yml"),
        ("auto-merge.yml", "cancel-closed-pr-auto-merge.yml"),
    ]

    for target_filename, cancel_filename in pairs:
        target_path = WORKFLOWS_DIR / target_filename
        cancel_path = WORKFLOWS_DIR / cancel_filename
        assert cancel_path.is_file(), f"Missing cancellation workflow: {cancel_path}"

        target_data = _load_workflow_yaml(target_path)
        cancel_text = cancel_path.read_text(encoding="utf-8")
        cancel_data = _load_workflow_yaml(cancel_path)

        # Target workflow must define name and top-level concurrency.group
        target_name = target_data.get("name")
        assert isinstance(target_name, str) and target_name
        target_concurrency = target_data.get("concurrency")
        assert isinstance(target_concurrency, dict)
        target_group = target_concurrency.get("group")
        assert isinstance(target_group, str) and target_group

        # Cancellation workflow trigger must be strictly pull_request: types: [closed]
        # Note: PyYAML (YAML 1.1) parses bare `on:` as boolean True.
        on_block = _workflow_on_trigger(cancel_data)
        assert isinstance(on_block, dict), f"{cancel_filename}: missing on: block"
        assert set(on_block.keys()) == {"pull_request"}, (
            f"{cancel_filename}: must only trigger on pull_request"
        )
        pr_trigger = on_block["pull_request"]
        assert isinstance(pr_trigger, dict)
        assert pr_trigger.get("types") == ["closed"], (
            f"{cancel_filename}: must trigger only on types: [closed]"
        )

        # Least-privilege permissions: empty {} or strictly read-only contents: read
        permissions = cancel_data.get("permissions")
        assert isinstance(permissions, dict), (
            f"{cancel_filename}: must declare explicit top-level permissions"
        )
        assert permissions in ({}, {"contents": "read"}), (
            f"{cancel_filename}: permissions must be {{}} or {{'contents': 'read'}}, got {permissions!r}"
        )

        # Top-level concurrency must have cancel-in-progress: true and exact PR group parity
        cancel_concurrency = cancel_data.get("concurrency")
        assert isinstance(cancel_concurrency, dict), (
            f"{cancel_filename}: must declare top-level concurrency"
        )
        assert cancel_concurrency.get("cancel-in-progress") is True, (
            f"{cancel_filename}: cancel-in-progress must be true"
        )
        cancel_group = cancel_concurrency.get("group")
        assert isinstance(cancel_group, str) and cancel_group
        assert "github.workflow" not in cancel_group, (
            f"{cancel_filename}: must not use github.workflow in concurrency.group"
        )

        sample_pr = 4242
        expected_pr_group = _eval_concurrency_group(
            target_group,
            workflow_name=target_name,
            event_name="pull_request",
            pr_number=sample_pr,
            ref=f"refs/pull/{sample_pr}/merge",
        )
        actual_pr_group = _eval_concurrency_group(
            cancel_group,
            workflow_name=str(cancel_data.get("name", "")),
            event_name="pull_request",
            pr_number=sample_pr,
            ref=f"refs/pull/{sample_pr}/merge",
        )
        assert actual_pr_group == expected_pr_group, (
            f"{cancel_filename} PR concurrency group {actual_pr_group!r} does not match "
            f"{target_filename} PR concurrency group {expected_pr_group!r}"
        )

        # Single minimal job with unconditionally-false guard, runs-on: ubuntu-latest,
        # explicit timeout-minutes, no job-level concurrency/permissions, and zero `uses:` actions
        jobs = cancel_data.get("jobs")
        assert isinstance(jobs, dict) and len(jobs) == 1, (
            f"{cancel_filename}: must define exactly one job"
        )
        (job,) = jobs.values()
        assert isinstance(job, dict)
        job_if = job.get("if")
        assert _is_false_condition(job_if), (
            f"{cancel_filename}: job must be unconditionally false, got {job_if!r}"
        )
        assert job.get("runs-on") == "ubuntu-latest"
        timeout = job.get("timeout-minutes")
        assert (
            isinstance(timeout, int) and not isinstance(timeout, bool) and timeout > 0
        ), f"{cancel_filename}: job must set explicit positive timeout-minutes"
        assert "concurrency" not in job, (
            f"{cancel_filename}: must not rely on job-level concurrency"
        )
        assert "permissions" not in job, (
            f"{cancel_filename}: must not elevate job-level permissions"
        )

        steps = job.get("steps", [])
        assert isinstance(steps, list)
        for step in steps:
            assert isinstance(step, dict)
            assert "uses" not in step, (
                f"{cancel_filename}: must not use third-party or local actions"
            )
        assert re.search(r"^\s*-?\s*uses\s*:", cancel_text, flags=re.MULTILINE) is None

        # Comments must document why two sibling workflows are required
        assert "github.workflow" in cancel_text
        assert "top-level" in cancel_text


def test_ci_workflow_concurrency_contract() -> None:
    """Verify ci.yml defines a stable top-level concurrency group without github.run_id."""
    ci_doc = _load_workflow_yaml(WORKFLOWS_DIR / "ci.yml")
    workflow_name = str(ci_doc["name"])

    concurrency = ci_doc.get("concurrency")
    assert isinstance(concurrency, dict), (
        "ci.yml must define a top-level concurrency mapping"
    )

    jobs = ci_doc.get("jobs")
    assert isinstance(jobs, dict) and jobs
    for job_id, job_cfg in jobs.items():
        assert isinstance(job_cfg, dict)
        assert "concurrency" not in job_cfg, (
            f"ci.yml.{job_id} must not define a job-level concurrency override"
        )

    group = concurrency.get("group")
    assert isinstance(group, str) and group.strip(), (
        "ci.yml concurrency.group must be a non-empty string"
    )
    assert "github.run_id" not in group, (
        "ci.yml concurrency.group must never fall back to github.run_id"
    )
    assert "github.event.pull_request.number" in group
    assert "github.ref" in group
    assert (
        concurrency.get("cancel-in-progress")
        == "${{ github.event_name == 'pull_request' }}"
    )

    pr_42 = _eval_concurrency_group(
        group,
        workflow_name=workflow_name,
        event_name="pull_request",
        pr_number=42,
        ref="refs/pull/42/merge",
        run_id="1001",
    )
    pr_42_rerun = _eval_concurrency_group(
        group,
        workflow_name=workflow_name,
        event_name="pull_request",
        pr_number=42,
        ref="refs/pull/42/merge",
        run_id="1002",
    )
    pr_99 = _eval_concurrency_group(
        group,
        workflow_name=workflow_name,
        event_name="pull_request",
        pr_number=99,
        ref="refs/pull/99/merge",
        run_id="1003",
    )
    assert pr_42 == pr_42_rerun
    assert pr_42 != pr_99

    non_pr_events = [
        ("push", "refs/heads/main"),
        ("merge_group", "refs/heads/gh-readonly-queue/main/pr-42-deadbeef"),
        ("schedule", "refs/heads/main"),
        ("workflow_dispatch", "refs/heads/main"),
    ]
    non_pr_keys: dict[str, str] = {}
    for event_name, ref in non_pr_events:
        key_a = _eval_concurrency_group(
            group,
            workflow_name=workflow_name,
            event_name=event_name,
            pr_number=None,
            ref=ref,
            run_id="2001",
        )
        key_b = _eval_concurrency_group(
            group,
            workflow_name=workflow_name,
            event_name=event_name,
            pr_number=None,
            ref=ref,
            run_id="2002",
        )
        key_other_ref = _eval_concurrency_group(
            group,
            workflow_name=workflow_name,
            event_name=event_name,
            pr_number=None,
            ref="refs/heads/release-branch",
            run_id="2003",
        )
        assert key_a == key_b, (
            f"{event_name} concurrency key must be stable across runs"
        )
        assert key_a != key_other_ref, (
            f"{event_name} concurrency key must be ref-scoped"
        )
        assert key_a not in {pr_42, pr_99}
        non_pr_keys[event_name] = key_a

    # Distinct non-PR triggers on the same ref must not collide with each other.
    assert len(set(non_pr_keys.values())) == len(non_pr_events)

    # cancel-in-progress must stay false on main push and merge_group so in-flight
    # runs finish, while detect-changes resolves cumulative main push diff bases
    # across any cancelled pending runs using read-only actions: read permissions.
    cancel_expr = concurrency.get("cancel-in-progress")
    assert cancel_expr == "${{ github.event_name == 'pull_request' }}"
    for non_pr_event in ("push", "merge_group", "schedule", "workflow_dispatch"):
        assert (non_pr_event == "pull_request") is False

    detect_job = jobs.get("detect-changes")
    assert isinstance(detect_job, dict)
    detect_perms = detect_job.get("permissions")
    assert detect_perms == {
        "actions": "read",
        "contents": "read",
        "pull-requests": "read",
    }
    detect_steps = detect_job.get("steps", [])
    assert isinstance(detect_steps, list)
    classify_step = next(
        step
        for step in detect_steps
        if isinstance(step, dict) and step.get("id") == "changes"
    )
    classify_env = classify_step.get("env", {})
    assert classify_env.get("CURRENT_RUN_ID") == "${{ github.run_id }}"
    classify_run = str(classify_step.get("run", ""))
    assert (
        "repos/${REPO}/actions/workflows/ci.yml/runs?branch=main&event=push&status=success&per_page=20"
        in classify_run
    )
    assert "DIFF_BASE" in classify_run
    assert "enable_full_verification" in classify_run


def _extract_concurrency_group(concurrency: Any, label: str) -> str:
    """Extract and validate a workflow or job concurrency group string."""
    if isinstance(concurrency, str):
        group = concurrency
    elif isinstance(concurrency, dict):
        raw_group = concurrency.get("group")
        assert isinstance(raw_group, str), (
            f"{label}: concurrency.group must be a string, got {raw_group!r}"
        )
        group = raw_group
    else:
        raise AssertionError(
            f"{label}: concurrency must be a string or mapping, got {concurrency!r}"
        )
    assert group.strip(), f"{label}: concurrency group must be non-empty"
    return group


def test_all_workflow_concurrency_groups_forbid_run_id() -> None:
    """Verify no top-level or job-level concurrency group across .github/workflows/*.yml references github.run_id."""
    checked_workflows = 0
    for workflow_path in _workflow_paths():
        doc = _load_workflow_yaml(workflow_path)
        checked_workflows += 1

        top_concurrency = doc.get("concurrency")
        assert top_concurrency is not None, (
            f"{workflow_path.name}: must define a top-level concurrency group"
        )
        top_group = _extract_concurrency_group(
            top_concurrency, f"{workflow_path.name} (top-level)"
        )
        assert re.search(r"github\s*\.\s*run_id", top_group, re.IGNORECASE) is None, (
            f"{workflow_path.name}: top-level concurrency.group must never reference github.run_id"
        )

        jobs = doc.get("jobs")
        assert isinstance(jobs, dict) and jobs, (
            f"{workflow_path.name}: expected non-empty jobs mapping"
        )
        for job_id, job_cfg in jobs.items():
            assert isinstance(job_cfg, dict), (
                f"{workflow_path.name}.{job_id}: expected job mapping"
            )
            if "concurrency" in job_cfg:
                job_group = _extract_concurrency_group(
                    job_cfg["concurrency"], f"{workflow_path.name}.{job_id}"
                )
                assert (
                    re.search(r"github\s*\.\s*run_id", job_group, re.IGNORECASE) is None
                ), (
                    f"{workflow_path.name}.{job_id}: job concurrency.group must never reference github.run_id"
                )

    assert checked_workflows >= 6, (
        f"Expected at least 6 workflows to be checked, checked {checked_workflows}"
    )


def test_auto_merge_workflow_concurrency_contract() -> None:
    """Verify auto-merge.yml defines a stable top-level concurrency group without github.run_id."""
    auto_merge_doc = _load_workflow_yaml(WORKFLOWS_DIR / "auto-merge.yml")
    workflow_name = str(auto_merge_doc["name"])

    concurrency = auto_merge_doc.get("concurrency")
    assert isinstance(concurrency, dict), (
        "auto-merge.yml must define a top-level concurrency mapping"
    )

    jobs = auto_merge_doc.get("jobs")
    assert isinstance(jobs, dict) and jobs
    for job_id, job_cfg in jobs.items():
        assert isinstance(job_cfg, dict)
        assert "concurrency" not in job_cfg, (
            f"auto-merge.yml.{job_id} must not define a job-level concurrency override"
        )

    group = concurrency.get("group")
    assert isinstance(group, str) and group.strip(), (
        "auto-merge.yml concurrency.group must be a non-empty string"
    )
    assert "github.run_id" not in group, (
        "auto-merge.yml concurrency.group must never fall back to github.run_id"
    )
    assert "github.event.pull_request.number" in group
    assert "github.ref" in group
    assert concurrency.get("cancel-in-progress") is True, (
        "auto-merge.yml concurrency must set cancel-in-progress: true"
    )

    pr_42 = _eval_concurrency_group(
        group,
        workflow_name=workflow_name,
        event_name="pull_request",
        pr_number=42,
        ref="refs/pull/42/merge",
        run_id="1001",
    )
    pr_42_rerun = _eval_concurrency_group(
        group,
        workflow_name=workflow_name,
        event_name="pull_request",
        pr_number=42,
        ref="refs/pull/42/merge",
        run_id="1002",
    )
    pr_99 = _eval_concurrency_group(
        group,
        workflow_name=workflow_name,
        event_name="pull_request",
        pr_number=99,
        ref="refs/pull/99/merge",
        run_id="1003",
    )
    assert pr_42 == f"{workflow_name}-42"
    assert pr_42 == pr_42_rerun
    assert pr_42 != pr_99

    fallback_events = [
        ("workflow_dispatch", "refs/heads/main"),
        ("push", "refs/heads/main"),
        ("pull_request", "refs/heads/main"),
    ]
    fallback_keys: dict[str, str] = {}
    for event_name, ref in fallback_events:
        key_a = _eval_concurrency_group(
            group,
            workflow_name=workflow_name,
            event_name=event_name,
            pr_number=None,
            ref=ref,
            run_id="2001",
        )
        key_b = _eval_concurrency_group(
            group,
            workflow_name=workflow_name,
            event_name=event_name,
            pr_number=None,
            ref=ref,
            run_id="2002",
        )
        key_other_ref = _eval_concurrency_group(
            group,
            workflow_name=workflow_name,
            event_name=event_name,
            pr_number=None,
            ref="refs/heads/release-branch",
            run_id="2003",
        )
        assert key_a == key_b, (
            f"{event_name} fallback concurrency key must be stable across runs"
        )
        assert key_a != key_other_ref, (
            f"{event_name} fallback concurrency key must be ref-scoped"
        )
        assert key_a not in {pr_42, pr_99}
        fallback_keys[event_name] = key_a

    # Distinct fallback triggers on the same ref must not collide with each other.
    assert len(set(fallback_keys.values())) == len(fallback_events)


def test_closed_pr_cancellation_workflows_stay_in_sync() -> None:
    """Verify any closed-PR cancellation workflow matches ci.yml or auto-merge.yml PR concurrency groups."""
    sample_prs = (42, 123)
    target_workflows = ("ci.yml", "auto-merge.yml")
    expected_pr_groups_by_pr: dict[int, set[str]] = {pr: set() for pr in sample_prs}

    for target_name in target_workflows:
        target_doc = _load_workflow_yaml(WORKFLOWS_DIR / target_name)
        target_concurrency = target_doc.get("concurrency")
        assert isinstance(target_concurrency, dict), (
            f"{target_name}: expected top-level concurrency mapping"
        )
        target_group = target_concurrency.get("group")
        assert isinstance(target_group, str) and target_group.strip()
        for pr_number in sample_prs:
            expected_pr_groups_by_pr[pr_number].add(
                _eval_concurrency_group(
                    target_group,
                    workflow_name=str(target_doc["name"]),
                    event_name="pull_request",
                    pr_number=pr_number,
                    ref=f"refs/pull/{pr_number}/merge",
                )
            )

    # Validate every discovered closed-PR cancellation workflow on disk.
    for workflow_path in _workflow_paths():
        doc = _load_workflow_yaml(workflow_path)
        if _is_closed_pr_cancellation_workflow(doc):
            _validate_closed_pr_cancellation_workflow(
                workflow_path.name, doc, expected_pr_groups_by_pr
            )

    # Self-test the discovery and sync validator against valid and drifted synthetic workflows.
    valid_ci_cancel = yaml.safe_load(
        textwrap.dedent(
            """\
            name: Cancel Closed PR CI Runs
            on:
              pull_request:
                types: [closed]
            concurrency:
              group: Unified Publication & Verification Build-${{ github.event.pull_request.number }}
              cancel-in-progress: true
            jobs:
              cancel:
                if: false
                runs-on: ubuntu-latest
                steps: []
            """
        )
    )
    assert _is_closed_pr_cancellation_workflow(valid_ci_cancel)
    _validate_closed_pr_cancellation_workflow(
        "synthetic-ci-cancel.yml", valid_ci_cancel, expected_pr_groups_by_pr
    )

    valid_auto_merge_cancel = yaml.safe_load(
        textwrap.dedent(
            """\
            name: Cancel Closed PR Auto-Merge Runs
            on:
              pull_request:
                types: [closed]
            concurrency:
              group: Auto Approve and Merge Non-Core PRs-${{ github.event.pull_request.number }}
              cancel-in-progress: true
            jobs:
              cancel:
                if: "false"
                runs-on: ubuntu-latest
                steps: []
            """
        )
    )
    assert _is_closed_pr_cancellation_workflow(valid_auto_merge_cancel)
    _validate_closed_pr_cancellation_workflow(
        "synthetic-auto-merge-cancel.yml",
        valid_auto_merge_cancel,
        expected_pr_groups_by_pr,
    )

    drifted_group = {
        **valid_ci_cancel,
        "concurrency": {
            "group": "Drifted Name-${{ github.event.pull_request.number }}",
            "cancel-in-progress": True,
        },
    }
    with pytest.raises(AssertionError, match="does not match"):
        _validate_closed_pr_cancellation_workflow(
            "drifted.yml", drifted_group, expected_pr_groups_by_pr
        )

    no_cancel_in_progress = {
        **valid_ci_cancel,
        "concurrency": {
            **valid_ci_cancel["concurrency"],
            "cancel-in-progress": False,
        },
    }
    with pytest.raises(AssertionError, match="cancel-in-progress"):
        _validate_closed_pr_cancellation_workflow(
            "no-cancel.yml", no_cancel_in_progress, expected_pr_groups_by_pr
        )

    missing_if_false = {
        **valid_ci_cancel,
        "jobs": {"cancel": {"runs-on": "ubuntu-latest", "steps": []}},
    }
    with pytest.raises(AssertionError, match="if: false"):
        _validate_closed_pr_cancellation_workflow(
            "missing-if.yml", missing_if_false, expected_pr_groups_by_pr
        )


def test_all_non_reusable_workflow_jobs_declare_bounded_timeouts() -> None:
    """Verify every non-reusable job across .github/workflows/*.yml declares bounded integer timeout-minutes."""
    checked_jobs = 0
    for workflow_path in _workflow_paths():
        doc = _load_workflow_yaml(workflow_path)
        jobs = doc.get("jobs")
        assert isinstance(jobs, dict) and jobs, (
            f"{workflow_path.name}: expected non-empty jobs mapping"
        )
        for job_id, job_cfg in jobs.items():
            assert isinstance(job_cfg, dict), (
                f"{workflow_path.name}.{job_id}: expected job mapping"
            )
            if _validate_job_timeout(workflow_path.name, str(job_id), job_cfg):
                checked_jobs += 1

    assert checked_jobs >= 15, (
        f"Expected at least 15 non-reusable workflow jobs with timeouts, checked {checked_jobs}"
    )

    # Edge-case verification: reject bool (isinstance(True, int) is True), out-of-range, and missing timeouts;
    # allow reusable callers (`uses`) and `if: false` stub jobs with or without small explicit timeouts.
    assert (
        _validate_job_timeout(
            "w.yml", "reusable", {"uses": "./.github/workflows/sub.yml"}
        )
        is False
    )
    assert (
        _validate_job_timeout(
            "w.yml", "stub-no-timeout", {"if": False, "runs-on": "ubuntu-latest"}
        )
        is False
    )
    assert (
        _validate_job_timeout(
            "w.yml", "stub-str-false", {"if": "false", "runs-on": "ubuntu-latest"}
        )
        is False
    )
    assert (
        _validate_job_timeout(
            "w.yml",
            "stub-small-timeout",
            {"if": False, "runs-on": "ubuntu-latest", "timeout-minutes": 1},
        )
        is True
    )

    for bad_timeout in (True, False, 0, -5, 121, "10"):
        with pytest.raises(AssertionError):
            _validate_job_timeout(
                "w.yml",
                "bad",
                {"runs-on": "ubuntu-latest", "timeout-minutes": bad_timeout},
            )

    assert (
        _validate_job_timeout(
            "ci.yml",
            "lean-certs",
            {"runs-on": "ubuntu-latest", "timeout-minutes": 240},
        )
        is True
    )
    with pytest.raises(AssertionError):
        _validate_job_timeout(
            "ci.yml",
            "lean-certs",
            {"runs-on": "ubuntu-latest", "timeout-minutes": 241},
        )

    with pytest.raises(AssertionError, match="missing explicit"):
        _validate_job_timeout("w.yml", "missing", {"runs-on": "ubuntu-latest"})


_ALWAYS_CALL_RE = re.compile(r"\balways\s*\(\s*\)", re.IGNORECASE)
_NOT_CANCELLED_RE = re.compile(r"^!\s*cancelled\s*\(\s*\)$", re.IGNORECASE)


def _strip_outer_parens(expr: str) -> str:
    """Strip balanced outermost parentheses from a GitHub Actions expression."""
    expr = expr.strip()
    while expr.startswith("(") and expr.endswith(")"):
        depth = 0
        in_quote = False
        closes_outer = True
        for idx, ch in enumerate(expr):
            if ch == "'":
                in_quote = not in_quote
            elif not in_quote:
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0 and idx < len(expr) - 1:
                        closes_outer = False
                        break
        if not closes_outer:
            break
        expr = expr[1:-1].strip()
    return expr


def _strip_single_quoted_strings(expr: str) -> str:
    """Replace single-quoted string literals with empty quotes so regexes ignore literals."""
    out: list[str] = []
    in_quote = False
    for ch in expr:
        if ch == "'":
            in_quote = not in_quote
            out.append(ch)
        elif not in_quote:
            out.append(ch)
    return "".join(out)


def _validate_job_always_cancellation_guard(
    workflow_name: str, job_id: str, job_cfg: dict[Any, Any]
) -> bool:
    """Reject any job-level `if:` containing `always()` unless guarded by `!cancelled()`.

    Returns True when the job uses `always()` and satisfies the `!cancelled()` guard,
    or False when the job's `if:` condition does not invoke `always()`.
    """
    if_expr = job_cfg.get("if")
    if not isinstance(if_expr, str):
        return False

    expr = if_expr.strip()
    if expr.startswith("${{") and expr.endswith("}}"):
        expr = expr[3:-2].strip()
    expr = _strip_outer_parens(expr)

    if not _ALWAYS_CALL_RE.search(_strip_single_quoted_strings(expr)):
        return False

    for or_branch in _split_top_level(expr, "||"):
        branch = _strip_outer_parens(or_branch)
        if not _ALWAYS_CALL_RE.search(_strip_single_quoted_strings(branch)):
            continue
        conjuncts = [
            _strip_outer_parens(part) for part in _split_top_level(branch, "&&")
        ]
        if not any(_NOT_CANCELLED_RE.match(conjunct) for conjunct in conjuncts):
            raise AssertionError(
                f"{workflow_name}.{job_id}: job-level `if:` uses always() without "
                f"a `!cancelled()` guard ({if_expr!r}); use `always() && !cancelled()` "
                "so cancelled workflow runs do not queue runners."
            )

    return True


def test_all_workflow_jobs_with_always_guard_against_cancellation() -> None:
    """Verify no job-level `if: always()` across .github/workflows/*.yml omits `!cancelled()`."""
    checked_always_jobs = 0
    for workflow_path in _workflow_paths():
        doc = _load_workflow_yaml(workflow_path)
        jobs = doc.get("jobs")
        assert isinstance(jobs, dict) and jobs, (
            f"{workflow_path.name}: expected non-empty jobs mapping"
        )
        for job_id, job_cfg in jobs.items():
            assert isinstance(job_cfg, dict), (
                f"{workflow_path.name}.{job_id}: expected job mapping"
            )
            if _validate_job_always_cancellation_guard(
                workflow_path.name, str(job_id), job_cfg
            ):
                checked_always_jobs += 1

    assert checked_always_jobs >= 1, (
        "Expected at least one job using `always() && !cancelled()` (e.g. ci.yml:ci-gate)"
    )

    # Positive cases: guarded always() forms and non-always() conditions must pass.
    for valid_if in (
        "always() && !cancelled()",
        "!cancelled() && always()",
        "${{ always() && !cancelled() }}",
        "always() && !cancelled() && needs.lint.result != 'skipped'",
        "!cancelled() && (always() || failure())",
        "(always() && !cancelled()) || failure()",
        "ALWAYS() && !Cancelled()",
    ):
        assert (
            _validate_job_always_cancellation_guard("w.yml", "ok", {"if": valid_if})
            is True
        )

    for non_always_if in (
        None,
        False,
        "false",
        "needs.detect-changes.outputs.core == 'true'",
        "github.event.head_commit.message != 'always()'",
    ):
        sample_cfg: dict[Any, Any] = (
            {} if non_always_if is None else {"if": non_always_if}
        )
        assert (
            _validate_job_always_cancellation_guard("w.yml", "other", sample_cfg)
            is False
        )

    # Negative cases: unguarded always() forms must be rejected.
    for bad_if in (
        "always()",
        "${{ always() }}",
        "always() && github.event_name == 'pull_request'",
        "always() || !cancelled()",
        "always() && cancelled()",
        "always() && !!cancelled()",
    ):
        with pytest.raises(AssertionError, match="!cancelled\\(\\)"):
            _validate_job_always_cancellation_guard("w.yml", "bad", {"if": bad_if})


def test_setup_lean_action_disables_github_cache_by_default() -> None:
    """Verify setup-lean caches immutable .lake/packages and disables lean-action's inline GitHub cache."""
    action_path = REPO_ROOT / ".github" / "actions" / "setup-lean" / "action.yml"
    doc = _load_workflow_yaml(action_path)

    inputs = doc.get("inputs")
    assert isinstance(inputs, dict)
    assert inputs["use-github-cache"]["default"] == "false"
    assert inputs["use-mathlib-cache"]["default"] == "true"
    assert inputs["build"]["default"] == "false"

    runs = doc.get("runs")
    assert isinstance(runs, dict)
    steps = runs.get("steps")
    assert isinstance(steps, list)

    packages_cache_indices = [
        idx
        for idx, step in enumerate(steps)
        if isinstance(step, dict)
        and isinstance(step.get("uses"), str)
        and re.fullmatch(r"actions/cache@[0-9a-f]{40}", step["uses"])
    ]
    assert len(packages_cache_indices) == 1, (
        "setup-lean: expected exactly one SHA-pinned actions/cache step for .lake/packages"
    )
    packages_cache_idx = packages_cache_indices[0]
    packages_cache_step = steps[packages_cache_idx]
    packages_cache_id = packages_cache_step.get("id")
    assert isinstance(packages_cache_id, str) and packages_cache_id, (
        "setup-lean: .lake/packages cache step must define an id for cache-hit wiring"
    )
    packages_with = packages_cache_step.get("with")
    assert isinstance(packages_with, dict)
    assert packages_with.get("path") == ".lake/packages"
    assert packages_with.get("key") == (
        "lean-packages-v1-${{ runner.os }}-${{ runner.arch }}-"
        "${{ hashFiles('lean-toolchain', 'lake-manifest.json') }}"
    )
    assert "restore-keys" not in packages_with, (
        "setup-lean: .lake/packages cache must omit restore-keys for strict immutability"
    )

    lean_action_indices = [
        idx
        for idx, step in enumerate(steps)
        if isinstance(step, dict)
        and isinstance(step.get("uses"), str)
        and re.fullmatch(
            r"leanprover/lean-action@[0-9a-f]{40}",
            step["uses"],
        )
    ]
    assert len(lean_action_indices) == 1
    lean_action_idx = lean_action_indices[0]
    assert packages_cache_idx < lean_action_idx, (
        "setup-lean: .lake/packages cache step must run before leanprover/lean-action"
    )

    lean_with = steps[lean_action_idx].get("with")
    assert isinstance(lean_with, dict)
    assert lean_with["use-github-cache"] == "${{ inputs.use-github-cache }}"
    assert lean_with["use-mathlib-cache"] == (
        f"${{{{ steps.{packages_cache_id}.outputs.cache-hit == 'true' "
        "&& 'false' || inputs.use-mathlib-cache }}"
    )
    assert lean_with["build"] == "${{ inputs.build }}"


def test_lean_build_cache_step_contract_across_workflows() -> None:
    """Verify ci.yml two-tier scoped caching and pages.yml/readme-maintenance.yml .lake/build caching via SHA-pinned actions/cache."""
    toolchain_hash = (
        "${{ hashFiles('lean-toolchain', 'lake-manifest.json', 'lakefile.toml') }}"
    )
    core_hash = (
        "${{ hashFiles('NumberTheory.lean', 'NumberTheory/**/*.lean', "
        "'Quasiperfect.lean', 'Quasiperfect/**/*.lean', "
        "'Search.lean', 'Search/**/*.lean') }}"
    )
    certs_core_hash = (
        "${{ hashFiles('NumberTheory.lean', 'NumberTheory/**/*.lean', "
        "'Quasiperfect.lean', 'Quasiperfect/**/*.lean') }}"
    )
    certs_hash = (
        "${{ hashFiles('QuasiperfectCerts.lean', 'QuasiperfectCerts/**/*.lean') }}"
    )

    expected_full_paths = [".lake/build"]
    expected_core_paths = [".lake/build/lib/lean", ".lake/build/bin"]
    expected_certs_paths = [
        ".lake/build/lib/lean/QuasiperfectCerts*",
        ".lake/build/ir/QuasiperfectCerts*",
    ]

    expected_full_prefix = (
        f"lean-build-${{{{ runner.os }}}}-${{{{ runner.arch }}}}-{toolchain_hash}-"
    )
    expected_full_key = (
        expected_full_prefix
        + "${{ hashFiles('NumberTheory.lean', 'NumberTheory/**/*.lean', "
        "'Quasiperfect.lean', 'Quasiperfect/**/*.lean', "
        "'QuasiperfectCerts.lean', 'QuasiperfectCerts/**/*.lean', "
        "'Search.lean', 'Search/**/*.lean') }}"
    )
    expected_core_prefix = (
        f"lean-core-v2-${{{{ runner.os }}}}-${{{{ runner.arch }}}}-{toolchain_hash}-"
    )
    expected_core_key = expected_core_prefix + core_hash
    expected_certs_toolchain_prefix = (
        f"lean-certs-${{{{ runner.os }}}}-${{{{ runner.arch }}}}-{toolchain_hash}-"
    )
    expected_certs_core_prefix = f"{expected_certs_toolchain_prefix}{certs_core_hash}-"
    expected_certs_key = f"{expected_certs_core_prefix}{certs_hash}"

    def _split_cache_paths(raw_path: object) -> list[str]:
        assert isinstance(raw_path, str)
        return [line.strip() for line in raw_path.splitlines() if line.strip()]

    single_cache_targets = [
        (
            "ci.yml",
            "lean-core",
            False,
            expected_core_paths,
            expected_core_key,
            [expected_core_prefix],
        ),
        (
            "pages.yml",
            "build",
            True,
            expected_full_paths,
            expected_full_key,
            [expected_full_prefix],
        ),
        (
            "readme-maintenance.yml",
            "capture-readme-assets",
            True,
            expected_full_paths,
            expected_full_key,
            [expected_full_prefix],
        ),
    ]

    for (
        workflow_name,
        job_id,
        require_dispatch_gate,
        expected_paths,
        expected_key,
        expected_restore_keys,
    ) in single_cache_targets:
        doc = _load_workflow_yaml(WORKFLOWS_DIR / workflow_name)
        jobs = doc.get("jobs")
        assert isinstance(jobs, dict)
        job_cfg = jobs[job_id]
        assert isinstance(job_cfg, dict)
        steps = job_cfg.get("steps")
        assert isinstance(steps, list)

        setup_indices = [
            idx
            for idx, step in enumerate(steps)
            if isinstance(step, dict)
            and step.get("uses") == "./.github/actions/setup-lean"
        ]
        assert len(setup_indices) == 1, (
            f"{workflow_name}.{job_id}: expected exactly one setup-lean step"
        )
        setup_idx = setup_indices[0]

        cache_indices = [
            idx
            for idx, step in enumerate(steps)
            if isinstance(step, dict)
            and isinstance(step.get("uses"), str)
            and step["uses"].startswith("actions/cache@")
            and isinstance(step.get("with"), dict)
            and _split_cache_paths(step["with"].get("path")) == expected_paths
        ]
        assert len(cache_indices) == 1, (
            f"{workflow_name}.{job_id}: expected exactly one cache step for {expected_paths}"
        )
        cache_idx = cache_indices[0]

        build_indices = [
            idx
            for idx, step in enumerate(steps)
            if isinstance(step, dict)
            and isinstance(step.get("run"), str)
            and "lake build " in step["run"]
        ]
        assert build_indices, (
            f"{workflow_name}.{job_id}: expected a lake build step after setup-lean"
        )
        first_build_idx = build_indices[0]

        assert setup_idx < cache_idx < first_build_idx, (
            f"{workflow_name}.{job_id}: Lean build cache step must run after setup-lean and before lake build"
        )

        cache_step = steps[cache_idx]
        assert re.fullmatch(r"actions/cache@[0-9a-f]{40}", cache_step["uses"]), (
            f"{workflow_name}.{job_id}: actions/cache must be pinned to a 40-char SHA"
        )
        cache_with = cache_step["with"]
        actual_paths = _split_cache_paths(cache_with["path"])
        assert actual_paths == expected_paths
        if workflow_name == "ci.yml":
            assert all("/ir" not in p for p in actual_paths), (
                f"{workflow_name}.{job_id}: lean-core cache must exclude .lake/build/ir"
            )
        assert cache_with["key"] == expected_key
        restore_keys = cache_with.get("restore-keys")
        assert isinstance(restore_keys, str)
        actual_restore_keys = [
            line.strip() for line in restore_keys.splitlines() if line.strip()
        ]
        assert actual_restore_keys == expected_restore_keys

        if require_dispatch_gate:
            assert cache_step.get("if") == "github.event_name == 'workflow_dispatch'", (
                f"{workflow_name}.{job_id}: .lake/build cache step must be gated on workflow_dispatch"
            )

    ci_doc = _load_workflow_yaml(WORKFLOWS_DIR / "ci.yml")

    # Verify ci.yml lean-certs-shards restores scoped lean-core-v2 artifacts before restoring lean-certs artifacts.
    shards_steps = ci_doc["jobs"]["lean-certs-shards"]["steps"]
    shards_setup_indices = [
        idx
        for idx, step in enumerate(shards_steps)
        if isinstance(step, dict) and step.get("uses") == "./.github/actions/setup-lean"
    ]
    assert len(shards_setup_indices) == 1
    shards_setup_idx = shards_setup_indices[0]

    shards_restore_indices = [
        idx
        for idx, step in enumerate(shards_steps)
        if isinstance(step, dict)
        and isinstance(step.get("uses"), str)
        and step["uses"].startswith("actions/cache/restore@")
    ]
    assert len(shards_restore_indices) == 2, (
        "ci.yml.lean-certs-shards: expected two actions/cache/restore steps (lean-core-v2 and lean-certs)"
    )
    shards_core_restore_idx, shards_certs_restore_idx = shards_restore_indices

    shards_build_indices = [
        idx
        for idx, step in enumerate(shards_steps)
        if isinstance(step, dict)
        and isinstance(step.get("run"), str)
        and "lake build " in step["run"]
    ]
    assert shards_build_indices
    assert (
        shards_setup_idx
        < shards_core_restore_idx
        < shards_certs_restore_idx
        < shards_build_indices[0]
    )

    shards_core_step = shards_steps[shards_core_restore_idx]
    assert re.fullmatch(
        r"actions/cache/restore@[0-9a-f]{40}", shards_core_step["uses"]
    ), "ci.yml.lean-certs-shards: actions/cache/restore must be pinned to a 40-char SHA"
    shards_core_with = shards_core_step["with"]
    shards_core_paths = _split_cache_paths(shards_core_with["path"])
    assert shards_core_paths == expected_core_paths
    assert all("/ir" not in p for p in shards_core_paths)
    assert shards_core_with["key"] == expected_core_key
    assert [
        line.strip()
        for line in shards_core_with["restore-keys"].splitlines()
        if line.strip()
    ] == [expected_core_prefix]

    shards_certs_step = shards_steps[shards_certs_restore_idx]
    assert re.fullmatch(
        r"actions/cache/restore@[0-9a-f]{40}", shards_certs_step["uses"]
    )
    shards_certs_with = shards_certs_step["with"]
    assert _split_cache_paths(shards_certs_with["path"]) == expected_certs_paths
    assert shards_certs_with["key"] == expected_certs_key
    assert [
        line.strip()
        for line in shards_certs_with["restore-keys"].splitlines()
        if line.strip()
    ] == [expected_certs_core_prefix, expected_certs_toolchain_prefix]

    # Verify ci.yml lean-certs uses two-tier disjoint caching:
    # 1) actions/cache/restore for scoped lean-core-v2 (.lake/build/lib/lean + .lake/build/bin)
    # 2) actions/cache scoped exclusively to QuasiperfectCerts* artifacts
    lean_certs_steps = ci_doc["jobs"]["lean-certs"]["steps"]
    setup_indices = [
        idx
        for idx, step in enumerate(lean_certs_steps)
        if isinstance(step, dict) and step.get("uses") == "./.github/actions/setup-lean"
    ]
    assert len(setup_indices) == 1
    setup_idx = setup_indices[0]

    restore_indices = [
        idx
        for idx, step in enumerate(lean_certs_steps)
        if isinstance(step, dict)
        and isinstance(step.get("uses"), str)
        and step["uses"].startswith("actions/cache/restore@")
    ]
    assert len(restore_indices) == 1, (
        "ci.yml.lean-certs: expected exactly one actions/cache/restore step for lean-core"
    )
    restore_idx = restore_indices[0]

    certs_cache_indices = [
        idx
        for idx, step in enumerate(lean_certs_steps)
        if isinstance(step, dict)
        and isinstance(step.get("uses"), str)
        and step["uses"].startswith("actions/cache@")
    ]
    assert len(certs_cache_indices) == 1, (
        "ci.yml.lean-certs: expected exactly one actions/cache step for QuasiperfectCerts"
    )
    certs_cache_idx = certs_cache_indices[0]

    build_indices = [
        idx
        for idx, step in enumerate(lean_certs_steps)
        if isinstance(step, dict)
        and isinstance(step.get("run"), str)
        and "lake build " in step["run"]
    ]
    assert build_indices
    first_build_idx = build_indices[0]

    assert setup_idx < restore_idx < certs_cache_idx < first_build_idx, (
        "ci.yml.lean-certs: must restore lean-core before overlaying lean-certs cache and running lake build"
    )

    restore_step = lean_certs_steps[restore_idx]
    assert re.fullmatch(r"actions/cache/restore@[0-9a-f]{40}", restore_step["uses"]), (
        "ci.yml.lean-certs: actions/cache/restore must be pinned to a 40-char SHA"
    )
    restore_with = restore_step["with"]
    restore_paths = _split_cache_paths(restore_with["path"])
    assert restore_paths == expected_core_paths
    assert all("/ir" not in p for p in restore_paths)
    assert restore_with["key"] == expected_core_key
    assert [
        line.strip()
        for line in restore_with["restore-keys"].splitlines()
        if line.strip()
    ] == [expected_core_prefix]

    certs_cache_step = lean_certs_steps[certs_cache_idx]
    assert re.fullmatch(r"actions/cache@[0-9a-f]{40}", certs_cache_step["uses"]), (
        "ci.yml.lean-certs: actions/cache must be pinned to a 40-char SHA"
    )
    certs_with = certs_cache_step["with"]
    certs_paths = _split_cache_paths(certs_with["path"])
    assert certs_paths == expected_certs_paths
    assert certs_with["key"] == expected_certs_key
    assert [
        line.strip() for line in certs_with["restore-keys"].splitlines() if line.strip()
    ] == [expected_certs_core_prefix, expected_certs_toolchain_prefix]


def _extract_lake_build_targets(text: str) -> list[str]:
    """Extract all `lake build` targets from shell lines in `text`."""
    targets: list[str] = []
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if line.startswith("lake build "):
            tokens = shlex.split(line)
            targets.extend(tokens[2:])
    return targets


def _extract_markdownlint_cmd(text: str) -> list[str]:
    """Extract the pinned `markdownlint-cli2` command tokens from `text`."""
    unwrapped = re.sub(r"\\\n\s*", " ", text)
    for raw_line in unwrapped.splitlines():
        line = raw_line.strip()
        if line.startswith(
            ".github/tools/markdownlint/node_modules/.bin/markdownlint-cli2"
        ):
            return shlex.split(line)
    raise AssertionError(
        "Expected a `.github/tools/markdownlint/node_modules/.bin/markdownlint-cli2` command"
    )


def test_agents_md_and_pre_commit_hooks_parity() -> None:
    """Verify AGENTS.md documents every pre-commit hook, matches stages, and drops retired manifest triggers."""
    agents_text = (REPO_ROOT / "AGENTS.md").read_text(encoding="utf-8")
    pre_commit_path = REPO_ROOT / ".pre-commit-config.yaml"
    pre_commit_raw = pre_commit_path.read_text(encoding="utf-8")
    pre_commit_doc = yaml.safe_load(pre_commit_raw)
    assert isinstance(pre_commit_doc, dict)

    repos = pre_commit_doc.get("repos")
    assert isinstance(repos, list) and repos

    hook_ids: list[str] = []
    has_pre_push_stage = "pre-push" in (pre_commit_doc.get("default_stages") or [])
    for repo_cfg in repos:
        assert isinstance(repo_cfg, dict)
        hooks = repo_cfg.get("hooks") or []
        assert isinstance(hooks, list)
        for hook in hooks:
            assert isinstance(hook, dict)
            hook_id = hook.get("id")
            assert isinstance(hook_id, str) and hook_id
            hook_ids.append(hook_id)
            stages = hook.get("stages") or []
            if isinstance(stages, list) and "pre-push" in stages:
                has_pre_push_stage = True

    assert hook_ids, "Expected at least one hook in .pre-commit-config.yaml"

    missing_hooks = [
        hook_id for hook_id in hook_ids if f"(`{hook_id}`)" not in agents_text
    ]
    assert not missing_hooks, (
        f"AGENTS.md is missing documentation for pre-commit hook(s): {missing_hooks}"
    )

    if has_pre_push_stage:
        assert "--hook-type pre-push" in agents_text
    else:
        assert "--hook-type pre-push" not in agents_text, (
            "AGENTS.md must not instruct installing pre-push hooks when "
            ".pre-commit-config.yaml defines no pre-push stages"
        )

    assert "bounds_manifest.json" not in agents_text, (
        "AGENTS.md must not reference retired bounds_manifest.json hook trigger"
    )
    assert "bounds_manifest" not in pre_commit_raw, (
        ".pre-commit-config.yaml must not reference retired bounds_manifest.json"
    )
    assert "check-literals" not in pre_commit_raw, (
        ".pre-commit-config.yaml must not define retired check-literals hook"
    )
    assert "check_literals.py" not in agents_text, (
        "AGENTS.md must not reference retired check_literals.py"
    )


def test_agents_md_and_ci_workflow_verification_parity() -> None:
    """Verify AGENTS.md matches ci.yml Lean targets, zsqrt2-hunter flags, and markdownlint command."""
    agents_text = (REPO_ROOT / "AGENTS.md").read_text(encoding="utf-8")
    ci_path = WORKFLOWS_DIR / "ci.yml"
    ci_doc = _load_workflow_yaml(ci_path)
    jobs = ci_doc["jobs"]

    # 1. Lean build targets and zsqrt2-hunter CLI flags parity across lean-core and lean-certs
    lean_steps = [*jobs["lean-core"]["steps"], *jobs["lean-certs"]["steps"]]
    lean_run_scripts = "\n".join(
        step["run"]
        for step in lean_steps
        if isinstance(step, dict) and isinstance(step.get("run"), str)
    )
    ci_build_targets = _extract_lake_build_targets(lean_run_scripts)
    agents_build_targets = _extract_lake_build_targets(agents_text)
    assert ci_build_targets, (
        "Expected `lake build` targets in ci.yml lean-core/lean-certs jobs"
    )
    assert set(agents_build_targets) == set(ci_build_targets), (
        f"AGENTS.md lake build targets {agents_build_targets} do not match "
        f"ci.yml lean targets {ci_build_targets}"
    )
    assert "QuasiperfectCerts" in agents_build_targets
    assert "QuasiperfectCerts.Bound10Cert" not in agents_text

    expected_hunter_cmd = "lake exe zsqrt2-hunter --prefix 7 --bound 2 --json"
    assert expected_hunter_cmd in lean_run_scripts
    assert expected_hunter_cmd in agents_text

    # 2. Shared .markdownlint.json config and pinned markdownlint-cli2 command parity
    markdownlint_config_path = REPO_ROOT / ".markdownlint.json"
    assert markdownlint_config_path.is_file(), (
        "Expected tracked .markdownlint.json at repository root"
    )
    markdownlint_cfg = json.loads(markdownlint_config_path.read_text(encoding="utf-8"))
    assert markdownlint_cfg == {
        "MD013": False,
        "MD033": False,
        "MD041": False,
        "MD034": False,
    }

    lint_steps = jobs["lint"]["steps"]
    lint_run_scripts = "\n".join(
        step["run"]
        for step in lint_steps
        if isinstance(step, dict) and isinstance(step.get("run"), str)
    )
    assert "$TMP_DIR/.markdownlint.json" not in lint_run_scripts
    expected_install_cmd = "npm --prefix .github/tools/markdownlint ci --ignore-scripts"
    assert expected_install_cmd in lint_run_scripts
    assert expected_install_cmd in agents_text

    ci_md_cmd = _extract_markdownlint_cmd(lint_run_scripts)
    agents_md_cmd = _extract_markdownlint_cmd(agents_text)
    assert ci_md_cmd[:3] == [
        ".github/tools/markdownlint/node_modules/.bin/markdownlint-cli2",
        "--config",
        ".markdownlint.json",
    ]
    assert agents_md_cmd == ci_md_cmd, (
        f"AGENTS.md markdownlint command {agents_md_cmd} does not match "
        f"ci.yml lint command {ci_md_cmd}"
    )
    assert {"README.md", "CONTRIBUTING.md", "SECURITY.md", "AGENTS.md"}.issubset(
        set(ci_md_cmd[3:])
    )


def _extract_ci_python_lint_commands(ci_doc: dict[Any, Any]) -> list[str]:
    """Extract commands from the `Run Python Static Linters & Repo Validators` step in ci.yml."""
    lint_steps = ci_doc["jobs"]["lint"]["steps"]
    target_step = next(
        (
            step
            for step in lint_steps
            if isinstance(step, dict)
            and step.get("name") == "Run Python Static Linters & Repo Validators"
        ),
        None,
    )
    assert isinstance(target_step, dict) and isinstance(target_step.get("run"), str), (
        "Expected `Run Python Static Linters & Repo Validators` step in ci.yml lint job"
    )

    commands: list[str] = []
    saw_cd_ualbf = False
    for raw_line in target_step["run"].splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#") or line.startswith("set "):
            continue
        if line == "cd ualbf-project":
            saw_cd_ualbf = True
            continue
        commands.append(line)

    assert saw_cd_ualbf, (
        "Expected `cd ualbf-project` in `Run Python Static Linters & Repo Validators`"
    )
    assert commands, (
        "Expected at least one command in `Run Python Static Linters & Repo Validators`"
    )
    return commands


def _extract_agents_lint_ualbf_commands(agents_text: str) -> list[str]:
    """Extract `ualbf-project` commands from the `ci.yml: lint` section of AGENTS.md."""
    section_match = re.search(
        r"^### Static Linters, Docs, Formatting & Action SHA Pins \(`ci\.yml: lint`\)\n(.*?)(?=^### |\Z)",
        agents_text,
        flags=re.MULTILINE | re.DOTALL,
    )
    assert section_match is not None, "Expected `ci.yml: lint` section in AGENTS.md"
    lint_section = section_match.group(1)

    for raw_line in lint_section.splitlines():
        line = raw_line.strip()
        if line.startswith("(cd ualbf-project && ") and line.endswith(")"):
            inner = line[1:-1]
            parts = [part.strip() for part in inner.split("&&")]
            assert parts[0] == "cd ualbf-project"
            return parts[1:]

    raise AssertionError(
        "Expected `(cd ualbf-project && ...)` command in AGENTS.md `ci.yml: lint` section"
    )


def test_ci_python_lint_parity_with_agents_md_and_pre_commit() -> None:
    """Verify CI Python lint commands match AGENTS.md and script validators have local pre-commit hooks."""
    ci_doc = _load_workflow_yaml(WORKFLOWS_DIR / "ci.yml")
    ci_commands = _extract_ci_python_lint_commands(ci_doc)

    # 1. Every command in `Run Python Static Linters & Paper Validators` must appear in AGENTS.md
    agents_text = (REPO_ROOT / "AGENTS.md").read_text(encoding="utf-8")
    agents_commands = _extract_agents_lint_ualbf_commands(agents_text)
    missing_in_agents = [cmd for cmd in ci_commands if cmd not in agents_commands]
    assert not missing_in_agents, (
        f"AGENTS.md `ci.yml: lint` ualbf-project command is missing CI lint command(s): "
        f"{missing_in_agents}"
    )

    # 2. Every `python3 scripts/...` validator must have a local language: system pre-commit hook
    pre_commit_doc = yaml.safe_load(
        (REPO_ROOT / ".pre-commit-config.yaml").read_text(encoding="utf-8")
    )
    assert isinstance(pre_commit_doc, dict)
    local_hooks: list[dict[Any, Any]] = []
    for repo_cfg in pre_commit_doc.get("repos") or []:
        if isinstance(repo_cfg, dict) and repo_cfg.get("repo") == "local":
            for hook in repo_cfg.get("hooks") or []:
                if isinstance(hook, dict):
                    local_hooks.append(hook)

    paper_steps = ci_doc["jobs"]["paper"]["steps"]
    paper_validator_cmds: list[str] = []
    for step in paper_steps:
        if isinstance(step, dict) and isinstance(step.get("run"), str):
            for raw_line in step["run"].splitlines():
                line = raw_line.strip()
                if line.startswith("python3 scripts/"):
                    paper_validator_cmds.append(line)

    ci_script_validators: list[list[str]] = []
    for cmd in [*ci_commands, *paper_validator_cmds]:
        tokens = shlex.split(cmd)
        if (
            len(tokens) >= 2
            and tokens[0] == "python3"
            and tokens[1].startswith("scripts/")
        ):
            ci_script_validators.append(tokens)

    assert ci_script_validators, (
        "Expected at least one `python3 scripts/...` validator in ci.yml lint job"
    )

    svg_targets = sorted(
        str(p.relative_to(REPO_ROOT))
        for p in (REPO_ROOT / "docs" / "assets").glob("*.svg")
    )
    assert svg_targets, "Expected at least one SVG file under docs/assets/"

    expected_audited_inputs: dict[str, tuple[str, ...]] = {
        "scripts/sync_env_reference.py": (
            "env_manifest.json",
            "env_manifest.schema.json",
            "ualbf-project/ENV_REFERENCE.md",
            "ualbf-project/env_util.py",
            "ualbf-project/manifest_util.py",
            "ualbf-project/scripts/sync_env_reference.py",
        ),
        "scripts/validate_paper.py": (
            "ualbf-project/paper/main.tex",
            "ualbf-project/paper/references.bib",
            "Quasiperfect/Basic.lean",
        ),
        "scripts/check_readme_humanization.py": (
            "README.md",
            "CONTRIBUTING.md",
            "SECURITY.md",
            *svg_targets,
            "ualbf-project/scripts/check_readme_humanization.py",
        ),
    }

    for ci_tokens in ci_script_validators:
        script_rel = ci_tokens[1]
        expected_entry_tokens = [
            "python3",
            f"ualbf-project/{script_rel}",
            *ci_tokens[2:],
        ]

        matching_hooks = [
            hook
            for hook in local_hooks
            if isinstance(hook.get("entry"), str)
            and shlex.split(hook["entry"]) == expected_entry_tokens
        ]
        assert len(matching_hooks) == 1, (
            f"Expected exactly one local pre-commit hook for CI command "
            f"`{' '.join(ci_tokens)}` with entry `{' '.join(expected_entry_tokens)}`, "
            f"found {len(matching_hooks)}"
        )

        hook = matching_hooks[0]
        hook_id = hook.get("id")
        assert hook.get("language") == "system", (
            f"Hook `{hook_id}` must use `language: system`"
        )
        assert hook.get("pass_filenames") is False, (
            f"Hook `{hook_id}` must set `pass_filenames: false`"
        )
        files_pattern = hook.get("files")
        assert isinstance(files_pattern, str) and files_pattern, (
            f"Hook `{hook_id}` must define a non-empty `files` regex"
        )
        compiled = re.compile(files_pattern)

        assert script_rel in expected_audited_inputs, (
            f"No audited input mapping registered in test for CI validator `{script_rel}`"
        )
        for audited_path in expected_audited_inputs[script_rel]:
            assert (REPO_ROOT / audited_path).is_file(), (
                f"Audited input path does not exist: {audited_path}"
            )
            assert compiled.search(audited_path) is not None, (
                f"Hook `{hook_id}` files pattern `{files_pattern}` does not match "
                f"audited input `{audited_path}`"
            )


def test_contract_tested_configs_and_docs_route_to_python_ci() -> None:
    """Verify every config/doc file checked by parity tests triggers the python CI job."""
    contract_tested_paths = (
        "AGENTS.md",
        ".markdownlint.json",
        ".pre-commit-config.yaml",
        ".github/dependabot.yml",
    )
    for rel_path in contract_tested_paths:
        assert (REPO_ROOT / rel_path).is_file(), (
            f"Expected tracked file at repository root: {rel_path}"
        )
        result = classify_ci_paths.classify_paths([rel_path])
        assert result.fail_closed_reason is None, (
            f"{rel_path} fell back to fail-closed routing: {result.fail_closed_reason}"
        )
        assert result.flags.python is True, (
            f"{rel_path} must enable the python CI job so workflow contract tests run, "
            f"got {result.flags}"
        )


_STATUS_CHECK_FUNC_RE = re.compile(
    r"\b(?:always|success|failure|cancelled)\s*\(\s*\)",
    re.IGNORECASE,
)


def _normalize_job_needs(job_cfg: dict[Any, Any]) -> list[str]:
    """Normalize a GitHub Actions job `needs:` field into a list of job IDs."""
    raw_needs = job_cfg.get("needs")
    if raw_needs is None:
        return []
    if isinstance(raw_needs, str):
        return [raw_needs]
    if isinstance(raw_needs, list):
        return [str(dep) for dep in raw_needs]
    raise AssertionError(f"Unexpected `needs` value: {raw_needs!r}")


def _toposort_workflow_jobs(
    jobs: dict[str, dict[Any, Any]],
) -> tuple[list[str], dict[str, list[str]], dict[str, set[str]]]:
    """Return topological order, direct needs, and transitive ancestor sets for a workflow DAG."""
    direct_needs: dict[str, list[str]] = {}
    for job_id, job_cfg in jobs.items():
        deps = _normalize_job_needs(job_cfg)
        for dep in deps:
            assert dep in jobs, f"Job {job_id!r} references unknown dependency {dep!r}"
        direct_needs[job_id] = deps

    order: list[str] = []
    state: dict[str, int] = {}  # 0/absent=unvisited, 1=visiting, 2=visited

    def _visit(node: str) -> None:
        node_state = state.get(node, 0)
        if node_state == 2:
            return
        if node_state == 1:
            raise AssertionError(f"Cycle detected in workflow job DAG at {node!r}")
        state[node] = 1
        for dep in direct_needs[node]:
            _visit(dep)
        state[node] = 2
        order.append(node)

    for job_id in jobs:
        _visit(job_id)

    ancestors: dict[str, set[str]] = {}
    for job_id in order:
        anc: set[str] = set()
        for dep in direct_needs[job_id]:
            anc.add(dep)
            anc.update(ancestors[dep])
        ancestors[job_id] = anc

    return order, direct_needs, ancestors


def _simulate_workflow_dag(
    workflow_doc: dict[Any, Any],
    *,
    event_name: str,
    job_outputs: dict[str, dict[str, str]] | None = None,
    injected_results: dict[str, str] | None = None,
    workflow_cancelled: bool = False,
    run_gate_scripts: bool = True,
) -> dict[str, str]:
    """Simulate GitHub Actions job evaluation with transitive-skip propagation.

    Models GitHub Actions job-level `if:` semantics:
    - Omitted `if:` defaults to `success()`.
    - Any `if:` without a status check function (`always()`, `success()`, `failure()`,
      `cancelled()`) is implicitly wrapped as `success() && (<expr>)`.
    - `success()` is True iff the workflow is not cancelled and every transitive
      ancestor in the `needs` DAG ended with `result == 'success'`.
    - When `run_gate_scripts` is True, `ci-gate` and `publication-gate` execute their
      embedded bash scripts from the workflow YAML to verify fail-closed gate verdicts.
    """
    raw_jobs = workflow_doc.get("jobs")
    assert isinstance(raw_jobs, dict) and raw_jobs
    jobs: dict[str, dict[Any, Any]] = {
        str(job_id): job_cfg for job_id, job_cfg in raw_jobs.items()
    }
    order, direct_needs, ancestors = _toposort_workflow_jobs(jobs)

    outputs_by_job = job_outputs or {}
    injected = injected_results or {}
    results: dict[str, str] = {}

    for job_id in order:
        job_cfg = jobs[job_id]
        raw_if = job_cfg.get("if")

        anc_results = {results[anc] for anc in ancestors[job_id]}
        is_success = (not workflow_cancelled) and all(
            results[anc] == "success" for anc in ancestors[job_id]
        )
        is_failure = "failure" in anc_results
        is_cancelled = workflow_cancelled

        context: dict[str, Any] = {
            "github.event_name": event_name,
            "always()": True,
            "success()": is_success,
            "failure()": is_failure,
            "cancelled()": is_cancelled,
        }
        for dep in direct_needs[job_id]:
            context[f"needs.{dep}.result"] = results[dep]
            for out_key, out_val in outputs_by_job.get(dep, {}).items():
                context[f"needs.{dep}.outputs.{out_key}"] = out_val

        if raw_if is None:
            should_run = is_success
        elif isinstance(raw_if, bool):
            should_run = raw_if
        elif isinstance(raw_if, str):
            expr = raw_if.strip()
            if expr.startswith("${{") and expr.endswith("}}"):
                expr = expr[3:-2].strip()
            if not _STATUS_CHECK_FUNC_RE.search(_strip_single_quoted_strings(expr)):
                expr = f"success() && ({expr})"
            should_run = _is_gha_truthy(_eval_gha_expr(expr, context))
        else:
            raise AssertionError(f"Unsupported `if:` value on {job_id!r}: {raw_if!r}")

        if not should_run:
            results[job_id] = "skipped"
            continue

        if job_id in injected:
            results[job_id] = injected[job_id]
            continue

        if run_gate_scripts and job_id in {"ci-gate", "publication-gate"}:
            steps = job_cfg.get("steps")
            assert isinstance(steps, list) and steps
            gate_step = steps[0]
            assert isinstance(gate_step, dict)
            script = gate_step.get("run")
            step_env_cfg = gate_step.get("env")
            assert isinstance(script, str) and isinstance(step_env_cfg, dict)

            resolved_env: dict[str, str] = {"PATH": "/usr/bin:/bin"}
            for env_key, env_val in step_env_cfg.items():
                val_str = str(env_val)

                def _subst(
                    match: re.Match[str],
                    _ctx: dict[str, Any] = context,
                ) -> str:
                    evaluated = _eval_gha_expr(match.group(1), _ctx)
                    return "" if evaluated is None else str(evaluated)

                resolved_env[str(env_key)] = GHA_EXPR_RE.sub(_subst, val_str)

            proc = subprocess.run(
                ["bash", "-c", script],
                env=resolved_env,
                capture_output=True,
                text=True,
                check=False,
            )
            results[job_id] = "success" if proc.returncode == 0 else "failure"
            continue

        results[job_id] = "success"

    return results


def _flags_to_detect_outputs(flags: classify_ci_paths.PipelineFlags) -> dict[str, str]:
    """Convert a PipelineFlags profile into `detect-changes` GitHub Actions outputs."""
    return {
        "core": "true" if flags.core else "false",
        "lean_core": "true" if flags.lean_core else "false",
        "lean_certs": "true" if flags.lean_certs else "false",
        "python": "true" if flags.python else "false",
        "paper": "true" if flags.paper else "false",
        "frontend_lint": "true" if flags.frontend_lint else "false",
        "frontend_static": "true" if flags.frontend_static else "false",
        "frontend_full": "true" if flags.frontend_full else "false",
    }


def test_ci_workflow_dag_transitive_skip_simulation() -> None:
    """Simulate ci.yml DAG across all 13 ROUTING_RULES profiles and fault-injection cases."""
    # 1. Self-check: verify the simulator reproduces GitHub Actions transitive-skip semantics
    # when a downstream job omits `always()` while a transitive ancestor skips.
    synthetic_unguarded_doc: dict[str, Any] = {
        "jobs": {
            "root": {},
            "optional": {"needs": ["root"], "if": "false"},
            "mid": {
                "needs": ["root", "optional"],
                "if": "always() && !cancelled() && needs.root.result == 'success'",
            },
            "downstream-unguarded": {
                "needs": ["mid"],
                "if": "github.event_name != 'pull_request'",
            },
            "downstream-guarded": {
                "needs": ["mid"],
                "if": "always() && !cancelled() && github.event_name != 'pull_request' && needs.mid.result == 'success'",
            },
        }
    }
    synthetic_results = _simulate_workflow_dag(
        synthetic_unguarded_doc,
        event_name="push",
        run_gate_scripts=False,
    )
    assert synthetic_results["optional"] == "skipped"
    assert synthetic_results["mid"] == "success"
    assert synthetic_results["downstream-unguarded"] == "skipped"
    assert synthetic_results["downstream-guarded"] == "success"

    # 2. Load real ci.yml and simulate every ROUTING_RULES profile on pull_request and push.
    ci_doc = _load_workflow_yaml(WORKFLOWS_DIR / "ci.yml")
    assert len(classify_ci_paths.ROUTING_RULES) == 15

    for rule in classify_ci_paths.ROUTING_RULES:
        detect_outputs = _flags_to_detect_outputs(rule.flags)
        for event_name in ("pull_request", "push"):
            sim = _simulate_workflow_dag(
                ci_doc,
                event_name=event_name,
                job_outputs={"detect-changes": detect_outputs},
                run_gate_scripts=True,
            )

            # Zero gate deadlocks across all 14 profiles on both pull_request and push.
            assert sim["ci-gate"] == "success", (
                f"ci-gate failed for profile {rule.name!r} on {event_name}: {sim}"
            )
            assert sim["publication-gate"] == "success", (
                f"publication-gate failed for profile {rule.name!r} on {event_name}: {sim}"
            )

            # Required downstream jobs run whenever their routing flags request them.
            expected_frontend_full = (
                "success" if rule.flags.frontend_full else "skipped"
            )
            expected_paper = "success" if rule.flags.paper else "skipped"
            assert sim["frontend-full"] == expected_frontend_full, (
                f"frontend-full mismatch for {rule.name!r} on {event_name}: {sim}"
            )
            assert sim["paper"] == expected_paper, (
                f"paper mismatch for {rule.name!r} on {event_name}: {sim}"
            )

            # Attestations run whenever their producer succeeds on push, and always skip on PR.
            if event_name == "pull_request":
                assert sim["attest-paper"] == "skipped", (
                    f"attest-paper must skip on pull_request for {rule.name!r}: {sim}"
                )
                assert sim["attest-site"] == "skipped", (
                    f"attest-site must skip on pull_request for {rule.name!r}: {sim}"
                )
            else:
                expected_attest_paper = (
                    "success" if sim["paper"] == "success" else "skipped"
                )
                expected_attest_site = (
                    "success" if sim["frontend-static"] == "success" else "skipped"
                )
                assert sim["attest-paper"] == expected_attest_paper, (
                    f"attest-paper mismatch for {rule.name!r} on push: {sim}"
                )
                assert sim["attest-site"] == expected_attest_site, (
                    f"attest-site mismatch for {rule.name!r} on push: {sim}"
                )

    # 3. Fault-injection: injecting failure, cancelled, or skipped into any direct upstream
    # dependency must cause frontend-full, paper, attest-paper, and attest-site to skip.
    full_outputs = _flags_to_detect_outputs(classify_ci_paths.FULL_FLAGS)
    direct_dep_targets: dict[str, tuple[str, ...]] = {
        "frontend-full": ("detect-changes", "frontend-static"),
        "paper": ("detect-changes", "lean-certs"),
        "attest-paper": ("paper", "publication-gate"),
        "attest-site": ("frontend-static", "publication-gate"),
    }
    for target_job, direct_deps in direct_dep_targets.items():
        for dep in direct_deps:
            for fault in ("failure", "cancelled", "skipped"):
                injected: dict[str, str] = {dep: fault}
                # When faulting a producer of an attestation job, force publication-gate
                # to succeed as well so we specifically verify the direct producer guard.
                if (
                    target_job in {"attest-paper", "attest-site"}
                    and dep != "publication-gate"
                ):
                    injected["publication-gate"] = "success"
                sim = _simulate_workflow_dag(
                    ci_doc,
                    event_name="push",
                    job_outputs={"detect-changes": full_outputs},
                    injected_results=injected,
                    run_gate_scripts=True,
                )
                assert sim[target_job] == "skipped", (
                    f"{target_job} must skip when direct dependency {dep!r} ends with "
                    f"{fault!r}, got {sim[target_job]!r} (full results: {sim})"
                )

    # 4. Cancellation fault-injection: workflow cancellation skips all guarded jobs.
    cancelled_sim = _simulate_workflow_dag(
        ci_doc,
        event_name="push",
        job_outputs={"detect-changes": full_outputs},
        workflow_cancelled=True,
        run_gate_scripts=True,
    )
    for guarded_job in (
        "lean-certs-shards",
        "lean-certs",
        "frontend-static",
        "frontend-full",
        "paper",
        "ci-gate",
        "publication-gate",
        "attest-paper",
        "attest-site",
    ):
        assert cancelled_sim[guarded_job] == "skipped", (
            f"{guarded_job} must skip when workflow is cancelled: {cancelled_sim}"
        )
