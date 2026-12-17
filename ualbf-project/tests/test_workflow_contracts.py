"""Contract tests for GitHub Actions workflow security, checksums, and provenance."""

import re
import subprocess
import textwrap
from pathlib import Path
from typing import Any

import yaml  # type: ignore[import-untyped]

APP_TOKEN_ACTION_RE = re.compile(
    r"uses: actions/create-github-app-token@[0-9a-f]{40} # v\d"
)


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

    # classify job: read-only permissions, fork guard, checks out base.ref, paginated fetch,
    # fail-closed allowlist policy, and --classify-only docs check
    assert "github.event.pull_request.draft == false" in classify_block
    assert fork_guard in classify_block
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

    # auto-approve-merge job: depends on classify, gated on eligible == 'true' and fork guard,
    # read-only GITHUB_TOKEN with writes via a SHA-pinned GitHub App token, no checkout,
    # and slurped review pagination
    assert "needs: classify" in merge_block
    assert "needs.classify.outputs.eligible == 'true'" in merge_block
    assert fork_guard in merge_block
    _assert_app_token_contract(merge_block)
    assert "actions/checkout" not in merge_block
    assert "github-actions[bot]" not in merge_block
    assert "BOT_LOGIN: ${{ steps.app-token.outputs.app-slug }}[bot]" in merge_block
    assert (
        'jq --arg bot_login "${BOT_LOGIN}" --arg head_sha "${HEAD_SHA}"' in merge_block
    )
    assert "select(.user.login == $bot_login" in merge_block
    assert "gh api --paginate --slurp" in merge_block
    assert "/reviews?per_page=100" in merge_block
    assert "(add // [])[]" in merge_block
    assert "gh pr review" in merge_block
    assert "--approve" in merge_block
    assert "gh pr merge" in merge_block
    assert "--auto --squash" in merge_block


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

    # build job must gate workflow_run on successful non-PR main runs from this repo
    assert "github.event.workflow_run.conclusion == 'success'" in build_block
    assert "github.event.workflow_run.event != 'pull_request'" in build_block
    assert "github.event.workflow_run.head_branch == 'main'" in build_block
    assert (
        "github.event.workflow_run.head_repository.full_name == github.repository"
        in build_block
    )

    # build job must declare least-privilege job-scoped permissions for attestation and artifact download
    build_perm_match = re.search(
        r"^    permissions:\n((?:      [^\n]+\n)+)", build_block, flags=re.MULTILINE
    )
    assert build_perm_match is not None
    build_perm_block = build_perm_match.group(1)
    assert "actions: read" in build_perm_block
    assert "contents: read" in build_perm_block
    assert "attestations: write" in build_perm_block
    assert "id-token: write" in build_perm_block
    assert "contents: write" not in build_perm_block
    assert "pages: write" not in build_perm_block
    assert "actions: write" not in build_perm_block

    # workflow_run path checks upstream artifacts, downloads static-site and compiled-paper via SHA-pinned action, and verifies checksums
    assert "outputs:\n      should_deploy:" in build_block
    assert "- name: Check Upstream CI Artifacts\n" in build_block
    assert "id: check-artifacts\n" in build_block
    assert 'select(.name == "static-site" and .expired == false)' in build_block
    assert 'select(.name == "compiled-paper" and .expired == false)' in build_block
    assert 'echo "has_artifacts=false" >> "$GITHUB_OUTPUT"' in build_block
    assert "GITHUB_STEP_SUMMARY" in build_block
    assert (
        len(re.findall(r"uses: actions/download-artifact@[0-9a-f]{40}", build_block))
        == 2
    )
    assert (
        "if: github.event_name == 'workflow_run' && steps.check-artifacts.outputs.has_artifacts == 'true'"
        in build_block
    )
    assert "name: static-site" in build_block
    assert "name: compiled-paper" in build_block
    assert "run-id: ${{ github.event.workflow_run.id }}" in build_block
    assert "sha256sum -c main.pdf.sha256" in build_block
    assert "sha256sum -c --quiet ../site.sha256" in build_block
    assert "cp artifacts/compiled-paper/main.pdf _site/main.pdf" in build_block

    # Native fallback build steps must be gated strictly on workflow_dispatch (never run on workflow_run)
    for step_pattern in (
        r"- name: Setup Node\.js\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Build and Check Static Site\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Setup Python\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Generate Publication-Mode Telemetry Macros\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Build Compiled LaTeX Paper\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Verify LaTeX Logs and Bundle main\.pdf\n        if: github\.event_name == 'workflow_dispatch'",
    ):
        assert re.search(step_pattern, build_block) is not None
    assert "uses: ./.github/actions/setup-node" in build_block
    assert "uses: ./.github/actions/setup-python" in build_block
    assert "ingest_cert.py --publication-mode" in build_block
    assert re.search(r"uses: xu-cheng/latex-action@[0-9a-f]{40}", build_block)

    # Publication-mode macros must be built before LaTeX compilation
    ingest_idx = build_block.index("ingest_cert.py --publication-mode")
    latex_idx = build_block.index("uses: xu-cheng/latex-action@")
    assert ingest_idx < latex_idx

    # SHA256SUMS step must run after assembling/bundling main.pdf and before uploading Pages artifact
    assemble_idx = build_block.index(
        "cp artifacts/compiled-paper/main.pdf _site/main.pdf"
    )
    copy_pdf_idx = build_block.index("cp ualbf-project/paper/main.pdf _site/main.pdf")
    checksum_idx = build_block.index("SHA256SUMS")
    upload_idx = build_block.index("actions/upload-pages-artifact@")
    assert assemble_idx < copy_pdf_idx < checksum_idx < upload_idx

    # Deterministic sorted checksum generation excluding SHA256SUMS itself
    assert "LC_ALL=C sort" in build_block
    assert "! -path './SHA256SUMS'" in build_block
    assert "sha256sum" in build_block
    assert "> SHA256SUMS" in build_block

    # SHA-pinned provenance attestation gated on non-PR events and available artifacts
    attest_match = re.search(
        r"- name:[^\n]*Attest[^\n]*\n"
        r"        if: github\.event_name != 'pull_request'[^\n]*\n"
        r"        uses: actions/attest-build-provenance@[0-9a-f]{40}",
        build_block,
    )
    assert attest_match is not None
    attest_block = build_block[attest_match.start() : upload_idx]
    assert "_site/main.pdf" in attest_block
    assert "_site/data/verified-manifests.json" in attest_block
    assert "_site/SHA256SUMS" in attest_block

    # deploy job preserves existing behavior with least-privilege permissions and skips cleanly when no artifacts exist
    assert "needs: build" in deploy_block
    assert "needs.build.outputs.should_deploy == 'true'" in deploy_block
    assert "github.event.workflow_run.conclusion == 'success'" in deploy_block
    assert (
        "github.event.workflow_run.head_repository.full_name == github.repository"
        in deploy_block
    )
    assert "pages: write" in deploy_block
    assert "id-token: write" in deploy_block
    assert "contents: write" not in deploy_block
    assert "actions/deploy-pages@" in deploy_block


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

    # detect-changes outputs core, python, paper, frontend_static, frontend_full
    detect_idx = content.index("\n  detect-changes:\n")
    lint_idx = content.index("\n  lint:\n")
    lean_idx = content.index("\n  lean:\n")
    fe_static_idx = content.index("\n  frontend-static:\n")
    fe_full_idx = content.index("\n  frontend-full:\n")
    py_idx = content.index("\n  python:\n")
    paper_idx = content.index("\n  paper:\n")
    gate_idx = content.index("\n  ci-gate:\n")
    attest_idx = content.index("\n  attest-paper:\n")
    assert (
        detect_idx
        < lint_idx
        < lean_idx
        < fe_static_idx
        < fe_full_idx
        < py_idx
        < paper_idx
        < gate_idx
        < attest_idx
    )

    detect_block = content[detect_idx:lint_idx]
    for output_name in (
        "core",
        "python",
        "paper",
        "frontend_static",
        "frontend_full",
    ):
        assert (
            f"{output_name}: ${{{{ steps.changes.outputs.{output_name} }}}}"
            in detect_block
        )
    assert "site_lockfile_without_flake" not in detect_block
    assert "contents: read" in detect_block
    assert "pull-requests: read" in detect_block
    assert "write" not in detect_block
    assert "if: github.event_name == 'pull_request'" in detect_block
    assert "ref: ${{ github.event.pull_request.base.ref }}" in detect_block
    assert "if: github.event_name == 'push'" in detect_block
    assert "fetch-depth: 0" in detect_block
    assert "PUSH_BEFORE: ${{ github.event.before }}" in detect_block
    assert "PUSH_SHA: ${{ github.sha }}" in detect_block
    assert "PUSH_FORCED: ${{ github.event.forced }}" in detect_block
    assert "classify_ci_paths.py" in detect_block
    assert "enable_full_verification" in detect_block

    # lint job runs unconditionally after detect-changes with native setup-python and absorbs readme-lint
    lint_block = content[lint_idx:lean_idx]
    assert "needs: [detect-changes]" in lint_block
    assert "permissions:" not in lint_block
    assert "uses: ./.github/actions/setup-python" in lint_block
    for expected_check in (
        "check_action_pins.py",
        "shellcheck ualbf-project/scripts/*.sh",
        "actionlint",
        "yamllint",
        "scripts/check_literals.py",
        "ruff format --check .",
        "ruff check .",
        "mypy .",
        "scripts/validate_paper.py",
        "scripts/check_readme_humanization.py",
        "check_lean_fmt.sh",
        "markdownlint-cli2",
        "node scripts/capture-readme-assets.ts --check-svg-only",
    ):
        assert expected_check in lint_block

    # lean job runs when core == 'true' || paper == 'true' and enforces strict Lean 4 gates
    lean_block = content[lean_idx:fe_static_idx]
    assert (
        "if: needs.detect-changes.outputs.core == 'true' || "
        "needs.detect-changes.outputs.paper == 'true'"
    ) in lean_block
    assert "uses: ./.github/actions/setup-lean" in lean_block
    assert "lake build NumberTheory Quasiperfect QuasiperfectCerts Search" in lean_block
    assert "lake build export-manifest" in lean_block
    assert "lake exe export-manifest" in lean_block

    # frontend-static runs Biome, typecheck, Astro build, static checks, and uploads static-site on non-PR
    fe_static_block = content[fe_static_idx:fe_full_idx]
    assert (
        "if: needs.detect-changes.outputs.frontend_static == 'true' || "
        "needs.detect-changes.outputs.frontend_full == 'true'"
    ) in fe_static_block
    assert "uses: ./.github/actions/setup-node" in fe_static_block
    assert "node scripts/capture-readme-assets.ts --check-svg-only" in fe_static_block
    assert "tool: biome@2.5.0" in fe_static_block
    assert "npm run lint" in fe_static_block
    assert "npm run typecheck" in fe_static_block
    assert "npm run build" in fe_static_block
    assert "npm run check" in fe_static_block
    assert "npm run check:static" in fe_static_block
    assert "if: github.event_name != 'pull_request'" in fe_static_block
    assert "LC_ALL=C sort -z" in fe_static_block
    assert "../site.sha256" in fe_static_block
    assert "name: static-site" in fe_static_block

    # frontend-full runs Playwright WCAG and Lighthouse CI when frontend_full == 'true'
    fe_full_block = content[fe_full_idx:py_idx]
    assert "needs: [detect-changes, lean, frontend-static]" in fe_full_block
    assert "if: needs.detect-changes.outputs.frontend_full == 'true'" in fe_full_block
    assert "uses: ./.github/actions/setup-node" in fe_full_block
    assert "tool: biome@2.5.0" in fe_full_block
    assert "npm run test:a11y" in fe_full_block
    assert "npm run test:lighthouse" in fe_full_block

    # python job uses setup-python + build-time lean-manifest
    py_block = content[py_idx:paper_idx]
    assert "needs: [detect-changes, lean]" in py_block
    assert "if: needs.detect-changes.outputs.python == 'true'" in py_block
    assert "uses: ./.github/actions/setup-python" in py_block
    assert "make check-python SKIP_LITERALS_CHECK=1 SKIP_STATIC_LINTERS=1" in py_block

    # paper job runs check-paper + latex-action + parse_latex_log.py and uploads compiled-paper
    paper_block = content[paper_idx:gate_idx]
    assert "needs: [detect-changes, lean]" in paper_block
    assert "if: needs.detect-changes.outputs.paper == 'true'" in paper_block
    assert "uses: ./.github/actions/setup-python" in paper_block
    assert "make check-paper" in paper_block
    assert re.search(r"uses: xu-cheng/latex-action@[0-9a-f]{40}", paper_block)
    assert "parse_latex_log.py" in paper_block
    assert "sha256sum main.pdf > main.pdf.sha256" in paper_block
    assert "name: compiled-paper" in paper_block


def test_ci_workflow_paper_checksums_and_provenance() -> None:
    """Verify ci.yml computes main.pdf.sha256 in read-only paper job and attests in attest-paper."""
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

    paper_idx = content.index("\n  paper:\n")
    gate_idx = content.index("\n  ci-gate:\n")
    attest_idx = content.index("\n  attest-paper:\n")
    assert paper_idx < gate_idx < attest_idx
    paper_block = content[paper_idx:gate_idx]
    attest_block = content[attest_idx:]

    # paper remains read-only and computes + uploads main.pdf and main.pdf.sha256
    assert "permissions:" not in paper_block
    assert "write" not in paper_block
    assert "sha256sum main.pdf > main.pdf.sha256" in paper_block
    assert "name: compiled-paper" in paper_block
    assert "main.pdf" in paper_block
    assert "main.pdf.sha256" in paper_block

    # attest-paper depends on paper, skips pull requests, and has least-privilege permissions
    assert "needs: [paper]" in attest_block
    assert "if: github.event_name != 'pull_request'" in attest_block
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

    # attest-paper avoids checkout, downloads compiled-paper, verifies checksum, and attests main.pdf
    assert "actions/checkout" not in attest_block
    assert re.search(r"uses: actions/download-artifact@[0-9a-f]{40}", attest_block)
    assert "name: compiled-paper" in attest_block
    assert "sha256sum -c main.pdf.sha256" in attest_block
    assert re.search(
        r"uses: actions/attest-build-provenance@[0-9a-f]{40}", attest_block
    )
    assert "subject-path: main.pdf" in attest_block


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
    attest_idx = content.index("\n  attest-paper:\n")
    assert paper_idx < gate_idx < attest_idx
    gate_block = content[gate_idx:attest_idx]

    assert "    name: Verification Gate\n" in gate_block
    assert "    runs-on: ubuntu-latest\n" in gate_block
    assert "    if: always()\n" in gate_block
    assert "actions/checkout" not in gate_block
    assert "permissions:" not in gate_block
    assert "write" not in gate_block

    # ci-gate must depend on all 7 upstream verification jobs
    expected_needs = [
        "detect-changes",
        "lint",
        "lean",
        "python",
        "paper",
        "frontend-static",
        "frontend-full",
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
        "python",
        "paper",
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
            "LEAN_RESULT": "success",
            "PYTHON_RESULT": "success",
            "PAPER_RESULT": "success",
            "FRONTEND_STATIC_RESULT": "success",
            "FRONTEND_FULL_RESULT": "success",
            "OUT_CORE": "true",
            "OUT_PYTHON": "true",
            "OUT_PAPER": "true",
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

    # 2. Docs-only PR: all 5 optional flags false, optional jobs skipped
    docs_only = {
        "OUT_CORE": "false",
        "OUT_PYTHON": "false",
        "OUT_PAPER": "false",
        "OUT_FRONTEND_STATIC": "false",
        "OUT_FRONTEND_FULL": "false",
        "LEAN_RESULT": "skipped",
        "PYTHON_RESULT": "skipped",
        "PAPER_RESULT": "skipped",
        "FRONTEND_STATIC_RESULT": "skipped",
        "FRONTEND_FULL_RESULT": "skipped",
    }
    assert run_gate(docs_only).returncode == 0

    # 3. Paper-only PR: lean + paper + python succeed, frontend skipped
    assert (
        run_gate(
            {
                **docs_only,
                "OUT_PAPER": "true",
                "OUT_PYTHON": "true",
                "LEAN_RESULT": "success",
                "PAPER_RESULT": "success",
                "PYTHON_RESULT": "success",
            }
        ).returncode
        == 0
    )

    # 4. Core/Lean PR: lean + python + paper + frontend-static succeed, frontend-full skipped
    assert (
        run_gate(
            {
                **docs_only,
                "OUT_CORE": "true",
                "OUT_PYTHON": "true",
                "OUT_PAPER": "true",
                "OUT_FRONTEND_STATIC": "true",
                "LEAN_RESULT": "success",
                "PYTHON_RESULT": "success",
                "PAPER_RESULT": "success",
                "FRONTEND_STATIC_RESULT": "success",
            }
        ).returncode
        == 0
    )

    # 5. Fail if detect-changes fails
    assert (
        run_gate(
            {
                **docs_only,
                "DETECT_CHANGES_RESULT": "failure",
                "OUT_CORE": "",
                "OUT_PYTHON": "",
                "OUT_PAPER": "",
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
    assert run_gate({"LEAN_RESULT": "failure"}).returncode != 0
    assert run_gate({"FRONTEND_STATIC_RESULT": "cancelled"}).returncode != 0
    assert run_gate({"FRONTEND_FULL_RESULT": "cancelled"}).returncode != 0
    assert (
        run_gate({**docs_only, "FRONTEND_STATIC_RESULT": "cancelled"}).returncode != 0
    )
    assert run_gate({**docs_only, "FRONTEND_FULL_RESULT": "cancelled"}).returncode != 0

    # 8. Fail if an enabled pipeline job is unexpectedly skipped or missing (empty)
    assert run_gate({"LEAN_RESULT": "skipped"}).returncode != 0
    assert run_gate({"LEAN_RESULT": ""}).returncode != 0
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
                "LEAN_RESULT": "skipped",
                "PAPER_RESULT": "success",
            }
        ).returncode
        != 0
    )


def _load_workflow_yaml(workflow_path: Path) -> dict[Any, Any]:
    """Parse a GitHub Actions workflow YAML file and assert it is a mapping."""
    loaded = yaml.safe_load(workflow_path.read_text(encoding="utf-8"))
    assert isinstance(loaded, dict), f"Expected mapping in {workflow_path}"
    return loaded


def _resolve_pr_concurrency_group(
    workflow_name: str, group_expr: str, pr_number: int
) -> str:
    """Resolve a PR workflow's top-level concurrency.group expression for a PR number."""
    resolved = group_expr.replace("${{ github.workflow }}", workflow_name)
    resolved = resolved.replace(
        "${{ github.event.pull_request.number }}", str(pr_number)
    )
    resolved = resolved.replace(
        "${{ github.event.pull_request.number || github.run_id }}", str(pr_number)
    )
    resolved = resolved.replace(
        "${{ github.event_name == 'pull_request' && format('pr-{0}', github.event.pull_request.number) || github.run_id }}",
        f"pr-{pr_number}",
    )
    assert "${{" not in resolved, (
        f"Unrecognized concurrency.group expression cannot be resolved: {group_expr!r}"
    )
    return resolved


def test_closed_pr_cancellation_workflows_match_target_concurrency_and_guardrails() -> (
    None
):
    """Verify zero-runner closed-PR cancellation workflows stay synchronized with ci.yml and auto-merge.yml."""
    repo_root = Path(__file__).resolve().parents[2]
    workflows_dir = repo_root / ".github" / "workflows"

    pairs = [
        ("ci.yml", "cancel-closed-pr-ci.yml"),
        ("auto-merge.yml", "cancel-closed-pr-auto-merge.yml"),
    ]

    for target_filename, cancel_filename in pairs:
        target_path = workflows_dir / target_filename
        cancel_path = workflows_dir / cancel_filename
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
        on_block = cancel_data.get("on", cancel_data.get(True))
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
        expected_pr_group = _resolve_pr_concurrency_group(
            target_name, target_group, sample_pr
        )
        actual_pr_group = _resolve_pr_concurrency_group(
            str(cancel_data.get("name", "")), cancel_group, sample_pr
        )
        assert actual_pr_group == expected_pr_group, (
            f"{cancel_filename} PR concurrency group {actual_pr_group!r} does not match "
            f"{target_filename} PR concurrency group {expected_pr_group!r}"
        )

        # Single minimal job with if: false, runs-on: ubuntu-latest, explicit timeout-minutes,
        # no job-level concurrency/permissions, and zero third-party `uses:` actions
        jobs = cancel_data.get("jobs")
        assert isinstance(jobs, dict) and len(jobs) == 1, (
            f"{cancel_filename}: must define exactly one job"
        )
        (job,) = jobs.values()
        assert isinstance(job, dict)
        job_if = job.get("if")
        assert job_if is False or (
            isinstance(job_if, str) and job_if.startswith("false && ")
        ), f"{cancel_filename}: job must be unconditionally false, got {job_if!r}"
        assert job.get("runs-on") == "ubuntu-latest"
        timeout = job.get("timeout-minutes")
        assert isinstance(timeout, int) and timeout > 0, (
            f"{cancel_filename}: job must set explicit positive timeout-minutes"
        )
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
