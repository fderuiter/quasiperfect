"""Contract tests for GitHub Actions workflow security, checksums, and provenance."""

import re
from pathlib import Path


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
    assert "ref: ${{ github.event.pull_request.base.ref }}" in classify_block
    assert "gh api --paginate" in classify_block
    assert "gh pr view" not in classify_block
    assert "auto_merge_policy.py pr_files.txt" in classify_block
    assert "validate_docs.py --classify-only pr_files.txt" in classify_block
    assert "git fetch" not in classify_block
    assert "is_core_file()" not in classify_block

    # auto-approve-merge job: depends on classify, gated on eligible == 'true' and fork guard,
    # write permissions, no checkout, and slurped review pagination
    assert "needs: classify" in merge_block
    assert "needs.classify.outputs.eligible == 'true'" in merge_block
    assert fork_guard in merge_block
    assert "contents: write" in merge_block
    assert "pull-requests: write" in merge_block
    assert "actions/checkout" not in merge_block
    assert "gh api --paginate --slurp" in merge_block
    assert "/reviews?per_page=100" in merge_block
    assert re.search(r"--jq[^\n]*\badd\b", merge_block) is not None
    assert "gh pr review" in merge_block
    assert "--approve" in merge_block
    assert "gh pr merge" in merge_block
    assert "--auto --squash" in merge_block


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

    # build job must gate workflow_run on successful non-PR main runs
    assert "github.event.workflow_run.conclusion == 'success'" in build_block
    assert "github.event.workflow_run.event != 'pull_request'" in build_block
    assert "github.event.workflow_run.head_branch == 'main'" in build_block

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

    # workflow_run path downloads static-site and compiled-paper via SHA-pinned action and verifies checksums
    assert (
        len(re.findall(r"uses: actions/download-artifact@[0-9a-f]{40}", build_block))
        == 2
    )
    assert "name: static-site" in build_block
    assert "name: compiled-paper" in build_block
    assert "run-id: ${{ github.event.workflow_run.id }}" in build_block
    assert "sha256sum -c main.pdf.sha256" in build_block
    assert "sha256sum -c --quiet ../site.sha256" in build_block
    assert "cp artifacts/compiled-paper/main.pdf _site/main.pdf" in build_block

    # Nix build steps must be gated strictly on workflow_dispatch (never run on workflow_run)
    for step_pattern in (
        r"- name: Setup Nix & Cache\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Build and Check Static Site \(Nix\)\n        if: github\.event_name == 'workflow_dispatch'",
        r"- name: Build Compiled LaTeX Paper and Bundle main\.pdf\n        if: github\.event_name == 'workflow_dispatch'",
    ):
        assert re.search(step_pattern, build_block) is not None

    # SHA256SUMS step must run after assembling/bundling main.pdf and before uploading Pages artifact
    assemble_idx = build_block.index(
        "cp artifacts/compiled-paper/main.pdf _site/main.pdf"
    )
    copy_pdf_idx = build_block.index('cp "$PAPER_OUT/main.pdf" _site/main.pdf')
    checksum_idx = build_block.index("SHA256SUMS")
    upload_idx = build_block.index("actions/upload-pages-artifact@")
    assert assemble_idx < copy_pdf_idx < checksum_idx < upload_idx

    # Deterministic sorted checksum generation excluding SHA256SUMS itself
    assert "LC_ALL=C sort" in build_block
    assert "! -path './SHA256SUMS'" in build_block
    assert "sha256sum" in build_block
    assert "> SHA256SUMS" in build_block

    # SHA-pinned provenance attestation gated on non-PR events
    attest_match = re.search(
        r"- name:[^\n]*Attest[^\n]*\n"
        r"        if: github\.event_name != 'pull_request'\n"
        r"        uses: actions/attest-build-provenance@[0-9a-f]{40}",
        build_block,
    )
    assert attest_match is not None
    attest_block = build_block[attest_match.start() : upload_idx]
    assert "_site/main.pdf" in attest_block
    assert "_site/data/verified-manifests.json" in attest_block
    assert "_site/SHA256SUMS" in attest_block

    # deploy job preserves existing behavior with least-privilege permissions
    assert "needs: build" in deploy_block
    assert "github.event.workflow_run.conclusion == 'success'" in deploy_block
    assert "pages: write" in deploy_block
    assert "id-token: write" in deploy_block
    assert "contents: write" not in deploy_block
    assert "actions/deploy-pages@" in deploy_block


def test_ci_workflow_decoupled_linters_caches_gating_and_static_site() -> None:
    """Verify ci.yml Stage 1 linters, consolidated devshell caches, fail-closed gating, and static-site upload."""
    repo_root = Path(__file__).resolve().parents[2]
    workflow_path = repo_root / ".github" / "workflows" / "ci.yml"
    content = workflow_path.read_text(encoding="utf-8")

    # Cache role consolidation: no verify-and-build, only core-gating, devshell, and frontend
    assert "cache-role: verify-and-build" not in content
    cache_roles = set(re.findall(r"cache-role:\s*([A-Za-z0-9_-]+)", content))
    assert cache_roles == {"core-gating", "devshell", "frontend"}

    # Every devshell job uses gc-max-store-size-linux: 4G
    devshell_matches = re.findall(
        r"cache-role: devshell\n\s+gc-max-store-size-linux:\s*([0-9]+G)", content
    )
    assert len(devshell_matches) == 6
    assert set(devshell_matches) == {"4G"}

    # detect-changes outputs core, python, paper, frontend, and site_lockfile_without_flake
    detect_idx = content.index("\n  detect-changes:\n")
    linters_idx = content.index("\n  verify-static-linters:\n")
    core_idx = content.index("\n  core-gating:\n")
    assert detect_idx < linters_idx < core_idx
    detect_block = content[detect_idx:linters_idx]
    for output_name in (
        "core",
        "python",
        "paper",
        "frontend",
        "site_lockfile_without_flake",
    ):
        assert (
            f"{output_name}: ${{{{ steps.changes.outputs.{output_name} }}}}"
            in detect_block
        )
    assert "contents: read" in detect_block
    assert "pull-requests: read" in detect_block
    assert "write" not in detect_block
    assert "if: github.event_name == 'pull_request'" in detect_block
    assert "ref: ${{ github.event.pull_request.base.ref }}" in detect_block
    assert "classify_ci_paths.py" in detect_block
    assert 'case "$file" in' not in detect_block
    assert "enable_full_verification" in detect_block

    # verify-static-linters runs in Stage 1 unconditionally after detect-changes (not build-verification-lib)
    linters_block = content[linters_idx:core_idx]
    assert "needs: [detect-changes]" in linters_block
    assert "build-verification-lib" not in linters_block
    assert "permissions:" not in linters_block
    assert "cache-role: devshell" in linters_block
    for expected_check in (
        "check_action_pins.py",
        "site_lockfile_without_flake == 'true'",
        "shellcheck ualbf-project/scripts/*.sh",
        "actionlint",
        "yamllint",
        "ruff format --check .",
        "ruff check .",
        "mypy .",
        "scripts/validate_docs.py --check-specs",
        "scripts/validate_tuning_guide.py",
    ):
        assert expected_check in linters_block

    # Stage 1/2 job gating conditions
    build_lib_idx = content.index("\n  build-verification-lib:\n")
    rust_qual_idx = content.index("\n  verify-rust-quality:\n")
    rust_rel_idx = content.index("\n  verify-rust-release-tests:\n")
    py_idx = content.index("\n  verify-python:\n")
    paper_idx = content.index("\n  verify-paper-sync:\n")
    fe_idx = content.index("\n  verify-frontend:\n")
    assert (
        core_idx
        < build_lib_idx
        < rust_qual_idx
        < rust_rel_idx
        < py_idx
        < paper_idx
        < fe_idx
    )

    assert (
        "needs.detect-changes.outputs.core == 'true'" in content[core_idx:build_lib_idx]
    )
    assert (
        "needs.detect-changes.outputs.python == 'true'"
        in content[build_lib_idx:rust_qual_idx]
    )
    assert (
        "if: needs.detect-changes.outputs.core == 'true'"
        in content[rust_qual_idx:rust_rel_idx]
    )
    assert (
        "if: needs.detect-changes.outputs.core == 'true'"
        in content[rust_rel_idx:py_idx]
    )
    assert (
        "if: needs.detect-changes.outputs.python == 'true'" in content[py_idx:paper_idx]
    )
    assert "SKIP_STATIC_LINTERS=1" in content[py_idx:paper_idx]
    assert (
        "if: needs.detect-changes.outputs.paper == 'true'" in content[paper_idx:fe_idx]
    )

    # verify-frontend packages and uploads static-site with deterministic site.sha256 on non-PR events
    fe_block = content[fe_idx:]
    assert "if: needs.detect-changes.outputs.frontend == 'true'" in fe_block
    assert "if: github.event_name != 'pull_request'" in fe_block
    assert "LC_ALL=C sort -z" in fe_block
    assert "../site.sha256" in fe_block
    assert "name: static-site" in fe_block


def test_ci_workflow_paper_checksums_and_provenance() -> None:
    """Verify ci.yml computes main.pdf.sha256 in read-only core-gating and attests in attest-paper."""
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

    core_idx = content.index("\n  core-gating:\n")
    attest_idx = content.index("\n  attest-paper:\n")
    build_lib_idx = content.index("\n  build-verification-lib:\n")
    assert core_idx < attest_idx < build_lib_idx
    core_block = content[core_idx:attest_idx]
    attest_block = content[attest_idx:build_lib_idx]

    # core-gating remains read-only and computes + uploads main.pdf and main.pdf.sha256
    assert "permissions:" not in core_block
    assert "write" not in core_block
    assert "sha256sum main.pdf > main.pdf.sha256" in core_block
    assert "name: compiled-paper" in core_block
    assert "main.pdf" in core_block
    assert "main.pdf.sha256" in core_block

    # attest-paper depends on core-gating, skips pull requests, and has least-privilege permissions
    assert "needs: [core-gating]" in attest_block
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
