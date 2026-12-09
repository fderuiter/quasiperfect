"""Contract tests for GitHub Actions workflow security, checksums, and provenance."""

import re
import subprocess
import textwrap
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

    # detect-changes remains fail-closed on non-PR events (including merge_group)
    detect_idx = content.index("\n  detect-changes:\n")
    linters_idx = content.index("\n  verify-static-linters:\n")
    detect_block = content[detect_idx:linters_idx]
    assert 'if [ "${EVENT_NAME}" != "pull_request" ]; then' in detect_block
    assert "enable_full_verification" in detect_block

    # ci-gate job exists after verify-frontend, named Verification Gate, read-only, no checkout
    fe_idx = content.index("\n  verify-frontend:\n")
    gate_idx = content.index("\n  ci-gate:\n")
    assert fe_idx < gate_idx
    gate_block = content[gate_idx:]

    assert "    name: Verification Gate\n" in gate_block
    assert "    runs-on: ubuntu-latest\n" in gate_block
    assert "    if: always()\n" in gate_block
    assert "actions/checkout" not in gate_block
    assert "permissions:" not in gate_block
    assert "write" not in gate_block

    # ci-gate must depend on all 9 upstream verification jobs
    expected_needs = [
        "detect-changes",
        "verify-static-linters",
        "core-gating",
        "build-verification-lib",
        "verify-rust-quality",
        "verify-rust-release-tests",
        "verify-python",
        "verify-paper-sync",
        "verify-frontend",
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
    for output_name in ("core", "python", "paper", "frontend"):
        assert f"${{{{ needs.detect-changes.outputs.{output_name} }}}}" in gate_block

    # Behavioral verification of the embedded fail-closed bash script
    script = _extract_ci_gate_script(gate_block)

    def run_gate(overrides: dict[str, str]) -> subprocess.CompletedProcess[str]:
        base_env = {
            "PATH": "/usr/bin:/bin",
            "DETECT_CHANGES_RESULT": "success",
            "VERIFY_STATIC_LINTERS_RESULT": "success",
            "CORE_GATING_RESULT": "success",
            "BUILD_VERIFICATION_LIB_RESULT": "success",
            "VERIFY_RUST_QUALITY_RESULT": "success",
            "VERIFY_RUST_RELEASE_TESTS_RESULT": "success",
            "VERIFY_PYTHON_RESULT": "success",
            "VERIFY_PAPER_SYNC_RESULT": "success",
            "VERIFY_FRONTEND_RESULT": "success",
            "OUT_CORE": "true",
            "OUT_PYTHON": "true",
            "OUT_PAPER": "true",
            "OUT_FRONTEND": "true",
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

    # 2. Docs-only PR: all 4 optional flags false, optional jobs skipped
    docs_only = {
        "OUT_CORE": "false",
        "OUT_PYTHON": "false",
        "OUT_PAPER": "false",
        "OUT_FRONTEND": "false",
        "CORE_GATING_RESULT": "skipped",
        "BUILD_VERIFICATION_LIB_RESULT": "skipped",
        "VERIFY_RUST_QUALITY_RESULT": "skipped",
        "VERIFY_RUST_RELEASE_TESTS_RESULT": "skipped",
        "VERIFY_PYTHON_RESULT": "skipped",
        "VERIFY_PAPER_SYNC_RESULT": "skipped",
        "VERIFY_FRONTEND_RESULT": "skipped",
    }
    assert run_gate(docs_only).returncode == 0

    # 3. Fail if detect-changes fails
    assert (
        run_gate(
            {
                **docs_only,
                "DETECT_CHANGES_RESULT": "failure",
                "OUT_CORE": "",
                "OUT_PYTHON": "",
                "OUT_PAPER": "",
                "OUT_FRONTEND": "",
            }
        ).returncode
        != 0
    )

    # 4. Fail if verify-static-linters fails or is skipped
    assert run_gate({"VERIFY_STATIC_LINTERS_RESULT": "failure"}).returncode != 0
    assert run_gate({"VERIFY_STATIC_LINTERS_RESULT": "skipped"}).returncode != 0

    # 5. Fail if any upstream job fails or is cancelled
    assert run_gate({"VERIFY_RUST_QUALITY_RESULT": "failure"}).returncode != 0
    assert run_gate({"VERIFY_FRONTEND_RESULT": "cancelled"}).returncode != 0
    assert (
        run_gate({**docs_only, "VERIFY_FRONTEND_RESULT": "cancelled"}).returncode != 0
    )

    # 6. Fail if an enabled pipeline job is unexpectedly skipped
    assert run_gate({"VERIFY_RUST_QUALITY_RESULT": "skipped"}).returncode != 0
    assert run_gate({"VERIFY_PYTHON_RESULT": "skipped"}).returncode != 0
    assert (
        run_gate(
            {
                **docs_only,
                "OUT_PAPER": "true",
                "VERIFY_PAPER_SYNC_RESULT": "success",
                "BUILD_VERIFICATION_LIB_RESULT": "success",
                "CORE_GATING_RESULT": "skipped",
            }
        ).returncode
        != 0
    )
    assert (
        run_gate(
            {
                **docs_only,
                "OUT_PYTHON": "true",
                "VERIFY_PYTHON_RESULT": "success",
                "BUILD_VERIFICATION_LIB_RESULT": "skipped",
            }
        ).returncode
        != 0
    )
