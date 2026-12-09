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
    """Verify pages.yml generates deterministic SHA256SUMS and SLSA provenance with least privilege."""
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

    build_idx = content.index("\n  build:\n")
    deploy_idx = content.index("\n  deploy:\n")
    assert build_idx < deploy_idx
    build_block = content[build_idx:deploy_idx]
    deploy_block = content[deploy_idx:]

    # build job must declare least-privilege job-scoped permissions for attestation
    build_perm_match = re.search(
        r"^    permissions:\n((?:      [^\n]+\n)+)", build_block, flags=re.MULTILINE
    )
    assert build_perm_match is not None
    build_perm_block = build_perm_match.group(1)
    assert "contents: read" in build_perm_block
    assert "attestations: write" in build_perm_block
    assert "id-token: write" in build_perm_block
    assert "contents: write" not in build_perm_block
    assert "pages: write" not in build_perm_block

    # SHA256SUMS step must run after bundling main.pdf and before uploading Pages artifact
    copy_pdf_idx = build_block.index('cp "$PAPER_OUT/main.pdf" _site/main.pdf')
    checksum_idx = build_block.index("SHA256SUMS")
    upload_idx = build_block.index("actions/upload-pages-artifact@")
    assert copy_pdf_idx < checksum_idx < upload_idx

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

    # deploy job preserves existing behavior
    assert "needs: build" in deploy_block
    assert "pages: write" in deploy_block
    assert "id-token: write" in deploy_block
    assert "actions/deploy-pages@" in deploy_block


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
