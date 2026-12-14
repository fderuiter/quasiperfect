#!/usr/bin/env python3
"""
Declarative, fail-closed CI path classifier for GitHub Actions `detect-changes`.

Maps repository-relative changed file paths to the four optional CI pipeline
gates (`core`, `python`, `paper`, `frontend`) using an ordered table of exact
paths, directory prefixes, single-directory suffixes, and extension suffixes
(never cross-directory `*` globs).

Any empty file list, invalid/traversal path, or unrecognized path fails closed
with all four pipelines enabled (`core=true`, `python=true`, `paper=true`,
`frontend=true`). Uses only the Python standard library and `manifest_util`.
"""

import argparse
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

_PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(_PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(_PROJECT_ROOT))

import manifest_util  # noqa: E402


@dataclass(frozen=True)
class PipelineFlags:
    """Boolean gate flags for the five optional CI pipelines."""

    core: bool = False
    python: bool = False
    paper: bool = False
    frontend_static: bool = False
    frontend_full: bool = False

    def __or__(self, other: "PipelineFlags") -> "PipelineFlags":
        return PipelineFlags(
            core=self.core or other.core,
            python=self.python or other.python,
            paper=self.paper or other.paper,
            frontend_static=self.frontend_static or other.frontend_static,
            frontend_full=self.frontend_full or other.frontend_full,
        )


FULL_FLAGS = PipelineFlags(
    core=True, python=True, paper=True, frontend_static=True, frontend_full=True
)
NONE_FLAGS = PipelineFlags(
    core=False, python=False, paper=False, frontend_static=False, frontend_full=False
)
FRONTEND_ONLY_FLAGS = PipelineFlags(frontend_static=True, frontend_full=True)
CORE_PYTHON_PAPER_FRONTEND_STATIC_FLAGS = PipelineFlags(
    core=True, python=True, paper=True, frontend_static=True, frontend_full=False
)
CORE_PYTHON_PAPER_FLAGS = PipelineFlags(core=True, python=True, paper=True)
CORE_PYTHON_FLAGS = PipelineFlags(core=True, python=True)
PAPER_PYTHON_FLAGS = PipelineFlags(python=True, paper=True)
PYTHON_ONLY_FLAGS = PipelineFlags(python=True)


@dataclass(frozen=True)
class PathRule:
    """A single declarative routing rule in the ordered CI path table."""

    name: str
    flags: PipelineFlags
    exact: frozenset[str] = frozenset()
    prefixes: tuple[str, ...] = ()
    dir_suffixes: tuple[tuple[str, str], ...] = ()
    suffixes: tuple[str, ...] = ()

    def matches(self, normalized_path: str) -> bool:
        """Return True if `normalized_path` matches any selector in this rule."""
        if normalized_path in self.exact:
            return True

        for prefix in self.prefixes:
            if normalized_path.startswith(prefix) and len(normalized_path) > len(
                prefix
            ):
                return True

        for dir_prefix, suffix in self.dir_suffixes:
            if normalized_path.startswith(dir_prefix):
                remainder = normalized_path[len(dir_prefix) :]
                if (
                    remainder
                    and "/" not in remainder
                    and remainder.endswith(suffix)
                    and len(remainder) > len(suffix)
                ):
                    return True

        return any(
            normalized_path.endswith(suffix) and len(normalized_path) > len(suffix)
            for suffix in self.suffixes
        )


# Ordered declarative routing table. First matching rule wins.
# Exact matches and directory prefixes are placed ahead of the final `.md`
# suffix rule so core/frontend/paper directories are never shadowed.
ROUTING_RULES: tuple[PathRule, ...] = (
    PathRule(
        name="shared_full_pipeline",
        flags=FULL_FLAGS,
        exact=frozenset(
            {
                ".github/workflows/ci.yml",
                "ualbf-project/Makefile",
                "ualbf-project/scripts/classify_ci_paths.py",
                "ualbf-project/scripts/materialize_manifests.py",
                "ualbf-project/manifest_util.py",
            }
        ),
        prefixes=(".github/actions/",),
    ),
    PathRule(
        name="frontend_only",
        flags=FRONTEND_ONLY_FLAGS,
        exact=frozenset({".lighthouserc.json"}),
        prefixes=(
            "site/",
            "site-audit/",
        ),
    ),
    PathRule(
        name="lean_and_frontend_manifests",
        flags=CORE_PYTHON_PAPER_FRONTEND_STATIC_FLAGS,
        exact=frozenset(
            {
                "lakefile.toml",
                "lake-manifest.json",
                "lean-toolchain",
                "NumberTheory.lean",
                "Quasiperfect.lean",
                "QuasiperfectCerts.lean",
                "Search.lean",
                "ualbf-project/proof_manifest.json",
                "ualbf-project/bounds_manifest.json",
            }
        ),
        prefixes=(
            "NumberTheory/",
            "Quasiperfect/",
            "QuasiperfectCerts/",
            "Search/",
            "ualbf-project/lean4-proofs/",
        ),
    ),
    PathRule(
        name="rust_and_lean_core",
        flags=CORE_PYTHON_PAPER_FLAGS,
        exact=frozenset(
            {
                "ualbf-project/Cargo.toml",
                "ualbf-project/Cargo.lock",
                "ualbf-project/clippy.toml",
                "ualbf-project/rustfmt.toml",
                "ualbf-project/coverage_ratchet.json",
                "ualbf-project/profile.json",
            }
        ),
        prefixes=(
            "ualbf-project/rust-engine/",
            "ualbf-project/verification-lib/",
        ),
    ),
    PathRule(
        name="shared_non_frontend_manifests",
        flags=CORE_PYTHON_PAPER_FLAGS,
        exact=frozenset(
            {
                "docs_manifest.json",
                "env_manifest.json",
                "env_manifest.schema.json",
                "ualbf-project/schema_manifest.json",
                "ualbf-project/metadata_manifest.json",
            }
        ),
    ),
    PathRule(
        name="core_and_paper_python",
        flags=CORE_PYTHON_PAPER_FLAGS,
        exact=frozenset(
            {
                "ualbf-project/cert_util.py",
                "ualbf-project/cli_util.py",
                "ualbf-project/env_util.py",
                "ualbf-project/hash_util.py",
                "ualbf-project/matrix_utils.py",
                "ualbf-project/time_utils.py",
            }
        ),
        prefixes=("ualbf-project/cert_lib/",),
    ),
    PathRule(
        name="core_python_and_scripts",
        flags=CORE_PYTHON_FLAGS,
        exact=frozenset(
            {
                "ualbf-project/scripts/check_cert_axioms.py",
                "ualbf-project/scripts/check_literals.py",
                "ualbf-project/scripts/export_lean_specs.py",
                "ualbf-project/scripts/check_coverage_gates.py",
                "ualbf-project/scripts/query_lean_theorems.lean",
                "ualbf-project/auditor.py",
                "ualbf-project/verify_cert.py",
                "ualbf-project/verify_metadata.py",
                "ualbf-project/lean_util.py",
            }
        ),
        prefixes=(
            "ualbf-project/auditor_lib/",
            "ualbf-project/verifier_lib/",
            "ualbf-project/spec_export_lib/",
            "ualbf-project/metadata_lib/",
        ),
        dir_suffixes=(("ualbf-project/scripts/", ".sh"),),
    ),
    PathRule(
        name="paper_and_paper_scripts",
        flags=PAPER_PYTHON_FLAGS,
        exact=frozenset(
            {
                "ualbf-project/scripts/verify_paper_sync.py",
                "ualbf-project/scripts/validate_paper.py",
                "ualbf-project/scripts/parse_latex_log.py",
            }
        ),
        prefixes=("ualbf-project/paper/",),
    ),
    PathRule(
        name="python_only",
        flags=PYTHON_ONLY_FLAGS,
        exact=frozenset(
            {
                "ualbf-project/doc_allowlist.json",
                ".github/workflows/pages.yml",
                ".github/workflows/auto-merge.yml",
                ".github/workflows/readme-maintenance.yml",
                "pyproject.toml",
                "ualbf-project/reference_search.py",
                "ualbf-project/scripts/auto_merge_policy.py",
                "ualbf-project/scripts/check_action_pins.py",
                "ualbf-project/scripts/check_python_quality.py",
                "ualbf-project/scripts/check_readme_humanization.py",
                "ualbf-project/scripts/refresh_tcb_hashes.py",
                "ualbf-project/scripts/sync_active_file_indices.py",
                "ualbf-project/scripts/validate_docs.py",
                "ualbf-project/scripts/validate_tuning_guide.py",
            }
        ),
        prefixes=(
            "ualbf-project/tests/",
            "ualbf-project/dashboard/",
            "ualbf-project/docs_validation_lib/",
            "ualbf-project/reference_search_lib/",
        ),
    ),
    PathRule(
        name="static_linters_only",
        flags=NONE_FLAGS,
        exact=frozenset(
            {
                "LICENSE",
                "scripts/capture-readme-assets.ts",
                "ualbf.code-workspace",
                "ualbf-project/.gitignore",
                ".gitignore",
                ".gitattributes",
                ".github/CODEOWNERS",
                ".github/dependabot.yml",
                ".pre-commit-config.yaml",
                ".yamllint.yml",
            }
        ),
        prefixes=(
            ".devcontainer/",
            ".vscode/",
            ".jules/",
            "docs/assets/",
            "ualbf-project/prototypes/",
        ),
        suffixes=(".md",),
    ),
)


@dataclass(frozen=True)
class PathMatch:
    """Classification outcome for a single path."""

    raw_path: str
    normalized_path: str | None
    rule_name: str
    flags: PipelineFlags


@dataclass(frozen=True)
class ClassificationResult:
    """Aggregated CI gate classification for a set of changed files."""

    flags: PipelineFlags
    matched_rules: tuple[str, ...]
    fallback_paths: tuple[str, ...]
    invalid_paths: tuple[str, ...]
    fail_closed_reason: str | None = None

    @property
    def core(self) -> bool:
        return self.flags.core

    @property
    def python(self) -> bool:
        return self.flags.python

    @property
    def paper(self) -> bool:
        return self.flags.paper

    @property
    def frontend_static(self) -> bool:
        return self.flags.frontend_static

    @property
    def frontend_full(self) -> bool:
        return self.flags.frontend_full

    def to_github_outputs(self) -> dict[str, str]:
        """Return the exact five GitHub Actions output key/value pairs."""
        return {
            "core": _bool_str(self.core),
            "python": _bool_str(self.python),
            "paper": _bool_str(self.paper),
            "frontend_static": _bool_str(self.frontend_static),
            "frontend_full": _bool_str(self.frontend_full),
        }


def _bool_str(value: bool) -> str:
    return "true" if value else "false"


def normalize_repo_path(raw_path: str) -> str | None:
    """
    Normalize a repository-relative POSIX path, or return None if invalid.

    Delegates to ``manifest_util.normalize_repo_path`` so path traversal and
    malformed paths fail closed identically across CI routing and policy checks.
    """
    return manifest_util.normalize_repo_path(raw_path)


def classify_path(
    raw_path: str,
    rules: Sequence[PathRule] = ROUTING_RULES,
) -> PathMatch:
    """Classify a single changed path against the ordered declarative table."""
    normalized = normalize_repo_path(raw_path)
    if normalized is None:
        return PathMatch(
            raw_path=raw_path,
            normalized_path=None,
            rule_name="fail_closed_invalid_path",
            flags=FULL_FLAGS,
        )

    for rule in rules:
        if rule.matches(normalized):
            return PathMatch(
                raw_path=raw_path,
                normalized_path=normalized,
                rule_name=rule.name,
                flags=rule.flags,
            )

    return PathMatch(
        raw_path=raw_path,
        normalized_path=normalized,
        rule_name="fail_closed_unrecognized",
        flags=FULL_FLAGS,
    )


def classify_paths(
    raw_paths: Sequence[str],
    rules: Sequence[PathRule] = ROUTING_RULES,
) -> ClassificationResult:
    """
    Classify all changed file paths for a pull request.

    Fails closed to all four pipelines when the file list is empty/whitespace-only,
    when any path is invalid/traversal, or when any path is unrecognized.
    """
    non_empty = [entry for entry in raw_paths if entry.strip()]
    if not non_empty:
        return ClassificationResult(
            flags=FULL_FLAGS,
            matched_rules=(),
            fallback_paths=(),
            invalid_paths=(),
            fail_closed_reason="Empty PR file list; enabling full verification.",
        )

    combined_flags = NONE_FLAGS
    matched_rules: list[str] = []
    seen_rules: set[str] = set()
    fallback_paths: list[str] = []
    invalid_paths: list[str] = []

    for raw_path in non_empty:
        match = classify_path(raw_path, rules=rules)
        combined_flags = combined_flags | match.flags
        if match.rule_name not in seen_rules:
            seen_rules.add(match.rule_name)
            matched_rules.append(match.rule_name)

        if match.normalized_path is None:
            invalid_paths.append(raw_path)
            continue

        if match.rule_name == "fail_closed_unrecognized":
            fallback_paths.append(match.normalized_path)

    fail_closed_reason: str | None = None
    if invalid_paths:
        fail_closed_reason = (
            f"Invalid or traversal path(s) detected ({len(invalid_paths)}); "
            "failing closed to full verification."
        )
    elif fallback_paths:
        fail_closed_reason = (
            f"Unrecognized path(s) detected ({len(fallback_paths)}); "
            "failing closed to full verification."
        )

    return ClassificationResult(
        flags=combined_flags,
        matched_rules=tuple(matched_rules),
        fallback_paths=tuple(fallback_paths),
        invalid_paths=tuple(invalid_paths),
        fail_closed_reason=fail_closed_reason,
    )


def write_github_output(output_path: Path, result: ClassificationResult) -> None:
    """Append the four CI output key=value lines to `$GITHUB_OUTPUT`."""
    lines = [f"{key}={value}\n" for key, value in result.to_github_outputs().items()]
    with output_path.open("a", encoding="utf-8") as handle:
        handle.writelines(lines)


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entry point for classifying newline-delimited changed PR paths."""
    parser = argparse.ArgumentParser(
        description="Classify changed PR file paths into CI pipeline gates."
    )
    parser.add_argument(
        "pr_files_path",
        nargs="?",
        default="-",
        help="Path to newline-delimited changed files list, or '-' to read stdin.",
    )
    parser.add_argument(
        "--github-output",
        type=Path,
        default=None,
        help="Optional path to GitHub Actions $GITHUB_OUTPUT file.",
    )
    args = parser.parse_args(argv)

    if args.pr_files_path == "-":
        raw_lines = sys.stdin.read().splitlines()
    else:
        try:
            raw_lines = (
                Path(args.pr_files_path).read_text(encoding="utf-8").splitlines()
            )
        except OSError as exc:
            print(
                f"ERROR: Could not read PR file list '{args.pr_files_path}': {exc}",
                file=sys.stderr,
            )
            return 1

    result = classify_paths(raw_lines)
    outputs = result.to_github_outputs()

    if result.fail_closed_reason:
        print(f"::warning::{result.fail_closed_reason}")
    for invalid in result.invalid_paths:
        print(f"::warning::Invalid path failed closed: {invalid!r}")
    for fallback in result.fallback_paths:
        print(f"::warning::Unrecognized path failed closed: {fallback}")

    print(
        "Detected changes: "
        f"core={outputs['core']}, "
        f"python={outputs['python']}, "
        f"paper={outputs['paper']}, "
        f"frontend_static={outputs['frontend_static']}, "
        f"frontend_full={outputs['frontend_full']}"
    )

    if args.github_output is not None:
        write_github_output(args.github_output, result)

    return 0


if __name__ == "__main__":
    sys.exit(main())
