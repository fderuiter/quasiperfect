"""Documentation alignment checks: toolchain sync, doc drift, Nix checks, CLI flags, active indices, removed IDs, and auditor checks."""

import ast
import importlib
import json
import os
import re
import sys

import manifest_util

DOC_DRIFT_RULES: tuple[tuple[str, re.Pattern[str], str], ...] = (
    (
        "stale-u128",
        re.compile(r"\bu128\b", re.IGNORECASE),
        "Stale `u128` reference detected; Rust engine uses 512-bit `U512`/`I512` in types.rs.",
    ),
    (
        "stale-128-bit",
        re.compile(r"\b128-bit\b", re.IGNORECASE),
        "Stale `128-bit` reference detected; Lean-Rust FFI and engine arithmetic use 512-bit (`U512`).",
    ),
    (
        "stale-verus-proofs",
        re.compile(r"\bverus-proofs\b", re.IGNORECASE),
        "Stale `verus-proofs` Nix check reference detected; active flake checks are formatting, warnings, rust-literals, and latex-paper.",
    ),
    (
        "stale-250k-prime-limit",
        re.compile(r"\b250,000\b|primes\s+below\s+250000\b", re.IGNORECASE),
        "Stale fixed `250,000` prime limit claim detected; bounds_manifest.json uses dynamic `sieve_limit: 0`.",
    ),
    (
        "stale-exponent-limit",
        re.compile(r"\b2e\s*(?:<=|≤)\s*8\b", re.IGNORECASE),
        "Stale fixed `2e <= 8` exponent limit claim detected; bounds_manifest.json uses dynamic `max_exponent: 0`.",
    ),
    (
        "stale-all-theorems-proven",
        re.compile(
            r"(?:every\s+theorem\s+(?:registered\s+)?in\s+`?proof_manifest\.json`?\s+is\s+proven|"
            r"all\s+(?:manifest\s+)?theorems(?:\s+(?:registered\s+)?in\s+`?proof_manifest\.json`?)?\s+are\s+proven)",
            re.IGNORECASE,
        ),
        "Stale claim that all manifest theorems are proven detected; proof_manifest.json contains 90 proven and 2 conjectural theorems.",
    ),
    (
        "stale-libualbf-engine",
        re.compile(r"\blibualbf_engine\.a\b", re.IGNORECASE),
        "Stale `libualbf_engine.a` reference detected; Lean static library is `libualbf_UALBF.a` in rust-engine/build/lean.rs.",
    ),
)

NIX_SYSTEM_ARCHS: frozenset[str] = frozenset(
    {"x86_64-linux", "aarch64-linux", "x86_64-darwin", "aarch64-darwin"}
)

REMOVED_IDENTIFIER_RULES: tuple[tuple[str, re.Pattern[str], str], ...] = (
    (
        "removed-verus-proofs",
        re.compile(r"\bverus-proofs\b", re.IGNORECASE),
        "Removed Nix check identifier `verus-proofs` detected outside a historical note.",
    ),
    (
        "removed-verify-verus",
        re.compile(r"\bverify-verus\b", re.IGNORECASE),
        "Removed CI cache role identifier `verify-verus` detected outside a historical note.",
    ),
    (
        "removed-cdg-forced-cascade",
        re.compile(r"\bcdg_forced_cascade\b", re.IGNORECASE),
        "Removed pruning identifier `cdg_forced_cascade` detected outside a historical note.",
    ),
    (
        "removed-test-verify-cert",
        re.compile(r"\btest_verify_cert\.py\b", re.IGNORECASE),
        "Removed monolithic test module `test_verify_cert.py` detected outside a historical note; use `test_verify_cert_*.py`.",
    ),
)

AGENTS_CI_CHECK_TOKENS: tuple[tuple[str, str], ...] = (
    ("detect-changes", "classify_ci_paths.py"),
    ("verify-rust-release-tests", "--emit-proof-tree-bundle"),
    ("verify-rust-release-tests", "--proof-tree-bundle"),
    ("verify-rust-release-tests", "UALBF.Certificate.Bound10Cert"),
    ("verify-rust-release-tests", "check_cert_axioms.py"),
    ("verify-frontend", "checks.${NIX_ARCH}.site"),
    ("verify-frontend", "checks.${NIX_ARCH}.frontend-static"),
    ("verify-frontend", "siteNpmDepsHash"),
)

HISTORICAL_NOTE_PATTERN: re.Pattern[str] = re.compile(
    r"<!--\s*historical[-_\s]?note\s*-->|\bhistorical(?:\s+note)?\b",
    re.IGNORECASE,
)


def _resolve_monorepo_root(repo_root: str) -> str:
    """Resolve the monorepo root whether given the repo root or ualbf-project/."""
    norm_root = os.path.normpath(repo_root)
    if (
        os.path.basename(norm_root) == "ualbf-project"
        and not os.path.exists(os.path.join(norm_root, "flake.nix"))
        and os.path.exists(os.path.join(os.path.dirname(norm_root), "ualbf-project"))
    ):
        return os.path.dirname(norm_root)
    return norm_root


def validate_toolchain_sync(repo_root: str) -> bool:
    """Verify that marked documentation sections match the lean-toolchain manifest file."""
    toolchain = manifest_util.load_lean_toolchain(repo_root)
    if toolchain is None:
        return True

    version_str, env_str = toolchain
    docs_to_check = manifest_util.load_docs_manifest_paths(
        repo_root,
        fallback_paths=[
            os.path.join(repo_root, "README.md"),
            os.path.join(repo_root, "ualbf-project", "TODO.md"),
        ],
    )

    mismatches: list[str] = []
    for doc_path in docs_to_check:
        if not os.path.exists(doc_path):
            continue
        try:
            with open(doc_path, encoding="utf-8") as f:
                content = f.read()
        except Exception:
            continue

        for match in manifest_util.TOOLCHAIN_VERSION_PATTERN.finditer(content):
            found_version = match.group(2)
            if found_version != version_str:
                rel_p = os.path.relpath(doc_path, repo_root)
                mismatches.append(
                    f"{rel_p}: expected version '{version_str}', found '{found_version}'"
                )

        for match in manifest_util.TOOLCHAIN_ENV_PATTERN.finditer(content):
            found_env = match.group(2)
            if found_env != env_str:
                rel_p = os.path.relpath(doc_path, repo_root)
                mismatches.append(
                    f"{rel_p}: expected environment '{env_str}', found '{found_env}'"
                )

    if mismatches:
        print(
            "Error: Toolchain documentation synchronization check failed!\n"
            "The following marked documentation sections do not match lean-toolchain:",
            file=sys.stderr,
        )
        for m in mismatches:
            print(f"  - {m}", file=sys.stderr)
        print(
            "\nRemedy: Run 'make verify-sync' or 'python3 ualbf-project/scripts/export_lean_specs.py' to update documentation.",
            file=sys.stderr,
        )
        return False

    return True


def validate_doc_drift(repo_root: str) -> bool:
    """Reject known stale documentation regressions in audited Markdown docs."""
    monorepo_root = _resolve_monorepo_root(repo_root)
    candidate_docs = [
        os.path.join(monorepo_root, "README.md"),
        os.path.join(monorepo_root, "AGENTS.md"),
        os.path.join(monorepo_root, "ualbf-project", "TODO.md"),
        os.path.join(monorepo_root, "ualbf-project", "lean4-proofs", "README.md"),
        os.path.join(monorepo_root, "ualbf-project", "rust-engine", "README.md"),
    ]
    if os.path.basename(os.path.normpath(repo_root)) == "ualbf-project":
        candidate_docs.append(os.path.join(repo_root, "TODO.md"))

    seen: set[str] = set()
    findings: list[tuple[str, int, str, str]] = []

    for doc_path in candidate_docs:
        norm_path = os.path.normpath(doc_path)
        if norm_path in seen or not os.path.isfile(norm_path):
            continue
        seen.add(norm_path)

        rel_path = os.path.relpath(norm_path, monorepo_root).replace("\\", "/")
        try:
            with open(norm_path, encoding="utf-8") as df:
                lines = df.read().splitlines()
        except Exception as e:
            print(
                f"Error reading '{rel_path}' during doc drift check: {e}",
                file=sys.stderr,
            )
            return False

        for line_no, line in enumerate(lines, start=1):
            for rule_id, pattern, message in DOC_DRIFT_RULES:
                if pattern.search(line):
                    findings.append((rel_path, line_no, rule_id, message))

    if findings:
        print(
            "Error: Documentation drift check failed! Stale claims detected:",
            file=sys.stderr,
        )
        for rel_path, line_no, rule_id, message in findings:
            print(
                f"  - {rel_path}:{line_no} [{rule_id}]: {message}",
                file=sys.stderr,
            )
        return False

    return True


def extract_flake_checks(flake_content: str) -> set[str]:
    """Extract top-level attribute names from the `checks = { ... };` block in flake.nix."""
    match = re.search(r"\bchecks\s*=\s*\{", flake_content)
    if match is None:
        return set()

    checks: set[str] = set()
    i = match.end()
    n = len(flake_content)
    depth = 1
    in_line_comment = False
    in_double_quote = False
    in_multiline_str = False
    line_buf: list[str] = []

    while i < n and depth > 0:
        ch = flake_content[i]
        nxt = flake_content[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
            i += 1
            continue

        if in_multiline_str:
            if ch == "'" and nxt == "'":
                third = flake_content[i + 2] if i + 2 < n else ""
                if third in ("'", "$"):
                    i += 3
                    continue
                in_multiline_str = False
                i += 2
                continue
            i += 1
            continue

        if in_double_quote:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_double_quote = False
            i += 1
            continue

        if ch == "#":
            in_line_comment = True
            i += 1
            continue
        if ch == "'" and nxt == "'":
            in_multiline_str = True
            i += 2
            continue
        if ch == '"':
            in_double_quote = True
            i += 1
            continue

        if ch == "{":
            if depth == 1:
                candidate = "".join(line_buf).strip()
                m_attr = re.match(r"^([A-Za-z0-9_-]+)\s*=", candidate)
                if m_attr:
                    checks.add(m_attr.group(1))
                line_buf.clear()
            depth += 1
            i += 1
            continue

        if ch == "}":
            depth -= 1
            line_buf.clear()
            i += 1
            continue

        if depth == 1:
            if ch in ("\n", ";"):
                candidate = "".join(line_buf).strip()
                m_attr = re.match(r"^([A-Za-z0-9_-]+)\s*=", candidate)
                if m_attr:
                    checks.add(m_attr.group(1))
                line_buf.clear()
            else:
                line_buf.append(ch)
        i += 1

    return checks


def validate_nix_checks_alignment(repo_root: str) -> bool:
    """Compare Nix check names referenced in README.md and AGENTS.md against flake.nix checks."""
    monorepo_root = _resolve_monorepo_root(repo_root)
    flake_path = os.path.join(monorepo_root, "flake.nix")
    if not os.path.isfile(flake_path):
        return True

    try:
        with open(flake_path, encoding="utf-8") as fh:
            flake_content = fh.read()
    except OSError as exc:
        print(f"Error reading flake.nix: {exc}", file=sys.stderr)
        return False

    active_checks = extract_flake_checks(flake_content)
    if not active_checks:
        print(
            "Error: Could not parse any Nix checks from flake.nix `checks = { ... };` block.",
            file=sys.stderr,
        )
        return False

    arch_check_re = re.compile(
        r"\bchecks\.(?:\$\{[^}]+\}|(?:x86_64|aarch64)-(?:linux|darwin))\.([A-Za-z0-9_-]+)"
    )
    short_check_re = re.compile(
        r"(?<![A-Za-z0-9_.-])checks\.([A-Za-z0-9_-]+)(?![A-Za-z0-9_-]|\.[A-Za-z0-9_${])"
    )

    findings: list[tuple[str, int, str]] = []
    for rel_doc in ("README.md", "AGENTS.md"):
        doc_path = os.path.join(monorepo_root, rel_doc)
        if not os.path.isfile(doc_path):
            continue
        try:
            with open(doc_path, encoding="utf-8") as df:
                lines = df.read().splitlines()
        except OSError as exc:
            print(f"Error reading '{rel_doc}': {exc}", file=sys.stderr)
            return False

        for line_no, line in enumerate(lines, start=1):
            referenced: list[str] = []
            referenced.extend(arch_check_re.findall(line))
            for short_name in short_check_re.findall(line):
                if short_name not in NIX_SYSTEM_ARCHS:
                    referenced.append(short_name)
            for check_name in referenced:
                if check_name not in active_checks:
                    findings.append((rel_doc, line_no, check_name))

    if findings:
        sorted_active = ", ".join(sorted(active_checks))
        print(
            "Error: Nix check documentation drift detected! Referenced check(s) not found in flake.nix:",
            file=sys.stderr,
        )
        for rel_doc, line_no, check_name in findings:
            print(
                f"  - {rel_doc}:{line_no}: unknown Nix check '{check_name}' "
                f"(active checks in flake.nix: {sorted_active})",
                file=sys.stderr,
            )
        print(
            "\nRemedy: Update README.md / AGENTS.md to reference only active checks defined in flake.nix.",
            file=sys.stderr,
        )
        return False

    return True


def extract_parse_args_flags(source_path: str) -> set[str]:
    """Extract all `--flag` option names defined via add_argument inside parse_args()."""
    if not os.path.isfile(source_path):
        return set()
    try:
        with open(source_path, encoding="utf-8") as fh:
            tree = ast.parse(fh.read(), filename=source_path)
    except (OSError, SyntaxError):
        return set()

    flags: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name == "parse_args":
            for sub in ast.walk(node):
                if (
                    isinstance(sub, ast.Call)
                    and isinstance(sub.func, ast.Attribute)
                    and sub.func.attr == "add_argument"
                ):
                    for arg in sub.args:
                        if (
                            isinstance(arg, ast.Constant)
                            and isinstance(arg.value, str)
                            and arg.value.startswith("--")
                        ):
                            flags.add(arg.value)
    return flags


def validate_dashboard_cli_flags(repo_root: str) -> bool:
    """Verify every CLI flag in run_gui.py / dashboard/cli.py parse_args is documented in README.md."""
    monorepo_root = _resolve_monorepo_root(repo_root)
    readme_path = os.path.join(monorepo_root, "README.md")
    if not os.path.isfile(readme_path):
        return True

    run_gui_path = os.path.join(
        monorepo_root, "ualbf-project", "rust-engine", "run_gui.py"
    )
    dashboard_cli_path = os.path.join(
        monorepo_root, "ualbf-project", "dashboard", "cli.py"
    )

    defined_flags = extract_parse_args_flags(run_gui_path)
    if not defined_flags:
        defined_flags = extract_parse_args_flags(dashboard_cli_path)
    if not defined_flags:
        return True

    try:
        with open(readme_path, encoding="utf-8") as fh:
            readme_content = fh.read()
    except OSError as exc:
        print(f"Error reading README.md: {exc}", file=sys.stderr)
        return False

    documented_flags = set(
        re.findall(r"(?<![A-Za-z0-9-])(--[a-z][a-z0-9-]*)", readme_content)
    )
    missing_flags = sorted(defined_flags - documented_flags)
    if missing_flags:
        print(
            "Error: Dashboard CLI flag documentation drift detected! "
            "The following parse_args flags are not documented in README.md:",
            file=sys.stderr,
        )
        for flag in missing_flags:
            print(f"  - {flag}", file=sys.stderr)
        print(
            "\nRemedy: Document the missing run_gui.py CLI flag(s) in README.md under 'Via the Dashboard'.",
            file=sys.stderr,
        )
        return False

    return True


def extract_active_files_index(readme_content: str) -> set[str] | None:
    """
    Extract bulleted file paths from an `## Active Proof/Source Files Index` section.
    Returns None if no Active Files Index heading is present.
    """
    heading_re = re.compile(
        r"^##\s+Active\s+(?:Proof|Source)\s+Files\s+Index\b", re.IGNORECASE
    )
    entry_re = re.compile(r"^\s*-\s+`([^`]+)`\s*$")

    in_section = False
    entries: set[str] = set()
    for line in readme_content.splitlines():
        if not in_section:
            if heading_re.match(line.strip()):
                in_section = True
            continue
        if re.match(r"^##\s+", line.strip()):
            break
        m_entry = entry_re.match(line)
        if m_entry:
            entries.add(m_entry.group(1).strip().replace("\\", "/"))

    if not in_section:
        return None
    return entries


ACTIVE_FILES_INDEX_EXCLUDE_DIRS = frozenset(
    {
        "target",
        ".lake",
        "lake-packages",
        "lake-manifest",
        "build",
        "dist",
        "node_modules",
        ".git",
        "venv",
        ".venv",
    }
)

ACTIVE_FILES_INDEX_TARGETS: tuple[tuple[str, str], ...] = (
    ("ualbf-project/lean4-proofs", ".lean"),
    ("ualbf-project/rust-engine", ".rs"),
)


def discover_active_files(subproject_dir: str, ext: str) -> list[str]:
    """Return sorted POSIX relative paths of active source/proof files with extension `ext`."""
    on_disk_files: set[str] = set()
    for root_dir, dirs, files in os.walk(subproject_dir):
        is_rust_engine = os.path.basename(root_dir) == "rust-engine"
        dirs[:] = [
            d
            for d in dirs
            if (
                d not in ACTIVE_FILES_INDEX_EXCLUDE_DIRS
                or (is_rust_engine and d == "build")
            )
            and not d.startswith(".")
            and not d.startswith("lake-")
        ]
        for filename in files:
            if filename.endswith(ext):
                rel_path = os.path.relpath(
                    os.path.join(root_dir, filename), subproject_dir
                ).replace("\\", "/")
                on_disk_files.add(rel_path)
    return sorted(on_disk_files)


def validate_active_file_indices(repo_root: str) -> bool:
    """Compare Active Files Index entries in lean4-proofs/README.md and rust-engine/README.md against files on disk."""
    monorepo_root = _resolve_monorepo_root(repo_root)
    targets = [
        (os.path.join(monorepo_root, rel_dir), ext)
        for rel_dir, ext in ACTIVE_FILES_INDEX_TARGETS
    ]

    valid = True
    for subproject_dir, ext in targets:
        readme_path = os.path.join(subproject_dir, "README.md")
        if not os.path.isfile(readme_path):
            continue

        try:
            with open(readme_path, encoding="utf-8") as fh:
                content = fh.read()
        except OSError as exc:
            print(f"Error reading '{readme_path}': {exc}", file=sys.stderr)
            return False

        indexed_files = extract_active_files_index(content)
        if indexed_files is None:
            continue

        on_disk_files = set(discover_active_files(subproject_dir, ext))

        missing_from_index = sorted(on_disk_files - indexed_files)
        stale_in_index = sorted(indexed_files - on_disk_files)
        if missing_from_index or stale_in_index:
            rel_readme = os.path.relpath(readme_path, monorepo_root).replace("\\", "/")
            print(
                f"Error: Active Files Index drift detected in '{rel_readme}':",
                file=sys.stderr,
            )
            for path in missing_from_index:
                print(
                    f"  - Missing from index (exists on disk): {path}",
                    file=sys.stderr,
                )
            for path in stale_in_index:
                print(
                    f"  - Stale in index (not found on disk): {path}",
                    file=sys.stderr,
                )
            print(
                f"\nRemedy: Run `make -C ualbf-project sync-active-file-indices` to sync '{rel_readme}' with tracked {ext} files on disk.",
                file=sys.stderr,
            )
            valid = False

    return valid


def validate_removed_identifiers(repo_root: str) -> bool:
    """Reject removed identifiers in authoritative docs and .github/actions/setup-nix/action.yml outside historical notes."""
    monorepo_root = _resolve_monorepo_root(repo_root)
    candidate_paths: list[str] = []

    manifest_path = os.path.join(monorepo_root, "docs_manifest.json")
    if os.path.isfile(manifest_path):
        try:
            with open(manifest_path, encoding="utf-8") as mf:
                raw_manifest = json.load(mf)
            if isinstance(raw_manifest, dict):
                for key, val in raw_manifest.items():
                    if key == "prefix_rules":
                        continue
                    if val == "authoritative" and key.endswith(".md"):
                        candidate_paths.append(os.path.join(monorepo_root, key))
        except (OSError, json.JSONDecodeError):
            pass

    candidate_paths.extend(
        [
            os.path.join(monorepo_root, "README.md"),
            os.path.join(monorepo_root, "AGENTS.md"),
            os.path.join(monorepo_root, "ualbf-project", "TODO.md"),
            os.path.join(monorepo_root, "ualbf-project", "lean4-proofs", "README.md"),
            os.path.join(monorepo_root, "ualbf-project", "rust-engine", "README.md"),
            os.path.join(
                monorepo_root, ".github", "actions", "setup-nix", "action.yml"
            ),
        ]
    )

    seen: set[str] = set()
    findings: list[tuple[str, int, str, str]] = []
    for path in candidate_paths:
        norm_path = os.path.normpath(path)
        if norm_path in seen or not os.path.isfile(norm_path):
            continue
        seen.add(norm_path)

        rel_path = os.path.relpath(norm_path, monorepo_root).replace("\\", "/")
        try:
            with open(norm_path, encoding="utf-8") as fh:
                lines = fh.read().splitlines()
        except OSError as exc:
            print(
                f"Error reading '{rel_path}' during removed-identifier check: {exc}",
                file=sys.stderr,
            )
            return False

        for line_no, line in enumerate(lines, start=1):
            if HISTORICAL_NOTE_PATTERN.search(line):
                continue
            for rule_id, pattern, message in REMOVED_IDENTIFIER_RULES:
                if pattern.search(line):
                    findings.append((rel_path, line_no, rule_id, message))

    if findings:
        print(
            "Error: Removed identifier check failed! Stale identifiers detected:",
            file=sys.stderr,
        )
        for rel_path, line_no, rule_id, message in findings:
            print(
                f"  - {rel_path}:{line_no} [{rule_id}]: {message}",
                file=sys.stderr,
            )
        print(
            "\nRemedy: Remove the obsolete identifier or mark the line as an explicit historical note.",
            file=sys.stderr,
        )
        return False

    return True


def _extract_make_check_targets(makefile_content: str) -> list[str]:
    """Extract prerequisite target names from the `check:` rule in ualbf-project/Makefile."""
    for line in makefile_content.splitlines():
        match = re.match(r"^check\s*:\s*([^#\n]+)", line)
        if match:
            prereqs = match.group(1).strip().split()
            return [t for t in prereqs if not t.startswith("$")]
    return []


def _extract_pre_commit_hook_ids(pre_commit_content: str) -> list[str]:
    """Extract hook IDs from `.pre-commit-config.yaml`."""
    return re.findall(
        r"^\s*-\s*id:\s*([A-Za-z0-9_-]+)\s*$", pre_commit_content, re.MULTILINE
    )


def _extract_ci_job_block(ci_content: str, job_name: str) -> str:
    """Extract the indented YAML block for a top-level job under `jobs:` in ci.yml."""
    lines = ci_content.splitlines()
    start_idx: int | None = None
    job_header_re = re.compile(rf"^  {re.escape(job_name)}:\s*$")
    next_job_re = re.compile(r"^  [A-Za-z0-9_-]+:\s*$")
    for idx, line in enumerate(lines):
        if start_idx is None:
            if job_header_re.match(line):
                start_idx = idx + 1
        elif next_job_re.match(line):
            return "\n".join(lines[start_idx:idx])
    if start_idx is not None:
        return "\n".join(lines[start_idx:])
    return ""


def _has_token(text: str, token: str) -> bool:
    """Return True if `token` appears in `text` as a standalone identifier token."""
    return (
        re.search(rf"(?<![A-Za-z0-9_-]){re.escape(token)}(?![A-Za-z0-9_-])", text)
        is not None
    )


def validate_agents_guide_parity(repo_root: str) -> bool:
    """Verify AGENTS.md stays in parity with Makefile `check` targets, pre-commit hook IDs, and key CI gates."""
    monorepo_root = _resolve_monorepo_root(repo_root)
    agents_path = os.path.join(monorepo_root, "AGENTS.md")
    if not os.path.isfile(agents_path):
        return True

    try:
        with open(agents_path, encoding="utf-8") as fh:
            agents_content = fh.read()
    except OSError as exc:
        print(f"Error reading AGENTS.md: {exc}", file=sys.stderr)
        return False

    findings: list[str] = []

    makefile_path = os.path.join(monorepo_root, "ualbf-project", "Makefile")
    if os.path.isfile(makefile_path):
        try:
            with open(makefile_path, encoding="utf-8") as fh:
                makefile_content = fh.read()
        except OSError as exc:
            print(f"Error reading ualbf-project/Makefile: {exc}", file=sys.stderr)
            return False

        for target in _extract_make_check_targets(makefile_content):
            if not _has_token(agents_content, target):
                findings.append(
                    f"Makefile `check` target `{target}` is not documented in AGENTS.md."
                )

    pre_commit_path = os.path.join(monorepo_root, ".pre-commit-config.yaml")
    if os.path.isfile(pre_commit_path):
        try:
            with open(pre_commit_path, encoding="utf-8") as fh:
                pre_commit_content = fh.read()
        except OSError as exc:
            print(f"Error reading .pre-commit-config.yaml: {exc}", file=sys.stderr)
            return False

        for hook_id in _extract_pre_commit_hook_ids(pre_commit_content):
            if not _has_token(agents_content, hook_id):
                findings.append(
                    f"Pre-commit hook `{hook_id}` from .pre-commit-config.yaml is not documented in AGENTS.md."
                )

    ci_path = os.path.join(monorepo_root, ".github", "workflows", "ci.yml")
    if os.path.isfile(ci_path):
        try:
            with open(ci_path, encoding="utf-8") as fh:
                ci_content = fh.read()
        except OSError as exc:
            print(f"Error reading .github/workflows/ci.yml: {exc}", file=sys.stderr)
            return False

        job_blocks: dict[str, str] = {}
        for job_name, token in AGENTS_CI_CHECK_TOKENS:
            if job_name not in job_blocks:
                job_blocks[job_name] = _extract_ci_job_block(ci_content, job_name)
            if token in job_blocks[job_name] and token not in agents_content:
                findings.append(
                    f"CI job `{job_name}` check `{token}` from .github/workflows/ci.yml is not documented in AGENTS.md."
                )

    if findings:
        print(
            "Error: AGENTS.md guide parity check failed! The following gates are missing from AGENTS.md:",
            file=sys.stderr,
        )
        for finding in findings:
            print(f"  - {finding}", file=sys.stderr)
        print(
            "\nRemedy: Sync AGENTS.md with ualbf-project/Makefile, .pre-commit-config.yaml, and .github/workflows/ci.yml.",
            file=sys.stderr,
        )
        return False

    return True


def validate_auditor_doc_checks(repo_root: str) -> bool:
    """
    Perform auditor documentation checks against proof_manifest.json, verifying backticked
    code symbols, unquoted static symbols, and Lean theorem proof statuses in authoritative documentation.
    """
    proof_manifest_path = os.path.join(repo_root, "proof_manifest.json")
    if not os.path.exists(proof_manifest_path):
        proof_manifest_path = os.path.join(
            repo_root, "ualbf-project", "proof_manifest.json"
        )

    if not os.path.exists(proof_manifest_path):
        print(
            f"Warning: proof_manifest.json not found at {proof_manifest_path}; skipping symbol and theorem verification.",
            file=sys.stderr,
        )
        return True

    try:
        with open(proof_manifest_path, encoding="utf-8") as f:
            manifest = json.load(f)
    except Exception as e:
        print(
            f"Warning: Failed to load proof_manifest.json: {e}; skipping symbol and theorem verification.",
            file=sys.stderr,
        )
        return True

    try:
        auditor = importlib.import_module("auditor")
        return bool(auditor.check_documentation(manifest, repo_root=repo_root))
    except Exception as e:
        print(
            f"Error executing auditor documentation verification: {e}",
            file=sys.stderr,
        )
        return False
