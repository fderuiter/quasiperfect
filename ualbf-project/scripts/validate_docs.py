"""
UALBF Documentation Validation Suite
====================================

This script performs automated verification that:
1. All markdown documentation files in the repository are registered in `docs_manifest.json`.
2. All relative markdown file links and section anchor references across registered documentation are valid.
3. Tuning guide parameters match bounds and profile manifests.
4. Specification manifest updates (`bounds_manifest.json` and `schema_manifest.json`) are in sync with generated code and proof artifacts (when `--check-specs` is passed).
"""

import ast
import glob
import json
import os
import re
import subprocess
import sys


def _ensure_project_root_on_path() -> None:
    project_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    if project_root not in sys.path:
        sys.path.insert(0, project_root)


def slugify(text: str) -> str:
    """Convert heading text to a markdown anchor slug following GitHub conventions."""
    # Remove HTML tags if present
    text = re.sub(r"<[^>]+>", "", text)
    # Convert to lowercase
    text = text.lower()
    # Strip punctuation except spaces and hyphens
    text = re.sub(r"[^\w\s-]", "", text)
    # Replace spaces / whitespace with hyphens
    text = re.sub(r"[\s]+", "-", text)
    return text.strip("-")


def extract_anchors(content: str) -> set:
    """Extract all valid section anchor slugs and explicit HTML anchors from markdown content."""
    anchors = set()
    in_code_block = False

    lines = content.splitlines()
    for line in lines:
        line_stripped = line.strip()
        if line_stripped.startswith("```"):
            in_code_block = not in_code_block
            continue
        if in_code_block:
            continue

        # Match ATX headings: # Heading
        m = re.match(r"^(#{1,6})\s+(.+)$", line_stripped)
        if m:
            heading_text = m.group(2).strip()
            # Strip trailing #s if any
            heading_text = re.sub(r"\s+#+$", "", heading_text)
            slug = slugify(heading_text)
            if slug:
                anchors.add(slug)
                # Also add single-hyphen collapsed slug for resilience
                anchors.add(re.sub(r"-+", "-", slug))

        # Match explicit HTML anchor names or ids: <a name="foo"> or <a id="foo">
        html_anchors = re.findall(
            r'<(?:a|span|div)[^>]*(?:name|id)=["\']([^"\'\s>]+)["\']',
            line,
            re.IGNORECASE,
        )
        for ha in html_anchors:
            anchors.add(ha)
            anchors.add(slugify(ha))

    return anchors


def extract_links(content: str) -> list:
    """
    Extract markdown links [text](target) and image links ![alt](target) outside fenced code blocks.
    Returns list of tuples: (line_no, link_text, target_url)
    """
    links = []
    in_code_block = False

    lines = content.splitlines()
    for idx, line in enumerate(lines, start=1):
        line_stripped = line.strip()
        if line_stripped.startswith("```"):
            in_code_block = not in_code_block
            continue
        if in_code_block:
            continue

        # Regex for markdown links: [text](url) and ![alt](url)
        matches = re.findall(r"!?\[([^\]]*)\]\(([^)]+)\)", line)
        for text, url in matches:
            links.append((idx, text, url.strip()))

    return links


def validate_markdown_links(repo_root: str, registered_files: list) -> bool:
    """Validate all relative links and section anchor references across registered markdown files."""
    file_anchors = {}
    valid = True

    # First pass: collect anchors from all registered markdown files
    for rel_path in registered_files:
        if not rel_path.endswith(".md"):
            continue
        abs_path = os.path.join(repo_root, rel_path)
        if os.path.exists(abs_path):
            try:
                with open(abs_path, encoding="utf-8") as f:
                    content = f.read()
                file_anchors[rel_path] = extract_anchors(content)
            except Exception as e:
                print(f"Error reading {rel_path}: {e}", file=sys.stderr)

    # Second pass: validate links and section anchors
    for rel_path in registered_files:
        if not rel_path.endswith(".md"):
            continue
        abs_path = os.path.join(repo_root, rel_path)
        if not os.path.exists(abs_path):
            continue

        try:
            with open(abs_path, encoding="utf-8") as f:
                content = f.read()
        except Exception:
            continue

        links = extract_links(content)
        dir_path = os.path.dirname(abs_path)

        for line_no, text, url in links:
            # Skip external links and email addresses
            if url.startswith(("http://", "https://", "mailto:", "ftp://", "tel:")):
                continue

            # Separate file path and anchor
            if "#" in url:
                target_path, anchor = url.split("#", 1)
            else:
                target_path, anchor = url, None

            # Remove query parameters if present
            if "?" in target_path:
                target_path = target_path.split("?", 1)[0]

            # If target_path is empty, it refers to an anchor in the current file
            if not target_path:
                target_abs = abs_path
                target_rel = rel_path
            else:
                target_abs = os.path.normpath(os.path.join(dir_path, target_path))
                target_rel = os.path.relpath(target_abs, repo_root)

            # Check if target file exists
            if not os.path.exists(target_abs):
                print(
                    f"Error: Broken relative link in '{rel_path}:{line_no}':\n"
                    f"  Link text: '{text}' -> Target path '{target_path}' not found (resolved to '{target_rel}').",
                    file=sys.stderr,
                )
                valid = False
                continue

            # If anchor is specified, check if anchor exists in target file
            if anchor:
                # Skip line number anchors (e.g. #L100 or #L100-L200) or non-markdown file anchors
                if re.match(
                    r"^L\d+(?:-L\d+)?$", anchor, re.IGNORECASE
                ) or not target_abs.endswith(".md"):
                    continue

                # Get target file anchors
                if target_rel in file_anchors:
                    anchors = file_anchors[target_rel]
                elif target_abs.endswith(".md"):
                    try:
                        with open(target_abs, encoding="utf-8") as tf:
                            anchors = extract_anchors(tf.read())
                            file_anchors[target_rel] = anchors
                    except Exception:
                        anchors = set()
                else:
                    anchors = set()

                norm_anchor = slugify(anchor)
                collapsed_anchor = re.sub(r"-+", "-", norm_anchor)

                if (
                    norm_anchor not in anchors
                    and collapsed_anchor not in anchors
                    and anchor not in anchors
                ):
                    print(
                        f"Error: Broken section anchor in '{rel_path}:{line_no}':\n"
                        f"  Link text: '{text}' -> Section anchor '#{anchor}' not found in '{target_rel}'.",
                        file=sys.stderr,
                    )
                    valid = False

    return valid


def validate_spec_sync(repo_root: str) -> bool:
    """Verify that generated specification artifacts match schema_manifest.json and bounds_manifest.json."""
    if os.path.exists(os.path.join(repo_root, "ualbf-project")):
        ualbf_project_dir = os.path.join(repo_root, "ualbf-project")
        monorepo_root = repo_root
    else:
        ualbf_project_dir = repo_root
        monorepo_root = (
            os.path.dirname(repo_root)
            if os.path.basename(repo_root) == "ualbf-project"
            else repo_root
        )

    spec_export_script = os.path.join(
        ualbf_project_dir, "scripts", "export_lean_specs.py"
    )

    if not os.path.exists(spec_export_script):
        print(
            f"Error: export_lean_specs.py not found at {spec_export_script}.",
            file=sys.stderr,
        )
        return False

    spec_files = [
        "rust-engine/src/schema_generated.rs",
        "lean4-proofs/schema_generated.h",
        "lean4-proofs/include/verification_lib.h",
        "lean4-proofs/UALBF/Engine/SearchState.lean",
        "rust-engine/src/lean_export.rs",
        "lean4-proofs/UALBF/FFI_generated.lean",
        "rust-engine/src/ffi_generated.rs",
        "rust-engine/src/manifest_constants.rs",
        "rust-engine/src/manifest_constants.h",
        "lean4-proofs/UALBF/ManifestConstants.lean",
        "../README.md",
        "TODO.md",
        "TCB.md",
        "ENV_REFERENCE.md",
    ]

    # Read original contents
    original_contents = {}
    for rel_path in spec_files:
        if rel_path.startswith("../"):
            full_path = os.path.normpath(
                os.path.join(monorepo_root, rel_path.removeprefix("../"))
            )
        else:
            full_path = os.path.join(ualbf_project_dir, rel_path)
        if os.path.exists(full_path):
            with open(full_path, encoding="utf-8") as f:
                original_contents[rel_path] = f.read()

    # Run spec export
    res = subprocess.run(
        [sys.executable, spec_export_script],
        cwd=ualbf_project_dir,
        capture_output=True,
        text=True,
    )

    if res.returncode != 0:
        print(f"Error executing export_lean_specs.py:\n{res.stderr}", file=sys.stderr)
        return False

    # Read newly generated contents and restore original files to preserve workspace state
    new_contents = {}
    mismatched = []

    for rel_path in spec_files:
        if rel_path.startswith("../"):
            full_path = os.path.normpath(
                os.path.join(monorepo_root, rel_path.removeprefix("../"))
            )
        else:
            full_path = os.path.join(ualbf_project_dir, rel_path)
        if os.path.exists(full_path):
            with open(full_path, encoding="utf-8") as f:
                new_contents[rel_path] = f.read()

        # Restore original file content
        if rel_path in original_contents:
            with open(full_path, "w", encoding="utf-8") as f:
                f.write(original_contents[rel_path])

        if original_contents.get(rel_path) != new_contents.get(rel_path):
            mismatched.append(rel_path)

    if mismatched:
        print(
            "Error: Specification synchronization check failed!\n"
            "The following generated specification files are out of sync with bounds_manifest.json / schema_manifest.json:",
            file=sys.stderr,
        )
        for m in mismatched:
            print(f"  - ualbf-project/{m}", file=sys.stderr)
        print(
            "\nRemedy: Run 'make verify-sync' or 'python3 scripts/export_lean_specs.py' to update generated specification artifacts.",
            file=sys.stderr,
        )
        return False

    return True


def validate_toolchain_sync(repo_root: str) -> bool:
    """Verify that marked documentation sections match the lean-toolchain manifest file."""
    _ensure_project_root_on_path()
    import manifest_util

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

    mismatches = []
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


STANDARD_ENV_VARS = {
    "PATH",
    "PYTHONPATH",
    "CPATH",
    "LIBRARY_PATH",
    "LD_LIBRARY_PATH",
    "DYLD_LIBRARY_PATH",
    "HOME",
    "USER",
    "SHELL",
    "TERM",
    "LANG",
    "LC_ALL",
    "LC_CTYPE",
    "TMPDIR",
    "TEMP",
    "TMP",
    "CI",
    "GITHUB_ACTIONS",
    "GITHUB_REPOSITORY",
    "GITHUB_EVENT_PATH",
    "GITHUB_TOKEN",
    "GH_TOKEN",
    "GITHUB_REF",
    "GITHUB_SHA",
    "GITHUB_WORKFLOW",
    "GITHUB_RUN_ID",
    "GITHUB_WORKSPACE",
    "REPO",
    "ISSUE_NUMBER",
    "PR_NUMBER",
    "SSL_CERT_FILE",
    "GIT_SSL_CAINFO",
    "NIX_ARCH",
    "PYTHONUNBUFFERED",
    "PWD",
}


class EnvVarASTVisitor(ast.NodeVisitor):
    def __init__(self, filename: str):
        self.filename = filename
        self.env_vars: list[tuple[int, str]] = []  # (lineno, var_name)

    def visit_Subscript(self, node: ast.Subscript):
        if (
            isinstance(node.value, ast.Attribute)
            and isinstance(node.value.value, ast.Name)
            and node.value.value.id == "os"
            and node.value.attr == "environ"
            and isinstance(node.slice, ast.Constant)
            and isinstance(node.slice.value, str)
        ):
            self.env_vars.append((node.lineno, node.slice.value))
        self.generic_visit(node)

    def visit_Call(self, node: ast.Call):
        func = node.func
        if isinstance(func, ast.Attribute):
            if (
                isinstance(func.value, ast.Name)
                and func.value.id == "os"
                and func.attr == "getenv"
            ):
                if (
                    node.args
                    and isinstance(node.args[0], ast.Constant)
                    and isinstance(node.args[0].value, str)
                ):
                    self.env_vars.append((node.lineno, node.args[0].value))
            elif isinstance(func.value, ast.Attribute) and isinstance(
                func.value.value, ast.Name
            ):
                if (
                    func.value.value.id == "os"
                    and func.value.attr == "environ"
                    and func.attr in ("get", "pop", "setdefault")
                ) and (
                    node.args
                    and isinstance(node.args[0], ast.Constant)
                    and isinstance(node.args[0].value, str)
                ):
                    self.env_vars.append((node.lineno, node.args[0].value))
            elif (
                isinstance(func.value, ast.Name)
                and func.value.id == "env_util"
                and func.attr in ("get_env_var", "require_env_var")
            ) and (
                node.args
                and isinstance(node.args[0], ast.Constant)
                and isinstance(node.args[0].value, str)
            ):
                self.env_vars.append((node.lineno, node.args[0].value))
        elif (
            isinstance(func, ast.Name)
            and func.id
            in (
                "get_env_var",
                "require_env_var",
            )
            and (
                node.args
                and isinstance(node.args[0], ast.Constant)
                and isinstance(node.args[0].value, str)
            )
        ):
            self.env_vars.append((node.lineno, node.args[0].value))

        self.generic_visit(node)

    def visit_Compare(self, node: ast.Compare):
        if (
            len(node.ops) == 1
            and isinstance(node.ops[0], (ast.In, ast.NotIn))
            and isinstance(node.left, ast.Constant)
            and isinstance(node.left.value, str)
        ):
            comp = node.comparators[0]
            if (
                isinstance(comp, ast.Attribute)
                and isinstance(comp.value, ast.Name)
                and comp.value.id == "os"
                and comp.attr == "environ"
            ):
                self.env_vars.append((node.lineno, node.left.value))
        self.generic_visit(node)


def validate_env_manifest(repo_root: str) -> bool:
    """Validate structure of env_manifest.json against env_manifest.schema.json."""
    scripts_dir = os.path.dirname(os.path.abspath(__file__))
    project_root = os.path.dirname(scripts_dir)
    if project_root not in sys.path:
        sys.path.insert(0, project_root)
    try:
        import env_util
    except ImportError:
        print("Error: Could not import env_util.", file=sys.stderr)
        return False

    manifest_path = os.path.join(repo_root, "env_manifest.json")
    schema_path = os.path.join(repo_root, "env_manifest.schema.json")

    if not os.path.exists(manifest_path):
        real_root = env_util.find_repo_root()
        manifest_path = os.path.join(real_root, "env_manifest.json")
        schema_path = os.path.join(real_root, "env_manifest.schema.json")

    if not os.path.exists(manifest_path) or not os.path.exists(schema_path):
        return True

    try:
        env_util.load_manifest_and_schema(manifest_path, schema_path)
    except Exception as e:
        print(
            f"Error validating env_manifest.json against schema: {e}", file=sys.stderr
        )
        return False

    return True


def validate_env_vars(repo_root: str) -> bool:
    """Static analysis stage: Scan Python files for os.environ, os.getenv, and env_util calls to verify registration in env_manifest.json."""
    _ensure_project_root_on_path()
    import manifest_util

    manifest = manifest_util.load_env_manifest(repo_root)
    if manifest is None:
        return True

    registered_vars = set(manifest.keys())

    exclude_dirs = {
        "tests",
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
        ".git",
    }

    unregistered_findings = []

    for root_dir, dirs, files in os.walk(repo_root):
        dirs[:] = [d for d in dirs if d not in exclude_dirs and not d.startswith(".")]

        for file in files:
            if not file.endswith(".py"):
                continue
            # Skip test files and env_util.py itself
            if (
                file.startswith("test_")
                or file.endswith("_test.py")
                or file in ("env_util.py",)
            ):
                continue

            rel_file = os.path.relpath(os.path.join(root_dir, file), repo_root)
            if any(
                part in exclude_dirs or part == "tests"
                for part in rel_file.split(os.sep)
            ):
                continue

            full_path = os.path.join(root_dir, file)
            try:
                with open(full_path, encoding="utf-8") as pf:
                    code = pf.read()
                tree = ast.parse(code, filename=rel_file)
                visitor = EnvVarASTVisitor(rel_file)
                visitor.visit(tree)

                for line_no, var_name in visitor.env_vars:
                    if (
                        var_name not in registered_vars
                        and var_name not in STANDARD_ENV_VARS
                    ):
                        unregistered_findings.append((rel_file, line_no, var_name))
            except Exception:
                pass

    # Also scan Rust engine sources for UALBF_* string literals
    rust_src_candidates = [
        os.path.join(repo_root, "ualbf-project", "rust-engine", "src"),
        os.path.join(repo_root, "rust-engine", "src"),
    ]
    rust_src_dir = next((p for p in rust_src_candidates if os.path.isdir(p)), None)
    rust_env_pattern = re.compile(r'"(UALBF_[A-Z0-9_]+)"')
    if rust_src_dir is not None:
        for root_dir, dirs, files in os.walk(rust_src_dir):
            dirs[:] = [
                d for d in dirs if d not in exclude_dirs and not d.startswith(".")
            ]
            for file in files:
                if not file.endswith(".rs"):
                    continue
                full_path = os.path.join(root_dir, file)
                rel_file = os.path.relpath(full_path, repo_root)
                try:
                    with open(full_path, encoding="utf-8") as rf:
                        for line_no, line in enumerate(rf, start=1):
                            if line.lstrip().startswith("//"):
                                continue
                            for match in rust_env_pattern.finditer(line):
                                var_name = match.group(1)
                                if var_name not in registered_vars:
                                    unregistered_findings.append(
                                        (rel_file, line_no, var_name)
                                    )
                except Exception:
                    pass

    if unregistered_findings:
        print(
            "Error: Static scan detected unregistered environment variable references:",
            file=sys.stderr,
        )
        for rel_f, line_no, var_name in unregistered_findings:
            print(
                f"  - {rel_f}:{line_no}: Unregistered environment variable '{var_name}'",
                file=sys.stderr,
            )
        print(
            "\nRemedy: Register missing environment variables in env_manifest.json and document active ones in TCB.md / README.md.",
            file=sys.stderr,
        )
        return False

    return True


def validate_env_bounds_alignment(repo_root: str) -> bool:
    """Verify that env_manifest.json search bound defaults match bounds_manifest.json."""
    _ensure_project_root_on_path()
    import manifest_util

    manifest = manifest_util.load_env_manifest(repo_root)
    if manifest is None:
        return True

    bounds_candidates = [
        os.path.join(repo_root, "ualbf-project", "bounds_manifest.json"),
        os.path.join(repo_root, "bounds_manifest.json"),
    ]
    bounds_path = next((p for p in bounds_candidates if os.path.exists(p)), None)
    if bounds_path is None:
        return True

    with open(bounds_path, encoding="utf-8") as bf:
        bounds_data = json.load(bf)
    cfg = manifest_util.unpack_bounds_manifest(bounds_data)

    expected_defaults = {
        "UALBF_TARGET_MIN_LOG10": cfg.target_min_log10,
        "UALBF_TARGET_MAX_LOG10": cfg.target_max_log10,
        "UALBF_SIEVE_LIMIT": cfg.sieve_limit,
        "UALBF_MAX_EXPONENT": cfg.max_exponent,
        "UALBF_PREFIX_STOP_THRESHOLD": cfg.prefix_stop_threshold,
        "UALBF_TRIAL_DIVISION_LIMIT": cfg.trial_division_limit,
    }

    mismatches = []
    for env_key, expected_val in expected_defaults.items():
        if env_key not in manifest:
            mismatches.append(
                f"{env_key}: missing from env_manifest.json (expected default {expected_val})"
            )
            continue
        actual_val = manifest[env_key].get("default")
        if actual_val != expected_val:
            mismatches.append(
                f"{env_key}: env_manifest.json default is {actual_val!r}, "
                f"expected {expected_val!r} from bounds_manifest.json"
            )

    if mismatches:
        print(
            "Error: Environment manifest defaults diverge from bounds_manifest.json:",
            file=sys.stderr,
        )
        for m in mismatches:
            print(f"  - {m}", file=sys.stderr)
        print(
            "\nRemedy: Update env_manifest.json defaults to match bounds_manifest.json and run 'make verify-sync'.",
            file=sys.stderr,
        )
        return False

    return True


def validate_env_docs_alignment(repo_root: str) -> bool:
    """Verify active env vars are documented and ualbf-project/ENV_REFERENCE.md matches env_manifest.json."""
    _ensure_project_root_on_path()
    import manifest_util

    root_str = os.fspath(repo_root)
    monorepo_root, ualbf_project_dir = manifest_util._resolve_repo_layout(root_str)
    if os.path.basename(root_str) == "ualbf-project":
        monorepo_root = os.path.dirname(root_str)
        ualbf_project_dir = root_str

    manifest = None
    for cand in (monorepo_root, ualbf_project_dir):
        if os.path.exists(os.path.join(cand, "env_manifest.json")):
            manifest = manifest_util.load_env_manifest(cand)
            break
    if manifest is None:
        return True

    active_vars = [k for k, v in manifest.items() if v.get("status") == "active"]

    env_ref_path = os.path.join(ualbf_project_dir, "ENV_REFERENCE.md")
    if not os.path.exists(env_ref_path):
        print(
            "Error: Environment variable documentation alignment check failed!\n"
            f"Generated reference file not found: {env_ref_path}\n"
            "\nRemedy: Run 'make verify-sync' or 'python3 ualbf-project/scripts/export_lean_specs.py' to generate ualbf-project/ENV_REFERENCE.md.",
            file=sys.stderr,
        )
        return False

    with open(env_ref_path, encoding="utf-8") as df:
        content = df.read()

    missing_vars = [v for v in active_vars if v not in content]
    if missing_vars:
        print(
            "Error: Environment variable documentation alignment check failed!\n"
            "The following active environment variables are not documented in ualbf-project/ENV_REFERENCE.md:",
            file=sys.stderr,
        )
        for mv in missing_vars:
            print(f"  - {mv}", file=sys.stderr)
        return False

    expected_content = manifest_util.render_env_reference(manifest)
    if content != expected_content:
        rel_p = os.path.relpath(env_ref_path, root_str).replace("\\", "/")
        print(
            "Error: Environment variable table synchronization check failed!\n"
            f"  - {rel_p}: generated ENV_REFERENCE.md is out of sync with env_manifest.json\n"
            "\nRemedy: Run 'make verify-sync' or 'python3 ualbf-project/scripts/export_lean_specs.py' to update documentation.",
            file=sys.stderr,
        )
        return False

    return True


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
)


def validate_doc_drift(repo_root: str) -> bool:
    """Reject known stale documentation regressions in audited Markdown docs (README.md, TODO.md)."""
    candidate_docs = [
        os.path.join(repo_root, "README.md"),
        os.path.join(repo_root, "ualbf-project", "TODO.md"),
    ]
    if os.path.basename(repo_root) == "ualbf-project":
        candidate_docs.append(os.path.join(repo_root, "TODO.md"))

    seen: set[str] = set()
    findings: list[tuple[str, int, str, str]] = []

    for doc_path in candidate_docs:
        norm_path = os.path.normpath(doc_path)
        if norm_path in seen or not os.path.isfile(norm_path):
            continue
        seen.add(norm_path)

        rel_path = os.path.relpath(norm_path, repo_root).replace("\\", "/")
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

    scripts_dir = os.path.dirname(os.path.abspath(__file__))
    ualbf_project_dir = os.path.dirname(scripts_dir)
    if ualbf_project_dir not in sys.path:
        sys.path.insert(0, ualbf_project_dir)

    try:
        import auditor

        return auditor.check_documentation(manifest, repo_root=repo_root)
    except Exception as e:
        print(
            f"Error executing auditor documentation verification: {e}",
            file=sys.stderr,
        )
        return False


GENERATED_TEX_NAMES = {"telemetry.tex", "verification_manifest.tex"}
WEB_CONTENT_EXTENSIONS = (".astro", ".html", ".mdx")
SITE_INTERNAL_ALLOWED_ASSETS = {"/main.pdf"}


def discover_web_content_files(repo_root: str) -> list[str]:
    """Return sorted repo-relative paths of authored web content files under site/src/."""
    site_src_dir = os.path.join(repo_root, "site", "src")
    if not os.path.isdir(site_src_dir):
        return []

    exclude_dirs = {"node_modules", "dist", ".astro", "build", "target"}
    discovered: list[str] = []
    for root_dir, dirs, files in os.walk(site_src_dir):
        dirs[:] = [d for d in dirs if d not in exclude_dirs and not d.startswith(".")]
        for filename in files:
            if filename.endswith(WEB_CONTENT_EXTENSIONS):
                rel_path = os.path.relpath(
                    os.path.join(root_dir, filename), repo_root
                ).replace("\\", "/")
                discovered.append(rel_path)

    return sorted(discovered)


def _discover_site_routes(site_src_dir: str) -> set[str]:
    """Build the set of valid internal site routes derived from site/src/pages/."""
    pages_dir = os.path.join(site_src_dir, "pages")
    routes: set[str] = set()
    if not os.path.isdir(pages_dir):
        return routes

    for root_dir, dirs, files in os.walk(pages_dir):
        dirs[:] = [d for d in dirs if not d.startswith(".")]
        for filename in files:
            if not filename.endswith((".astro", ".md", ".mdx", ".html")):
                continue
            rel = os.path.relpath(os.path.join(root_dir, filename), pages_dir).replace(
                "\\", "/"
            )
            stem = os.path.splitext(rel)[0]
            if stem == "index":
                routes.add("/")
            elif stem.endswith("/index"):
                route_prefix = "/" + stem[: -len("/index")].strip("/")
                routes.add(route_prefix)
                routes.add(route_prefix + "/")
            else:
                route_prefix = "/" + stem.strip("/")
                routes.add(route_prefix)
                routes.add(route_prefix + "/")

    return routes


def validate_site_internal_links(repo_root: str) -> bool:
    """Verify internal route links (withBase('/...') and static href="/...") across site/src/."""
    site_src_dir = os.path.join(repo_root, "site", "src")
    if not os.path.isdir(site_src_dir):
        return True

    valid_routes = _discover_site_routes(site_src_dir)
    if not valid_routes:
        return True

    with_base_re = re.compile(r"""withBase\(\s*['"]([^'"]+)['"]\s*\)""")
    href_re = re.compile(r"""\bhref\s*=\s*['"](/[^'"#?]*)(?:[?#][^'"]*)?['"]""")

    valid = True
    for root_dir, dirs, files in os.walk(site_src_dir):
        dirs[:] = [
            d
            for d in dirs
            if d not in {"node_modules", "dist", ".astro"} and not d.startswith(".")
        ]
        for filename in sorted(files):
            if not filename.endswith((".astro", ".tsx", ".ts", ".html", ".mdx")):
                continue
            abs_path = os.path.join(root_dir, filename)
            rel_path = os.path.relpath(abs_path, repo_root).replace("\\", "/")
            try:
                with open(abs_path, encoding="utf-8") as handle:
                    lines = handle.read().splitlines()
            except OSError as exc:
                print(
                    f"Error reading site source '{rel_path}': {exc}",
                    file=sys.stderr,
                )
                return False

            for line_no, line in enumerate(lines, start=1):
                targets: list[str] = []
                targets.extend(with_base_re.findall(line))
                targets.extend(href_re.findall(line))

                for raw_target in targets:
                    clean_target = raw_target.split("#", 1)[0].split("?", 1)[0]
                    if not clean_target:
                        continue
                    if not clean_target.startswith("/"):
                        clean_target = "/" + clean_target
                    if clean_target in SITE_INTERNAL_ALLOWED_ASSETS:
                        continue
                    if clean_target in valid_routes:
                        continue

                    public_candidate = os.path.join(
                        repo_root, "site", "public", clean_target.lstrip("/")
                    )
                    if os.path.exists(public_candidate):
                        continue

                    print(
                        f"Error: Broken internal site link in '{rel_path}:{line_no}': "
                        f"target '{raw_target}' does not match any page in site/src/pages/.",
                        file=sys.stderr,
                    )
                    valid = False

    return valid


def classify_pr_files(manifest: object, pr_files_path: str) -> None:
    """Classify modified PR files against docs_manifest.json for authoritative or unregistered docs."""
    _ensure_project_root_on_path()
    import manifest_util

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

    if authoritative_touched:
        print("AUTHORITATIVE_TOUCHED=1")


def main():
    args = sys.argv[1:]
    check_specs = False
    classify_only = False
    pr_files_path = None

    filtered_args = []
    for arg in args:
        if arg == "--check-specs":
            check_specs = True
        elif arg == "--classify-only":
            classify_only = True
        else:
            filtered_args.append(arg)

    if filtered_args:
        pr_files_path = os.path.abspath(filtered_args[0])

    cwd_root = os.getcwd()
    if os.path.exists(os.path.join(cwd_root, "docs_manifest.json")):
        repo_root = cwd_root
        manifest_path = os.path.join(repo_root, "docs_manifest.json")
    else:
        repo_root = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
        manifest_path = os.path.join(repo_root, "docs_manifest.json")
        if not os.path.exists(manifest_path):
            repo_root = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
            manifest_path = os.path.join(repo_root, "docs_manifest.json")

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

    _ensure_project_root_on_path()
    import manifest_util

    try:
        docs_manifest = manifest_util.parse_docs_manifest(raw_manifest)
    except ValueError as e:
        print(f"Error: Invalid schema in docs_manifest.json - {e}", file=sys.stderr)
        sys.exit(1)

    if classify_only:
        if not pr_files_path or not os.path.exists(pr_files_path):
            print(
                "Error: --classify-only requires an existing PR files list path.",
                file=sys.stderr,
            )
            sys.exit(1)
        classify_pr_files(docs_manifest, pr_files_path)
        return

    # Find all .md files in the repository, whitelisting dot-prefixed skill/prefix directories
    exclude_exact = {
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
    allowed_dot_prefixes_set: set[str] = {".jules/skills/"}
    allowed_dot_ancestors: set[str] = {".jules", ".jules/skills"}
    for prefix in docs_manifest.prefix_rules:
        if prefix.startswith("."):
            allowed_dot_prefixes_set.add(prefix)
            parts = prefix.rstrip("/").split("/")
            for idx in range(1, len(parts) + 1):
                allowed_dot_ancestors.add("/".join(parts[:idx]))
    allowed_dot_prefixes = tuple(sorted(allowed_dot_prefixes_set))

    filtered_md_files = []
    for root_dir, dirs, files in os.walk(repo_root):
        rel_root = os.path.relpath(root_dir, repo_root)
        norm_rel_root = "" if rel_root == "." else rel_root.replace("\\", "/")

        pruned_dirs = []
        for d in dirs:
            if d in exclude_exact or d.startswith("result") or d.startswith("lake-"):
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

        for fname in files:
            if fname.endswith(".md"):
                rel_path = os.path.relpath(
                    os.path.join(root_dir, fname), repo_root
                ).replace("\\", "/")
                filtered_md_files.append(rel_path)

    # Check that all registered exact manifest entries exist on disk
    missing_registered = []
    for rel_path in docs_manifest.exact_entries:
        if not os.path.exists(os.path.join(repo_root, rel_path)):
            missing_registered.append(rel_path)

    if missing_registered:
        print(
            "Error: The following registered files in docs_manifest.json do not exist on disk:",
            file=sys.stderr,
        )
        for entry in missing_registered:
            print(f"  - {entry}", file=sys.stderr)
        sys.exit(1)

    # Check if all .md files are registered in manifest (exact entry or prefix rule)
    unregistered = []
    for md_file in filtered_md_files:
        if (
            manifest_util.classify_doc_path(md_file, docs_manifest) is None
            and manifest_util.classify_doc_path(
                f"ualbf-project/{md_file}", docs_manifest
            )
            is None
        ):
            unregistered.append(md_file)

    if unregistered:
        print(
            "Error: The following documentation files are not registered in docs_manifest.json:",
            file=sys.stderr,
        )
        for entry in unregistered:
            print(f"  - {entry}", file=sys.stderr)
        print(
            "\nPlease add them to docs_manifest.json with their authority level ('authoritative' or 'informal').",
            file=sys.stderr,
        )
        sys.exit(1)

    # Check if all .tex files in paper/ are registered in manifest
    # Paths are taken relative to the repository root, like the manifest keys,
    # so the result does not depend on the directory the script runs from.
    all_tex_files = [
        os.path.relpath(p, repo_root)
        for p in glob.glob(os.path.join(repo_root, "**", "*.tex"), recursive=True)
    ]
    filtered_tex_files = []
    for tex_file in all_tex_files:
        parts = tex_file.split(os.sep)
        if not any(
            part.startswith(".")
            or part.startswith("_")
            or part.startswith("result")
            or part.startswith("lake-")
            or part in exclude_exact
            for part in parts
        ):
            if os.path.basename(tex_file) in GENERATED_TEX_NAMES:
                continue
            filtered_tex_files.append(tex_file.replace("\\", "/"))

    unregistered_tex = []
    for tex_file in filtered_tex_files:
        if manifest_util.classify_doc_path(tex_file, docs_manifest) is None:
            unregistered_tex.append(tex_file)

    if unregistered_tex:
        print(
            "Error: The following LaTeX paper files are not registered in docs_manifest.json:",
            file=sys.stderr,
        )
        for entry in unregistered_tex:
            print(f"  - {entry}", file=sys.stderr)
        print(
            "\nPlease add them to docs_manifest.json with their authority level ('authoritative' or 'informal').",
            file=sys.stderr,
        )
        sys.exit(1)

    # Check if all authored web content files under site/src/ are registered in manifest
    unregistered_web = [
        web_file
        for web_file in discover_web_content_files(repo_root)
        if manifest_util.classify_doc_path(web_file, docs_manifest) is None
    ]
    if unregistered_web:
        print(
            "Error: The following web content files are not registered in docs_manifest.json:",
            file=sys.stderr,
        )
        for entry in unregistered_web:
            print(f"  - {entry}", file=sys.stderr)
        print(
            "\nPlease add them to docs_manifest.json with their authority level ('authoritative' or 'informal').",
            file=sys.stderr,
        )
        sys.exit(1)

    # Validate internal links across static site sources
    if not validate_site_internal_links(repo_root):
        print("Static site internal link validation failed.", file=sys.stderr)
        sys.exit(1)

    # Validate relative links and section anchors across registered documentation
    registered_files = sorted(
        set(docs_manifest.exact_entries.keys()) | set(filtered_md_files)
    )
    if not validate_markdown_links(repo_root, registered_files):
        print("Documentation link/anchor validation failed.", file=sys.stderr)
        sys.exit(1)

    # Perform auditor documentation verification against proof_manifest.json
    if not validate_auditor_doc_checks(repo_root):
        print("Auditor documentation verification failed.", file=sys.stderr)
        sys.exit(1)

    # Run paper source validation
    scripts_dir = os.path.dirname(os.path.abspath(__file__))
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import validate_paper

    paper_dir = os.path.join(repo_root, "ualbf-project", "paper")
    if os.path.exists(paper_dir) and not validate_paper.validate_paper_sources(
        paper_dir, repo_root
    ):
        print("Error: Paper validation failed.", file=sys.stderr)
        sys.exit(1)

    # Run tuning guide parameter validation against bounds and profile manifests
    from validate_tuning_guide import validate_tuning_guide

    ualbf_project_dir = os.path.join(repo_root, "ualbf-project")
    if not os.path.exists(ualbf_project_dir):
        ualbf_project_dir = repo_root
    if not validate_tuning_guide(ualbf_project_dir):
        sys.exit(1)

    if not validate_toolchain_sync(repo_root):
        sys.exit(1)

    if not validate_env_manifest(repo_root):
        sys.exit(1)

    if not validate_env_bounds_alignment(repo_root):
        sys.exit(1)

    if not validate_env_vars(repo_root):
        sys.exit(1)

    if not validate_env_docs_alignment(repo_root):
        sys.exit(1)

    if not validate_doc_drift(repo_root):
        sys.exit(1)

    # Check specification sync if requested or in default mode without PR file path
    if (check_specs or pr_files_path is None) and not validate_spec_sync(repo_root):
        sys.exit(1)

    # Check if a specific file list was provided (e.g. from PR)
    if pr_files_path and os.path.exists(pr_files_path):
        classify_pr_files(docs_manifest, pr_files_path)


if __name__ == "__main__":
    main()
