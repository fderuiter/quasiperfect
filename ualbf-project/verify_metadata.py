#!/usr/bin/env python3
"""
UALBF Metadata Verification Hub (CLI entrypoint and backwards-compatible facade).

Delegates implementation to `metadata_lib` while preserving CLI flags and public re-exports.
"""

import argparse
import sys

import cli_util
from metadata_lib.allowlist import (  # noqa: F401
    DOC_ALLOWLIST_FILENAME,
    SAFE_COMMON_WORDS,
    _build_default_safe_common_words,
    _collect_json_keys,
    build_dynamic_allowlist,
    get_all_repo_paths,
    load_static_doc_allowlist,
)
from metadata_lib.backticks import (  # noqa: F401
    SUPERSCRIPTS,
    extract_backticks_with_lines,
    extract_code_constructs,
    find_leaf_parameters,
    get_nested_value,
    get_parameter_candidates,
    is_backtick_valid,
    is_parameter_documented,
    verify_module_readme_references,
)
from metadata_lib.lean_scan import (  # noqa: F401
    extract_axioms_from_lean_source,
    extract_fqns_from_lean_content,
    find_construct,
    strip_comments,
    validate_axiomatic_bounds_manifest,
)
from metadata_lib.runner import run_verification  # noqa: F401

__version__ = "0.1.0"


def build_arg_parser() -> argparse.ArgumentParser:
    """Build the CLI argument parser for verify_metadata.py."""
    parser = argparse.ArgumentParser(
        description=(
            "Verify UALBF metadata manifests, bounds manifest consistency, "
            "documentation code references, and README backtick integrity."
        )
    )
    parser.add_argument(
        "--version",
        action="version",
        version=f"%(prog)s {__version__}",
    )
    return parser


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    """Parse CLI arguments for verify_metadata.py."""
    return build_arg_parser().parse_args(argv)


def main(argv: list[str] | None = None, *, base_dir: str | None = None) -> None:
    """Main CLI entrypoint."""
    if argv is not None:
        parse_args(argv)
    cli_util.run_cli(lambda: run_verification(base_dir=base_dir))


if __name__ == "__main__":
    main(sys.argv[1:])
