#!/usr/bin/env python3
"""
UALBF Documentation Validation Suite (CLI entrypoint and backwards-compatible facade).

Delegates implementation to `docs_validation_lib` while preserving direct imports
and monkeypatching hooks on `validate_docs`.
"""

import os
import sys

_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if _PROJECT_ROOT not in sys.path:
    sys.path.insert(0, _PROJECT_ROOT)

from docs_validation_lib.alignment import (  # noqa: F401
    AGENTS_CI_CHECK_TOKENS,
    DOC_DRIFT_RULES,
    HISTORICAL_NOTE_PATTERN,
    NIX_SYSTEM_ARCHS,
    REMOVED_IDENTIFIER_RULES,
    _resolve_monorepo_root,
    extract_active_files_index,
    extract_flake_checks,
    extract_parse_args_flags,
    validate_active_file_indices,
    validate_agents_guide_parity,
    validate_auditor_doc_checks,
    validate_dashboard_cli_flags,
    validate_doc_drift,
    validate_nix_checks_alignment,
    validate_removed_identifiers,
    validate_toolchain_sync,
)
from docs_validation_lib.cli import (  # noqa: F401
    main,
    parse_cli_args,
)
from docs_validation_lib.env_checks import (  # noqa: F401
    STANDARD_ENV_VARS,
    EnvVarASTVisitor,
    validate_env_bounds_alignment,
    validate_env_docs_alignment,
    validate_env_manifest,
    validate_env_vars,
)
from docs_validation_lib.links import (  # noqa: F401
    GENERATED_TEX_NAMES,
    SITE_INTERNAL_ALLOWED_ASSETS,
    WEB_CONTENT_EXTENSIONS,
    _discover_site_routes,
    discover_web_content_files,
    extract_anchors,
    extract_links,
    slugify,
    validate_markdown_links,
    validate_site_internal_links,
)
from docs_validation_lib.pr_classify import (  # noqa: F401
    classify_pr_files,
    validate_spec_sync,
)

if __name__ == "__main__":
    main()
