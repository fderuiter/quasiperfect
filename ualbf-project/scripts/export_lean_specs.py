#!/usr/bin/env python3
"""CLI entrypoint and backwards-compatible facade for UALBF specification export."""

import os
import sys

repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if repo_root not in sys.path:
    sys.path.insert(0, repo_root)

from spec_export_lib import SPEC_FILES  # noqa: F401
from spec_export_lib.c_gen import (  # noqa: F401
    generate_c_headers,
    generate_c_schema_header,
)
from spec_export_lib.docs_sync import (  # noqa: F401
    sync_env_docs,
    sync_proof_manifest_docs,
    sync_toolchain_docs,
)
from spec_export_lib.layout import (  # noqa: F401
    compute_transport_layout,
    map_rust_type_to_c_info,
    map_type,
    normalize_mtime_if_lean_spec,
)
from spec_export_lib.lean_verus_gen import (  # noqa: F401
    generate_ffi_lean_spec,
    generate_lean_types,
    parse_lean_exports,
    parse_lean_externs,
)
from spec_export_lib.runner import (  # noqa: F401
    _copy_writable_file,
    _resolve_project_root,
    _resolve_spec_path,
    _run_export,
    _stage_inputs_for_check,
    build_arg_parser,
    check_specs,
    main,
)
from spec_export_lib.rust_gen import (  # noqa: F401
    _format_rust_file,
    generate_ffi,
    generate_rust_types,
)

if __name__ == "__main__":
    main()
