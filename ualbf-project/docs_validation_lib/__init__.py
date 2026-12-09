"""Internal subpackage for UALBF documentation validation, link checking, and PR classification."""

import sys
from typing import Any


def resolve_validate_docs_attr(attr: str, default: Any) -> Any:
    """Resolve an attribute from the validate_docs facade module if loaded, else fall back."""
    mod = sys.modules.get("validate_docs")
    if mod is not None and hasattr(mod, attr):
        return getattr(mod, attr)
    return default
