"""Internal subpackage for UALBF audit staging, manifest generation, doc checks, and import checks."""

import sys
from typing import Any


def resolve_auditor_attr(attr: str, default: Any) -> Any:
    """Resolve an attribute from the auditor facade module if loaded, else fall back."""
    mod = sys.modules.get("auditor")
    if mod is not None and hasattr(mod, attr):
        return getattr(mod, attr)
    return default
