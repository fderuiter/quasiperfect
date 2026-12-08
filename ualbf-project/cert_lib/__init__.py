"""Internal subpackage for certificate JSON loading, schema validation, signing, and envelopes."""

import sys
from typing import Any


def resolve_cert_util_attr(attr: str, default: Any) -> Any:
    """Resolve an attribute from the cert_util facade module if loaded, else fall back."""
    mod = sys.modules.get("cert_util")
    if mod is not None and hasattr(mod, attr):
        return getattr(mod, attr)
    return default
