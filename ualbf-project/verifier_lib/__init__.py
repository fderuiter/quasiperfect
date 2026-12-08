"""Internal implementation package for verify_cert.py."""

import sys
from typing import Any


def resolve_verify_cert_attr(attr_name: str, default: Any) -> Any:
    """Resolve an attribute on the verify_cert facade if loaded, else fallback.

    Preserves monkeypatch/mock.patch compatibility for callers patching
    attributes on the top-level ``verify_cert`` module.
    """
    mod = sys.modules.get("verify_cert")
    if mod is not None and hasattr(mod, attr_name):
        return getattr(mod, attr_name)
    return default
