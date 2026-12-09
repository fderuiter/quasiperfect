"""Internal implementation package for reference_search.py."""

from __future__ import annotations

import sys
from typing import Any


def resolve_reference_search_attr(attr_name: str, default: Any) -> Any:
    """Resolve an attribute on the reference_search facade if loaded, else fallback.

    Preserves monkeypatch/mock.patch compatibility for callers patching
    attributes on the top-level ``reference_search`` module.
    """
    mod = sys.modules.get("reference_search")
    if mod is not None and hasattr(mod, attr_name):
        return getattr(mod, attr_name)
    return default
