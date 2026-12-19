#!/usr/bin/env bash
set -euo pipefail

# ualbf-project/scripts/check-code-quality.sh
# Automated Repository Quality Check Script
# Scans Lean files for prompt breakdown tags and synthetic tactic macros.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

DEFAULT_REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
TARGET_ROOT="${1:-$DEFAULT_REPO_ROOT}"
TARGET_ROOT="${TARGET_ROOT%/}"
SCAN_ROOTS=(
    "$TARGET_ROOT/NumberTheory.lean"
    "$TARGET_ROOT/Quasiperfect.lean"
    "$TARGET_ROOT/QuasiperfectCerts.lean"
    "$TARGET_ROOT/Search.lean"
    "$TARGET_ROOT/NumberTheory"
    "$TARGET_ROOT/Quasiperfect"
    "$TARGET_ROOT/QuasiperfectCerts"
    "$TARGET_ROOT/Search"
)
LEAN_DIR="$TARGET_ROOT"

echo "Scanning Lean source files in: $LEAN_DIR"

VIOLATIONS=0

# Pattern 1: Prompt breakdown tags & prompt artifact patterns
PROMPT_TAG_PATTERN='\b5[a-z]\b|\b5[a-z]_[0-9]+\b|\[source[0-9]+\]'

# Pattern 2: Synthetic tactic macro definitions in proof files
TACTIC_MACRO_PATTERN='^\s*(macro|elab)\s+"[^"]+"'

LEAN_FILES="$(find "${SCAN_ROOTS[@]}" -type d -name ".lake" -prune -o -type f -name "*.lean" -print)"

while IFS= read -r file; do
    if [ -z "$file" ]; then
        continue
    fi

    # Check for prompt breakdown tags
    if grep -n -E "$PROMPT_TAG_PATTERN" "$file" > /dev/null 2>&1; then
        echo "[QUALITY ERROR] Prompt artifact/breakdown tag detected in $file:"
        grep -n -E "$PROMPT_TAG_PATTERN" "$file" | sed 's/^/  /'
        VIOLATIONS=$((VIOLATIONS + 1))
    fi

    # Check for synthetic tactic macros in proof files
    if grep -n -E "$TACTIC_MACRO_PATTERN" "$file" > /dev/null 2>&1; then
        echo "[QUALITY ERROR] Tactic macro definition detected in $file:"
        grep -n -E "$TACTIC_MACRO_PATTERN" "$file" | sed 's/^/  /'
        VIOLATIONS=$((VIOLATIONS + 1))
    fi

    # Enforce <= 500 LOC modularity limit on Layer 1 NumberTheory/ files
    if [[ "$file" == "$TARGET_ROOT/NumberTheory/"* ]]; then
        line_count=$(wc -l < "$file")
        if [ "$line_count" -gt 500 ]; then
            echo "[QUALITY ERROR] Layer 1 file exceeds 500 LOC ($line_count lines): $file"
            echo "  Split into focused submodules under NumberTheory/ behind a thin root re-export."
            VIOLATIONS=$((VIOLATIONS + 1))
        fi
    fi
done <<< "$LEAN_FILES"

if [ "$VIOLATIONS" -ne 0 ]; then
    echo "=================================================="
    echo "FAILED: Found $VIOLATIONS code quality violation(s) in Lean proof files."
    echo "=================================================="
    exit 1
fi

echo "=================================================="
echo "PASSED: All Lean proof files satisfied code quality standards."
echo "=================================================="
exit 0
