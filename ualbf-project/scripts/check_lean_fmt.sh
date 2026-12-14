#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
TARGET_DIR="${1:-$REPO_ROOT}"
TMP_FILE="$(mktemp "${TMPDIR:-/tmp}/check_lean_fmt.XXXXXX")"
trap 'rm -f "$TMP_FILE"' EXIT

BAD_FILES=0
cd "$TARGET_DIR"

if [ -d "NumberTheory" ] && [ -d "Quasiperfect" ] && [ -d "Search" ]; then
    SCAN_ROOTS=(NumberTheory.lean Quasiperfect.lean QuasiperfectCerts.lean Search.lean NumberTheory Quasiperfect QuasiperfectCerts Search)
else
    SCAN_ROOTS=(.)
fi

while IFS= read -r file; do
    awk '
        {
            sub(/[ \t]+$/, "");  # Remove trailing whitespace
            gsub(/\t/, "    ");  # Replace tabs with 4 spaces
            print
        }
    ' "$file" > "$TMP_FILE"

    if ! diff -u "$file" "$TMP_FILE"; then
        echo "Formatting error in $file"
        BAD_FILES=1
    fi
done < <(find "${SCAN_ROOTS[@]}" -type d -name ".lake" -prune -o -type f -name "*.lean" -print)

if [ "$BAD_FILES" -ne 0 ]; then
    echo "Lean formatting checks failed. Please fix the files listed above."
    exit 1
fi

echo "Lean formatting checks passed."
