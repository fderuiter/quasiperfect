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

    # Enforce <= 500 LOC modularity limit on Layer 2 Quasiperfect/Kernel/ files
    if [[ "$file" == "$TARGET_ROOT/Quasiperfect/Kernel/"* ]]; then
        rel_path="${file#"$TARGET_ROOT"/}"
        case "$rel_path" in
            # Tracked legacy exceptions on main (do not add new entries):
            Quasiperfect/Kernel/Div3Omega8Verifier/Leaves.lean|\
            Quasiperfect/Kernel/SecondLargestVerifier/DFSState.lean|\
            Quasiperfect/Kernel/SecondLargestVerifier/Trap.lean)
                ;;
            *)
                line_count=$(wc -l < "$file")
                if [ "$line_count" -gt 500 ]; then
                    echo "[QUALITY ERROR] Layer 2 kernel file exceeds 500 LOC ($line_count lines): $file"
                    echo "  Split into focused submodules under Quasiperfect/Kernel/ behind a thin root facade."
                    VIOLATIONS=$((VIOLATIONS + 1))
                fi
                ;;
        esac
    fi

    # Enforce Layer 2 / Layer 3 separation across ALL of Quasiperfect/
    if [[ "$file" == "$TARGET_ROOT/Quasiperfect/"* ]]; then
        rel_path="${file#"$TARGET_ROOT"/}"
        base_name="$(basename "$file")"

        # Reject any *Cert*.lean certificate modules in Quasiperfect/ outside Quasiperfect/Kernel/
        if [[ "$rel_path" != Quasiperfect/Kernel/* && "$base_name" == *Cert*.lean ]]; then
            case "$rel_path" in
                # Pre-existing algebraic CRT & small Pocklington primality helper (not a reflective sweep):
                Quasiperfect/PeriodicValuation/Certs.lean)
                    ;;
                *)
                    echo "[QUALITY ERROR] Layer 3 certificate file placed inside Layer 2 Quasiperfect/: $file"
                    echo "  Relocate certificate modules (*Cert*.lean) to QuasiperfectCerts/."
                    VIOLATIONS=$((VIOLATIONS + 1))
                    ;;
            esac
        fi

        # Block unisolated Layer 2 certificate sweeps across all of Quasiperfect/
        # (excluding Kernel/SoundnessTests/ and *Tests.lean)
        if [[ "$rel_path" != Quasiperfect/Kernel/SoundnessTests/* && "$rel_path" != Quasiperfect/*Tests.lean && "$rel_path" != Quasiperfect/Kernel/*Tests.lean ]]; then
            sweep_hits="$(python3 - "$file" "$rel_path" <<'PYEOF'
import re, sys

path = sys.argv[1]
rel_path = sys.argv[2]
text = open(path, encoding="utf-8").read()
# Strip Lean block comments /- ... -/ and line comments -- ... while preserving newlines
text = re.sub(r'/-[\s\S]*?-/', lambda m: '\n' * m.group(0).count('\n'), text)
text = re.sub(r'--[^\n]*', '', text)

# Pre-existing non-certificate analytical/demo files with tracked helper sweeps
LEGACY_ALLOWED_FILES = {
    "Quasiperfect/AnalyticalLowerBound.lean",
    "Quasiperfect/AbundancyBound.lean",
    "Quasiperfect/FarkasFrontier.lean",
    "Quasiperfect/LRATFrontier.lean",
}

if rel_path in LEGACY_ALLOWED_FILES:
    sys.exit(0)

# Split into top-level declaration blocks starting at column 0
decl_starts = [m.start() for m in re.finditer(
    r'^(?:(?:@\[[^\]]*\]\s*\n)*(?:private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|inductive|structure|instance|class|axiom|opaque|end|namespace|section)\b)',
    text, re.MULTILINE)]
decl_starts.append(len(text))

for idx in range(len(decl_starts) - 1):
    block = text[decl_starts[idx]:decl_starts[idx + 1]]
    m = re.match(
        r'^(?:@\[[^\]]*\]\s*\n)*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_\']+)\b',
        block)
    if not m:
        continue
    name = m.group(1)
    if rel_path.startswith("Quasiperfect/Kernel/") and (
        name.startswith("test_")
        or name.startswith("coupledDemo")
        or name.startswith("ratDemo")
        or name in {
            "coprime15Omega9Cert_valid",
            "coprime21Omega9Cert_valid",
            "div3Omega8Cert_valid",
            "small_admissible_no17_tree",
        }
    ):
        continue
    pos = block.find(":=")
    if pos == -1:
        continue
    sig = block[:pos]
    body = block[pos + 2:].strip()
    if not re.fullmatch(r'(?:by\s+decide(?:\s+\+kernel)?|rfl)', body):
        continue
    # Flag boolean `= true` sweeps, `check*` calls, and `bhv*` filter summary evaluations
    if re.search(r'=\s*true\b', sig) or re.search(r'\b(?:check|bhv)[A-Za-z0-9_\']*\b', sig):
        line_no = text[:decl_starts[idx]].count('\n') + 1
        print(f"{line_no}: {name}")
PYEOF
            )"
            if [ -n "$sweep_hits" ]; then
                echo "[QUALITY ERROR] Unisolated Layer 2 certificate sweep detected in $file:"
                printf '%s\n' "$sweep_hits" | sed 's/^/  /'
                echo "  Move heavy 'by decide' / 'rfl' certificate sweeps to zero-Mathlib Layer 3 shards under QuasiperfectCerts/."
                VIOLATIONS=$((VIOLATIONS + 1))
            fi
        fi
    fi
done <<< "$LEAN_FILES"

# Verify RefutationTree registration for every Quasiperfect/Kernel/*Verifier.lean module
REFUTATION_SOUNDNESS="$TARGET_ROOT/Quasiperfect/Kernel/RefutationTree/Soundness.lean"
if [ -f "$REFUTATION_SOUNDNESS" ]; then
    while IFS= read -r vfile; do
        if [ -z "$vfile" ]; then
            continue
        fi
        vbase="$(basename "$vfile")"
        vstem="${vbase%.lean}"
        vprefix="${vstem%Verifier}"
        registered=0
        if grep -q "Quasiperfect\.Kernel\.${vstem}" "$REFUTATION_SOUNDNESS"; then
            registered=1
        elif grep -q "RefutationTree" "$vfile"; then
            registered=1
        elif [ -d "$TARGET_ROOT/Quasiperfect/Kernel/${vstem}" ] && \
             grep -rq "RefutationTree" "$TARGET_ROOT/Quasiperfect/Kernel/${vstem}"; then
            registered=1
        elif [ -f "$TARGET_ROOT/Quasiperfect/Kernel/${vprefix}Core.lean" ] && \
             grep -q "RefutationTree" "$TARGET_ROOT/Quasiperfect/Kernel/${vprefix}Core.lean"; then
            registered=1
        fi
        if [ "$registered" -eq 0 ]; then
            echo "[QUALITY ERROR] Kernel verifier is not registered with RefutationTree: $vfile"
            echo "  Register a LeafPlugin / RefutationTree bridge in Quasiperfect/Kernel/RefutationTree/."
            VIOLATIONS=$((VIOLATIONS + 1))
        fi
    done < <(find "$TARGET_ROOT/Quasiperfect/Kernel" -maxdepth 1 -type f -name "*Verifier.lean" | sort)
fi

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
