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
            # - SigmaSmoothness281Verifier.lean is scheduled for retirement in PR 403af759.
            Quasiperfect/Kernel/Div3Omega8Verifier/Leaves.lean|\
            Quasiperfect/Kernel/SecondLargestVerifier/DFSState.lean|\
            Quasiperfect/Kernel/SecondLargestVerifier/Trap.lean|\
            Quasiperfect/Kernel/SigmaSmoothness281Verifier.lean)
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

        # Block unisolated Layer 2 certificate sweeps outside SoundnessTests/
        if [[ "$rel_path" != Quasiperfect/Kernel/SoundnessTests/* ]]; then
            case "$rel_path" in
                # Tracked legacy PR #1021 exceptions on main (do not add new entries):
                Quasiperfect/Kernel/Div15ConfigBVerifier/SubcaseNo17.lean|\
                Quasiperfect/Kernel/Div15ConfigBVerifier/SubcaseWith17Pos01.lean|\
                Quasiperfect/Kernel/Div15ConfigBVerifier/SubcaseWith17Pos23.lean|\
                Quasiperfect/Kernel/Div3Omega22Verifier/SubcaseQ43.lean)
                    ;;
                *)
                    SWEEP_PATTERN='(^(private[[:space:]]+)?(theorem|lemma)[[:space:]].*check[A-Za-z0-9_'\'']*.*=[[:space:]]*true[[:space:]]*:=[[:space:]]*by[[:space:]]+decide|^[[:space:]]*check[A-Za-z0-9_'\'']+.*=[[:space:]]*true[[:space:]]*:=[[:space:]]*by[[:space:]]+decide)'
                    if grep -n -E "$SWEEP_PATTERN" "$file" > /dev/null 2>&1; then
                        echo "[QUALITY ERROR] Unisolated Layer 2 certificate sweep detected in $file:"
                        grep -n -E "$SWEEP_PATTERN" "$file" | sed 's/^/  /'
                        echo "  Move heavy 'by decide' certificate sweeps to zero-Mathlib Layer 3 shards under QuasiperfectCerts/."
                        VIOLATIONS=$((VIOLATIONS + 1))
                    fi
                    ;;
            esac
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
        case "$vbase" in
            # Tracked legacy exceptions on main (do not add new entries):
            # - SigmaSmoothness281Verifier.lean is scheduled for retirement in PR 403af759.
            # - SigmaSmoothnessBHVVerifier.lean (PR #1030), Div15ConfigBVerifier.lean &
            #   Div3Omega22Verifier.lean (PR #1021) predate this gate.
            Div15ConfigBVerifier.lean|\
            Div3Omega22Verifier.lean|\
            SigmaSmoothness281Verifier.lean|\
            SigmaSmoothnessBHVVerifier.lean)
                continue
                ;;
        esac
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
