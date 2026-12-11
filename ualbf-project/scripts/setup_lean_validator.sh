#!/usr/bin/env bash
set -euo pipefail

# Provision the pinned Lean 4 toolchain from ualbf-project/lean4-proofs/lean-toolchain
# and build the standalone Lean 4 proof-tree validator binary (`lake build validator`).

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
REPO_ROOT="$(cd "${PROJECT_DIR}/.." && pwd)"
LEAN_DIR="${PROJECT_DIR}/lean4-proofs"
TOOLCHAIN_FILE="${LEAN_DIR}/lean-toolchain"
VALIDATOR_BIN="${LEAN_DIR}/.lake/build/bin/validator"

METHOD="auto"
INSTALL_DIR=""
SKIP_VERIFICATION_LIB=0

usage() {
    cat <<'EOF'
Usage: setup_lean_validator.sh [OPTIONS]

Provision the pinned Lean 4 toolchain (from ualbf-project/lean4-proofs/lean-toolchain)
and build the compiled Lean 4 proof-tree validator executable.

Options:
  --method <auto|elan|nix>   Provisioning method (default: auto)
  --install-dir <dir>        Copy the built validator binary into <dir>/validator
  --skip-verification-lib    Skip building libverification_lib before linking validator
  -h, --help                 Show this help message and exit
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --method)
            if [[ $# -lt 2 ]]; then
                echo "Error: --method requires a value (auto, elan, or nix)." >&2
                exit 2
            fi
            METHOD="$2"
            shift 2
            ;;
        --install-dir)
            if [[ $# -lt 2 ]]; then
                echo "Error: --install-dir requires a directory path." >&2
                exit 2
            fi
            INSTALL_DIR="$2"
            shift 2
            ;;
        --skip-verification-lib)
            SKIP_VERIFICATION_LIB=1
            shift
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            echo "Error: Unknown option '$1'." >&2
            usage >&2
            exit 2
            ;;
    esac
done

case "${METHOD}" in
    auto|elan|nix) ;;
    *)
        echo "Error: Invalid --method '${METHOD}' (expected auto, elan, or nix)." >&2
        exit 2
        ;;
esac

if [[ ! -f "${TOOLCHAIN_FILE}" ]]; then
    echo "Error: Lean toolchain file not found at '${TOOLCHAIN_FILE}'." >&2
    exit 1
fi

TOOLCHAIN="$(tr -d '[:space:]' < "${TOOLCHAIN_FILE}")"
if [[ -z "${TOOLCHAIN}" ]]; then
    echo "Error: Lean toolchain file '${TOOLCHAIN_FILE}' is empty." >&2
    exit 1
fi

# Extract version number (e.g. 4.30.0 from leanprover/lean4:v4.30.0)
EXPECTED_VERSION="${TOOLCHAIN##*:}"
EXPECTED_VERSION="${EXPECTED_VERSION#v}"

echo "[setup_lean_validator] Pinned toolchain: ${TOOLCHAIN} (expected version: ${EXPECTED_VERSION})"

ensure_verification_lib() {
    if [[ "${SKIP_VERIFICATION_LIB}" -eq 1 ]]; then
        echo "[setup_lean_validator] Skipping verification-lib build (--skip-verification-lib)."
        return 0
    fi

    local existing_lib=""
    for candidate in \
        "${PROJECT_DIR}/target/release/libverification_lib.so" \
        "${PROJECT_DIR}/target/release/libverification_lib.dylib" \
        "${PROJECT_DIR}/verification-lib/target/release/libverification_lib.so" \
        "${PROJECT_DIR}/verification-lib/target/release/libverification_lib.dylib"; do
        if [[ -f "${candidate}" ]]; then
            existing_lib="${candidate}"
            break
        fi
    done

    if [[ -n "${existing_lib}" ]]; then
        echo "[setup_lean_validator] Reusing existing verification_lib: ${existing_lib}"
        return 0
    fi

    echo "[setup_lean_validator] Building libverification_lib (required to link validator)..."
    if command -v make >/dev/null 2>&1; then
        make -C "${PROJECT_DIR}" verification-lib
    elif command -v cargo >/dev/null 2>&1; then
        (cd "${PROJECT_DIR}/verification-lib" && cargo rustc --release --lib --features python,signing --crate-type cdylib)
    else
        echo "Error: Neither 'make' nor 'cargo' is available to build libverification_lib." >&2
        exit 1
    fi
}

verify_lean_version() {
    if ! command -v lean >/dev/null 2>&1 || ! command -v lake >/dev/null 2>&1; then
        echo "Error: 'lean' and 'lake' must be on PATH after toolchain setup." >&2
        exit 1
    fi
    local actual_version
    actual_version="$(cd "${LEAN_DIR}" && lean --version)"
    echo "[setup_lean_validator] Active Lean: ${actual_version}"
    if [[ "${actual_version}" != *"${EXPECTED_VERSION}"* ]]; then
        echo "Error: Active Lean version does not match pinned toolchain '${TOOLCHAIN}' (expected '${EXPECTED_VERSION}')." >&2
        exit 1
    fi
}

provision_with_elan() {
    local elan_home="${ELAN_HOME:-${HOME}/.elan}"
    local elan_bin="${elan_home}/bin"
    if [[ -d "${elan_bin}" ]]; then
        export PATH="${elan_bin}:${PATH}"
    fi

    if ! command -v elan >/dev/null 2>&1; then
        if ! command -v curl >/dev/null 2>&1; then
            echo "Error: 'curl' is required to install elan." >&2
            exit 1
        fi
        echo "[setup_lean_validator] Installing elan with toolchain ${TOOLCHAIN}..."
        curl --proto '=https' --tlsv1.2 -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
            | sh -s -- -y --no-modify-path --default-toolchain "${TOOLCHAIN}"
        export PATH="${elan_bin}:${PATH}"
    fi

    if ! elan toolchain list | grep -Fq "${TOOLCHAIN}"; then
        echo "[setup_lean_validator] Installing Lean toolchain ${TOOLCHAIN} via elan..."
        elan toolchain install "${TOOLCHAIN}"
    else
        echo "[setup_lean_validator] Lean toolchain ${TOOLCHAIN} is already installed in elan."
    fi

    verify_lean_version
    ensure_verification_lib

    echo "[setup_lean_validator] Building validator with 'lake build validator'..."
    (cd "${LEAN_DIR}" && lake build validator)
}

provision_with_nix() {
    if ! command -v nix >/dev/null 2>&1; then
        echo "Error: 'nix' is not installed or not on PATH." >&2
        exit 1
    fi

    ensure_verification_lib
    echo "[setup_lean_validator] Building validator inside Nix devShell..."
    (
        cd "${REPO_ROOT}"
        nix develop --command bash -euo pipefail -c \
            "cd '${LEAN_DIR}' && lake build validator"
    )
}

if [[ "${METHOD}" == "nix" ]]; then
    provision_with_nix
elif [[ "${METHOD}" == "elan" ]]; then
    provision_with_elan
else
    # auto mode: prefer existing matching lean/lake or elan; otherwise install elan if curl is available, else try nix.
    ELAN_BIN_DIR="${ELAN_HOME:-${HOME}/.elan}/bin"
    if [[ -d "${ELAN_BIN_DIR}" ]]; then
        export PATH="${ELAN_BIN_DIR}:${PATH}"
    fi

    if command -v elan >/dev/null 2>&1; then
        provision_with_elan
    elif command -v lean >/dev/null 2>&1 && command -v lake >/dev/null 2>&1 \
        && (cd "${LEAN_DIR}" && lean --version) | grep -Fq "${EXPECTED_VERSION}"; then
        verify_lean_version
        ensure_verification_lib
        echo "[setup_lean_validator] Building validator with 'lake build validator'..."
        (cd "${LEAN_DIR}" && lake build validator)
    elif command -v curl >/dev/null 2>&1; then
        provision_with_elan
    elif command -v nix >/dev/null 2>&1; then
        provision_with_nix
    else
        echo "Error: Cannot provision Lean ${TOOLCHAIN}: neither elan, curl, nor nix is available." >&2
        exit 1
    fi
fi

if [[ ! -x "${VALIDATOR_BIN}" ]]; then
    echo "Error: Expected compiled validator binary at '${VALIDATOR_BIN}' was not produced or is not executable." >&2
    exit 1
fi

FINAL_BIN="${VALIDATOR_BIN}"
if [[ -n "${INSTALL_DIR}" ]]; then
    mkdir -p "${INSTALL_DIR}"
    cp -f "${VALIDATOR_BIN}" "${INSTALL_DIR}/validator"
    chmod +x "${INSTALL_DIR}/validator"
    FINAL_BIN="$(cd "${INSTALL_DIR}" && pwd)/validator"
    echo "[setup_lean_validator] Installed validator binary to: ${FINAL_BIN}"
fi

echo "[setup_lean_validator] Validator binary ready: ${FINAL_BIN}"
