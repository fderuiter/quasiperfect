#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

sudo apt-get update -qq
sudo apt-get install -y --no-install-recommends \
  build-essential \
  curl \
  git \
  libz3-dev \
  libgmp-dev \
  libuv1-dev \
  libclang-dev \
  m4 \
  pkg-config \
  python3 \
  python3-pip \
  python3-venv \
  shellcheck

if ! command -v rustup >/dev/null 2>&1; then
  curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain 1.96.0
  # shellcheck disable=SC1091
  . "$HOME/.cargo/env"
fi
rustup component add clippy rustfmt llvm-tools-preview || true

if ! command -v elan >/dev/null 2>&1; then
  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
fi

# Prebuild verification_lib (-lverification_lib) and fetch Mathlib4 .olean cache.
# Mathlib4 cache fetch is non-fatal for offline or rate-limited environments (matching Makefile lean-cache).
cd ualbf-project
make verification-lib
if ! make lean-cache; then
  echo "Warning: make lean-cache failed (offline or rate-limited); continuing." >&2
fi

cat <<'EOF'

Dev Container setup complete.
Next step: run "Developer: Reload Window" in VS Code—or open ualbf.code-workspace via "File: Open Workspace from File..."—so the Lean 4 and Rust extensions pick up the installed toolchains.
EOF
