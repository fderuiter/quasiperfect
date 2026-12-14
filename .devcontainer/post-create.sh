#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

sudo apt-get update -qq
sudo apt-get install -y --no-install-recommends \
  build-essential \
  curl \
  git \
  python3 \
  python3-pip \
  python3-venv \
  shellcheck

if ! command -v elan >/dev/null 2>&1; then
  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
fi

# Fetch Mathlib4 .olean cache (non-fatal for offline or rate-limited environments).
cd ualbf-project
if ! make lean-cache; then
  echo "Warning: make lean-cache failed (offline or rate-limited); continuing." >&2
fi

cat <<'EOF'

Dev Container setup complete.
Next step: run "Developer: Reload Window" in VS Code—or open ualbf.code-workspace via "File: Open Workspace from File..."—so the Lean 4 extension picks up the installed toolchain.
EOF
