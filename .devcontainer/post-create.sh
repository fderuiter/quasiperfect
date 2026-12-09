#!/usr/bin/env bash
set -euo pipefail

# Ensure Nix is on PATH in non-login shells.
if ! command -v nix >/dev/null 2>&1; then
  if [ -f /nix/var/nix/profiles/default/etc/profile.d/nix-daemon.sh ]; then
    # shellcheck disable=SC1091
    . /nix/var/nix/profiles/default/etc/profile.d/nix-daemon.sh
  elif [ -f "$HOME/.nix-profile/etc/profile.d/nix.sh" ]; then
    # shellcheck disable=SC1091
    . "$HOME/.nix-profile/etc/profile.d/nix.sh"
  fi
fi

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

ENV_DIR="$HOME/.config/ualbf"
ENV_FILE="$ENV_DIR/nix-devshell-env.sh"
mkdir -p "$ENV_DIR"

# Export the flake.nix devShells.default environment (PATH and required FFI/Z3/Lean vars)
# so the VS Code remote server, extension host, and integrated terminals inherit it.
nix develop .#default --command bash -euo pipefail -c '
  env_file="$1"
  {
    printf "# Generated from flake.nix devShells.default by .devcontainer/post-create.sh\n"
    printf "export PATH=%q:\"\${PATH}\"\n" "$PATH"
    for var in CPATH LEAN_SYSROOT LIBCLANG_PATH Z3_SYS_Z3_HEADER Z3_LIBRARY_PATH_OVERRIDE PKG_CONFIG_PATH NIX_CFLAGS_COMPILE NIX_LDFLAGS; do
      if [ -n "${!var:-}" ]; then
        printf "export %s=%q\n" "$var" "${!var}"
      fi
    done
  } > "$env_file"
' _ "$ENV_FILE"

SOURCE_LINE='[ -f "$HOME/.config/ualbf/nix-devshell-env.sh" ] && . "$HOME/.config/ualbf/nix-devshell-env.sh"'
for rc_file in "$HOME/.profile" "$HOME/.bashrc"; do
  touch "$rc_file"
  if ! grep -Fq "$SOURCE_LINE" "$rc_file"; then
    printf '\n%s\n' "$SOURCE_LINE" >> "$rc_file"
  fi
done

# Prebuild verification_lib (-lverification_lib) and fetch Mathlib4 .olean cache inside nix develop.
# Mathlib4 cache fetch is non-fatal for offline or rate-limited environments (matching Makefile lean-cache).
nix develop .#default --command bash -euo pipefail -c '
  cd ualbf-project
  make verification-lib
  if ! make lean-cache; then
    echo "Warning: make lean-cache failed (offline or rate-limited); continuing." >&2
  fi
'

cat <<'EOF'

Dev Container setup complete.
Exported the Nix devShell environment to ~/.config/ualbf/nix-devshell-env.sh (sourced from ~/.profile and ~/.bashrc).
Next step: run "Developer: Reload Window" in VS Code—or open ualbf.code-workspace via "File: Open Workspace from File..."—so the Lean 4 and Rust extensions inherit the exported Nix environment variables.
EOF
