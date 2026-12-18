#!/bin/bash
# usage: tools/install_hooks.sh
# Installs tools/hooks/pre-commit (quick tests + eval baseline check) into this repo's hooks dir (shared by its worktrees).
# Refuses to overwrite a different existing pre-commit hook. Re-run after editing the script. Skip a commit: --no-verify.
set -euo pipefail
SRC="$(cd "$(dirname "$0")/.." && pwd)"
H="$(git -C "$SRC" rev-parse --git-path hooks)"; case "$H" in /*) ;; *) H="$SRC/$H";; esac
mkdir -p "$H"
if [ -e "$H/pre-commit" ] && ! cmp -s "$SRC/tools/hooks/pre-commit" "$H/pre-commit"; then
  echo "a different pre-commit hook exists in $H; move it away first" >&2; exit 1
fi
cp "$SRC/tools/hooks/pre-commit" "$H/pre-commit"; chmod +x "$H/pre-commit"
echo "installed pre-commit hook in $H"
