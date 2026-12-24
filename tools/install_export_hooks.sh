#!/bin/bash
# usage: tools/install_export_hooks.sh <export-checkout-dir>
# Copies the pre-commit hook and its shared check (tools/pubcheck.sh) into the export checkout's .git/hooks.
# `./p pub` refreshes these copies itself after pubcheck.sh or the hook changes. Does not touch the working tree or history.
set -euo pipefail
SRC="$(cd "$(dirname "$0")/.." && pwd)"
DST="${1:?usage: install_export_hooks.sh <export-checkout-dir>}"
H="$(git -C "$DST" rev-parse --git-path hooks)"; case "$H" in /*) ;; *) H="$DST/$H";; esac
mkdir -p "$H"
cp "$SRC/tools/pubcheck.sh" "$H/pubcheck.sh"
cp "$SRC/tools/hooks/pre-commit-export" "$H/pre-commit"
chmod +x "$H/pre-commit" "$H/pubcheck.sh"
echo "installed pre-commit hook in $H"
