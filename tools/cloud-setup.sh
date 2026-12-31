#!/usr/bin/env bash
# Setup for a fresh cloud/Linux clone (docs/NEW-MACHINE.md): rsync (apt-get, skipped when present), then `uv sync`,
# which brings the Python side including the hf CLI (.venv/bin/hf, dependency group "publish"). No credentials here:
# log in afterwards (`gh auth login`, `.venv/bin/hf auth login` or HF_TOKEN), copy ~/.config/principia/secrets.env by hand.
set -euo pipefail
cd "$(dirname "$0")/.."
# rsync (site step, ./p pub) and zstd (unpacking a .zst pack on Python < 3.14)
if ! command -v rsync >/dev/null 2>&1 || ! command -v zstd >/dev/null 2>&1; then
  SUDO=""
  if [ "$(id -u)" -ne 0 ]; then SUDO="sudo"; fi
  if command -v apt-get >/dev/null 2>&1; then
    $SUDO apt-get update -qq && $SUDO apt-get install -y -qq rsync zstd
  else
    echo "cloud-setup: rsync or zstd is missing and there is no apt-get: install them by hand" >&2
  fi
fi
if ! command -v uv >/dev/null 2>&1; then
  echo "cloud-setup: uv is missing (https://docs.astral.sh/uv/)" >&2
  exit 1
fi
uv sync -q
# ./p runs the system `python3 -I`, not .venv: it must be >= 3.11
python3 -I -c 'import sys; sys.exit(sys.version_info < (3, 11))' 2>/dev/null \
  || echo "cloud-setup: system python3 is missing or older than 3.11; ./p needs it on PATH" >&2
echo "cloud-setup: done. Next: logins, ./p data fetch ..., ./p data unpack DIR, ./p chores --doctor"
