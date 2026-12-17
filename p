#!/bin/sh
# Short launcher: ./p <command> ... (same as python3 -I principia.py from the repo root)
cd "$(dirname "$0")" && exec python3 -I principia.py "$@"
