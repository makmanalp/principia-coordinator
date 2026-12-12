#!/bin/sh
# Fetch the landed Lean files the checker parses into DIR (default ../data/floor-eligibility-lean, gitignored).
DIR=${1:-$(dirname "$0")/../data/floor-eligibility-lean}; mkdir -p "$DIR"
for f in $(cat "$(dirname "$0")/lean_files.txt"); do
  for d in Collatz/Community/Ledger Collatz/Ledger; do
    curl -s "https://principia-math.com/api/collatz/file?path=$d/$f.lean&raw=1" -o "$DIR/$f.lean"
    head -c 9 "$DIR/$f.lean" | grep -q '{"error"' || break
  done
done
