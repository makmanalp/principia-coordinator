#!/bin/bash
# Pandoro217: all runs for the central-entry audit. Usage: runall.sh A|B
cd "$(dirname "$0")"
S=${TMPDIR:-/tmp}
if [ "$1" = A ]; then
  ./entry 1 5 6 2 12 28 2 > out/w1_L2.jsonl
  ./entry -1 5 6 200 12 28 2 > out/wm1_L200.jsonl
  ./entry -1 5 6 16 12 26 2 > out/wm1_L16.jsonl
else
  ./entry 5 1 6 400 12 28 2 > out/w5_scaled_L400.jsonl
  ./entry 5 5 6 400 12 26 2 > out/w5_literal_L400.jsonl
  ./entry 1 5 6 400 12 26 2 > out/w1_L400.jsonl
fi
