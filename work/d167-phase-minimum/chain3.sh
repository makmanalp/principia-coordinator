#!/bin/sh
# three- and four-excursion chains (exact); run from the repo root
cd "$(dirname "$0")"
for s in "45,9 45,14 45,18" "45,8 45,10 45,15" "45,10 45,15 45,19" "40,8 40,9 40,10 40,11"; do python3 -I -u multi.py "$s"; done
