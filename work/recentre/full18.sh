#!/bin/sh
cd "$(dirname "$0")"
for p in T AT A; do printf '%s depth 18: ' $p; ./mycheck 18 < lab_$p.txt; done
