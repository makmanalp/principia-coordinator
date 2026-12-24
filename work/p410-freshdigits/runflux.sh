#!/bin/sh
cd "$(dirname "$0")"
for k in 1 2 3 4 5 6 7 8 9 10 11 12; do lg=$((2*k+12)); [ $lg -gt 33 ] && lg=33; ./flux 0 $k $lg; done
for k in 2 4 6 8 10 12; do lg=$((2*k+12)); [ $lg -gt 33 ] && lg=33; ./flux 1 $k $lg; done
