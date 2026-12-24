#!/bin/sh
cd "$(dirname "$0")"
for k in 9 10 11 12 13 14 15; do ./fast 3 1 0 $k; ./fast 3 1 1 $k; ./fast 3 1 2 $k; ./fast 3 5 0 $k; done
for k in 4 5 6 7 8 9 10 11 12 13 14; do ./fast 5 1 3 $k; ./fast 5 1 0 $k; done
./fast 3 1 0 16
