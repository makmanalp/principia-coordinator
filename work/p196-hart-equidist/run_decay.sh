#!/bin/zsh
cd <repo>/work/p196-hart-equidist
for spec in "3 1 5 0" "3 5 5 0" "3 -1 5 0" "3 5 7 0" "3 1 7 0" "5 1 3 0" "5 1 7 0"; do
  python3 -I transfer.py ${=spec} 1 2 3 4 5 6 7 8 9 10 11
done
