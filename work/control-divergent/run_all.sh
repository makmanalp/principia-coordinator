#!/bin/sh
# All forest + audit runs of the divergent-map control.  Stdlib Python, exact integers.
cd "$(dirname "$0")"
run() { echo "== $*"; python3 -I ctl.py "$@" --out out; }
{
run audit c31    desc  --levels 20 --N 100000
run audit c51    desc  --levels 18 --N 100000
run audit ouro   desc  --levels 16 --N 100000
run audit mat    desc  --levels 11 --N 100000
run audit plant1 desc  --levels 18 --N 100000
run audit plant2 desc  --levels 17 --N 100000
} > logs/desc.log 2>&1
{
run audit c31    merge --levels 18 --N 100000
run audit c31    relay --levels 18 --N 100000
run audit c31    relay --levels 18 --N 100000 --C 8
run audit c51    merge --levels 17 --N 100000
run audit c51    relay --levels 17 --N 100000
run audit c51    relay --levels 17 --N 100000 --C 8
run audit ouro   merge --levels 15 --N 100000
run audit ouro   relay --levels 15 --N 100000
run audit ouro   relay --levels 15 --N 100000 --C 8
run audit mat    relay --levels 10 --N 100000 --C 8
run audit plant1 relay --levels 16 --N 100000 --C 8
run audit plant2 relay --levels 15 --N 100000 --C 8
} > logs/pairs.log 2>&1
{
run audit c31    relay --levels 16 --N 100000 --C 8 --F 16/1
run audit c51    relay --levels 16 --N 100000 --C 8 --F 16/1
run audit ouro   relay --levels 14 --N 100000 --C 8 --F 16/1
run audit plant1 relay --levels 15 --N 100000 --C 8 --F 16/1
} > logs/unsound_price.log 2>&1
echo ALL DONE
