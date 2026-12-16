#!/bin/bash
# compare C matched counts with ref.py at lg=11 (q=1,5,-1); prints PASS/FAIL per line
lg=11
for q in 1 5 -1; do
 python3 ref.py $q $lg > /tmp/ref_$q.txt 2>&1
 g(){ ./fast $q $lg "$@" | sed -n 's/.*matched=\([0-9]*\).*/\1/p'; }
 r(){ grep -F "$1" /tmp/ref_$q.txt | sed -n 's/.*matched=\([0-9]*\).*/\1/p'; }
 chk(){ a=$(g "${@:2}"); b=$(r "$1"); [ "$a" = "$b" ] && echo "PASS q=$q $1 ($a)" || echo "FAIL q=$q $1 C=$a ref=$b"; }
 chk "plain: " plain
 chk "drop 100/101" drop 100 101; chk "drop 1/1" drop 1 1; chk "drop 1/2" drop 1 2
 chk "res kind0 m=3" res 0 3; chk "res kind0 m=9" res 0 9; chk "res kind1 m=3" res 1 3; chk "res kind3 m=9" res 3 9
 chk "filt rho=2" filt 2 1; chk "cap 600" cap 600
 chk "hk dom lam=1" hk 0 1; chk "hk dom lam=2" hk 0 2; chk "hk mult lam=2" hk 1 2; chk "hk keep:" hk 2 0
 chk "hk keepany" hk 3 0; chk "hk dom-swap lam=2" hk 4 2; chk "hk maxout lam=2" hk 5 2
done
