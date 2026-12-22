"""Is 'D' does not divide N~_A' (n-354a9642bb §5 target) equivalent to x* not in Z?
Lemma A' gives Delta*N_A = 3^{k_A} D_B R_w + D(...), so D | Delta*N_A <=> D | D_B*R_w.
Count codings (all primitive cycle-range necklaces S <= SMAX, all reachable codings, stuck
or not) where D' | N~_A although x* is not an integer (possible only if gcd(D, D_B) > 1).
Uses our own p270 coding enumerator (data, ours).  Usage: python3 -I dprime_vs_int.py SMAX"""
import os
import sys
from math import gcd

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "p270-cycle-steer"))
from stuck_identity import blk, delta, codings, necklaces  # noqa: E402

smax = int(sys.argv[1])
tot = hits = stuckhits = 0
ex = []
for S in range(3, smax + 1):
    for w in necklaces(S):
        s, k, r = blk(w)
        if not (3**k < 2**s < 4**k):
            continue
        D = 2**s - 3**k
        for a, b, rot, lens in codings(w):
            blocks = [a + b * n for n in lens]
            ss = [blk(p)[0] for p in blocks]
            ks = [blk(p)[1] for p in blocks]
            na = sum(2 ** sum(ss[1:j + 1]) * 3 ** sum(ks[j + 1:]) for j in range(len(blocks)))
            dl = delta(a, b)
            Dp = D // gcd(D, dl)
            tot += 1
            if na % Dp == 0 and r % D != 0:
                hits += 1
                st = len(set(lens)) >= 3
                stuckhits += st
                if len(ex) < 5:
                    sb, kb, _ = blk(b)
                    ex.append((w, a, b, D, Dp, 2**sb - 3**kb, st))
print(f"S<={smax}: codings {tot}; D'|N~_A with x* not integer: {hits} ({stuckhits} stuck)")
for e in ex:
    print("  word,A,B,D,D',D_B,stuck =", e)
