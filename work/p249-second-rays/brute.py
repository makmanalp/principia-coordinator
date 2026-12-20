"""Independent exhaustive check (written from the statement, no greedy): enumerate every word (e_1 >= 2, e_i >= 1)
of total exponent <= Emax from f = -c/(q-2), record point -> lengths, and compare with greedy.words_to on every point,
and with the trunk points of gap H followed by ones.  python3 -I brute.py Emax q c   (Emax <= 18: ~2^Emax words)"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as R
from collections import defaultdict
from greedy import words_to, trunk_word

Emax = int(sys.argv[1]); q = int(sys.argv[2]); c = int(sys.argv[3])
assert Emax <= 18, "memory cap: Emax <= 18"
f = R(-c, q - 2)
reach = defaultdict(lambda: defaultdict(set))   # E -> point -> lengths


def rec(x, E, n):
    reach[E][x].add(n)
    for e in range(1, Emax - E + 1):
        rec((q * x + c) / 2 ** e, E + e, n + 1)


for a in range(2, Emax + 1):
    rec((q * f + c) / 2 ** a, a, 1)
bad = total = 0
for E, pts in reach.items():
    for x, lens in pts.items():
        total += 1
        g = sorted(len(w) for w in words_to(x, q, c))
        if g != sorted(lens):
            bad += 1
            if bad < 5:
                print("MISMATCH", E, x, sorted(lens), g)
seen = {}
clash = 0
for E, pts in reach.items():
    for x in pts:
        if x in seen and seen[x] != E:
            clash += 1
        seen[x] = E
print(f"q={q} c={c} Emax={Emax}: points {total}, greedy mismatches {bad}, fixed-cost clashes {clash}")
gl = 2 if q == 3 else 1
for H in range(3, Emax):
    w = trunk_word([(H, Emax)], q)
    x = f; E = 0; verdict = []
    for t, e in enumerate(w, 1):
        x = (q * x + c) / 2 ** e; E += e
        if E > Emax:
            break
        if t > gl:
            verdict.append(max(reach[E].get(x, {0})) - t)
    if verdict:
        print(f"  H={H}: brute gains at trunk points t={gl + 1}..: {verdict}")
