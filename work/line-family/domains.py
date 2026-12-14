#!/usr/bin/env python3 -I
"""True 3-adic domain of every hop: the ball U = U_leaf mod 3^e on which the SAME helper form (same parity words,
same catalogue receipt) is an integer in its class.  e = (31 + v3(m) - v3(slope)) + v3(class modulus).
J: class modulus = gate slope (catalogue_rebuilt.tsv, receipt book[index]).  P/F/D/V: lower bound only (mod 9)."""
import sys, json
from collections import Counter
L = json.load(open(sys.argv[1]))
cat = {}
for line in open(sys.argv[2]):
    if line.startswith("#"): continue
    x, y, st, rc = line.split("\t")
    p = rc.strip().split(":")
    if p[0] == "I": cat[(p[1], int(p[2]))] = (int(p[3]), int(p[4]))
def v3(n):
    k = 0
    while n % 3 == 0: n //= 3; k += 1
    return k
hist = Counter(); slack = Counter(); kinds = Counter(); rows = []
for x in L:
    E = 31 + v3(x["m"]); es = []; exact = True
    for h in x["hops"]:
        f0, f1 = int(h["form"][0]), int(h["form"][1])
        a = E - v3(f1)
        if h["kind"] == "J":
            bk, i = h["src"][:-1].split("["); bk = bk[:-4] if bk.endswith("Path") else bk
            g0, gs = cat[(bk, int(i))]
            assert (f0 - g0) % gs == 0 and f1 % gs == 0
            e = a + max(2, v3(gs))
        else:
            e = a + 2; exact = False
        h["a"] = a; h["e"] = e; es.append(e); hist[(h["kind"], e)] += 1
    x["E"] = E; x["emax"] = max(es); x["exact"] = exact
    slack[(E - max(es), exact)] += 1
    rows.append((x["m"], x["r"], E, max(es), exact, len(es)))
print("hop domain exponent e (J exact):", sorted((e, n) for (k, e), n in hist.items() if k == "J"))
print("non-J lower bounds:", sorted((e, n) for (k, e), n in Counter({(0, e): sum(n for (k, e2), n in hist.items() if k != "J" and e2 == e) for (k, e) in hist if k != "J"}).items()))
print("leaf exponent E minus max hop exponent, (slack, all-J?) -> leaves:", sorted(slack.items()))
print("J hops valid on the whole line (e<=31):", sum(n for (k, e), n in hist.items() if k == "J" and e <= 31), "valid on the 27 neighbours (e<=28):", sum(n for (k, e), n in hist.items() if k == "J" and e <= 28), "of", sum(n for (k, e), n in hist.items() if k == "J"))
print("leaf mass by absolute exponent E:", sorted(Counter(x["E"] for x in L).items()))
json.dump(L, open(sys.argv[3], "w"))
