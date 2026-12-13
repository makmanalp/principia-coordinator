#!/usr/bin/env python3 -I
"""Coset invariant of world d (Dingus43).  T_d(n) = n/2 or 3n/2 mod d, and 9n - d = 9n mod d, so for gcd(n, d) = 1 the
class of n in (Z/d)^* / <2, 3> is invariant under T_d and shared by the two arms of every caller: world d splits into
[(Z/d)^* : <2,3>] sub-worlds, and Q can only fail between two cycles of one coset.
usage: cosets.py ledger.tsv  -> per sign: index statistics, and the worlds with no false caller found, split into
'every coset has at most one known cycle' (explained) and 'some coset has two' (rare-basin candidates)."""
import sys


def subgroup(d):
    G, todo = {1 % d}, [1 % d]
    while todo:
        x = todo.pop()
        for g in (2, 3):
            y = x * g % d
            if y not in G:
                G.add(y)
                todo.append(y)
    return G


def phi(d):
    from math import gcd
    return sum(1 for i in range(1, d + 1) if gcd(i, d) == 1)


rows = [l.rstrip("\n").split("\t") for l in open(sys.argv[1])][1:]
for sign in ("+1", "-1"):
    expl, cand, idx_gt1, multi = [], [], 0, 0
    for r in rows:
        if r[1] != sign:
            continue
        d = int(r[0])
        G = subgroup(d)
        index = phi(d) // len(G)
        idx_gt1 += index > 1
        labs = [int(x) for x in r[4].split(",")] if r[4] else []
        per = {}
        for l in labs:
            per.setdefault(min(l * g % d for g in G), []).append(l)
        two = max((len(v) for v in per.values()), default=0) >= 2
        multi += two
        if r[5] == "-" and int(r[3]) >= 2:
            (cand if two else expl).append("%d(index %d)" % (d, index))
        if r[5] != "-":
            assert two, "false caller in a world without two cycles in one coset?"
    print("sign %s: index > 1 in %d worlds; some coset with two known cycles in %d worlds" % (sign, idx_gt1, multi))
    print("  no false caller found, every coset has <= 1 known cycle (explained by the coset invariant): %s" % (" ".join(expl) or "none"))
    print("  no false caller found although one coset has two known cycles (rare-basin candidates): %s" % (" ".join(cand) or "none"))
