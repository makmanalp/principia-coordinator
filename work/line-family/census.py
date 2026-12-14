#!/usr/bin/env python3 -I
"""Offset census of the 119 leaves: which pairs (j,c)<->(j',c') occur, per third of n."""
import sys, json
from fractions import Fraction
from collections import Counter, defaultdict
L = json.load(open(sys.argv[1]))
def key(h):
    a = (h["jin"], Fraction(h["cin"])); b = (h["jout"], Fraction(h["cout"]))
    return (a, b) if a <= b else (b, a)
pairs = Counter(); by3 = defaultdict(Counter); labels = Counter(); lab3 = defaultdict(set)
for x in L:
    th = x["r"] % 3
    for h in x["hops"]:
        k = key(h); pairs[k] += 1; by3[th][k] += 1
        for l in k: labels[l] += 1; lab3[th].add(l)
print("leaves per third", Counter(x["r"] % 3 for x in L))
print("hops", sum(pairs.values()), "distinct offset pairs", len(pairs), "distinct labels", len(labels))
for th in (0, 1, 2):
    print(" third", th, "hops", sum(by3[th].values()), "distinct pairs", len(by3[th]), "labels", len(lab3[th]))
s = [set(by3[t]) for t in (0, 1, 2)]
print("pairs in all three thirds", len(s[0] & s[1] & s[2]), "in exactly two", sum(1 for p in pairs if sum(p in q for q in s) == 2), "in one", sum(1 for p in pairs if sum(p in q for q in s) == 1))
l = [lab3[t] for t in (0, 1, 2)]
print("labels in all three", len(l[0] & l[1] & l[2]), "two", sum(1 for p in labels if sum(p in q for q in l) == 2), "one", sum(1 for p in labels if sum(p in q for q in l) == 1))
print("j range", min(j for j, c in labels), max(j for j, c in labels))
import math
def sz(l):
    j, c = l
    return math.log2(abs(c) / Fraction(3) ** j) if c else -99
bins = Counter(int(sz(l) // 4) * 4 for l in labels)
print("log2(|c|/3^j) by 4-bit bins (distinct labels):", sorted(bins.items()))
print("integer c:", sum(1 for j, c in labels if c.denominator == 1), "of", len(labels))
print("top pairs:")
for (a, b), n in pairs.most_common(25):
    print("  %4d  (%d, %s) <-> (%d, %s)   thirds %s" % (n, a[0], a[1], b[0], b[1], [by3[t][(a, b)] for t in (0, 1, 2)]))
print("top labels:")
for (j, c), n in labels.most_common(25):
    print("  %4d  (%d, %s)  thirds %s" % (n, j, c, [int((j, c) in lab3[t]) for t in (0, 1, 2)]))
# clocks, chain lengths, moduli
print("clock k range", min(h["k"] for x in L for h in x["hops"]), max(h["k"] for x in L for h in x["hops"]))
print("chain length by modulus:", sorted(Counter((x["m"], len(x["hops"])) for x in L).items())[:0], {m: (min(len(x["hops"]) for x in L if x["m"] == m), max(len(x["hops"]) for x in L if x["m"] == m), sum(1 for x in L if x["m"] == m)) for m in sorted({x["m"] for x in L})})
