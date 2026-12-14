#!/usr/bin/env python3 -I
"""Scores R1-R5 of PREDICTION.md.  usage: analyse.py leaves119_dom.json catalogue_rebuilt.tsv raised.tsv outdir"""
import sys, json, os
from fractions import Fraction as Fr
from math import gcd
from collections import Counter, defaultdict
L = json.load(open(sys.argv[1])); outd = sys.argv[4]
B0 = 3512105790603346; S = 2 ** 32 * 3 ** 13
cat = {}
for line in open(sys.argv[2]):
    if line.startswith("#"): continue
    x, y, st, rc = line.split("\t"); p = rc.strip().split(":")
    if p[0] == "I": cat[(p[1], int(p[2]))] = (int(p[3]), int(p[4]))
RAISED = [tuple(map(int, l.split())) for l in open(sys.argv[3]) if l.strip()]
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def endpoint(form, k):
    c, s = form
    if s % (1 << k): return None
    odd = 0; x = c
    for _ in range(k):
        odd += x & 1; x = T(x)
    return (x, 3 ** odd * (s >> k))
def upper(f): return (9 * f[0] - 1, 9 * f[1])
def gate(h):
    bk, i = h["src"][:-1].split("["); bk = bk[:-4] if bk.endswith("Path") else bk
    return cat[(bk, int(i))]
def priced(X, Y, A, SS, g):
    if X % 2304 != 2098 or Y % 2304: return "five"
    if any((hh - X) % gcd(Y, P) == 0 for hh, P in RAISED): return "raised"
    if not (0 < X < (A << 30) and 0 < Y <= (SS << 30)): return "budget"
    if not (Y % g[1] == 0 and (X - g[0]) % g[1] == 0): return "class"
    return ""
U0 = endpoint(upper((B0, S)), 32)[0]
# ---------- R1: transfer to the two neighbours
print("== R1 transfer of J hops to b0 +- 2^32*3^10")
used = {+1: [], -1: []}
for sgn in (+1, -1):
    D = sgn * 3 ** 28; res = Counter(); why = Counter()
    for x in L:
        r, m = x["r"], x["m"]
        b = (B0 + sgn * 2 ** 32 * 3 ** 10 + S * r, S * m)          # neighbour buyer on the same n-class
        up = endpoint(upper(b), 32); lo = endpoint(b, 32)
        assert lo == (9 * up[0] - 16, 9 * up[1]) and up[0] == U0 + D + 3 ** 31 * r
        for h in x["hops"]:
            if h["kind"] != "J": continue
            f0, f1 = int(h["form"][0]), int(h["form"][1])
            shift = Fr(f1 * D, 3 ** 31 * m)
            shallow = h["e"] <= 28
            if shift.denominator != 1:
                res[(shallow, "fail")] += 1; why["not integral"] += 1; continue
            f = (f0 + int(shift), f1)
            bad = priced(f[0], f[1], b[0], b[1], gate(h))
            lab = lambda j, c: (int(Fr(3) ** j * up[0] + Fr(c)), int(Fr(3) ** j * up[1]))
            a_in = upper(f) if h["back"] else f; a_out = f if h["back"] else upper(f)
            okc = endpoint(a_in, h["k"]) == lab(h["jin"], h["cin"]) and endpoint(a_out, h["k"]) == lab(h["jout"], h["cout"])
            if bad or not okc:
                res[(shallow, "fail")] += 1; why[bad or "chain"] += 1
            else:
                res[(shallow, "pass")] += 1
                # as a form in n (all n on the neighbour line): X + Y n
                Y = f1 // m; X = f[0] - Y * r
                used[sgn].append((X, Y) + gate(h) + (h["src"],))
    print(" sign", sgn, "shallow pass/fail", res[(True, "pass")], res[(True, "fail")], "deep pass/fail", res[(False, "pass")], res[(False, "fail")], dict(why))
    with open(os.path.join(outd, "neigh_%s_used.tsv" % ("plus" if sgn > 0 else "minus")), "w") as fo:
        fo.write("# shallow J hops as forms in n on b0 %s 2^32*3^10 + 2^32*3^13 n; columns X Y class_x class_y class_start receipt\n" % ("+" if sgn > 0 else "-"))
        seen = set()
        for X, Y, g0, gs, src in used[sgn]:
            if (X, Y) in seen: continue
            seen.add((X, Y)); bk, i = src[:-1].split("[")
            fo.write("%d\t%d\t%d\t%d\t0\tI:%s:%s:%d:%d\n" % (X, Y, g0 % gs, gs, bk[:-4], i, g0, gs))
        print("   distinct helper forms written", len(seen))
# ---------- R2: skeleton components by threshold
print("== R2 skeleton components (J hops with e <= e0)")
def comps(e0):
    par = {}
    def find(a):
        par.setdefault(a, a)
        while par[a] != a: par[a] = par[par[a]]; a = par[a]
        return a
    for x in L:
        for h in x["hops"]:
            if h["kind"] == "J" and h["e"] <= e0:
                a = find((h["jin"], h["cin"])); b = find((h["jout"], h["cout"])); par[a] = b
    A = find((0, "0")); Bc = find((2, "-16"))
    return A == Bc, sorted(k for k in par if find(k) == A), sorted(k for k in par if find(k) == Bc)
for e0 in (20, 22, 24, 26, 27, 28, 29, 30, 31):
    j, A, Bc = comps(e0)
    print(" e0", e0, "joined", j, "|comp(0,0)|", len(A), "|comp(2,-16)|", len(Bc))
j, A, Bc = comps(28)
print(" comp of (0,0) at e0=28:", " ".join("(%d,%s)" % a for a in A))
print(" comp of (2,-16) at e0=28:", " ".join("(%d,%s)" % a for a in Bc))
# ---------- R3: deep hops per leaf
print("== R3 hops with e > 31 per leaf (J exact; non-J: lower bound of e)")
lo = [sum(1 for h in x["hops"] if h["e"] > 31) for x in L]
hi = [sum(1 for h in x["hops"] if h["e"] > 31 or h["kind"] != "J") for x in L]
print(" certain-deep count histogram", sorted(Counter(lo).items()))
print(" leaves with exactly one certain-deep hop and no undecided non-J hop:", sum(1 for a, b in zip(lo, hi) if a == 1 and b == 1), "; with at most one possible deep hop:", sum(1 for b in hi if b <= 1), "of", len(L))
s = sorted(lo); print(" median certain-deep", s[len(s) // 2], "median upper bound", sorted(hi)[len(hi) // 2])
# ---------- R4: re-realisation
print("== R4 offset pairs and helper word families")
fam = defaultdict(set); leaves_of = defaultdict(set)
for x in L:
    for h in x["hops"]:
        a = (h["jin"], h["cin"]); b = (h["jout"], h["cout"]); key = (a, b) if a <= b else (b, a)
        fam[key].add((h["k"], int(h["form"][0]) % (1 << h["k"]), h["kind"]))
        leaves_of[key].add((x["r"], x["m"]))
multi = [k for k in fam if len(leaves_of[k]) >= 2]
one = sum(1 for k in multi if len(fam[k]) == 1)
print(" pairs used on >=2 leaves:", len(multi), "; carried by one word family:", one, "; re-realised by >=2 word families:", len(multi) - one)
print(" all pairs:", len(fam), "; pairs with >=2 word families:", sum(1 for k in fam if len(fam[k]) >= 2), "; max families for one pair:", max(len(v) for v in fam.values()))
ex = sorted(((len(fam[k]), k) for k in fam), reverse=True)[:6]
for n_, k in ex: print("   %d word families: (%d,%s) <-> (%d,%s) on %d leaves" % (n_, k[0][0], k[0][1], k[1][0], k[1][1], len(leaves_of[k])))
words = Counter()
for x in L:
    for h in x["hops"]: words[(h["k"], int(h["form"][0]) % (1 << h["k"]))] += 1
print(" distinct helper words (k, h mod 2^k):", len(words), "of", sum(words.values()), "hops")
# relative offsets (generators): Lup = 3^dj Llo + kappa
gen = Counter(); gen3 = defaultdict(set)
for x in L:
    for h in x["hops"]:
        (jl, cl), (ju, cu) = ((h["jout"], h["cout"]), (h["jin"], h["cin"])) if h["back"] else ((h["jin"], h["cin"]), (h["jout"], h["cout"]))
        dj = ju - jl; kap = Fr(cu) - Fr(3) ** dj * Fr(cl)
        gen[(dj, kap)] += 1; gen3[(dj, kap)].add(x["r"] % 3)
print("== relative offsets (dj,kappa) of T^k(9h-1) against T^k(h): distinct", len(gen), "; on all three thirds", sum(1 for g in gen3.values() if len(g) == 3), "; dj range", min(d for d, k in gen), max(d for d, k in gen))
d = [float(-k / Fr(3) ** dj) for dj, k in gen]
print("   delta = -kappa/3^dj range %.4f .. %.4f ; share in [1/9, 2]: %.3f" % (min(d), max(d), sum(1 for v in d if 1 / 9 <= v <= 2) / len(d)))
print("   top:", ", ".join("(%d,%s)x%d" % (g[0], g[1], n_) for g, n_ in gen.most_common(12)))
json.dump({"A28": A, "B28": Bc}, open(os.path.join(outd, "skeleton28.json"), "w"))
