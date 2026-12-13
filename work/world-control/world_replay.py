#!/usr/bin/env python3 -I
"""World control for a closed 2-adic forest given in DreamingOfClouds' r512 package format (Pandoro62, own code, stdlib).

Adapted from Dingus42's work/critic-barriers/transfer.py (n-3ce80b163c): same world map, same label, same tests;
rewritten as a reader of the foreign format so that no foreign code is run.  The package is DATA only.

Package format (r512-forests/README.md of github.com/DreamingOfClouds/collatz-ray40-witness, read as data):
  helpers.tsv : header line "# ... A=<A> S=<S> ...", rows  i j d tag arg1 arg2 a s   (helper f(z) = a + s z, s = 2^i 3^j)
  labels.txt  : header "nlabels ncomps", rows  a k comp      (odd-slope label a + 3^k z; comp 0/1 = buyer arms)
  leaves.txt  : rows  res depth bits                         (leaf z = res mod 2^depth)
  witness.txt : "L res depth", then rows "C u v t ca cb"     (labels u, v coincide after t steps on the leaf)

World d (d odd, 3 does not divide d): T_d(n) = n/2 or (3n+d)/2.  T_d(d x) = d T(x), so the forest's affine forms at the
2-adic point z = j/d are the world integers d*f(j/d) = d a + s j.  Every world integer is labelled by the cycle its T_d
orbit enters (signed least-|.| cycle element).  Q(x): x and 9x-1 carry the same label (world integers n and 9n-d).

For every sample point we check, by exact integers:
  (I1) the buyer arms B, 9B-1 reach their root labels after v2(S), v2(9S) forced steps (label identity),
  (I2) every helper arm f, 9f-1 reaches its label (label identity) -- all helpers of the leaf's chain,
  (I3) every hop C u v t: run(label u, t) == run(label v, t),
then Q at the buyer, Q at every helper of the chain (the helpers on the label-graph paths the witness uses), and the
price inequality 0 < f(z) < 2^E B(z) at the false helpers.  A false buyer with no false helper on its chain would
contradict the identities (L1); it is counted, not asserted, so the run reports it.

usage: world_replay.py PKGDIR d N [--neg] [--E 30] [--json OUT] [--zmap M:R]
  z = j/d for j = 1..N (with --neg: j = -1..-N); j divisible by d is skipped for |d| > 1.
  --zmap M:R : the package's z is a sub-parameter, z_pkg = (z_outer - R)/M is NOT used here; reserved.
"""
import sys
import json
from collections import Counter, deque
from fractions import Fraction

LIM = 1 << 20


def v2(n):
    return (n & -n).bit_length() - 1


def make_world(d):
    def step(n):
        return (3 * n + d) >> 1 if n & 1 else n >> 1
    memo = {}

    def label(n):
        path, seen, x = [], {}, n
        for _ in range(10 ** 6):
            if x in memo:
                lab = memo[x]
                break
            if x in seen:
                lab = min(path[seen[x]:], key=abs)
                break
            seen[x] = len(path)
            path.append(x)
            x = step(x)
        else:
            return None
        for y in path:
            if abs(y) < LIM:
                memo[y] = lab
        return lab
    return step, label


def keyT(X, Y):
    """normal form of X + Y z after its forced 2-steps (ordinary map, d = 1 on the 2-adic variable): (a, k), a + 3^k z."""
    a, s = X, Y
    while s % 2 == 0:
        if a & 1:
            a, s = (3 * a + 1) // 2, 3 * s // 2
        else:
            a, s = a // 2, s // 2
    k = 0
    while s % 3 == 0:
        s //= 3
        k += 1
    assert s == 1, "slope not 2^i 3^j"
    return a, k


def read_pkg(pkg):
    A = S = None
    helpers = []
    for line in open(pkg + "/helpers.tsv"):
        if line.startswith("#"):
            for w in line.replace(";", " ").split():
                if w.startswith("A="):
                    A = int(w[2:])
                if w.startswith("S="):
                    S = int(w[2:])
            continue
        w = line.rstrip("\n").split("\t")
        i, j, dd, tag, a1, a2, a, s = w[0], w[1], w[2], w[3], w[4], w[5], int(w[6]), int(w[7])
        assert s == 2 ** int(i) * 3 ** int(j), "s != 2^i 3^j"
        assert a == int(dd) + (s * A) // S, "a != d + floor(s A / S)"
        helpers.append((a, s, "%s:%s:%s" % (tag, a1, a2)))
    lines = open(pkg + "/labels.txt").read().split("\n")
    nl, nc = map(int, lines[0].split())
    labels = [tuple(map(int, l.split())) for l in lines[1:] if l.strip()]
    assert len(labels) == nl
    leaves = []
    for line in open(pkg + "/leaves.txt"):
        if line.startswith("#") or not line.strip():
            continue
        w = line.split()
        leaves.append((int(w[0]), int(w[1])))
    wits = []
    for line in open(pkg + "/witness.txt"):
        w = line.split()
        if not w:
            continue
        if w[0] == "L":
            wits.append(((int(w[1]), int(w[2])), []))
        elif w[0] == "C":
            wits[-1][1].append(tuple(map(int, w[1:6])))
    assert [x for x, _ in wits] == leaves, "witness leaves != leaves.txt"
    return A, S, helpers, labels, leaves, wits


def tiling_check(leaves):
    """exact: the leaves partition Z_2 (Kraft sum 1 and no leaf is a prefix of another)."""
    tot = sum(Fraction(1, 2 ** dd) for _, dd in leaves)
    keys = set(leaves)
    nested = 0
    for r, dd in leaves:
        for e in range(dd):
            if (r % (1 << e), e) in keys:
                nested += 1
    return tot == 1 and nested == 0, tot, nested


def build(A, S, helpers, labels):
    idx = {(a, k): n for n, (a, k, c) in enumerate(labels)}
    rootB, rootU = keyT(A, S), keyT(9 * A - 1, 9 * S)
    assert rootB in idx and rootU in idx, "root arms not among the labels"
    adj = {}
    miss = 0
    for h, (a, s, rec) in enumerate(helpers):
        k0, k1 = keyT(a, s), keyT(9 * a - 1, 9 * s)
        if k0 not in idx or k1 not in idx:
            miss += 1
            continue
        u, v = idx[k0], idx[k1]
        adj.setdefault(u, []).append((v, h))
        adj.setdefault(v, []).append((u, h))
    # own components; must reproduce the package's comp column up to renaming
    comp = {}
    for s0 in range(len(labels)):
        if s0 in comp:
            continue
        comp[s0] = s0
        q = deque([s0])
        while q:
            x = q.popleft()
            for y, _ in adj.get(x, []):
                if y not in comp:
                    comp[y] = s0
                    q.append(y)
    ren = {}
    bad = 0
    for n, (a, k, c) in enumerate(labels):
        if ren.setdefault(comp[n], c) != c:
            bad += 1
    if len(set(ren.values())) != len(ren):
        bad += 1
    return idx, idx[rootB], idx[rootU], adj, miss, bad


def path(adj, u, v):
    if u == v:
        return []
    prev = {u: None}
    q = deque([u])
    while q:
        x = q.popleft()
        if x == v:
            break
        for y, h in adj.get(x, []):
            if y not in prev:
                prev[y] = (x, h)
                q.append(y)
    if v not in prev:
        return None
    out = []
    while prev[v] is not None:
        out.append(prev[v][1])
        v = prev[v][0]
    return out[::-1]


def main():
    argv = sys.argv[1:]
    pkg, d, N = argv[0], int(argv[1]), int(argv[2])
    neg = "--neg" in argv
    E = int(argv[argv.index("--E") + 1]) if "--E" in argv else 30
    out_json = argv[argv.index("--json") + 1] if "--json" in argv else None
    A, S, helpers, labels, leaves, wits = read_pkg(pkg)
    ok_tile, kraft, nested = tiling_check(leaves)
    idx, rB, rU, adj, miss, badcomp = build(A, S, helpers, labels)
    chains = []
    broken = 0
    for (res, depth), ch in wits:
        cur, hs = rU, []          # chain runs from comp 1 (arm 9B-1) to comp 0 (arm B)
        okc = True
        for u, v, t, ca, cb in ch:
            p = path(adj, cur, v)
            if p is None:
                okc = False
                break
            hs += p
            cur = u
        p = path(adj, cur, rB) if okc else None
        if p is None:
            okc = False
        else:
            hs += p
        if not okc:
            broken += 1
        chains.append((ch, hs, okc))
    maxd = max(dd for _, dd in leaves)
    dinv = pow(d, -1, 1 << maxd)
    leaf_of = {lf: n for n, lf in enumerate(leaves)}
    step, label = make_world(d)

    def run(n, k):
        for _ in range(k):
            n = step(n)
        return n

    def val(li, j):
        a, k, _ = labels[li]
        return d * a + 3 ** k * j

    st = Counter()
    labs = Counter()
    ratios = []
    rec_false = Counter()
    width = Counter()
    firsts = []
    nohelper = []
    for jj in range(1, N + 1):
        j = -jj if neg else jj
        if abs(d) > 1 and j % d == 0:
            continue
        tr = (j * dinv) % (1 << maxd)
        li = None
        for e in range(maxd + 1):
            li = leaf_of.get((tr % (1 << e), e))
            if li is not None:
                break
        if li is None:
            st["no leaf (tiling gap)"] += 1
            continue
        (res, depth), _ = wits[li]
        ch, hs, okc = chains[li]
        nB = d * A + S * j
        nU = 9 * nB - d
        st["samples"] += 1
        if run(nB, v2(S)) != val(rB, j) or run(nU, v2(9 * S)) != val(rU, j):
            st["FAIL root arm identity"] += 1
        st["root arm identities"] += 2
        for u, v, t, ca, cb in ch:
            st["hop identities"] += 1
            if run(val(u, j), t) != run(val(v, j), t):
                st["FAIL hop identity"] += 1
        hl = []
        for h in hs:
            a, s, rec = helpers[h]
            lo = d * a + s * j
            hi = 9 * lo - d
            st["helper arm identities"] += 2
            if run(lo, v2(s)) != val(idx[keyT(a, s)], j) or run(hi, v2(9 * s)) != val(idx[keyT(9 * a - 1, 9 * s)], j):
                st["FAIL helper arm identity"] += 1
            hl.append((h, lo, label(lo), label(hi)))
        lb, lu = label(nB), label(nU)
        if lb is None or lu is None:
            st["label not found"] += 1
            continue
        labs[lb] += 1
        t = Fraction(j, d)
        Bt = Fraction(nB, d)
        st["z >= 0" if t >= 0 else "z < 0"] += 1
        st["B(z) > 0" if Bt > 0 else "B(z) < 0"] += 1
        fh = [x for x in hl if x[2] != x[3]]
        if lb == lu:
            st["buyer Q true"] += 1
            if fh:
                st["true buyer with false helpers on its chain"] += 1
            continue
        st["buyer Q FALSE"] += 1
        width[len(fh)] += 1
        if not fh:
            st["FALSE BUYER WITH NO FALSE HELPER (N1 point)"] += 1
            nohelper.append((str(t), res, depth, nB, lb, lu))
            continue
        st["false buyers carried by a false helper"] += 1
        st["false helpers on false chains"] += len(fh)
        pok = sm = smaller = 0
        for h, lo, l0, l1 in fh:
            f = Fraction(lo, d)
            rec_false[helpers[h][2].rsplit(":", 1)[0]] += 1
            ratios.append(abs(f / Bt))
            if 0 < f < (1 << E) * Bt:
                pok += 1
            if abs(f) < (1 << E) * abs(Bt):
                sm += 1
            if abs(f) < abs(Bt):
                smaller += 1
        st["false helpers with 0 < f < 2^E B (price inequality as stated)"] += pok
        st["false helpers with |f| < 2^E |B|"] += sm
        st["false helpers with |f| < |B|"] += smaller
        if pok:
            st["false buyers with a price-cheaper false helper"] += 1
        if smaller == 0:
            st["false buyers all of whose false helpers are larger in size"] += 1
        if len(firsts) < 2:
            hmin = min(fh, key=lambda x: abs(x[1]))
            firsts.append(dict(z=str(t), leaf=[res, depth], buyer=nB, labels=[lb, lu], nfalse=len(fh),
                               smallest_false_helper=dict(a=helpers[hmin[0]][0], s=helpers[hmin[0]][1],
                                                          receipt=helpers[hmin[0]][2], world_int=hmin[1],
                                                          labels=[hmin[2], hmin[3]])))
    rep = dict(pkg=pkg, d=d, N=N, neg=neg, A=A, S=S, leaves=len(leaves), helpers=len(helpers), labels=len(labels),
               tiling_exact=ok_tile, kraft=str(kraft), nested=nested, helpers_without_labels=miss,
               comp_mismatch=badcomp, broken_chains=broken, stats=dict(st), buyer_labels=dict(labs.most_common()),
               false_width=dict(sorted(width.items())), receipts_false=dict(rec_false.most_common(6)),
               first_false=firsts, n1_points=nohelper[:20])
    if ratios:
        ratios.sort()
        rep["ratio_f_over_B"] = [float(ratios[0]), float(ratios[len(ratios) // 2]), float(ratios[-1])]
    print("%s  d=%d  j=%s1..%d  leaves %d helpers %d labels %d  tiling %s  comp-mismatch %d  broken %d  unlabelled-helpers %d"
          % (pkg.rstrip("/").split("/", )[-2] + "/" + pkg.rstrip("/").split("/")[-1], d, "-" if neg else "", N,
             len(leaves), len(helpers), len(labels), ok_tile, badcomp, broken, miss))
    for k in sorted(st):
        print("  %-66s %d" % (k, st[k]))
    print("  buyer labels:", dict(labs.most_common()))
    if ratios:
        print("  |f/B| over false helpers: min %.3g median %.3g max %.3g" % tuple(rep["ratio_f_over_B"]))
        print("  false-helper width (number of false helpers per false buyer):", dict(sorted(width.items())))
    for f in firsts[:1]:
        print("  first false:", json.dumps(f))
    if out_json:
        json.dump(rep, open(out_json, "w"), indent=1)


if __name__ == "__main__":
    main()
