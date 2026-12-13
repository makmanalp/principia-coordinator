#!/usr/bin/env python3 -I
"""World control for a closed forest given as LEAVES + USED HELPERS only (no label table needed).  Pandoro62, own code, stdlib.

Use when the package's witness refers to a label table that is not shipped (DreamingOfClouds' odd-u branch: witnesses index
BA.lab, 386,431 labels, "not stored"; k24 whole_ray: no witness at all).  Each sampled leaf is RE-CLOSED here from the used
helpers alone, then the world test of Dingus42's transfer.py (n-3ce80b163c) is run on the re-closed chain:

  labels   = forced-step normal forms keyT(f), keyT(9f-1) of every used helper f = X + Y t, and of the root arms B, 9B-1;
  merges   = two labels whose D-step images on the leaf class t = res + 2^D w are the same affine form in w
             (a class-level identity, so it holds at every 2-adic point of the class);
  closure  = root arms B and 9B-1 joined by helper edges + merges;  chain = one BFS path.
At the world point t = j/d (world integers d*f(j/d)) we replay every identity on the chain with exact integers, label the
world integers by the T_d cycle they enter, and test Q at the buyer and at every helper of the chain, plus the price
inequality 0 < f(t) < 2^E B(t) at the false helpers.

usage: world_reclose.py LEAVES USED A S r a d N [--leafmod] [--E 30] [--json OUT] [--label NAME]
  LEAVES : comma-separated files, rows "res depth" (or "res 2^depth" with --leafmod), ray coordinates t
  USED   : tsv with X Y in the first two columns (header lines starting with X or # skipped), last column = receipt
  r a    : the cylinder t = r mod 2^a that is sampled; world points t = j/d with j = d r mod 2^a, j = j0 + 2^a m, m = 0..N-1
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


def read_leaves(fn, leafmod):
    out = []
    op = __import__("gzip").open if fn.endswith(".gz") else open
    for line in op(fn, "rt"):
        w = line.split()
        if not w or w[0].startswith("#") or not w[0].lstrip("-").isdigit():
            continue
        r, x = int(w[0]), int(w[1])
        D = v2(x) if leafmod else x
        if leafmod:
            assert x == 1 << D
        out.append((r % (1 << D), D))
    return out


def read_used(fn):
    hs = []
    op = __import__("gzip").open if fn.endswith(".gz") else open
    for line in op(fn, "rt"):
        w = line.rstrip("\n").split("\t")
        if not w[0].lstrip("-").isdigit():
            continue
        hs.append((int(w[0]), int(w[1]), w[-1]))
    return hs


def main():
    av = sys.argv[1:]
    LEAVES, USED, A, S, r, a, d, N = av[0], av[1], int(av[2]), int(av[3]), int(av[4]), int(av[5]), int(av[6]), int(av[7])
    leafmod = "--leafmod" in av
    E = int(av[av.index("--E") + 1]) if "--E" in av else 30
    out_json = av[av.index("--json") + 1] if "--json" in av else None
    name = av[av.index("--label") + 1] if "--label" in av else LEAVES.rsplit("/", 1)[-1]
    leaves = sorted(set(lf for fn in LEAVES.split(",") for lf in read_leaves(fn, leafmod)))
    helpers = read_used(USED)
    # labels
    keys = {}
    lab_list = []

    def lid(k):
        if k not in keys:
            keys[k] = len(lab_list)
            lab_list.append(k)
        return keys[k]
    rB, rU = lid(keyT(A, S)), lid(keyT(9 * A - 1, 9 * S))
    hedge = []
    adjH = {}
    for h, (X, Y, rec) in enumerate(helpers):
        u, v = lid(keyT(X, Y)), lid(keyT(9 * X - 1, 9 * Y))
        hedge.append((u, v))
        adjH.setdefault(u, []).append((v, ("h", h)))
        adjH.setdefault(v, []).append((u, ("h", h)))
    leaf_of = {lf: n for n, lf in enumerate(leaves)}
    maxd = max(D for _, D in leaves)
    cache = {}

    def reclose(li):
        if li in cache:
            return cache[li]
        res, D = leaves[li]
        groups = {}
        for n, (aa, k) in enumerate(lab_list):
            X, Y = aa + 3 ** k * res, 3 ** k << D
            for _ in range(D):
                if X & 1:
                    X, Y = (3 * X + 1) >> 1, (3 * Y) >> 1
                else:
                    X, Y = X >> 1, Y >> 1
            groups.setdefault((X, Y), []).append(n)
        adjM = {}
        nmerge = 0
        for g in groups.values():
            for x, y in zip(g, g[1:]):
                adjM.setdefault(x, []).append((y, ("m", x, y)))
                adjM.setdefault(y, []).append((x, ("m", x, y)))
                nmerge += 1
        prev = {rU: None}
        q = deque([rU])
        while q:
            x = q.popleft()
            if x == rB:
                break
            for y, e in adjH.get(x, []) + adjM.get(x, []):
                if y not in prev:
                    prev[y] = (x, e)
                    q.append(y)
        if rB not in prev:
            cache[li] = None
            return None
        ch, v = [], rB
        while prev[v] is not None:
            ch.append(prev[v][1])
            v = prev[v][0]
        cache[li] = (ch[::-1], nmerge)
        return cache[li]

    step, label = make_world(d)

    def run(n, k):
        for _ in range(k):
            n = step(n)
        return n

    def val(n, j):
        aa, k = lab_list[n]
        return d * aa + 3 ** k * j

    st = Counter()
    labs = Counter()
    width = Counter()
    ratios = []
    recf = Counter()
    firsts, n1 = [], []
    dinv = pow(d, -1, 1 << maxd)
    j0 = (d * r) % (1 << a)
    m = 0
    while st["samples"] + st["skipped"] < N:
        j = j0 + (m << a)
        m += 1
        if abs(d) > 1 and j % d == 0:
            st["skipped"] += 1
            continue
        tr = (j * dinv) % (1 << maxd)
        li = None
        for e in range(maxd + 1):
            li = leaf_of.get((tr % (1 << e), e))
            if li is not None:
                break
        if li is None:
            st["no leaf (tiling gap)"] += 1
            st["samples"] += 1
            continue
        res, D = leaves[li]
        rc = reclose(li)
        st["samples"] += 1
        if rc is None:
            st["LEAF NOT RE-CLOSED by used helpers"] += 1
            continue
        ch, nm = rc
        nB = d * A + S * j
        nU = 9 * nB - d
        st["root arm identities"] += 2
        if run(nB, v2(S)) != val(rB, j) or run(nU, v2(9 * S)) != val(rU, j):
            st["FAIL root arm identity"] += 1
        hl = []
        for e in ch:
            if e[0] == "m":
                st["merge identities"] += 1
                if run(val(e[1], j), D) != run(val(e[2], j), D):
                    st["FAIL merge identity"] += 1
            else:
                X, Y, rec = helpers[e[1]]
                lo = d * X + Y * j
                hi = 9 * lo - d
                st["helper arm identities"] += 2
                u, v = hedge[e[1]]
                if run(lo, v2(Y)) != val(u, j) or run(hi, v2(9 * Y)) != val(v, j):
                    st["FAIL helper arm identity"] += 1
                hl.append((e[1], lo, label(lo), label(hi)))
        lb, lu = label(nB), label(nU)
        if lb is None or lu is None:
            st["label not found"] += 1
            continue
        labs[lb] += 1
        t = Fraction(j, d)
        Bt = Fraction(nB, d)
        st["t >= 0" if t >= 0 else "t < 0"] += 1
        st["B(t) > 0" if Bt > 0 else "B(t) < 0"] += 1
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
            n1.append((str(t), res, D, nB, lb, lu))
            continue
        st["false buyers carried by a false helper"] += 1
        st["false helpers on false chains"] += len(fh)
        pok = smaller = 0
        for h, lo, l0, l1 in fh:
            f = Fraction(lo, d)
            recf[helpers[h][2].split(":")[0] + ":" + helpers[h][2].split(":")[1]] += 1
            ratios.append(abs(f / Bt))
            if 0 < f < (1 << E) * Bt:
                pok += 1
            if abs(f) < abs(Bt):
                smaller += 1
        st["false helpers with 0 < f < 2^E B (price inequality as stated)"] += pok
        st["false helpers with |f| < |B|"] += smaller
        if pok:
            st["false buyers with a price-cheaper false helper"] += 1
        if len(firsts) < 2:
            hmin = min(fh, key=lambda x: abs(x[1]))
            firsts.append(dict(t=str(t), leaf=[res, D], buyer=nB, labels=[lb, lu], nfalse=len(fh),
                               smallest_false_helper=dict(X=helpers[hmin[0]][0], Y=helpers[hmin[0]][1],
                                                          receipt=helpers[hmin[0]][2], world_int=hmin[1],
                                                          labels=[hmin[2], hmin[3]])))
    rep = dict(name=name, d=d, N=N, A=A, S=S, cylinder=[r, a], leaves=len(leaves), helpers=len(helpers),
               labels=len(lab_list), leaves_reclosed=len([1 for v in cache.values() if v]), stats=dict(st),
               buyer_labels=dict(labs.most_common()), false_width=dict(sorted(width.items())),
               receipts_false=dict(recf.most_common(6)), first_false=firsts, n1_points=n1[:20])
    if ratios:
        ratios.sort()
        rep["ratio_f_over_B"] = [float(ratios[0]), float(ratios[len(ratios) // 2]), float(ratios[-1])]
    print("%s  d=%d  cylinder %d/2^%d  N=%d  leaves %d helpers %d labels %d" % (name, d, r, a, N, len(leaves), len(helpers), len(lab_list)))
    for k in sorted(st):
        print("  %-66s %d" % (k, st[k]))
    print("  buyer labels:", dict(labs.most_common()))
    if ratios:
        print("  |f/B| over false helpers: min %.3g median %.3g max %.3g" % tuple(rep["ratio_f_over_B"]))
    if firsts:
        print("  first false:", json.dumps(firsts[0]))
    if out_json:
        json.dump(rep, open(out_json, "w"), indent=1)


if __name__ == "__main__":
    main()
