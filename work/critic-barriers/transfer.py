#!/usr/bin/env python3 -I
"""Model-transfer test of a closed height-one forest (Dingus42, critic run; exact integers, stdlib + principia.affine.labels).

World d (d coprime to 6, d != 0): the map T_d(n) = n/2 (n even), (3n+d)/2 (n odd) on integers.  T_d(d x) = d T_1(x), so
world d is the ordinary shortcut map on the 2-adic integers x = n/d:
  d = 1   ordinary positive integers (control),
  d = -1  x = -n: the ordinary map on NEGATIVE integers (= 3x-1 on positives),
  d = 5   x = n/5: positive rationals with denominator 5 (positivity kept, integrality dropped).
A forest leaf "t = res mod 2^depth" with its witness chain is a list of forced-step identities between affine forms in t.
For the buyer B(t) = A + S t at the 2-adic point t = j/d we replay every identity on the world integers
  d*(X + Y t) = d X + Y j,
and we label every world integer by the cycle its T_d-orbit enters.  Q(c) is "c and 9c-1 carry the same label"
(world integers: n and 9n-d).  Output: identities checked, false buyers, the false helpers that carry each false buyer,
and whether the forest's price inequality 0 < f(t) < 2^30 B(t) holds there.

usage: transfer.py FORESTDIR A S d N [--neg]      (t = j/d for j = 1..N;  with --neg: j = -1..-N)
"""
import sys
from collections import Counter, deque
from fractions import Fraction

sys.path.insert(0, __file__.rsplit("/work/", 1)[0])
from principia.affine.labels import build  # label indexing only (must match wit.txt); all checks below are own code

E = 30
LIM = 1 << 20


def v2(n):
    return (n & -n).bit_length() - 1


def make_world(d):
    def step(n):
        return (3 * n + d) >> 1 if n & 1 else n >> 1
    memo = {}

    def label(n):
        """minimum |.| element of the cycle the orbit of n enters (signed), exact; None if not found in 10^6 steps."""
        path = []
        seen = {}
        x = n
        for _ in range(10 ** 6):
            if x in memo:
                lab = memo[x]
                break
            if x in seen:
                cyc = path[seen[x]:]
                lab = min(cyc, key=abs)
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


def read_forest(dirname):
    leaves, wits = [], []
    for line in open(dirname + "/wit.txt"):
        w = line.split()
        if w[0] == "L":
            leaves.append((int(w[1]), int(w[2])))
            wits.append([])
        elif w[0] == "C":
            wits[-1].append((int(w[1]), int(w[2])))
    helpers = {}
    for line in open(dirname + "/used.tsv"):
        if line.startswith("#"):
            continue
        w = line.rstrip("\n").split("\t")
        helpers[(int(w[0]), int(w[1]))] = w[5]
    return leaves, wits, helpers


def main():
    dirname, A, S, d, N = sys.argv[1], int(sys.argv[2]), eval(sys.argv[3].replace("^", "**")), int(sys.argv[4]), int(sys.argv[5])
    neg = "--neg" in sys.argv
    leaves, wits, helpers = read_forest(dirname)
    lab = build(A, S, list(helpers))
    L, R1 = lab.L, lab.R1
    adj = {}
    for u, v, h in lab.edges if hasattr(lab, "edges") else []:
        adj.setdefault(u, []).append((v, h))
        adj.setdefault(v, []).append((u, h))
    if not adj:
        adj = lab.adjacency()

    def path(u, v):
        """helpers along a BFS path u -> v in the helper graph (own BFS)."""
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
        assert v in prev, ("labels not joined by helpers", u, v)
        out = []
        while prev[v] is not None:
            out.append(prev[v][1])
            v = prev[v][0]
        return out[::-1]

    chains = []
    for (res, depth), ch in zip(leaves, wits):
        cur, hs = 0, []
        for u, v in ch:
            hs += path(cur, u)
            cur = v
        hs += path(cur, R1)
        chains.append((ch, hs))
    maxd = max(dd for _, dd in leaves)
    dinv = pow(d, -1, 1 << maxd)
    leaf_of = {}
    for i, (res, depth) in enumerate(leaves):
        leaf_of[(res, depth)] = i

    step, label = make_world(d)

    def run(n, k):
        for _ in range(k):
            n = step(n)
        return n

    def val(i, j):
        return d * L[i][0] + 3 ** L[i][1] * j

    def keyT(X, Y):
        """own normal form: strip the forced 2-steps of X + Y t; returns (a, k) with a + 3^k t."""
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
        assert s == 1
        return a, k

    idx = {(a, k): i for i, (a, k, c) in enumerate(L)}
    stats = Counter()
    labels_seen = Counter()
    ratios = []
    false_receipts = Counter()
    first_false = None
    examples = []
    for jj in range(1, N + 1):
        j = -jj if neg else jj
        if d != 1 and d != -1 and j % d == 0:
            continue  # keep the reduced denominator exactly |d|
        t_res = (j * dinv) % (1 << maxd)
        li = None
        for depth in range(maxd + 1):
            li = leaf_of.get((t_res % (1 << depth), depth))
            if li is not None:
                break
        assert li is not None, "tiling"
        res, depth = leaves[li]
        ch, hs = chains[li]
        nB = d * A + S * j
        nU = 9 * nB - d
        stats["samples"] += 1
        # identities: arms reach their labels, hops meet after `depth` steps, helper arms reach their labels
        assert run(nB, v2(S)) == val(0, j) and run(nU, v2(9 * S)) == val(R1, j), "arm identity"
        for u, v in ch:
            assert run(val(u, j), depth) == run(val(v, j), depth), "hop identity"
            stats["hop identities"] += 1
        hl = []
        for X, Y in hs:
            lo = d * X + Y * j
            hi = 9 * lo - d
            a0, a1 = keyT(X, Y), keyT(9 * X - 1, 9 * Y)
            assert run(lo, v2(Y)) == val(idx[a0], j) and run(hi, v2(9 * Y)) == val(idx[a1], j), "helper identity"
            stats["helper identities"] += 1
            hl.append((X, Y, lo, label(lo), label(hi)))
        lb, lu = label(nB), label(nU)
        assert lb is not None and lu is not None
        labels_seen[lb] += 1
        t = Fraction(j, d)
        Bt = Fraction(nB, d)
        stats["t >= 0" if t >= 0 else "t < 0"] += 1
        stats["B(t) > 0" if Bt > 0 else "B(t) < 0"] += 1
        if lb == lu:
            stats["buyer Q true"] += 1
            # a true buyer can still sit on false helpers (two false edges cancelling): count
            if any(x[3] != x[4] for x in hl):
                stats["true buyer with a false helper on its chain"] += 1
            continue
        stats["buyer Q FALSE"] += 1
        fh = [x for x in hl if x[3] != x[4]]
        assert fh, "false buyer with all helpers true: impossible if identities hold"
        stats["false helpers on false chains"] += len(fh)
        price_ok = sized = smaller = 0
        for X, Y, lo, l0, l1 in fh:
            f = Fraction(lo, d)
            false_receipts[helpers[(X, Y)].split(":")[0] + ":" + helpers[(X, Y)].split(":")[1]] += 1
            ratios.append(abs(f / Bt))
            if 0 < f < (1 << E) * Bt:
                price_ok += 1
            if abs(f) < (1 << E) * abs(Bt):
                sized += 1
            if abs(f) < abs(Bt):
                smaller += 1
        stats["false helpers with 0 < f < 2^30 B (price inequality as stated)"] += price_ok
        stats["false helpers with |f| < 2^30 |B|"] += sized
        stats["false helpers with |f| < |B|"] += smaller
        if smaller == 0:
            stats["false buyers all of whose false helpers are larger in size"] += 1
        if first_false is None:
            first_false = (j, nB, lb, lu)
        if len(examples) < 1:
            examples.append((str(t), nB, lb, lu, [(X, Y, lo, l0, l1, helpers[(X, Y)]) for X, Y, lo, l0, l1 in fh]))
    print("world d = %d, t = j/d, j = %s1..%d, forest %s (%d leaves, %d helpers)" % (d, "-" if neg else "", N, dirname.rsplit("/", 1)[-1], len(leaves), len(helpers)))
    for k in sorted(stats):
        print("  %-66s %d" % (k, stats[k]))
    print("  cycle labels of the buyers (world integers):", dict(labels_seen.most_common()))
    if ratios:
        ratios.sort()
        print("  |f/B| over false helpers: min %.3g median %.3g max %.3g" % (float(ratios[0]), float(ratios[len(ratios) // 2]), float(ratios[-1])))
        print("  false-helper catalogue receipts (kind:book):", dict(false_receipts.most_common(8)))
    if first_false:
        print("  first false buyer: j = %d, world integer %d, labels %d vs %d" % first_false)
    for t, nB, lb, lu, fh in examples:
        print("  example t = %s: buyer world integer %d labels (%d, %d); false helpers:" % (t, nB, lb, lu))
        print("     (%d false helpers on this chain; the three smallest:)" % len(fh))
        for X, Y, lo, l0, l1, rec in sorted(fh, key=lambda x: abs(x[2]))[:3]:
            print("     f = %d + %d t -> world integer %d, labels (%d, %d), receipt %s" % (X, Y, lo, l0, l1, rec))


if __name__ == "__main__":
    main()
