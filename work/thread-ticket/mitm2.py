#!/usr/bin/env python3 -I
"""Pandoro67 (backlog #149): COMPLETE enumeration of thread-aimed helpers inside ticket classes, by meet-in-the-middle.

Setting (Dingus49, work/gate-minus1/partner.py, partner3.py): thread u = 3^34 v + A1 -> 0 of B(v) = A + S v.
A helper is c(v) = (2^a u - c_p)/3^o, slope Y = 2^a 3^(34-o), where c_p = sum_i 3^(o-1-i) 2^(k_i) over the odd
positions k_0 < ... < k_(o-1) = n-1 of a parity word.  It lies in ticket class x mod y = 2^s 3^m for every v iff
y | Y (s <= a, m <= 34-o), its first s parities are those of x (positions < s = prefix `pre` of x, op odd steps), and
    c_p == 2^a A1 - 3^o x   (mod 3^(o+m)).                                                     (*)
Same search box as partner3.py: a >= max(s,8), n <= a + 1 - lo, Shield.fit (2098 mod 2304, not Raised, class, budget
2^30), ladder shift r = a - o - e' + 2 from the lower fate of 9 beta - 1 (beta = -c_p/3^o).

Algorithm (exact, no node cap).  Split the free odd positions at h = s + L.  c_p = 3^f Low + High where
Low = Horner value of (pre + low positions), High = that of the f positions >= h.  (*) <=>
    High == 2^a A1 (mod 3^f)   and   Low + 3^(op+g) x == (2^a A1 - High)/3^f   (mod 3^(op+g+m)),  g = #low.
Low side: one table per g (all subsets of [s,h) of size g), keyed by Low + 3^(op+g) x mod 3^(op+g+m); independent of a.
High side: Dingus49's 3-adic digit DFS (each next odd position has a forced parity), positions >= h only, residue
R = (2^a A1 - High)/3^f tracked mod 3^34 (machine ints), one table lookup per feasible g at every node.
Every hit is re-derived with exact integers and re-checked by fit() (copied from partner3.py) before printing.
usage: mitm2.py CATALOGUE.tsv PART NPARTS --rmin RM [--lo L] [--L SPLIT] [--only X] [--maxtab N]

mitm2 = mitm + the shift lemma (Paper, in MEMO.md): a helper with lower fate -1 and ladder shift r >= RM has
    9 c_p + 3^o <= 3^o 2^(a-o+2-RM),  i.e.  c_p <= Cb(o,a) := 3^(o-2) (2^(a-o+2-RM) - 1),
because 2^(e') >= |9 beta - 1| for any orbit of 9 beta - 1 that reaches -1 with e' even steps.  So the top position
n-1 <= log2 Cb(o,a) and the partial High sum may never exceed max_o Cb(o,a): with --lo very negative (default -60;
c(0) > 0 already forces n-1 < a + log2 A1 < a + 54) the run is COMPLETE for {lower fate -1, r >= RM} in every class.
Helpers printed: fit()-priced, fate -1, r >= RM only (others are pruned or dropped)."""
import sys, os, time
from fractions import Fraction as Fr
from math import gcd, comb
A = 126768278387294290; S = 2 ** 32 * 3 ** 16; A1 = 11434924882485926
M34 = 3 ** 34
P3 = [3 ** i for i in range(80)]
P2M = [pow(2, k, M34) for k in range(400)]
RAISED = ((1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184))
def fit(X, Y, cls, E=30):          # verbatim logic of partner3.fit (copy of principia.affine.pools.Low2304.fit)
    x, y, st = cls
    if X % 2304 != 2098 or Y % 2304: return "low"
    if any((X - h) % gcd(Y, P) == 0 for h, P in RAISED): return "raised"
    if not (Y % y == 0 and (X - x) % y == 0 and X >= st): return "class"
    if not (0 < X < (A << E) and 0 < Y <= (S << E)): return "budget"
    return ""
def lower_fate(cp, o, cap=4000):   # verbatim from partner.py
    y = Fr(-(9 * cp + 3 ** o), 3 ** o)
    n1 = o1 = 0
    while n1 < cap:
        if y == -1: return ("-1", n1, o1)
        if y == 0: return ("0", n1, o1)
        if y.denominator == 1:
            if y in (-5, -7, -10): return ("-5", n1, o1)
            if y in (-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34): return ("-17", n1, o1)
            if y in (1, 2): return ("1", n1, o1)
        if y.numerator % 2 == 0: y = y / 2
        else: y = (3 * y + 1) / 2; o1 += 1
        n1 += 1
    return ("?", n1, o1)
def val(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
def amax_of(o):
    a = 0
    while 2 ** (a + 1) * 3 ** (34 - o) <= (S << 30): a += 1
    return a
AMAX = {o: amax_of(o) for o in range(0, 35)}
def arg(name, default, cast=int):
    return cast(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default

def build_table(s, L, pre, op, m, x, gmax):
    """tab[g]: key -> list of masks (bit i = position s+i)."""
    Lpre = 0
    for k in pre: Lpre = 3 * Lpre + (1 << k)
    tab = [dict() for _ in range(gmax + 1)]
    mods = [P3[op + g + m] for g in range(gmax + 1)]
    adds = [P3[op + g] * x for g in range(gmax + 1)]
    stack = [(0, Lpre, 0, 0)]          # (next position index, Low, g, mask)
    while stack:
        i, Lv, g, mask = stack.pop()
        key = (Lv + adds[g]) % mods[g]
        d = tab[g]
        if key in d: d[key].append(mask)
        else: d[key] = [mask]
        if g == gmax: continue
        for j in range(i, L):
            stack.append((j + 1, 3 * Lv + (1 << (s + j)), g + 1, mask | (1 << j)))
    return tab

def run_class(ci, x, y, st, rec, lo, Lforce, maxtab, out, rmin):
    s, m = val(y, 2), val(y, 3)
    assert y == 2 ** s * 3 ** m
    if x % gcd(y, 2304) != 2098 % gcd(y, 2304): return None
    pre = []; z = x
    for i in range(s):
        if z % 2: pre.append(i); z = (3 * z + 1) // 2
        else: z //= 2
    op = len(pre); omax = 34 - m; t0 = time.time()
    if omax < op or AMAX[omax] < max(s, 8):
        print("# class %d (%d mod 2^%d 3^%d, %s): infeasible (op=%d, omax=%d)" % (ci, x, s, m, rec, op, omax), flush=True); return 0
    Atop = AMAX[omax]; Fmax = omax - op
    span = Atop + 1 - lo - s                         # free positions available at the top a
    if Lforce is not None: L = Lforce
    else:
        L = max(0, min(span, int(round((0.585 * span + 3) / 1.585))))
        while L > 0 and sum(comb(L, g) for g in range(min(L, Fmax) + 1)) > maxtab: L -= 1
    h = s + L; gmax = min(L, Fmax)
    tab = build_table(s, L, pre, op, m, x, gmax)
    tbuild = time.time() - t0
    nodes = [0]; hits = []
    def emit(a, low, high):
        pos = tuple(pre) + tuple(s + i for i in range(L) if low >> i & 1) + tuple(sorted(high))
        o = len(pos); n = pos[-1] + 1
        if not (n <= a + 1 - lo and op <= o <= omax and a <= AMAX[o] and a >= max(s, 8)): return
        cp = 0
        for i, k in enumerate(pos): cp += 3 ** (o - 1 - i) << k
        Xn = (A1 << a) - cp
        if Xn % 3 ** o: return
        X = Xn // 3 ** o; Y = 2 ** a * 3 ** (34 - o)
        if fit(X, Y, (x, y, st)): return
        if cp > 3 ** (o - 2) * (2 ** (a - o + 2 - rmin) - 1): dropped[0] += 1; return
        tag, n1, o1 = lower_fate(cp, o)
        r = a - o - (n1 - o1) + 2 if tag == "-1" else "."
        if tag == "?": print("# UNRESOLVED lower fate", o, n, a, X, Y, ",".join(map(str, pos)), flush=True); return
        if r == "." or r < rmin: dropped[0] += 1; return
        D0 = max(n, n1) - a
        hits.append(r)
        print(r, o, n, a, tag, n1, o1, D0, X, Y, "%d:%d:%d" % (x, y, st), rec, ",".join(map(str, pos)), flush=True)
    dropped = [0]
    for a in range(max(s, 8), Atop + 1):
        Cb = {o: 3 ** (o - 2) * (2 ** (a - o + 2 - rmin) - 1) if a - o + 2 - rmin >= 0 else -1 for o in range(max(op, 2), omax + 1)}
        Cbmax = max(Cb.values())
        if Cbmax <= 0: continue
        olo = op
        while AMAX[olo] < a: olo += 1
        if olo > omax: continue
        R0 = P2M[a] * (A1 % M34) % M34
        topmax = min(a - lo, Cbmax.bit_length() - 1)  # n - 1 <= a - lo and 2^(n-1) <= c_p <= Cbmax
        # words with no position >= h (incl. F = 0): High = 0, f = 0
        for g in range(max(0, olo - op), min(gmax, omax - op) + 1):
            for mask in tab[g].get(R0 % P3[op + g + m], ()):
                emit(a, mask, ())
        def dfs(R, kmax, f, path, H):
            nodes[0] += 1
            for g in range(max(0, olo - op - f), min(gmax, omax - op - f) + 1):
                if H > Cb.get(op + g + f, -1): continue
                lst = tab[g].get(R % P3[op + g + m])
                if lst:
                    for mask in lst: emit(a, mask, path)
            if op + f >= omax: return
            r3 = R % 3
            if r3 == 0: return
            k = kmax if (kmax % 2 == 0) == (r3 == 1) else kmax - 1
            p3f = P3[f]
            while k >= h:
                H2 = H + (p3f << k)
                if H2 > Cbmax: k -= 2; continue
                path.append(k)
                dfs((R - P2M[k]) % M34 // 3, k - 1, f + 1, path, H2)
                path.pop()
                k -= 2
        r3 = R0 % 3
        for t in range(h, topmax + 1):
            if (t % 2 == 0) != (r3 == 1): continue
            dfs((R0 - P2M[t]) % M34 // 3, t - 1, 1, [t], 1 << t)
    good = [r for r in hits if r in (-2, -1)]
    nodes[0] = "%d (dropped %d)" % (nodes[0], dropped[0])
    print("# class %d (%d mod 2^%d 3^%d, %s): op=%d omax=%d a<=%d L=%d (table %.1fs) nodes %s, helpers r>=rmin %d, on -1: %d, r in {-2,-1}: %d, best r %s, %.1fs"
          % (ci, x, s, m, rec, op, omax, Atop, L, tbuild, nodes[0], len(hits), sum(1 for r in hits if r != "."), len(good),
             max([r for r in hits if r != "."], default="-"), time.time() - t0), flush=True)
    return len(good)

def main():
    path, part, nparts = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    lo = arg("--lo", -60); rmin = arg("--rmin", None)
    assert rmin is not None; Lforce = arg("--L", None); only = arg("--only", 0); maxtab = arg("--maxtab", 3000000)
    order = arg("--order", None, str)
    cat = []
    for line in open(path):
        if line.startswith("#") or not line.strip(): continue
        x, y, st, rec = line.rstrip("\n").split("\t")
        cat.append((int(x), int(y), int(st), rec))
    cat.sort(key=lambda c: (val(c[1], 2) + 2 * val(c[1], 3), c[0]))   # partner3's class numbering
    idx = list(range(len(cat)))
    if order: idx = [int(l.split()[0]) for l in open(order) if l.strip() and not l.startswith("#")]
    print("# r o n a lower n' o' D0 X Y class receipt oddpos   (lo=%d rmin=%d; Q(c) <-> E_(d+r)(w) for d >= D0; Q(B) <-> E_(d-2)(w))" % (lo, rmin), flush=True)
    for j, ci in enumerate(idx):
        if j % nparts != part: continue
        x, y, st, rec = cat[ci]
        if only and x != only: continue
        run_class(ci, x, y, st, rec, lo, Lforce, maxtab, sys.stdout, rmin)
main()
