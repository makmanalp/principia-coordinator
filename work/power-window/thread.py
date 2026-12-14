#!/usr/bin/env python3 -I
"""Dingus48: thread of t0 = -A1/3^34 on the power-window ray, own stdlib code (reads a pool TSV as data).
Coordinates: u = 3^34 v + A1 (thread point u = 0; sibling S_{d+1}: v2(u) = d).  World scaling D = 3^34:
a form X + Y v becomes the integer form c + Y u, c = D X - Y A1, stepped by T_D(n) = n/2 | (3n+D)/2.
Buyer arms at clock 32: upper D*u (value 0 at t0, slope 3^34), lower D*(9u - 16) (value -16 -> -1).
Outputs: (1) labels whose value at t0 lies in the basin of 0 (set Z); (2) size bound L_max; (3) the walk of
'candidates' (labels whose 3-exponent is still <= 34 + CMAX + 1) and the exact first-link test: is the upper
root identified with any pool label in any child of S_{d+1} within CMAX further levels?
usage: thread.py POOL.tsv [CMAX] [DSTART_THRESHOLD] [DMAX]"""
import sys, time
A = 126768278387294290; S = 2 ** 32 * 3 ** 16; A1 = 11434924882485926
D = 3 ** 34
CMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 8
THR = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
DMAX = int(sys.argv[4]) if len(sys.argv) > 4 else 700
EMAX = 34 + CMAX + 1

def norm(c, Y):
    while Y % 2 == 0:
        if c % 2 == 0:
            c //= 2; Y //= 2
        else:
            c = (3 * c + D) // 2; Y = 3 * Y // 2
    return c, Y

def v3(n):
    k = 0
    while n % 3 == 0:
        n //= 3; k += 1
    return k, n

# buyer roots, as a check of the coordinates
lo = norm(D * A - S * A1, S); up = norm(D * (9 * A - 1) - 9 * S * A1, 9 * S)
assert lo == (-16 * D, 9 * D) and up == (0, D), (lo, up)
print("roots: lower (c,Y) = (-16 D, 3^36), upper = (0, 3^34)  [D = 3^34]", flush=True)

t0 = time.time()
Z = []            # labels in the basin of 0
cands = []        # (c, e, id) with rho = 1 and e <= EMAX
nlab = nint = 0; Lmax = 0; Lmax_id = None; rho_other = 0; ehist = {}
for ln, line in enumerate(open(sys.argv[1])):
    if line.startswith("#") or not line.strip():
        continue
    w = line.split("\t")
    X, Y = int(w[0]), int(w[1])
    for arm, (x, y) in enumerate(((X, Y), (9 * X - 1, 9 * Y))):
        nlab += 1
        c, Yo = norm(D * x - y * A1, y)
        e, rho = v3(Yo)
        if rho != 1:
            rho_other += 1
        ehist[e] = ehist.get(e, 0) + 1
        # basin-of-0 test on the thread value c/D: step until 0 or an integer (D | c)
        cc, steps, odd = c, 0, 0
        while cc != 0 and cc % D != 0:
            if cc % 2 == 0:
                cc //= 2
            else:
                cc = (3 * cc + D) // 2; odd += 1
            steps += 1
        if cc == 0:
            Z.append((X, Y, arm, e, rho, steps, odd))
        else:
            nint += 1
            L = abs(cc // D).bit_length() + steps      # o(d) >= (d - L)/2 for this label (see note)
            if L > Lmax:
                Lmax, Lmax_id = L, (X, Y, arm)
        if rho == 1 and e <= EMAX:
            cands.append((c, e, (X, Y, arm)))
print("labels %d; reach a nonzero integer (not in basin of 0): %d; in the basin of 0: %d; slopes not 3-smooth: %d"
      % (nlab, nint, len(Z), rho_other))
for z in Z[:40]:
    print("  BASIN0 helper X=%d Y=%d arm=%d exponent=%d rho=%d steps=%d odd=%d" % z)
print("L_max = %d (label %s): every label not in the basin of 0 has at least (d - L_max)/2 odd steps by thread depth d" % (Lmax, Lmax_id))
print("exponent histogram (3-adic valuation of the odd normal slope), min %d max %d; count with e <= %d: %d"
      % (min(ehist), max(ehist), EMAX, len(cands)))
print("scan time %.0f s" % (time.time() - t0), flush=True)

def linktest(d, cs):
    """children of S_{d+1} down to CMAX levels: is the upper root's form equal to a candidate's form in some node?
    returns list of (level, id).  Forms are (const, slope) in the node variable."""
    root = (D, 2 * D)                                   # D*u with u = 2^d (1 + 2 sigma), after d halvings
    nodes = [(norm(*root), 34, [(norm(c + Y, 2 * Y), i) for c, Y, i in cs])]
    hits = []
    for lev in range(1, CMAX + 1):
        nxt = []
        for (rc, rY), re_, fs in nodes:
            for f, i in fs:
                if f[0] == rc and f[1] == rY:
                    hits.append((lev, i))
            if lev == CMAX:
                continue
            for bit in (0, 1):
                r2 = norm(rc + bit * rY, 2 * rY)
                keep = []
                for (fc, fY), i in fs:
                    g = norm(fc + bit * fY, 2 * fY)
                    keep.append((g, i))
                nxt.append((r2, 0, keep))
        nodes = nxt
    return hits

# thread walk: candidates carry (c, Y, e); drop when e > EMAX (exponents never decrease)
cur = [(c, 3 ** e, e, i) for c, e, i in cands]
first_iso = None; last_link = None; tested_from = None; prev_sig = None
for d in range(0, DMAX + 1):
    if not cur:
        print("d=%d: candidate set EMPTY -> from here on the upper root is isolated in every child of every sibling "
              "S_{d'+1}, d' >= %d, through level %d (exponents only grow)" % (d, d, CMAX), flush=True)
        break
    if len(cur) <= THR:
        if tested_from is None:
            tested_from = d
        hits = linktest(d, [(c, Y, i) for c, Y, e, i in cur])
        if hits:
            last_link = d; first_iso = None
            sig = (len(hits), tuple(sorted(set(l for l, _ in hits))))
            if sig != prev_sig:
                print("d=%d: %d candidates, %d LINKS to the upper root at levels %s, e.g. %s" % (d, len(cur), len(hits), sig[1], hits[:2]), flush=True)
            prev_sig = sig
        else:
            if first_iso is None:
                first_iso = d
            if d % 10 == 0 or len(cur) < 50:
                print("d=%d: %d candidates, no link within %d levels (upper root isolated on S_%d)" % (d, len(cur), CMAX, d + 1), flush=True)
    elif d % 5 == 0:
        print("d=%d: %d candidates (above threshold %d, link test skipped)" % (d, len(cur), THR), flush=True)
    nxt = []
    for c, Y, e, i in cur:                              # thread child u -> 2u, one forced world step
        if c % 2 == 0:
            nxt.append((c // 2, Y, e, i))
        elif e + 1 <= EMAX:
            nxt.append(((3 * c + D) // 2, 3 * Y, e + 1, i))
    cur = nxt
print("link test run from d = %s; last depth with a link: %s; isolated from d = %s" % (tested_from, last_link, first_iso))
print("total time %.0f s" % (time.time() - t0))
