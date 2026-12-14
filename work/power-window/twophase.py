#!/usr/bin/env python3 -I
"""Dingus48: two-phase test at t0 = -A1/3^34 on the power-window ray (own stdlib code; pool TSV read as data).
Coordinates as in thread.py (u = 3^34 v + A1, world scaling D = 3^34, forms c + Y u, T_D).
Step 1: scan the pool for labels whose thread value lies in the basin of 0; those arriving with slope 3^34
        coincide with the buyer's upper arm form from their arrival depth on (thread identification).
Step 2: follow the partner label of each such helper along the thread: cycle reached and offset
        Delta = (3-exponent - depth) - 32 relative to the buyer's lower arm, which sits on -1 with exponent 32 + d.
Step 3: (P) of DreamingOfClouds' two-phase lemma: partners on -1 at Delta = -1 and Delta = +1; then replay the
        sibling S_{d+1} (v2(u) = d) for d = d1..DMAX: both children at depth d+2 must identify the lower root
        with one of the two partners, as forms.
usage: twophase.py POOL.tsv [DMAX] > log; writes zero_helpers.tsv"""
import sys, time
A = 126768278387294290; S = 2 ** 32 * 3 ** 16; A1 = 11434924882485926
D = 3 ** 34
DMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 700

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

def step(c, Y):                     # thread child: u -> 2u, one forced world step
    return (c // 2, Y) if c % 2 == 0 else ((3 * c + D) // 2, 3 * Y)

LO = norm(D * A - S * A1, S); UP = norm(D * (9 * A - 1) - 9 * S * A1, 9 * S)
assert LO == (-16 * D, 9 * D) and UP == (0, D)
t0 = time.time()
zero = []                           # (X, Y, arm, arrival depth, arrival slope exponent)
nlab = 0; arr_hist = {}
for line in open(sys.argv[1]):
    if line.startswith("#") or not line.strip():
        continue
    w = line.split("\t"); X, Y = int(w[0]), int(w[1])
    for arm, (x, y) in enumerate(((X, Y), (9 * X - 1, 9 * Y))):
        nlab += 1
        c, Yo = norm(D * x - y * A1, y)
        if c % D == 0 and c != 0:
            continue                # nonzero integer value: never reaches 0
        d = 0
        while c != 0 and c % D != 0:
            c, Yo = step(c, Yo); d += 1
        if c == 0:
            e, rho = v3(Yo)
            assert rho == 1
            zero.append((X, Y, arm, d, e)); arr_hist[e] = arr_hist.get(e, 0) + 1
print("labels %d; labels in the basin of 0 at t0: %d; arrival exponents (3-adic slope exponent at 0): %s; scan %.0f s"
      % (nlab, len(zero), sorted(arr_hist.items()), time.time() - t0), flush=True)

both = {}
for X, Y, arm, d, e in zero:
    both.setdefault((X, Y), {})[arm] = (d, e)
res = {}                            # (cycle tag, Delta) -> list
out = open("zero_helpers.tsv", "w")
out.write("# X\tY\tzero_arm\tarrival_depth\tarrival_exponent\tpartner_cycle\tpartner_depth\tDelta\n")
for (X, Y), arms in sorted(both.items()):
    for arm, (dz, ez) in arms.items():
        p = 1 - arm
        if p in arms:
            tag, dp, delta = "0", arms[p][0], arms[p][1] - 34
        else:
            x, y = ((X, Y), (9 * X - 1, 9 * Y))[p]
            c, Yo = norm(D * x - y * A1, y); d = 0; seen = {}
            while c != -D and d < 4000 and c not in seen:
                if c % D == 0:
                    seen[c] = d
                c, Yo = step(c, Yo); d += 1
            if c == -D:
                tag, dp, delta = "-1", d, v3(Yo)[0] - d - 32
            elif c in seen:
                cyc = []; cc = c
                while True:
                    cyc.append(cc // D); cc, _ = step(cc, 1)
                    if cc == c:
                        break
                tag, dp, delta = "cyc%d" % min(cyc, key=abs), d, None
            else:
                tag, dp, delta = "?", d, None
        out.write("%d\t%d\t%d\t%d\t%d\t%s\t%d\t%s\n" % (X, Y, arm, dz, ez, tag, dp, delta))
        if ez == 34:
            res.setdefault((tag, delta), []).append((max(dz, dp), X, Y, arm))
out.close()
print("helpers with a label on the upper root's form (arrival exponent 34): partner label by (cycle, Delta), count, earliest depth")
for k in sorted(res, key=str):
    print("  %-22s %6d   earliest joint arrival depth %d  e.g. X=%d Y=%d zero_arm=%d" % ((str(k), len(res[k])) + min(res[k])))
m1, p1 = res.get(("-1", -1)), res.get(("-1", 1))
z0 = res.get(("-1", 0))
if z0:
    print("Delta = 0 present: the partner has the lower root's own form -> the thread cylinder itself closes at depth %d" % min(z0)[0])
if not (m1 and p1):
    print("(P) fails in the simplest form: Delta=-1 %s, Delta=+1 %s" % (bool(m1), bool(p1)))
    sys.exit(0)
hm, hp = min(m1), min(p1)
d1 = max(hm[0], hp[0])
print("(P) holds from d1 = %d: lower root (-1, K), partners (-1, K-1) [X=%d Y=%d] and (-1, K+1) [X=%d Y=%d]" % (d1, hm[1], hm[2], hp[1], hp[2]))
forms = {"lo": LO}
for nm, h in (("m", hm), ("p", hp)):
    x, y = ((h[1], h[2]), (9 * h[1] - 1, 9 * h[2]))[1 - h[3]]
    forms[nm] = norm(D * x - y * A1, y)
ok = bad = 0; firstbad = None; which = {}
for d in range(0, DMAX + 1):
    if d >= d1:
        closed = 0
        for b in (0, 1):            # u = 2^d (1 + 2 b + 4 tau): the two children of S_{d+1} at depth d+2
            g = {}
            for nm, (c, Y) in forms.items():
                c1, Y1 = norm(c + Y, 2 * Y)
                g[nm] = norm(c1 + b * Y1, 2 * Y1)
            hit = [nm for nm in ("m", "p") if g[nm] == g["lo"]]
            if hit:
                closed += 1; which[(d % 2, b)] = hit[0]
        if closed == 2:
            ok += 1
        else:
            bad += 1; firstbad = firstbad if firstbad is not None else d
    forms = {nm: step(c, Y) for nm, (c, Y) in forms.items()}
print("sibling replay d = %d..%d: both children at depth d+2 join the lower root to the upper class: %d of %d; first failure: %s"
      % (d1, DMAX, ok, ok + bad, firstbad))
print("identification used by (d mod 2, child bit): %s   [m = partner at K-1, p = partner at K+1]" % sorted(which.items()))
print("total %.0f s" % (time.time() - t0))
