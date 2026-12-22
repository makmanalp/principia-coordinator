"""Analysis of scan_d3000_r300.txt + S_min(R) from the cycle inequality. Own stdlib code (Dingus172)."""
from __future__ import annotations
import collections
from decimal import Decimal, getcontext
from math import lgamma, log

getcontext().prec = 90
LN2, LN3 = Decimal(2).ln(), Decimal(3).ln()

rows = []
for l in open("scan_d3000_r300.txt"):
    a = l.split()
    rows.append((int(a[0]), int(a[1]), int(a[1]) / int(a[0]), int(a[3]), int(a[4]), float(a[5]), float(a[6]), float(a[7]), float(a[8])))
print("cycles:", len(rows), "strata d:", len({r[0] for r in rows}))
# (1) proved inequality: 0 < Lambda <= K*log(1+1/(3*ratio))
bad = [r for r in rows if not (0 < r[5] <= r[4] * log(1 + 1 / (3 * r[2])) * (1 + 1e-9))]
print("violations of 0<Lambda<=K*log(1+d/(3 x_min)):", len(bad))
# tightness
tight = max(rows, key=lambda r: r[5] / (r[4] * log(1 + 1 / (3 * r[2]))))
print("tightest:", tight[:6], "Lambda/bound=%.3f" % (tight[5] / (tight[4] * log(1 + 1 / (3 * tight[2])))))
# (2) cycles per stratum, clean controls
by = collections.defaultdict(list)
for r in rows:
    by[r[0]].append(r)
cnt = collections.Counter(len(v) for v in by.values())
print("number of cycles per d (count of d):", sorted(cnt.items())[:12], "max", max(cnt))
clean = []
for d, v in by.items():
    v.sort(key=lambda r: r[1])
    if len(v) >= 2:
        # largest gap: all cycles but the top group below ratio g, top cycle min ratio
        top = v[-1]
        below = max(r[7] for r in v[:-1])  # max element ratio of the lower cycles
        lowmin = max(r[2] for r in v[:-1])
        clean.append((top[2], d, len(v), lowmin, top[3], top[4]))
clean.sort(reverse=True)
print("strata whose top cycle has min-ratio>=30 (ratio, d, #cycles, largest min-ratio among the others, S, K):")
for c in clean:
    if c[0] >= 30:
        print("  ", c)
two = [(c[0], c[1], c[4], c[5]) for c in clean if c[2] == 2]
print("strata with exactly 2 cycles, top by ratio of 2nd:", two[:8])
one = sorted(d for d, v in by.items() if len(v) == 1)
print("strata with exactly ONE cycle (like d=1) among d<3000:", len(one), one[:40])
# (3) E statistics
ls = sorted(r[6] for r in rows)
print("log2 E quantiles: min %.1f 1%% %.1f 10%% %.1f median %.1f 90%% %.1f max %.1f" % (
    ls[0], ls[len(ls) // 100], ls[len(ls) // 10], ls[len(ls) // 2], ls[9 * len(ls) // 10], ls[-1]))
hi = [r for r in rows if r[2] >= 20]
print("cycles with min-ratio>=20:", len(hi), "their log2E range %.1f..%.1f" % (min(r[6] for r in hi), max(r[6] for r in hi)))


# (4) S_min(R): least K (and S) with 0 < S ln2 - K ln3 <= K*ln(1+1/(3R))
def smin(R: Decimal) -> tuple[int, int, Decimal]:
    bound = (1 + 1 / (3 * R)).ln()
    theta = LN3 / LN2
    # continued fraction of theta; scan convergents/semiconvergents above theta
    a, x = [], theta
    for _ in range(60):
        ai = int(x)
        a.append(ai)
        x = 1 / (x - ai)
    p0, q0, p1, q1 = 1, 0, a[0], 1
    best = None
    for i in range(1, 60):
        # semiconvergents p = p0 + j p1, q = q0 + j q1, j=1..a[i]
        for j in range(1, a[i] + 1):
            p, q = p0 + j * p1, q0 + j * q1
            lam = p * LN2 - q * LN3
            if lam > 0 and lam <= q * bound:
                if best is None or q < best[1]:
                    best = (p, q, lam)
            if best is not None and q > best[1]:
                break
        p0, q0, p1, q1 = p1, q1, p0 + a[i] * p1, q0 + a[i] * q1
        if best is not None and q1 > best[1]:
            return best
    raise RuntimeError


for name, R in [("70.77 (d=1091)", Decimal("70.77")), ("243 (d=29)", Decimal(243)), ("2^40", Decimal(2) ** 40),
                ("2^68", Decimal(2) ** 68), ("2^71", Decimal(2) ** 71)]:
    S, K, lam = smin(R)
    lg2 = (lgamma(S + 1) - lgamma(K + 1) - lgamma(S - K + 1)) / log(2) - log(S) / log(2) - (S + float(lam.ln()) / log(2))
    print(f"R={name}: least shape among semiconvergents (S,K)=({S},{K}) Lambda={float(lam):.3e}; for d=1 log2 E = {lg2:.4g}")
