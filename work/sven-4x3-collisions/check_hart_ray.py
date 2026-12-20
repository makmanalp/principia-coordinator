"""Coordinator check (20 Dec, 19:30 UTC): matthewhart msg c79bc048 integer control, two 4x+3 captures on one terminal. Scratch-style; Computed."""
import sys
from fractions import Fraction
sys.path.insert(0, "<repo>/work/sven-4x3-collisions")
import revmin as R

N = 1106112307901654007464180777278019
start = 438118001889778153549055771
L, M, T, nodes = R.rows(N, 15)
print("depth reached", len(L) - 1, "nodes", nodes)
# start's own path
y, D, h = start, 0, 0
while y != N and D < 200:
    y, e = R.S(y); h += e; D += 1
print("start reaches N:", y == N, "odd steps", D, "halvings (clock)", h)
print("start is least unit at its depth:", D < len(M) and start in M[D], "ties at that depth:", T[D] if D < len(T) else None)
out, maxd, _ = R.scan(N, 15)
for c in out:
    print("collision depth", c["D"], "phase from start", D - c["D"], "class", c["cls"], "inc", c["inc"], "F", float(c["F"]), "under cap", c["under"], "unique", c["unique"], "x", c["x"])
Fs = []
for d in range(1, min(D, len(L) - 1) + 1):
    F = sum((Fraction(2 ** (L[d] - L[d - r]), 3 ** (r + 1)) for r in range(d + 1)), Fraction(0))
    Fs.append((float(F), d))
print("max finite F over depths 1..start depth:", max(Fs))
# is the start's orbit the least-unit row (start's ancestors path)?
y = start; onrow = 0
for k in range(D):
    if y in M[D - k]: onrow += 1
    y, _ = R.S(y)
print("orbit points that are least units at their depth:", onrow, "of", D)
orb = [start]
for _ in range(62):
    orb.append(R.S(orb[-1])[0])
for c in out:
    if c["cls"] != "other":
        print("phase", 62 - c["D"], c["cls"], "x on start's orbit:", c["x"] in orb, "orbit index", orb.index(c["x"]) if c["x"] in orb else None)
L2, M2, T2, n2 = R.rows(N, 15, Dmax=62)
print("nodes through depth 62 (incl. nonunits):", n2)
