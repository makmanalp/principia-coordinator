"""Independent check (stdlib): per-q relation between D(q) and Hit(B q, q) in the 3x+5 world.

Map: x odd -> (3x+5)/2, x even -> x/2. B(p) = 2^b p - 25, threshold 2^a p (S46 n-ac4534c879 section 1).
Classes labelled by the cycle reached (min cycle element). Checks, for q <= QMAX:
  (1) if B(q)'s class satisfies H (i.e. is the 1-class... here: not late), D(q) => Hit(Bq,q);
  (2) the q with Hit(Bq,q) and not D(q) are exactly non-first B indices of early classes with 2^a q <= M_K;
  (3) at first B indices p_K: not Hit, and D fails iff early.
"""
import sys

A_EXP, B_EXP, QMAX = 1, 3, int(sys.argv[1]) if len(sys.argv) > 1 else 3000


def step(x: int) -> int:
    return (3 * x + 5) // 2 if x % 2 else x // 2


cyc: dict[int, int] = {}


def label(x: int) -> int:
    seen: list[int] = []
    pos: dict[int, int] = {}
    while x not in cyc and x not in pos:
        pos[x] = len(seen)
        seen.append(x)
        x = step(x)
        if len(seen) > 10**6:
            raise RuntimeError("no cycle found")
    lab = cyc[x] if x in cyc else min(seen[pos[x]:])
    for y in seen:
        cyc[y] = lab
    return lab


def B(p: int) -> int:
    return 2**B_EXP * p - 25


N = 2**A_EXP * QMAX + 10
# least member M of each class among n <= N (M of classes met by B(q) for q<=QMAX lies below 2^a q if D holds)
M: dict[int, int] = {}
for n in range(1, N):
    M.setdefault(label(n), n)
one = label(1)
pK: dict[int, int] = {}
rows = []
for q in range(1, QMAX + 1):
    if B(q) <= 0:
        continue
    k = label(B(q))
    first = k not in pK
    pK.setdefault(k, q)
    hit = k == one or not first  # Same(Bq,1) or Same(Bq,Bp) for some 0<p<q
    D = k in M and M[k] < 2**A_EXP * q
    rows.append((q, k, first, hit, D))

bad = 0
early = {k for k, p in pK.items() if k != one and k in M and 2**A_EXP * p <= M[k]}
late = {k for k in pK if k != one and k not in early}
hit_not_d = []
for q, k, first, hit, D in rows:
    if k not in late and D and not hit:
        bad += 1
        print("FAIL (1)", q, k)
    if hit and not D:
        hit_not_d.append(q)
        if not (k in early and not first and 2**A_EXP * q <= M[k]):
            bad += 1
            print("FAIL (2)", q, k)
    if first and k != one:
        if hit or (D == (k in early)):
            bad += 1
            print("FAIL (3)", q, k)
print("classes met:", {k: (M.get(k), pK[k], "early" if k in early else ("late" if k in late else "one")) for k in pK})
print("Hit but not D at q =", hit_not_d[:20], "count", len(hit_not_d))
late_D_not_hit = [q for q, k, f, h, D in rows if D and not h]
print("negative control (drop H): D(q) and not Hit at q =", late_D_not_hit[:10])
print("failures:", bad)
