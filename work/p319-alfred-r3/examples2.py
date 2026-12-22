"""n=3 examples: pairwise tests (window / exact integer) for some ranking vs the joint system (2).
Uses Rw, comps, cycle_z, rep from examples.py (our own code)."""
from fractions import Fraction as F
from itertools import product, permutations
import sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from examples import Rw, comps, cycle_z, rep

def pair_tests(R, n, E, g, rank, d=1):
    """rank[i] = rank of z_i. Returns (window_ok, exact_ok) for all pairs."""
    A, B = 2 ** E, 3 ** g; W = 2 * (A + B)
    win = ex = True
    for i in range(n):
        for j in range(i + 1, n):
            s0 = 1 if rank[i] > rank[j] else -1
            s1 = 1 if rank[(i + 1) % n] > rank[(j + 1) % n] else -1
            m = d * (R[i] - R[j])
            if s0 != s1:
                # reversal: m = 2(A a - B b), sign(a)=s1, sign(b)=s0 => sign(m) = s1 and |m| >= W
                if not ((m > 0) == (s1 > 0) and abs(m) >= W): win = False
            if m % 2 or rep(m // 2, A, B, s1, s0) is None: ex = False
    return win, ex

def joint(common, ws, d=1):
    U = sum(common); zs = cycle_z([list(common) + list(w) for w in ws], d)
    n = len(ws)
    dd = [[(zs[i] - zs[j]) / 2 ** (U + 1) for j in range(n)] for i in range(n)]
    l1 = all(x.denominator == 1 for r in dd for x in r)
    l2 = all(z.denominator == 1 for z in zs)
    return zs, dd, l1, l2

def search(common, h, D, n=3, limit=4):
    U = sum(common); g = len(common) + h; E = U + D
    if 2 ** E <= 3 ** g: return
    words = list(comps(D, h)); Rv = {w: Rw(w) for w in words}
    W = 2 * (2 ** E + 3 ** g); W3 = 2 * (2 ** (E + 1) + 3 ** g)
    stats = dict(tot=0, win=0, win_ineq=0, exact=0, exact_l1fail=0, l1=0, l1_not_l2=0, l2=0)
    shown = {"win_ineq": 0, "exact_l1fail": 0, "l1_not_l2": 0, "l2": 0}
    for tri in product(words, repeat=n):
        if len(set(tri)) < n or tri != min(tri[k:] + tri[:k] for k in range(n)): continue
        stats["tot"] += 1
        R = [Rv[w] for w in tri]
        span = max(R) - min(R)
        win_any = ex_any = False; exrank = None
        if span >= W:
            for rank in permutations(range(n)):
                w_, e_ = pair_tests(R, n, E, g, rank)
                win_any |= w_
                if e_ and not ex_any: ex_any = True; exrank = rank
        need_joint = ex_any or (win_any and span < W3)
        zs = dd = None; l1 = l2 = False
        if need_joint or True:
            zs, dd, l1, l2 = joint(common, tri)
        stats["win"] += win_any; stats["exact"] += ex_any; stats["l1"] += l1; stats["l2"] += l2
        cases = []
        if win_any and span < W3: stats["win_ineq"] += 1; cases.append("win_ineq")
        if ex_any and not l1: stats["exact_l1fail"] += 1; cases.append("exact_l1fail")
        if l1 and not l2: stats["l1_not_l2"] += 1; cases.append("l1_not_l2")
        if l2: cases.append("l2")
        for c in cases:
            if shown[c] < limit:
                shown[c] += 1
                print(f"[{c}] common={list(common)} words={[list(w) for w in tri]} g={g} E={E} U={U} R={R} span={span} W={W} W3={W3}"
                      f" exrank={exrank}\n     z={[str(z) for z in zs]} d01={dd[0][1]} d12={dd[1][2]} d20={dd[2][0]}")
    print("STATS", list(common), h, D, stats); sys.stdout.flush()

if __name__ == "__main__":
    for common, h, D in [((), 4, 10), ((), 4, 11), ((), 4, 12), ((), 5, 11), ((1,), 5, 12)]:
        search(common, h, D)
