"""Pandoro187: restart/tree step and endpoint bound for anton's 12/21 argument (msg 6e5249e0).

Own code, stdlib only, exact Fractions.  Written from f_a, f_b, T and the (lam, E) model
derived in work/p186-anton-1221/maps1221.py (imported: T3 table, step).
Run: python3 -I tree.py
"""

from __future__ import annotations

import math
import os
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "p186-anton-1221"))
from maps1221 import T3_table, res8, step  # noqa: E402

TAB = T3_table()
L5 = {(Fr(3), Fr(7)), (Fr(5), Fr(5)), (Fr(9), Fr(19)), (Fr(9), Fr(18)), (Fr(27), Fr(145, 3))}
EXC = {(Fr(3), Fr(7)), (Fr(5), Fr(5))}  # oriented forms of (3,10) and swapped (-5,5)


def v2(q: Fr) -> int:
    n, d = q.numerator, q.denominator
    assert n != 0
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    while d % 2 == 0:
        d //= 2
        k -= 1
    return k


def par(q: Fr) -> int:
    assert q.denominator % 2 == 1
    return q.numerator % 2


def Tq(q: Fr) -> Fr:
    return q / 2 if par(q) == 0 else (3 * q + 1) / 2


# ---------------- model from G directly (O1) -----------------
def fa(c: tuple[Fr, Fr]) -> tuple[Fr, Fr]:  # compose affine (s,t): x -> s x + t  with f_a
    s, t = c
    return (s * Fr(8, 9), t + s * Fr(-5, 9))


def fb(c: tuple[Fr, Fr]) -> tuple[Fr, Fr]:
    s, t = c
    return (s * Fr(8, 9), t + s * Fr(-7, 9))


def strip(s: Fr, t: Fr, m: int) -> tuple[Fr, Fr, int]:
    """Apply T^m to the affine family t + s*w (w in Z_2), needs v2(s) >= m. Returns (s', t', J)."""
    J = 0
    for _ in range(m):
        assert v2(s) >= 1
        if par(t) == 0:
            s, t = s / 2, t / 2
        else:
            s, t = 3 * s / 2, (3 * t + 1) / 2
            J += 1
    return s, t, J


def orient(g: Fr, d: Fr) -> tuple[Fr, Fr]:
    return (g, d) if g > 0 else (-g, d - 12 * g)  # G o R


def direct_state(g: Fr, d: Fr, word: list[int]) -> tuple[Fr, Fr, int]:
    """(lam, E, J) after the packets in word, straight from G o f_X(2w-5) and T^(3n+v2(2g))."""
    g, d = orient(g, d)
    k = v2(2 * g)
    # x = 2w - 5 in the innermost coordinate: G o f_X o (w -> 2w-5)
    c = (g, d)
    for b in word:
        c = fa(c) if b == 0 else fb(c)
    s, t = c[0] * 2, c[1] - 5 * c[0]
    s2, t2, J = strip(s, t, 3 * len(word) + k)
    return s2, -t2, J


def init_state(g: Fr, d: Fr) -> tuple[Fr, Fr]:
    lam, E, _ = direct_state(g, d, [])
    return lam, E


def run_word(lam: Fr, E: Fr, word: list[int]) -> tuple[Fr, Fr, int]:
    S = 0
    for b in word:
        lam, E, j, _ = step(lam, E, b, TAB)
        S += j - 2
    return lam, E, S


# ---------------- shortest losing word -----------------
def shortest_loss(lam: Fr, E: Fr, dmax: int, rng: random.Random | None = None):
    """BFS: shortest word with a negative cumulative sum(j-2). Returns (word, lam', E', S) or None."""
    frontier = [((), lam, E, 0)]
    for _ in range(dmax):
        nxt = []
        hits = []
        for w, la, e, s in frontier:
            for b in (0, 1):
                la2, e2, j, _ = step(la, e, b, TAB)
                s2 = s + j - 2
                if s2 < 0:
                    hits.append((w + (b,), la2, e2, s2))
                else:
                    nxt.append((w + (b,), la2, e2, s2))
        if hits:
            return hits[0] if rng is None else rng.choice(hits)
        frontier = nxt
    return None


def check_model() -> None:
    rng = random.Random(1)
    cases = [(Fr(5, 3), Fr(14, 3)), (Fr(10, 3), Fr(29, 3)), (Fr(1), Fr(0)), (Fr(-5, 3), Fr(14, 3) - 0),
             (Fr(7), Fr(3)), (Fr(2), Fr(9)), (Fr(27), Fr(4718, 81))]
    for g, d in cases:
        lam, E = init_state(g, d)
        for _ in range(30):
            word = [rng.randrange(2) for _ in range(rng.randrange(1, 13))]
            l1, e1, _ = run_word(lam, E, word)
            l2, e2, _ = direct_state(g, d, word)
            assert (l1, e1) == (l2, e2), (g, d, word)
    print("O1 model: iterated (lam,E) == direct T^(3n+v2(2g)) strip of G o f_X, 7 maps x 30 words: PASS")


# ---------------- class members f_Y o C o f_X (o R) -----------------
def comp(a: tuple[Fr, Fr], b: tuple[Fr, Fr]) -> tuple[Fr, Fr]:  # a o b
    return (a[0] * b[0], a[0] * b[1] + a[1])


def f_letter(e: int) -> tuple[Fr, Fr]:
    return (Fr(2**e, 3), Fr(-1, 3))


CORES = {"id": (Fr(1), Fr(0)), "G0": (Fr(5, 3), Fr(14, 3)), "G1": (Fr(10, 3), Fr(29, 3)),
         "R": (Fr(-1), Fr(-12))}


def random_member(rng: random.Random) -> tuple[str, tuple[Fr, Fr]]:
    name = rng.choice(["id", "G0", "G1"])
    G = CORES[name]
    if rng.random() < 0.5:
        G = comp(G, CORES["R"])
        name += "oR"
    for _ in range(rng.randrange(0, 4)):  # pre-compose block words
        G = comp(G, (Fr(8, 9), Fr(-5, 9)) if rng.random() < 0.5 else (Fr(8, 9), Fr(-7, 9)))
        name += "of"
    for _ in range(rng.randrange(0, 4)):  # post-compose letters
        G = comp(f_letter(rng.randrange(1, 4)), G)
        name = "f." + name
    return name, G


def endpoint_C(g: Fr, d: Fr) -> Fr:
    """C with M_n <= C (9/8)^n 3^(S_n): C = lam_init * max|G| on [-7,-5] / (2g), oriented."""
    g, d = orient(g, d)
    lam0, _ = init_state(g, d)
    mx = max(abs(g * -7 + d), abs(g * -5 + d))
    return lam0 * mx / (2 * g)


def all_nodes(lam: Fr, E: Fr, depth: int):
    out = [((), lam, E, 0)]
    fr = out[:]
    for _ in range(depth):
        nx = []
        for w, la, e, s in fr:
            for b in (0, 1):
                la2, e2, j, _ = step(la, e, b, TAB)
                nx.append((w + (b,), la2, e2, s + j - 2))
        out += nx
        fr = nx
    return out


def class_test() -> None:
    rng = random.Random(7)
    worst = 0.0
    states = set()
    minM = None
    for _ in range(60):
        name, (g, d) = random_member(rng)
        lam, E = init_state(g, d)
        C = endpoint_C(g, d)
        for w, la, e, s in all_nodes(lam, E, 9):
            M = la + e
            assert e > 0 and M > 0
            n = len(w)
            ratio = float(M / (C * Fr(9, 8) ** n * Fr(3) ** s)) if s >= 0 else float(M * Fr(3) ** (-s) / (C * Fr(9, 8) ** n))
            worst = max(worst, ratio)
            states.add((la, e))
            minM = M if minM is None else min(minM, M)
    print(f"class members (60 random f_Y o core o f_X [o R], all nodes to depth 9): states={sorted(states)}")
    print(f"   subset of the 5-list: {states <= L5}; min M={minM}; max M/(C(9/8)^n 3^S)={worst:.4f} (<=1 expected)")


# ---------------- restart chains on arbitrary states -----------------
def restart_chain(lam: Fr, E: Fr, packets: int, rng=None, dmax: int = 30):
    n = 0
    S = 0
    rows = []
    while n < packets:
        if (lam, E) in EXC:
            rows.append((n, -S, lam, E, "EXC"))
            break
        r = shortest_loss(lam, E, min(dmax, packets - n), rng)
        if r is None:
            rows.append((n, -S, lam, E, "safe>=%d" % min(dmax, packets - n)))
            break
        w, lam, E, s = r
        n += len(w)
        S += s
        rows.append((n, -S, lam, E, len(w)))
    return rows


def chains() -> None:
    rng = random.Random(11)
    maxratio = 0.0
    maxlen = 0
    total_nodes = 0
    for trial in range(300):
        # random 2-adic unit slope times power of 3, random E
        i = rng.randrange(-2, 4)
        num = rng.randrange(1, 200) * 2 + 1
        den = rng.choice([1, 1, 5, 7, 11, 25])
        lam = Fr(num, den) * Fr(3) ** i
        E = Fr(rng.randrange(-50, 500), rng.choice([1, 3, 9, 5]))
        if E.denominator % 2 == 0:
            continue
        rows = restart_chain(lam, E, 40)
        for n, N, la, e, ln in rows:
            total_nodes += 1
            if isinstance(ln, int):
                maxlen = max(maxlen, ln)
            if N > 0:
                maxratio = max(maxratio, n / N)
    print(f"restart chains, 300 random states, <=40 packets: max shortest-loss length={maxlen}, "
          f"max n/N at restart nodes={maxratio:.3f} (bound 157/21={157/21:.3f}+O(1)/N; log3/log(9/8)={math.log(3)/math.log(9/8):.3f})")


def adversarial() -> None:
    """States 2-adically close to the exceptional ones: lam = 3 + 8^a u etc."""
    worst = []
    for a in range(1, 6):
        for u in (1, 3, 5, -1):
            for base in ((Fr(3), Fr(7)), (Fr(5), Fr(5)), (Fr(-5), Fr(10)), (Fr(-3), Fr(10))):
                lam = base[0] + 8**a * u
                for dE in (0, 8**a, -(8**a), 3 * 8 ** (a + 1)):
                    E = base[1] + dE
                    rows = restart_chain(lam, E, 40)
                    first = rows[0]
                    worst.append((first[4], a, str(lam), str(E)))
    lens = [w for w in worst if isinstance(w[0], int)]
    lens.sort(reverse=True)
    print("adversarial near-exceptional states: longest first loss words (len, a, lam, E):", lens[:5])


def pullback70() -> None:
    """Of anton's 80 pull-backs, the 70 off-list ones: do they reach E<1 or M<1 (proved bounds)?"""
    lst = sorted(L5)
    res = []
    for lc, ec in lst:
        for b in (0, 1):
            for r in range(8):
                P, h, _ = TAB[r]
                lam = 9 * lc / P
                E = (8 * ec + h - lc * b) / P
                if E.denominator % 2 == 0 or res8(-(E + b * lam / 9)) != r:
                    continue
                if (lam, E) in L5:
                    continue
                # orient (lam>0) via swap if needed: (lam,E,M) -> (-lam, M, E)
                la, e = (lam, E) if lam > 0 else (-lam, lam + E)
                found10 = found1 = foundneg = None
                fr = [(la, e)]
                for dpt in range(0, 13):
                    for x, y in fr:
                        M = x + y
                        if foundneg is None and (y <= 0 or M <= 0):
                            foundneg = dpt
                        if found1 is None and (y < 1 or M < 1):
                            found1 = dpt
                        if found10 is None and M < 10:
                            found10 = dpt
                    if found1 is not None:
                        break
                    fr = [step(x, y, bb, TAB)[:2] for x, y in fr for bb in (0, 1)]
                res.append(((str(lc), str(ec), b, r), str(la), str(e), found10, found1, foundneg))
    n1 = sum(1 for x in res if x[4] is not None)
    print(f"pull-backs off the list: {len(res)}; reach E<1 or M<1 within 12 packets: {n1}; "
          f"reach M<10: {sum(1 for x in res if x[3] is not None)}; reach E<=0 or M<=0: {sum(1 for x in res if x[5] is not None)}")
    print("   max depth to E<1 or M<1:", max((x[4] for x in res if x[4] is not None), default=None))
    for x in res:
        if x[4] is None:
            print("   NOT reaching E<1/M<1:", x)


def negative_controls() -> None:
    G0 = CORES["G0"]
    for name, (g, d) in (("G0+2^20", (G0[0], G0[1] + 2**20)), ("G0-2^20", (G0[0], G0[1] - 2**20)),
                         ("G0-2^20/3", (G0[0], G0[1] - Fr(2**20, 3)))):
        lam, E = init_state(g, d)
        C = endpoint_C(g, d)
        rows = restart_chain(lam, E, 60)
        bad = None
        for n, N, la, e, ln in rows:
            if e <= 0 or la + e <= 0:
                bad = (n, N, "E<=0" if e <= 0 else "M<=0")
                break
        # also scan all nodes to depth 12 for a sign violation
        neg = None
        for w, la, e, s in all_nodes(lam, E, 12):
            if e <= 0 or la + e <= 0:
                neg = (len(w), "".join(map(str, w)))
                break
        print(f"neg control {name}: root (lam,E)=({lam},{float(E):.4g}); first sign violation on chain: {bad}; "
              f"first in tree<=12: {neg}; chain rows={[(r[0], r[1], r[4]) for r in rows[:8]]}")


def lower_bound_demo() -> None:
    """M<1 => every bit-1 branch strictly lowers M (all 8 residues)."""
    ok = True
    for r in range(8):
        P, h, _ = TAB[r]
        # (P M - h)/8 < M  for all 0 < M < 1  <=> (P-8) M < h on (0,1): check endpoints
        for M in (Fr(1, 10**6), Fr(1) - Fr(1, 10**6)):
            ok &= (P * M - h) / 8 < M
    print("lower bound lemma: for 0<M<1 every branch has M' < M:", ok,
          "| fixed points of bit-1 recursion 8M'=PM-h with consistent residue:",
          [(r, Fr(TAB[r][1], TAB[r][0] - 8)) for r in range(8) if TAB[r][0] != 8 and Fr(TAB[r][1], TAB[r][0] - 8) > 0
           and res8(-Fr(TAB[r][1], TAB[r][0] - 8)) == r])


def item2_deeper(rmax: int) -> None:
    """Safety to depth r for lam = 3 mod 8 (and lam=5,7 directly, no swap), M free; classes mod 8^(r-1)."""
    from maps1221 import safe_depth
    from itertools import product
    for lr in (3, 5, 7, 1):
        surv = [(lr, m) for m in range(8) if safe_depth(Fr(lr), Fr(m - lr), 1, TAB)]
        line = []
        for r in range(2, rmax + 1):
            p = 8 ** (r - 1)
            new = []
            for la, m in surv:
                for ka, km in product(range(8), repeat=2):
                    L_, M_ = la + ka * p, m + km * p
                    if safe_depth(Fr(L_), Fr(M_ - L_), r, TAB):
                        new.append((L_, M_))
            surv = new
            cls = sorted({(a % p, b % p) for a, b in surv})
            line.append((r, len(surv), cls if len(cls) <= 2 else len(cls)))
        print(f"item2 lam={lr} mod 8:", line)


if __name__ == "__main__":
    check_model()
    lower_bound_demo()
    class_test()
    pullback70()
    negative_controls()
    chains()
    adversarial()
    if len(sys.argv) > 1:
        item2_deeper(int(sys.argv[1]))
