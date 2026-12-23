"""Pandoro349: 3x+d controls for parts 22/23 of @alfredrossi (n-4adc4615fe, n-467ede82ec) and for our joint lemma.
Own code from the note statements; exact integers/Fractions; Decimal logs only for Z = K/(3 Lambda).
A primitive cycle x of 3x+d gives the rational 3y+1 lap y = x/d with reduced denominator d (gcd(min,d)=1)."""
from __future__ import annotations

import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from math import gcd

getcontext().prec = 60
LN2, LN3 = Decimal(2).ln(), Decimal(3).ln()


def cycles(d: int, start_max: int, steps: int) -> list[list[int]]:
    """Odd elements (in order, from the minimum) of each primitive cycle of T_d found from odd starts < start_max."""
    out: dict[int, list[int]] = {}
    for n0 in range(1, start_max, 2):
        if n0 % d == 0 and d > 1:
            continue
        x, seen = n0, set()
        for _ in range(steps):
            if x in seen:
                break
            seen.add(x)
            x = x // 2 if x % 2 == 0 else (3 * x + d) // 2
        else:
            continue
        cyc, y = [], x
        while True:
            cyc.append(y)
            y = y // 2 if y % 2 == 0 else (3 * y + d) // 2
            if y == x:
                break
        odd = [v for v in cyc if v % 2]
        m = min(odd)
        if m in out or gcd(m, d) != 1:
            continue
        i = cyc.index(m)
        cyc = cyc[i:] + cyc[:i]
        out[m] = cyc
    res = []
    for cyc in out.values():
        res.append(cyc)
    return res


def v3(n: int) -> int:
    k = 0
    while n % 3 == 0:
        n //= 3
        k += 1
    return k


def analyse(d: int, cyc: list[int]) -> dict | None:
    S = len(cyc)
    odd_idx = [i for i, v in enumerate(cyc) if v % 2]
    K = len(odd_idx)
    xs = [cyc[i] for i in odd_idx]
    gaps = [(odd_idx[(j + 1) % K] - odd_idx[j]) % S or S for j in range(K)]
    assert sum(gaps) == S
    for j in range(K):  # 2^e x' = 3x + d
        assert 2 ** gaps[j] * xs[(j + 1) % K] == 3 * xs[j] + d
    if K < 2 or gcd(S, K) != 1:
        return None
    # rotate to a maximum of t_i K - i S
    t = [0]
    for e in gaps[:-1]:
        t.append(t[-1] + e)
    s0 = max(range(K), key=lambda i: t[i] * K - i * S)
    xs = xs[s0:] + xs[:s0]
    gaps = gaps[s0:] + gaps[:s0]
    t = [0]
    for e in gaps[:-1]:
        t.append(t[-1] + e)
    h = [(i * S) // K - t[i] for i in range(K)]
    assert min(h) == 0 and h[0] == 0
    H = max(h)
    lam = S * LN2 - K * LN3
    Z = Decimal(K) / (3 * lam)
    r = pow(S, -1, K)
    dl = [1 if i == 0 else 0 for i in range(K)]
    marked = [h[i] != h[(i - r) % K] + dl[i] for i in range(K)]
    # B from the rank list
    rank_list = [h[(j * r) % K] for j in range(K)]  # date with rank j is j*r mod K
    B = 1 + sum(1 for j in range(K - 1) if rank_list[j] != rank_list[j + 1])
    assert sum(marked) == B, (d, S, K)
    # F values (global scaling) and F' (local scaling); y = x/d
    ys = [Fr(x, d) for x in xs]
    Y = [ys[i] / 2 ** h[i] for i in range(K)]
    res = {"d": d, "S": S, "K": K, "H": H, "B": B, "Z": Z, "min": min(xs)}
    worst_global = worst_local = None
    maxl = 0
    for j in range(K):
        jr = (j - r) % K
        D = Y[j] - Y[jr] / 2 ** dl[j]
        F = d * 2 ** (H + 1) * D
        assert F.denominator == 1 and F != 0
        c = max(h[j], h[jr] + dl[j])
        Fl = d * 2**c * D
        assert Fl.denominator == 1 and Fl != 0
        assert abs(F) < d * 2 ** (H + 2) * Fr(str(Z)) * (1 + Fr(1, 10**30))
        # length of the unmarked stretch ending just before date j
        l = 0
        while l < K and not marked[(j - 1 - l) % K]:
            l += 1
        if l >= K:
            return None
        maxl = max(maxl, l)
        assert v3(int(F)) >= l and v3(int(Fl)) >= l
        # inequality (1) with d (global) and local version
        gl = Decimal(3) ** l / (d * 2 ** (H + 2) * Z)
        lo = Decimal(3) ** l / (d * 2 ** (c + 1) * Z)
        assert gl < 1 and lo < 1
        g1 = Decimal(3) ** l / (2 ** (H + 2) * Z)  # read with d = 1
        if worst_global is None or g1 > worst_global[0]:
            worst_global = (g1, l, j)
        if worst_local is None or lo > worst_local[0]:
            worst_local = (lo, l, j, c)
    res["maxl"] = maxl
    res["d1_ratio"] = worst_global
    # joint lemma: # maximal unmarked runs (cyclic) <= J + 1
    J = sum(1 for i in range(K) if h[i] != h[(i + 1) % K])
    changes = sum(1 for i in range(K) if marked[i] != marked[(i + 1) % K])
    runs_unmarked = changes // 2 if changes else (0 if all(marked) else 1)
    assert runs_unmarked <= J + 1, (d, S, K)
    res["J"], res["unmarked_runs"] = J, runs_unmarked
    # part 22 bin lemma at H<=2-type scale: N_d with 2*3^N > max x  (true d-world sizes); runs of constant height
    N = 0
    while 2 * 3**N <= max(xs):
        N += 1
    runs = []
    cur = 1
    start = next((i for i in range(K) if h[i] != h[i - 1]), None)
    if start is None:
        runs = [K]
    else:
        cur = 0
        for k in range(K):
            i = (start + k) % K
            if k > 0 and h[i] != h[i - 1]:
                runs.append(cur)
                cur = 0
            cur += 1
        runs.append(cur)
    excess = sum(max(0, l - N) for l in runs)
    assert excess <= N + 1
    # d = 1 reading of the bin lemma: N1 from 2^(h+1) Z without the factor d
    import math
    N1 = math.ceil(((Decimal(2) ** (H + 1) * Z).ln() / LN3 - Decimal(2).ln() / LN3) + Decimal("1e-30"))
    ex1 = sum(max(0, l - N1) for l in runs)
    res["bin"] = (N, excess, N1, ex1, ex1 > N1 + 1)
    return res


def main() -> None:
    dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    smax = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    allc = tested = 0
    prim5 = 0
    fails23, fails22 = [], []
    for d in range(1, dmax, 2):
        if d % 3 == 0:
            continue
        for cyc in cycles(d, smax, int(sys.argv[3]) if len(sys.argv) > 3 else 4000):
            allc += 1
            if d >= 5:
                prim5 += 1
            a = analyse(d, cyc)
            if a is None:
                continue
            tested += 1
            if a["d1_ratio"][0] >= 1:
                fails23.append(a)
            if a["bin"][4]:
                fails22.append(a)
    print(f"primitive cycles d<{dmax}: {allc}; with 5<=d: {prim5}; tested (gcd(S,K)=1, K>=2): {tested}")
    print("all asserts passed: marks==B, F,F' integral nonzero, |F| bound, 3^l | F, (1) with d (global+local), "
          "joint lemma runs<=J+1, part-22 bin lemma with true sizes")
    print(f"part 23 read with d=1 fails (3^l >= 2^(H+2) Z) on {len(fails23)} cycles; first 6:")
    for a in sorted(fails23, key=lambda a: -a["d1_ratio"][0])[:6]:
        g1, l, j = a["d1_ratio"]
        print(f"   d={a['d']} (S,K)=({a['S']},{a['K']}) min={a['min']} H={a['H']} l={l} 3^l/(2^(H+2)Z)={g1:.3f}")
    print(f"part 22 bin lemma read with d=1 fails on {len(fails22)} cycles; first 4:")
    for a in fails22[:4]:
        print(f"   d={a['d']} (S,K)=({a['S']},{a['K']}) H={a['H']} bin(N_d,excess,N_1,excess_1)={a['bin'][:4]}")


if __name__ == "__main__":
    main()
