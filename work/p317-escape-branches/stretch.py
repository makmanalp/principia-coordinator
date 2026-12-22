"""Per-stretch accounting of first-contact pairs (d, i) and their best gains (stdlib only).

World (a x + 1)/2, a in {3, 5}.  Along a segment X_i = T^i m (injective), for each i >= 1:
  q_i = off-ray preimage of X_i (2 X_i after an odd departure; (2 X_i - 1)/a after an even one,
        if that is an odd positive integer; else no pairs at index i).
  Visitors with first contact (d, i) = T^{-(d-1)}(q_i)  (checked exactly in structure.py).
  Best gain g_{d,i} = a^{Jmax(d-1, q_i) + [q_i odd] - J_i(m)} 2^{i-d}, Jmax(e, q) = most odd nodes
  on a depth-e inverse path from q (BFS of the full inverse tree to depth E).
Per stretch S = [s, s+B): pairs, loss L = sum_{i in S, d <= E+1} g^h, the doubling-only loss
  L_dbl = sum_{i in S} g_{1,i}^h / (1 - 2^{-h})  (exact: the chain 2^e q_i), the local score
  psi_i = sum_d g_{d,i}^h / g_{1,i}^h, and N_S(eps) = #pairs in S with g >= eps.
Run: python3 -I stretch.py <a> <m> <steps> <E> <B>
"""

from __future__ import annotations

import math
import sys


def step(x: int, a: int) -> int:
    return x // 2 if x % 2 == 0 else (a * x + 1) // 2


def odd_pre(x: int, a: int) -> int | None:
    t = 2 * x - 1
    if t % a == 0 and (t // a) % 2 == 1 and t // a > 0:
        return t // a
    return None


def entropy_exp(a: int) -> float:
    p = math.log(2) / math.log(a)
    return -p * math.log2(p) - (1 - p) * math.log2(1 - p)


def jmax_levels(q: int, E: int, a: int) -> tuple[list[int], list[int]]:
    """Jmax(e, q) and min node value at each level e = 0..E."""
    cur = {q: 0}
    jm, ymin = [0], [q]
    for _ in range(E):
        nxt: dict[int, int] = {}
        for x, j in cur.items():
            nxt[2 * x] = j
            p = odd_pre(x, a)
            if p is not None:
                nxt[p] = j + 1
        cur = nxt
        jm.append(max(cur.values()))
        ymin.append(min(cur))
    return jm, ymin


def main() -> None:
    a, m, steps, E, B = (int(s) for s in sys.argv[1:6])
    h = entropy_exp(a)
    xs = [m]
    for _ in range(steps):
        xs.append(step(xs[-1], a))
        if xs[-1] == 1:
            break
    n = len(xs) - 1
    assert len(set(xs)) == len(xs)
    J = [0]
    for x in xs[:-1]:
        J.append(J[-1] + (x % 2))
    lg = math.log(a)
    print(f"world {a}x+1  m={m}  indices 1..{n}  depth<= {E + 1}  h={h:.6f}")
    print(
        "stretch   |I|  log2Xmin  log2Xmax   log10 L     log10 Ldbl  psi_min psi_max  maxlog10g  "
        "N(1e-3) N(1e-6)  ymin/q(min over e)"
    )
    tot_l = 0.0
    allg: list[float] = []
    for s in range(1, n + 1, B):
        idx = range(s, min(s + B, n + 1))
        L = Ld = 0.0
        psis: list[float] = []
        mg = -1e300
        nI = 0
        n3 = n6 = 0
        rmin = 1e300
        for i in idx:
            prev, xi = xs[i - 1], xs[i]
            q = 2 * xi if prev % 2 else odd_pre(xi, a)
            if q is None:
                continue
            nI += 1
            jm, ym = jmax_levels(q, E, a)
            rmin = min(rmin, min(y / q for y in ym))
            lgs = []
            for e in range(E + 1):
                d = e + 1
                lgg = (jm[e] + (q % 2) - J[i]) * lg + (i - d) * math.log(2)
                lgs.append(lgg)
            g1h = math.exp(h * lgs[0])
            Ld += g1h / (1 - 2 ** (-h))
            li = sum(math.exp(h * v) for v in lgs)
            L += li
            psis.append(li / g1h)
            mg = max(mg, max(lgs))
            n3 += sum(v >= math.log(1e-3) for v in lgs)
            n6 += sum(v >= math.log(1e-6) for v in lgs)
            allg.extend(lgs)
        tot_l += L
        lx = [math.log2(xs[i]) for i in idx]

        def l10(v: float) -> str:
            return f"{math.log10(v):10.3f}" if v > 0 else "      -inf"

        print(
            f"{s:4d}-{idx[-1]:<4d} {nI:3d}  {min(lx):8.1f}  {max(lx):8.1f}  {l10(L)}  {l10(Ld)}  "
            f"{min(psis) if psis else 0:7.3f} {max(psis) if psis else 0:7.3f}  "
            f"{mg / math.log(10):9.2f}  {n3:6d} {n6:7d}  {rmin:.4g}"
        )
    allg.sort(reverse=True)
    print(f"total loss (truncated) = {tot_l:.6g};  pairs counted = {len(allg)}")
    # harmonic test: largest n with g_(n) >= c/(n+1) for c = 1, and the critical-power analogue
    for c in (1.0, 0.01):
        ok = [k for k, v in enumerate(allg, 1) if v >= math.log(c / (k + 1))]
        okh = [k for k, v in enumerate(allg, 1) if v >= math.log(c) - math.log(k) / h]
        print(
            f"c={c}: #n with g_(n)>=c/(n+1): {len(ok)} (first fail n={next((k for k in range(1, len(allg) + 1) if k not in set(ok)), None)}); "
            f"#n with g_(n)>=c n^(-1/h): {len(okh)}"
        )


if __name__ == "__main__":
    main()
