"""Independent finite checks for anton's n-1f8016899d (Information across separate visits).
Written from the statements in the 9-page paper; stdlib only; run: python3 -I check3.py
Dingus138 (Fable 5.2), 19 Dec 2026.  Part D is a finite-size probe of a limit theorem, not a proof."""
from __future__ import annotations

from fractions import Fraction as Fr
from math import ceil, e, log, log2, pi
import random
import sys

sys.setrecursionlimit(10000)

# ---- A. constants ---------------------------------------------------------------------------
assert 83**10000 < 3**12955 * 20**10000  # w = log_3 4.15 - 1 < 0.2955
H2 = lambda p: -p * log2(p) - (1 - p) * log2(1 - p)
C = lambda h: min(log2(h + 1), 0.5 * log2(2 * pi * e * (h / 4 + 1 / 12)))
assert C(5) < 2.256 and H2(11 / 2000) < 99 / 2000
ub = Fr(2955, 10000) * Fr(2256, 1000) + 5 * (Fr(99, 2000) + Fr(11, 2000))
assert ub == Fr(58853, 62500) and ub < Fr(95, 100)
keep = 1 - 0.005 - 0.005 / 0.0055
print(f"A C_5={C(5):.5f} H2(.0055)={H2(0.0055):.5f} bound={float(ub):.6f} retained>{keep:.4f} "
      f"excess>{1 / 5.137 - 0.95 / 5:.5f} (sharper {1 / 5.137 - float(ub) / 5:.5f}); xi=0: {1 / 5.137 - 0.2955 * 2.256 / 5:.5f}")
print("A table h, w*C_h/h (xi=0, R=4.15):", " ".join(f"{h}:{0.2955 * C(h) / h:.4f}" for h in (2, 3, 4, 5, 8, 16, 25)))


# ---- B. the two congruences at an interior date ------------------------------------------------
def T(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


rnd = random.Random(7)
nchk = 0
for _ in range(3000):
    x = rnd.randrange(1, 10**12)
    st, J = [x], [0]
    for _ in range(80):
        J.append(J[-1] + (st[-1] & 1))
        st.append(T(st[-1]))
    s = rnd.randrange(1, 50)
    a, b = rnd.randrange(1, s + 1), rnd.randrange(1, 30)
    K = lambda t: J[s + t] - J[s]
    # future: 2 x_s + 1 = -sum_{t=1..b} 2^(t-1) 3^(-K_t)  (mod 2^b)
    rhs = sum(2 ** (t - 1) * pow(3, -K(t), 2**b) for t in range(1, b + 1))
    assert (2 * st[s] + 1 + rhs) % 2**b == 0
    # past: 2 x_s + 1 = sum_{r=1..a} 2^(-r) 3^(-K_{1-r})  (mod 3^q), q = J_s - J_{s-a}
    q = -K(-a)
    if q > 0:
        rhs = sum(pow(2, -r, 3**q) * 3 ** (-K(1 - r)) for r in range(1, a + 1))
        assert (2 * st[s] + 1 - rhs) % 3**q == 0
    nchk += 1
print(f"B forward (mod 2^b) and backward (mod 3^q) congruences: {nchk} random (start, date, a, b) exact")


# ---- D. finite-size probe of inequality (1), xi = 0: uniform law on all stayers --------------------
def stayers(k: int) -> tuple[list[int], int]:
    X = 2**k
    hi_band = 83 * X // 20
    m = ceil(log2(4.15 * X)) + 1
    out: list[int] = []

    def rec(t: int, r: int, Jp: int, c: int, lo: int, hi: int) -> None:
        # x = r mod 2^t, x_t = (Jp * x + c) / 2^t with Jp = 3^J; lo <= x <= hi
        if t == m:
            x = lo + ((r - lo) % 2**t)
            while x <= hi:
                out.append(x)
                x += 2**t
            return
        for bit in (0, 1):
            r2 = r + bit * 2**t
            xt = (Jp * r2 + c) >> t
            if xt & 1:
                J2, c2 = Jp * 3, 3 * c + 2**t
            else:
                J2, c2 = Jp, c
            lo2 = max(lo, -((c2 - X * 2 ** (t + 1)) // J2))
            hi2 = min(hi, (hi_band * 2 ** (t + 1) - c2) // J2)
            first = lo2 + ((r2 - lo2) % 2 ** (t + 1))
            if first <= hi2:
                rec(t + 1, r2, J2, c2, lo2, hi2)

    rec(0, 0, 1, 0, X, hi_band)
    return out, m


for k in (16, 24, 32, 40, 48):
    S, m = stayers(k)
    n = len(S)
    if k == 16:  # brute-force confirmation of the enumerator
        X = 2**k
        brute = []
        for x in range(X, 83 * X // 20 + 1):
            z, ok = x, True
            for _ in range(m):
                z = T(z)
                if not (X <= z <= 83 * X // 20):
                    ok = False
                    break
            if ok:
                brute.append(x)
        assert brute == sorted(S), (len(brute), n)
    # information increments, most significant digit first (m digits)
    cnt: list[dict[int, int]] = [dict() for _ in range(m + 1)]
    for x in S:
        for j in range(m + 1):
            p = x >> (m - j)
            cnt[j][p] = cnt[j].get(p, 0) + 1
    res = {}
    for r in (4, 8):
        acc = {h: 0.0 for h in (2, 3, 4, 5, 6)}
        for x in S:
            I = [0.0] * (m + r)
            for j in range(1, m + 1):
                I[j - 1] = log2(cnt[j - 1][x >> (m - j + 1)] / cnt[j][x >> (m - j)])
            for j0 in range(m):
                D = sum(I[j0 : j0 + r]) / r
                for h in acc:
                    acc[h] += min(1.0, h * D)
        res[r] = {h: acc[h] / (n * m) for h in acc}
    print(f"D X=2^{k}, m={m}: {n} stayers, H/m={log2(n) / m:.4f} (w=0.2954); E min(1,hD_r) for h=2..6: "
          + "; ".join(f"r={r}: " + " ".join(f"{res[r][h]:.3f}" for h in res[r]) for r in res)
          + " | bounds w*C_h: " + " ".join(f"{0.2954 * C(h):.3f}" for h in (2, 3, 4, 5, 6)), flush=True)
