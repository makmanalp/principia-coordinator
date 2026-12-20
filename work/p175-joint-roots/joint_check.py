"""Exact replay: both signed tests miss at roots-in-waiting (think-b6acedd72607).

Stdlib only, exact integers. Notation of n-a7683e3ded: K = 2^40, T = shortcut map,
B(p) = 2^63 p - 5, C(v) = 2^67 v - 17, t(w) = 1184256 w when 2048 | w (factor 257).

Test (i)  (-5 exact price) at (x, price q), time r, dyadic k, extra turns j:
    9^(21+j) | Y = 2^k T^r(x) + 5   and   p = 8^j Y / 9^(21+j) < q.
Test (ii) (-17 earlier request) at time r, dyadic k, m >= 8 turns:
    2187^m | Y = 2^k T^r(x) + 17,  w = 2^(11m-67) Y / 2187^m,  and  w is "earlier":
    H side: K t(w) < x.      J side (x = C(v), 2048 | v): t(w) < t(v), i.e. w < v.

For each r the script enumerates every k up to KCAP and, for that k, the best j (resp. m)
allowed by the 3-adic valuation; price is monotone in j (resp. m), so this is exhaustive
in k: the k loop stops by an exact rule (price fails at the largest j, resp. m, the size of Y
allows; the ratio grows with k), and reaching KCAP raises an error.

Run: python3 -I joint_check.py            (all sections, about a minute)
"""

from __future__ import annotations

import sys

K = 2**40
T257 = 1184256  # 4608 * 257
KCAP = 400


def step(x: int) -> int:
    return (3 * x + 1) // 2 if x % 2 else x // 2


def v3(n: int) -> int:
    assert n != 0
    e = 0
    while n % 3 == 0:
        n //= 3
        e += 1
    return e


def test_i(y: int, x: int, q: int) -> tuple[int, int] | None:
    """Fire test (i) at orbit value y (= T^r x) with price bound p < q. Return (k, j) or None."""
    for k in range(KCAP + 1):
        Y = (y << k) + 5
        jm = max(
            0, (Y.bit_length() * 6310 // 10000 + 1 - 42) // 2
        )  # j <= (log3 Y - 42)/2
        if 8**jm * (y << k) >= q * 9 ** (21 + jm):
            break  # price fails for every j <= jm, and for all larger k (exact stop rule below)
        e = v3(Y)
        if e < 42:
            continue
        j = (e - 42) // 2
        # p = 8^j Y / 9^(21+j) < q   <=>   8^j Y < q 9^(21+j)
        if 8**j * Y < q * 9 ** (21 + j):
            return (k, j)
    else:
        raise RuntimeError("KCAP reached in test_i")
    return None


def test_ii(y: int, num: int, den: int) -> tuple[int, int] | None:
    """Fire test (ii) at orbit value y; "earlier" means w * den < num. Return (k, m) or None."""
    for k in range(KCAP + 1):
        Y = (y << k) + 17
        mm = max(8, Y.bit_length() * 6310 // 10000 // 7 + 1)  # m <= log3(Y)/7 < mm
        # w >= 2^(11m-67) Y / 2187^m >= 2^(11mm-67) (2^k y) / 2187^mm for every m <= mm
        if ((y << k) << (11 * mm - 67)) * den >= num * 2187**mm:
            break
        e = v3(Y)
        m = e // 7
        if m < 8:
            continue
        w = (Y // 2187**m) << (11 * m - 67)
        if w * den < num:
            return (k, m)
    else:
        raise RuntimeError("KCAP reached in test_ii")
    return None


def scan(
    x: int, horizon: int, q: int, num: int, den: int
) -> tuple[str, int, tuple[int, int]] | None:
    y = x
    for r in range(horizon + 1):
        hit = test_i(y, x, q)
        if hit:
            return ("i", r, hit)
        hit2 = test_ii(y, num, den)
        if hit2:
            return ("ii", r, hit2)
        y = step(y)
    return None


def h_family(L: int, N: int, idx: int) -> int:
    """x = 3^N s with x = -1 mod 2^L; idx-th member."""
    s0 = (-pow(3, -N, 2**L)) % 2**L
    s = s0 + idx * 2**L
    x = 3**N * s
    assert x % 2**L == 2**L - 1 and x % 3**N == 0
    return x


def j_family(a: int) -> tuple[int, int, int]:
    """Construction of n-3aec9e0752: returns (v, p, phase end 11a+4)."""
    M = 22 * a + 128
    m3 = 3**M
    m2 = 2 ** (a + 67)
    u3 = (-3 * pow(2, -(67 + 11 * a), m3)) % m3
    u2 = ((25 - 5 * 2 ** (a + 4)) * pow(3, -(43 + 7 * a), m2)) % m2
    # CRT
    u = (u3 + m3 * (((u2 - u3) * pow(m3, -1, m2)) % m2)) % (m3 * m2)
    if u == 0:
        u = m3 * m2
    num = 3 ** (43 + 7 * a) * u + 5 * 2 ** (a + 4) - 25
    assert num % m2 == 0
    p = num // m2
    v = 2 ** (11 * a) * u
    return v, p, 11 * a + 4


def main() -> int:
    out: list[str] = []
    # ---------- Section 1: H family, both tests, whole rising phase ----------
    fails = 0
    count = 0
    import math

    def in_region(
        x: int, N: int
    ) -> bool:  # theorem condition 7.8 N >= 303 + log3((x+1)/3^N)
        return 7.8 * N >= 303 + math.log((x + 1) / 3**N, 3) + 1e-9

    inside = 0
    for L, N, idxs in [
        (60, 40, range(6)),
        (100, 40, range(6)),
        (150, 45, range(6)),
        (200, 50, range(6)),
        (300, 60, range(6)),
        (400, 70, range(6)),
        (100, 52, [0, 1, 7, 10**6, 3**80]),
        (200, 65, [0, 5, 10**9]),
        (480, 80, [0, 2, 3**60]),
        (700, 100, [0, 1, 3**100]),
    ]:
        for idx in idxs:
            x = h_family(L, N, idx)
            inside += in_region(x, N)
            # rising phase sanity: T^r x > x for 1 <= r <= L, and x has no odd preimage (3 | x)
            y = x
            for r in range(1, L + 1):
                y = step(y)
                assert y > x
            q = x // K + 1
            res = scan(x, L, q, x, K * T257)
            count += 1
            if res:
                fails += 1
                out.append(f"H L={L} N={N} idx={idx}: FIRES {res}")
    out.append(f"S1 H-family: {inside} of {count} members inside the theorem's region")
    out.append(
        f"S1 H-family: {count} members, both tests over r<=L, k<={KCAP}: fired at {fails}"
    )

    # ---------- Section 2: J family of n-3aec9e0752, both tests on its phase ----------
    for a in (10, 11, 12):
        v, p, rend = j_family(a)
        x = 2**67 * v - 17
        y = x
        for _ in range(12 * a + 71):
            y = step(y)
        assert y == 2**63 * p - 5 and 0 < p <= 4 * v, "construction replay failed"
        q = T257 * v
        res = scan(x, rend, q, v, 1)
        out.append(
            f"S2 J-family a={a}: T^(12a+71)C(v)=B(p) ok, p<=4v ok; tests over r<={rend}: {'FIRES ' + str(res) if res else 'both miss'}"
        )

    # ---------- Section 3: negative controls (checker must fire) ----------
    # 3a: x = -1 mod 2^L and x = -5 mod 9^21: test (i) must fire at r = 0, k = 0, j = 0.
    L = 80
    m9 = 9**21
    x = None
    for t in range(1, 10**6):
        cand = m9 * t - 5
        if cand % 2**L == 2**L - 1:
            x = cand
            break
    if x is None:
        # CRT directly
        r0 = (-5) % m9
        x = r0 + m9 * ((((2**L - 1) - r0) * pow(m9, -1, 2**L)) % 2**L)
    q = x // K + 1
    res = scan(x, L, q, x, K * T257)
    out.append(
        f"S3a control x=-5 mod 9^21, x=-1 mod 2^80: {res}  (expected ('i', 0, (0, 0)))"
    )
    # 3b: drop the 3^N hypothesis: x = -1 mod 2^L, x = beta mod 3^42 chosen so test (i) fires at r = e > 0.
    #     Take k = 5 (2^5 = 32 = 5 mod 27, e = v3(5-32) = 3): need 3^42 | 2^5 T^3 x + 5.
    k, rr = 5, 3
    assert v3(5 - 2**k) == rr
    # 2^r Y = 2^k 3^r (x+1) + 2^r (5 - 2^k): need 3^42 | that, i.e. x+1 = -2^(r-k) (5-2^k)/3^r mod 3^(42-r)
    mod = 3 ** (42 - rr)
    beta = (-pow(2, rr - k, mod) * ((5 - 2**k) // 3**rr)) % mod
    # x = -1 mod 2^L, x+1 = beta mod 3^(42-r)
    xp1 = beta + mod * ((((0) - beta) * pow(mod, -1, 2**L)) % 2**L)  # x+1 = 0 mod 2^L
    x = xp1 - 1 + mod * 2**L * 5  # push it larger so the price bound holds
    q = x // K + 1
    res = scan(x, L, q, x, K * T257)
    out.append(
        f"S3b control (3^N dropped, x+1=beta mod 3^39): {res}  (expected test i at r=3, k=5)"
    )
    # 3c: mutate the price constant (allow p < 2^30 q): with the true family, the -5 test still
    #     cannot fire in phase (the obstruction is 3-adic, not price), so report what happens.
    x = h_family(100, 40, 0)
    res_i = None
    y = x
    for r in range(101):
        hit = test_i(y, x, (x // K + 1) * 2**30)
        if hit:
            res_i = (r, hit)
            break
        y = step(y)
    out.append(f"S3c mutated price (q*2^30) on H family L=100,N=40: {res_i}")
    # 3d: N too small (N = 1): search members for an in-phase firing
    found = None
    for idx in range(0, 4000):
        x = h_family(60, 1, idx)
        r = scan(x, 60, x // K + 1, x, K * T257)
        if r:
            found = (idx, r)
            break
    out.append(f"S3d N=1 (only 3|x), L=60, first 4000 members: first firing {found}")
    # 3e: test (ii) must fire at x = 2187^8 Z - 17 (r = 0, k = 0, m = 8), Z = 2^L-adjusted, 3 does not divide Z
    Zc = 1
    while True:
        x = 2187**8 * Zc - 17
        if Zc % 3 and x % 2 == 1:
            break
        Zc += 1
    res = scan(x, 10, x // K + 1, x, K * T257)
    out.append(
        f"S3e control x = 2187^8*{Zc} - 17: {res}  (expected ('ii', 0, (0, 8)) unless (i) fires first)"
    )
    # ---------- Section 4: the integer lemma behind the proof ----------
    worst = 0.0
    for c0 in (5, 17):
        for k in range(0, 121):
            e = v3(c0 - 2**k)
            V = e + math.log(2**k + abs(c0 - 2**k), 3)
            for r in range(0, 301):
                Z = 2**k * 3**r + 2**r * (c0 - 2**k)
                assert Z != 0
                assert v3(Z) <= V + 1e-9
                worst = max(worst, v3(Z) - (2 * math.log(2 ** (k + 1) + c0, 3)))
    out.append(
        f"S4 Z(k,r) != 0 and v3(Z) <= e + log3(2^k+|c0-2^k|) for c0 in (5,17), k<=120, r<=300: ok (max v3(Z) - 2log3(2^(k+1)+c0) = {worst:.3f})"
    )
    print("\n".join(out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
