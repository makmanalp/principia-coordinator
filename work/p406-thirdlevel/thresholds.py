"""Integer and threshold checks for n-25d9732e9b section 4 (stdlib; exact integers / Fractions).

ln2 = 2 atanh(1/3), ln3 = ln2 + 2 atanh(1/5), fixed point 10^P with P = 4330 (each term floored: error < 1 unit
per term, a few thousand units total, far below the 10^-4300 we use). log2 3 by interval continued fraction.
"""

from fractions import Fraction as Fr
from math import gcd, floor

P = 4330
ONE = 10**P


def atanh_inv(u: int) -> int:
    s, j, p = 0, 1, ONE // u
    u2 = u * u
    while p:
        s += p // j
        j += 2
        p //= u2
    return s


L2 = 2 * atanh_inv(3)
L3 = L2 + 2 * atanh_inv(5)
ERR = 10**5  # generous error allowance in units of 10^-P

N = 4300
th = L3 * 10**N // L2
th_lo, th_hi = Fr(th - 10, 10**N), Fr(th + 10, 10**N)


def cf_interval(lo: Fr, hi: Fr) -> list[int]:
    out = []
    while True:
        a, b = floor(lo), floor(hi)
        if a != b:
            return out
        out.append(a)
        lo, hi = lo - a, hi - a
        if lo == 0 or hi == 0:
            return out
        lo, hi = 1 / hi, 1 / lo


def convergents(a: list[int]):
    p0, q0, p1, q1 = 1, 0, a[0], 1
    yield p1, q1
    for x in a[1:]:
        p0, q0, p1, q1 = p1, q1, x * p1 + p0, x * q1 + q0
        yield p1, q1


def klam(S: int, K: int) -> Fr:
    """K * Lambda = K (S ln2 - K ln3), lower bound (error allowance subtracted)."""
    lam = S * L2 - K * L3
    return Fr(K * (lam - (S + K) * ERR), ONE)


ROWS = [  # a, b, d, delta, L, n, k, left_above, right_below
    (10, 15, 10, Fr("0.003"), 35, 18, 7, Fr("0.942"), Fr("0.819")),
    (15, 20, 17, Fr("0.003"), 46, 24, 9, Fr("0.924"), Fr("0.676")),
    (20, 40, 84, Fr("0.003"), 90, 40, 16, Fr("0.876"), Fr("0.628")),
    (40, 100, 84, Fr("0.003"), 215, 70, 28, Fr("0.786"), Fr("0.027")),
    (100, 310, 5000, Fr("0.00145"), 660, 120, 49, Fr("0.824"), Fr("0.008")),
    (310, 2000, 8000, Fr("0.0000628"), 4205, 120, 49, Fr("0.992"), Fr("0.013")),
]
NOTE_KL = ["0.123590247", "0.060304590", "0.012432389", "0.013067954", "0.000209427", "0.000142055"]
EPS = [Fr("0.012")] * 4 + [Fr("0.006"), Fr("0.00026")]


def frac_dist(x: Fr) -> Fr:
    f = x - floor(x)
    return min(f, 1 - f)


def main() -> None:
    a = cf_interval(th_lo, th_hi)
    conv = list(convergents(a))
    nconv = sum(1 for p, q in conv if q <= 10**2000)
    print("partial quotients:", len(a), "first:", a[:12], " convergents with q <= 10^2000:", nconv)
    upper = [(p, q) for p, q in conv if Fr(p, q) > th_hi]
    ln2 = Fr(L2, ONE)
    th60 = Fr(th, 10**N)
    for r, (lo_e, hi_e, d, delta, L, n, k, la, rb) in enumerate(ROWS):
        lo, hi = 10**lo_e, 10**hi_e
        last = r == len(ROWS) - 1
        cands = []
        for p, q in upper:
            if q > hi:
                break
            g = max(1, -(-lo // q))
            K = g * q
            if K < hi or (last and K == hi):
                cands.append((klam(g * p, K), q, g))
        mn = min(cands)
        B = Fr("0.510") + Fr("0.351") * d
        ok3L = 3**L > 4 * B * hi
        # condition (1) check and unperturbed argmin
        dists = [(frac_dist(l * th60), l) for l in range(1, L + 1)]
        mind, argl = min(dists)
        need_ok = all(dd > delta + Fr(2, lo) + Fr(3 * l, 10**12) for dd, l in dists)
        left = 1 - (n + 1) * (delta + Fr(3, lo))
        right = Fr(7, 9) ** k * (B + Fr((n + 1) * 3**n, lo))
        kok = k <= floor(Fr("0.414") * (n - 1)) and n <= L
        lam_bound = Fr(5, 10**6) if lo_e < 100 else Fr(1, 10**9)
        dl = (EPS[r] / 6 + lam_bound) / ln2
        print(f"row {lo_e},{hi_e}: min KLambda {float(mn[0]):.9f} at q~10^{len(str(mn[1]))-1} g={mn[2]} (note {NOTE_KL[r]}),"
              f" 1/d={1/d:.6f} ok={mn[0] >= 1/d}; 3^L>4B10^b {ok3L}; min||l log2 3|| {float(mind):.10f} at l={argl},"
              f" (1)-check {need_ok}; left {float(left):.4f} (>{la}: {left > la}) right {float(right):.4f}"
              f" (<{rb}: {right < rb}) contradiction {left > right}; k,n ok {kok}; (eps/6+Lam)/ln2 {float(dl):.7f} < delta {dl < delta}")
    # Part 30 pair
    K, S = 205632218873398596256, 325919355854421968365
    kl = klam(S, K)
    d, delta, L, n, k = 55, Fr("0.0145"), 47, 40, 16
    B = Fr("0.510") + Fr("0.351") * d
    md = min(frac_dist(Fr(l * S, K)) for l in range(1, L + 1))
    left = 1 - (n + 1) * (delta + Fr(3, K))
    right = Fr(7, 9) ** k * (B + Fr((n + 1) * 3**n, K))
    lam = float(Fr(S * L2 - K * L3, ONE))
    import math
    p33 = 12 * (52 * math.log(K) / K) ** 0.41
    print(f"Part 30: gcd {gcd(S, K)}, sigma {S / K:.12f} (<1.586), KLambda {float(kl):.6f} (>.01830: {kl > Fr('0.01830')}),"
          f" Lambda {lam:.3e}, Part33 bound {p33:.3e}; 3^47>4BK {3**L > 4 * B * K}; min||lS/K|| l<=47 {float(md):.5f} (>.016: {md > Fr('0.016')});"
          f" left {float(left):.5f} right {float(right):.5f}; (0.01+5e-6)/ln2 = {float((Fr('0.01') + Fr(5, 10**6)) / ln2):.6f} < .0145;"
          f" k ok {k <= floor(Fr('0.414') * (n - 1))}")
    # small end
    Q = 3**10 * 2**7
    K0 = 10**10
    m_lo = Fr(3**27, 2) * (Fr(K0 - 28 * (Fr("0.029") * K0 + 1), Q) - 28)
    print(f"small end: m >= {float(m_lo):.4e}, K/(3m) <= {float(K0 / (3 * m_lo)):.3e} (<5e-6),"
          f" limit {float(Fr(2 * Q, 3 * 3**27) / (1 - 28 * Fr('0.029'))):.3e};"
          f" J/K bound log2(1.002)+0.018/ln2 = {math.log2(1.002) + 0.018 / math.log(2):.5f} (<0.029);"
          f" Part33 Lambda bound at 1e10 {12 * (52 * math.log(1e10) / 1e10) ** 0.41:.5f} (<0.018);"
          f" at 1e100 {12 * (52 * math.log(1e100) / 1e100) ** 0.41:.2e}")
    print(f"P/m<4.008 => m > 2(K-1)/3.008, Lambda < K/(3m) < {3.008 / 6:.5f}*K/(K-1) (<0.502); 2^W < {4.008 * math.exp(0.502):.3f} (<8)")


if __name__ == "__main__":
    main()
