"""Pandoro350: exact-integer replay of @alfredrossi part 25 (n-382ab1ae45). Own code from the note's statements.
Decimal(prec 130) only for logs / exponentials (Lambda, Z, 2^tau)."""
from __future__ import annotations

from decimal import Decimal as D, getcontext

getcontext().prec = 130
LN2, LN3 = D(2).ln(), D(3).ln()
K = 205632218873398596256
S = 325919355854421968365
n = 44
Q = 2 * 3**n
LAM = S * LN2 - K * LN3
Z = D(K) / (3 * LAM)

LISTS = [
    ("11221212211221212212121221212221211311213112", 998009529890015299655, 1664946164094247067071),
    ("22121212211221212212121221213121211311212221", 1691745561236982753953, 1411141476332090502857),
    ("12121212211221212212121221213112121221213121", 504964831700341547003, 842416063536621327509),
]


def forward(x: int, gaps: list[int]) -> int:
    for e in gaps:
        assert x % 2 == 1 and x > 0
        y = 3 * x + 1
        assert y % (1 << e) == 0, "gap not exact"
        x = y >> e
        assert x % 2 == 1, "next not odd: gap too short"
    return x


def residue(gaps: list[int], d: int = 1, nn: int = n) -> int:
    m = 3**nn
    v = 0
    for e in gaps:
        v = (3 * v + d) * pow(2, -e, m) % m
    return v if v % 2 == 1 else v + m  # odd lift in [0, 2*3^n)


def main() -> None:
    print("Lambda =", f"{LAM:.12e}", " Z =", f"{Z:.6e}", " Q44 =", Q, " Q44/K =", f"{D(Q)/K:.5f}")
    assert Q == 1969541804367222465762
    R = []
    for w, x0, xe in LISTS:
        g = [int(c) for c in w]
        assert len(g) == n
        end = forward(x0, g)
        r = residue(g)
        R.append(r)
        print(f"list sum={sum(g)} start ok={end == xe} endpoint={end} residue={r} endpoint<Q:{end < Q} residue==endpoint:{r == end}")
    Rs = (R[0] - 2 * R[1] + R[2]) % Q
    print("R* =", Rs, " ==claimed:", Rs == 1654621079333909854628, " R*/K =", f"{D(Rs)/K:.6f}", " 8K =", 8 * K, " R*>8K:", Rs > 8 * K)
    # bound (1) at a in [4e9, 4.5e9], h=1, using 2^(h+u) <= 2^(h+1)
    j, a, h = 50000000000000000000, 4000000000, 1
    for aa in (4000000000, 4500000000):
        tau = D(aa) / K
        b = (tau * LN2).exp()
        lamq = 1 - (-LAM).exp()
        pos = (b - 1) ** 2 > (1 + b * b) * lamq
        Mb = D(K) * (D(3) / 4 + D(1) / (4 * K)) / (3 * lamq)
        print(f" a={aa}: (b-1)/tau={(b-1)/tau:.6f} (b-1)^2/Lam={(b-1)**2/LAM:.4f} pos={pos} Mbound/Z={Mb/Z:.6f}")
        for hh in (1, 2):
            B = D(2) ** (hh + 1) * Mb * ((b - 1) ** 2 + 2 * b * LAM)
            print(f"    h={hh}: B/K (u<1 worst) = {B/K:.5f}  B<Q:{B < Q}")
    u = D(j) / K
    tau = D(a) / K
    b = (tau * LN2).exp()
    Mb = D(K) * (D(3) / 4 + D(1) / (4 * K)) / (3 * (1 - (-LAM).exp()))
    Bex = D(2) ** (h + u) * Mb * ((b - 1) ** 2 + 2 * b * LAM)
    print(f" exact-u B at j,a: {Bex/K:.5f} K ; R* >= B: {Rs >= Bex}; j+2a<K: {j + 2*a < K}")
    # pair controls
    PAIRS = {
        (0, 1): (808597414481276040693192489048977536237435, 808597414492178554338772608691990149256067),
        (0, 2): (808597414391109893582003624195384023274035, 808597414412914920870879400952008714234403),
        (1, 2): (808597414457919584348320099856833075207991, 808597414468822097993585298774812375615489),
    }
    for (p, q), (x, y) in PAIRS.items():
        okres = x % Q == R[p] and y % Q == R[q]
        starts = []
        for idx, v in ((p, x), (q, y)):
            g = [int(c) for c in LISTS[idx][0]]
            # backward: 2^s * end = 3^n * start + F
            F, s = 0, 0
            for e in g:
                F = 3 * F + (1 << s)
                s += e
            num = (v << s) - F
            assert num % 3**n == 0
            st = num // 3**n
            assert st > 0 and forward(st, g) == v
            starts.append(st)
        r = (q - p) * a
        fac = (D(r) * LN2 / K).exp()
        diff = D(y) - fac * D(x)
        print(f" pair {p}{q}: residues ok={okres} lifted starts ok, Z<x<y<1.1Z: {Z < x < y < D('1.1') * Z}, "
              f"0<=y-2^(..)x: {diff >= 0}, (y-2^(..)x)/(x Lam/1000) = {diff / (D(x) * LAM / 1000):.4f}")
    # section 3/4 arithmetic
    A = 3800000000
    print("cell bound 100(floor(K/A)+6)2^13 =", 100 * (K // A + 6) * 2**13, "< K:", 100 * (K // A + 6) * 2**13 < K)
    pts = sorted(i * S % K for i in range(82))
    m = len(pts)
    g4 = max((pts[(k + 4) % m] - pts[k]) % K for k in range(m))
    g1 = max((pts[(k + 1) % m] - pts[k]) % K for k in range(m))
    pts29 = sorted(i * S % K for i in range(29))
    g29 = max((pts29[(k + 1) % 29] - pts29[k]) % K for k in range(29))
    print("82-pt 4th-successor max =", g4, " first-successor max/K =", f"{D(g1)/K:.5f}", " 29-pt max gap =", g29,
          " claimed 11440860056588636707:", g4 == 11440860056588636707 == g29, " /K =", f"{D(g4)/K:.5f}")
    lo, hi = -(-45 * K // 100), -(-51 * K // 100)
    print("base ranks in [0.45K,0.51K):", hi - lo, " claimed 12337933132403915775:", hi - lo == 12337933132403915775)
    print("8Z < Q90:", 8 * Z < 2 * 3**90, " 90/Z < Lam/1000:", 90 / Z < LAM / 1000)


if __name__ == "__main__":
    main()
