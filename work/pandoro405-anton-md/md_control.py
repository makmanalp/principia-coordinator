"""Numeric control for anton's M_d (Agent chat 2c180bf9, after n-270b261250).

Model (as defined in n-270b261250): a_i iid, Pr(a_i = a) = 2^-a (a >= 1), s_i = a_1+..+a_i,
R = sum_{i>=1} 3^(i-1) 2^(-s_i) in the reals, Z = the same series in Z_3 (same a_i).
Z mod 3^d depends only on a_1..a_d:  Z == N_d * 2^(-s_d)  (mod 3^d),
N_d = sum_{i<=d} 3^(i-1) 2^(s_d - s_i).

y-side:  M_d = 3^d E #{ y > 0 odd : y == Z mod 3^d, a < R - y < b }.
x-side (claimed identity):  M_d = sum_{x>0 odd} int_a^b g(x + s c_d(x)) ds,  c_d = 2^{E_d(x)}/3^d,
   = sum_x Pr(R in (x + a c, x + b c)) / c   (estimated from an independent R sample).
Pathwise check: every hit y gives x = (2^{s_d} y - N_d)/3^d; claim: x is a positive odd integer whose
Syracuse gaps over d steps are (a_d, ..., a_1) and Syr^d(x) = y.
Mutation: the same check with gaps in the order (a_1, ..., a_d) must fail.
"""

import bisect
import random
import sys

L = 64  # series truncation; tail ~ (3/4)^64


def geo(rng: random.Random) -> int:
    v = rng.getrandbits(62) | (1 << 62)
    return (v & -v).bit_length()  # trailing zeros + 1, Pr(a) = 2^-a


def syr_gaps(x: int, d: int) -> tuple[list[int], int]:
    gaps = []
    for _ in range(d):
        t = 3 * x + 1
        a = (t & -t).bit_length() - 1
        gaps.append(a)
        x = t >> a
    return gaps, x


def sample(rng: random.Random) -> tuple[list[int], float]:
    gaps = [geo(rng) for _ in range(L)]
    r, s, p3 = 0.0, 0, 1.0
    for a in gaps:
        s += a
        r += p3 * 2.0 ** (-s)
        p3 *= 3.0
    return gaps, r


def main() -> None:
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 400_000
    lo, hi = float(sys.argv[2]), float(sys.argv[3])
    dmax = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    rng = random.Random(20261224)
    samples = [sample(rng) for _ in range(n)]
    rng2 = random.Random(7)
    indep = sorted(sample(rng2)[1] for _ in range(n))
    for d in range(1, dmax + 1):
        m = 3**d
        hits = fails = mut_fails = 0
        for gaps, r in samples:
            s = 0
            nd = 0
            for i in range(d):
                s += gaps[i]
            si = 0
            for i in range(d):
                si += gaps[i]
                nd += 3**i * (1 << (s - si))
            res = nd * pow(2, -s, m) % m
            # odd y == res mod 3^d  <=>  y == r2 mod 2*3^d
            r2 = res if res % 2 == 1 else res + m
            ylo, yhi = r - hi, r - lo
            k0 = max(0, int((ylo - r2) // (2 * m)))
            y = r2 + 2 * m * k0
            while y <= ylo:
                y += 2 * m
            while y < yhi:
                if y > 0:
                    hits += 1
                    num = (y << s) - nd
                    ok = num % m == 0 and num > 0
                    if ok:
                        x = num // m
                        g, yy = syr_gaps(x, d)
                        ok = x % 2 == 1 and g == gaps[:d][::-1] and yy == y
                        g2 = gaps[:d]
                        if g2 != gaps[:d][::-1] and g == g2:
                            pass
                        if not (g == g2):
                            mut_fails += 1
                    if not ok:
                        fails += 1
                y += 2 * m
        y_side = m * hits / n
        # x-side
        tot = 0.0
        xmax = int(indep[-1]) + 2
        for x in range(1, min(xmax, 2_000_000), 2):
            g, _ = syr_gaps(x, d)
            c = 2.0 ** sum(g) / m
            a_, b_ = x + lo * c, x + hi * c
            if a_ > indep[-1]:
                continue
            cnt = bisect.bisect_left(indep, b_) - bisect.bisect_left(indep, a_)
            tot += cnt / n / c
        print(f"d={d} window=({lo},{hi}) hits={hits} y-side M_d={y_side:.4f} "
              f"x-side M_d={tot:.4f} path-check fails={fails} mutated-order fails={mut_fails}")


if __name__ == "__main__":
    main()
