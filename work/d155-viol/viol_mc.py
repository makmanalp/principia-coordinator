"""Monte Carlo control at large scales for part m-a0317ebc2c3b (Dingus155, stdlib, exact big integers).

World T_d, d in {+1, -1}.  Sample n uniformly in [2^(k-1), 2^k); the pair is (n, m) with m = 3n + (3+d)/2,
i.e. the columns (2n, 2n+1) after one forced step each.  Work on odd iterates: x -> odd part of 3x+d.
Two orbits have the same fate as soon as they share an odd value.

Reported per k:
  unm(H)  share of pairs with NO common odd iterate above H (H = 0: none outside the cycles), i.e. the pairs
          whose agreement, if any, is decided inside the table [1, H] / by the cycle reached;
  v10     share with f(n) = 1, f(m) = 0  (Viol);  v01 the other orientation;  p = share of n reaching 1;
  kappa   v10 / unm(0).
In 3x+1 every sampled orbit reached 1 (so v10 = v01 = 0 in the sample; no claim beyond the sample).

    python3 -I viol_mc.py <d> <samples> <k1,k2,...> [seed]
"""
import random
import sys

CYC = {1: {1}, -1: {1, 5, 7, 17, 25, 37, 55, 41, 61, 91}}
BASIN1 = {1}  # odd cycle values of the cycle through 1 (both worlds: fixed odd point 1)


def odd_orbit(x: int, d: int, cyc: set[int], cap: int) -> list[int] | None:
    """Odd iterates from x (made odd first) up to and including the first cycle value; None if cap is hit."""
    x >>= (x & -x).bit_length() - 1
    out = [x]
    while x not in cyc:
        x = 3 * x + d
        x >>= (x & -x).bit_length() - 1
        out.append(x)
        if len(out) > cap:
            return None
    return out


def run(d: int, samples: int, ks: list[int], seed: int) -> None:
    rng = random.Random(seed)
    cyc = CYC[d]
    c = (3 + d) // 2
    hs = [0, 1 << 10, 1 << 20]
    print(f"world 3x{d:+d}, pair (n, 3n+{c}), samples {samples}, seed {seed}")
    print("k | unm(0) | unm(2^10) | unm(2^20) | unm(0)*sqrt(k) | p | v10 | v01 | kappa=v10/unm(0) | unresolved")
    for k in ks:
        unm = [0, 0, 0]
        v10 = v01 = ones = bad = 0
        for _ in range(samples):
            n = rng.randrange(1 << (k - 1), 1 << k)
            a = odd_orbit(n, d, cyc, 40 * k + 1000)
            b = odd_orbit(3 * n + c, d, cyc, 40 * k + 1000)
            if a is None or b is None:
                bad += 1
                continue
            fa, fb = a[-1] in BASIN1, b[-1] in BASIN1
            ones += fa
            v10 += fa and not fb
            v01 += fb and not fa
            sa = set(a)
            common = [x for x in b if x in sa and x not in cyc]
            top = max(common) if common else 0
            for i, h in enumerate(hs):
                if top <= h:
                    unm[i] += 1
        s = samples - bad
        u0 = unm[0] / s
        kap = (v10 / unm[0]) if unm[0] else float("nan")
        print(f"{k} | {u0:.4f} | {unm[1] / s:.4f} | {unm[2] / s:.4f} | {u0 * k ** 0.5:.2f} | {ones / s:.4f} | "
              f"{v10 / s:.4f} | {v01 / s:.4f} | {kap:.3f} | {bad}", flush=True)


if __name__ == "__main__":
    d = int(sys.argv[1])
    samples = int(sys.argv[2])
    ks = [int(t) for t in sys.argv[3].split(",")]
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 155
    run(d, samples, ks, seed)
