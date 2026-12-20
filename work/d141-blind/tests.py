"""Dingus141 phase-2 cheap tests (stdlib only). Exact integers; seeded sampling where stated."""
import random
from math import comb, log2, sqrt


def T(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def c1_survival(samples: int = 300, bits: int = 3400, steps: int = 3200) -> None:
    """C1: equal-clock merge time of (x, x+1) and of (b, 9b-1), random big x (fair parities for < bits steps)."""
    rng = random.Random(141)
    marks = [50, 200, 800, 3200]
    for name, arm in (("x,x+1", lambda x: x + 1), ("b,9b-1 (b=1 mod 9)", lambda b: 9 * b - 1)):
        alive = {m: 0 for m in marks}
        for _ in range(samples):
            x = rng.getrandbits(bits) | (1 << (bits - 1))
            if name.startswith("b"):
                x = x - x % 9 + 1
            y = arm(x)
            t_merge = None
            for t in range(1, steps + 1):
                x, y = T(x), T(y)
                if x == y:
                    t_merge = t
                    break
            for m in marks:
                if t_merge is None or t_merge > m:
                    alive[m] += 1
        print("C1", name, {m: (round(alive[m] / samples, 3), round(alive[m] / samples * sqrt(1 + m), 2)) for m in marks},
              "(survival, survival*sqrt(1+t))")


def c3_sojourn(limit: int = 1 << 18) -> None:
    """C3: longest run of consecutive shortcut iterates with max/min < 3 (all iterates), per start; vs log2(min)."""
    best = (0.0, 0, 0, 0)
    longest = (0, 0, 0)
    for x0 in range(3, limit):
        lo = hi = x = x0
        t = 0
        while True:
            x = T(x)
            if x <= 2:
                break
            nlo, nhi = min(lo, x), max(hi, x)
            if nhi >= 3 * nlo:
                break
            lo, hi, t = nlo, nhi, t + 1
        if lo >= 64:
            r = t / log2(lo)
            if r > best[0]:
                best = (r, x0, t, lo)
        if t > longest[0]:
            longest = (t, x0, lo)
    print("C3 max t/log2(min) over starts with min>=64:", tuple(round(v, 3) if isinstance(v, float) else v for v in best),
          "| longest run (t, start, min):", longest)


def c4_hits(nmax: int = 20) -> None:
    """C4: for each (N,K), D = 2^N - 3^K, |D|>1: number of parity words with D | c_w, vs comb(N,K)/|D|."""
    tot_exp = 0.0
    tot_hit = 0
    rows = []
    for n in range(2, nmax + 1):
        hits = [0] * (n + 1)
        # DFS over words; c = sum_{odd step at i} 3^(#odd after i) 2^i, built left to right: odd -> c = 3c + 2^i
        stack = [(0, 0, 0)]
        cs: list[list[int]] = [[] for _ in range(n + 1)]
        while stack:
            i, k, c = stack.pop()
            if i == n:
                cs[k].append(c)
                continue
            stack.append((i + 1, k, c))
            stack.append((i + 1, k + 1, 3 * c + (1 << i)))
        for k in range(1, n + 1):
            d = (1 << n) - 3**k
            if abs(d) <= 1:
                continue
            h = sum(1 for c in cs[k] if c % d == 0)
            e = comb(n, k) / abs(d)
            tot_exp += e
            tot_hit += h
            if h:
                rows.append((n, k, d, h, round(e, 3)))
    print("C4 total hits", tot_hit, "expected (sum comb/|D|)", round(tot_exp, 2))
    print("C4 nonzero cells (N,K,D,hits,expected):", rows)


if __name__ == "__main__":
    c4_hits()
    c3_sojourn()
    c1_survival()
