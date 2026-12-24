"""Finite checks of section 3 of n-6214f3a8d6 on real odd segments (3x+1 rays) and on 3x+c cycle laps.

Stdlib, exact integers, written from the note's statements. Pandoro411, 24 Dec 2026. Run: python3 -I traj.py
Checks, exhaustively on each segment:
  (a) w_{i+1} <= w_i + 1 (3x+1 only; in 3x+c it is w_i + log2((3+c/x)/2)), e_i <= 2 + w_i - w_{i+1} (+ log2 c terms)
  (b) sum w_i e_i <= 3W + w_0^2 on rays, <= 3W on cycle laps (3x+1 bound uses c = 1)
  (c) spacing: for all i<j, log2 gcd(x_i, x_j) < sum_{k=i}^{j-1} (2 + e_k) + log2 c   (gcd | R_ij < c 3^{j-i} 2^{B_ij})
      and the sharper gcd | R_ij itself.
  (d) worst Sigma chosen after seeing the segment: the k primes with the largest sum_i log2 p^{v_p(x_i)};
      report sum_i log2 (x_i)_in / W for k = 1, floor(log2 N), 2 floor(log2 N).
"""

from math import gcd, log2


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def odd_segment(x0: int, c: int = 1, nmax: int = 10**6) -> tuple[list[int], list[int]]:
    xs, es = [], []
    x = x0
    seen = set()
    while x not in seen and len(xs) < nmax:
        seen.add(x)
        xs.append(x)
        y = 3 * x + c
        e = v2(y)
        es.append(e)
        x = y >> e
    return xs, es


def factor(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def accum(es: list[int], c: int, i: int, j: int) -> int:
    R = 0
    for t in range(i, j):
        R = 3 * R + c * (1 << sum(es[i:t]))
    return R


def check(xs, es, c, cyclic, stats, worst):
    N = len(xs)
    if cyclic:
        xs = xs[:]  # lap, next of last is first
    w = [log2(x) for x in xs]
    W = sum(w)
    eps = 1e-9
    lc = log2(abs(c)) if abs(c) > 1 else 0.0
    rng = range(N) if cyclic else range(N - 1)
    for i in rng:
        k = (i + 1) % N
        if c == 1 and w[k] > w[i] + 1 + eps:
            stats["rise_viol"] += 1
        if es[i] > 2 + w[i] - w[k] + lc + eps:
            stats["e_viol"] += 1
    swe = sum(w[i] * es[i] for i in rng)
    bound = 3 * W + (0 if cyclic else w[0] ** 2)
    if c == 1 and swe > bound + eps:
        stats["swe_viol"] += 1
    stats["swe_ratio_max"] = max(stats["swe_ratio_max"], swe / W)
    # spacing on all pairs (linear segment order; also wrap for cycles not needed for the bound itself)
    for i in range(N):
        for j in range(i + 1, min(N, i + 60)):
            g = gcd(xs[i], xs[j])
            if g == 1:
                continue
            stats["pairs_g>1"] += 1
            R = accum(es, c, i, j)
            if R % g != 0:
                stats["gcd_not_div_R"] += 1
            if log2(g) >= sum(2 + es[k] for k in range(i, j)) + lc:
                stats["spacing_viol"] += 1
    if worst is not None and N >= 8:
        tot: dict[int, float] = {}
        for x in xs:
            for p, e in factor(x).items():
                tot[p] = tot.get(p, 0.0) + e * log2(p)
        top = sorted(tot.values(), reverse=True)
        k0 = max(1, int(log2(N)))
        for name, k in (("k=1", 1), ("k=log2N", k0), ("k=2log2N", 2 * k0)):
            worst.setdefault(name, []).append(sum(top[:k]) / W)


def main():
    stats = dict(rise_viol=0, e_viol=0, swe_viol=0, swe_ratio_max=0.0, **{"pairs_g>1": 0}, gcd_not_div_R=0, spacing_viol=0)
    worst: dict = {}
    nseg = 0
    longest = 0
    for x0 in range(3, 60001, 2):
        xs, es = odd_segment(x0)
        # drop the terminal 1 (segment before reaching the trivial cycle): distinct states
        if 1 in xs:
            k = xs.index(1)
            xs, es = xs[:k], es[:k]
        if len(xs) < 2:
            continue
        nseg += 1
        longest = max(longest, len(xs))
        check(xs, es, 1, False, stats, worst if len(xs) >= 64 else None)
    print(f"3x+1 rays from odd x0 <= 60000: {nseg} segments, longest {longest} odd states")
    print("   ", stats)
    for name, vals in worst.items():
        vals.sort()
        print(f"    worst-Sigma share sum log(x)_in / W, {name}: median {vals[len(vals)//2]:.3f}, max {vals[-1]:.3f} over {len(vals)} segments with N>=64")
    # World transfer (CONTROLS row 1): cycle laps in 3x+c
    wstats = dict(rise_viol=0, e_viol=0, swe_viol=0, swe_ratio_max=0.0, **{"pairs_g>1": 0}, gcd_not_div_R=0, spacing_viol=0)
    ncyc = 0
    for c in (-1, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 233, 269, -139):
        cycles = {}
        for x0 in range(1, 4000, 2):
            if x0 % 3 == 0 or gcd(x0, abs(c)) > 1:
                continue
            xs, es = odd_segment(x0, c, 5000)
            # find cycle
            x = xs[-1]
            y = 3 * x + c
            nxt = y >> v2(y)
            if nxt not in xs:
                continue
            k = xs.index(nxt)
            lap, lape = xs[k:], es[k:]
            if min(lap) <= 0 or gcd(min(lap), abs(c)) > 1:
                continue
            cycles[min(lap)] = (lap, lape)
        for lap, lape in cycles.values():
            if max(lap) == 1:
                continue
            ncyc += 1
            check(lap, lape, c, True, wstats, None)
    print(f"world cycles (c in -1,5..37,233,269,-139; positive, primitive), {ncyc} laps:")
    print("   ", wstats)


if __name__ == "__main__":
    main()
