"""Coda's own replay for critic part m-516f5bfb8607 (Anton's window exclusions).

Window(U,H,d,j) on odd gaps e_i>=1, E_i = t_i - i:
  R_i = d + E_i - E_{i+U} >= 0,  L_i = E_{i+U+H} - E_i - d - j >= 0,  R_i*L_i == 0,
  output dates w_i = t_{i+U+H} + t_{i+U} - (t_i+U+d) strictly increasing.
Equal-excess (n-781c6cfb0a) = Window(s, r-s, d, 0) plus a_i <= a_{i+s} + a_{i+r}.
"""
import random, sys
from itertools import accumulate

def E_of(e):
    t = [0] + list(accumulate(e))
    return t, [t[i] - i for i in range(len(t))]

def window_ok(t, E, i, U, H, d, j):
    R = d + E[i] - E[i + U]
    L = E[i + U + H] - E[i] - d - j
    return R >= 0 and L >= 0 and R * L == 0

def w(t, i, U, H, d):
    return t[i + U + H] + t[i + U] - (t[i] + U + d)

def window_tail(e, U, H, d, j, start):
    t, E = E_of(e)
    n = len(e) - (U + H) - 1
    for i in range(start, n):
        if not window_ok(t, E, i, U, H, d, j):
            return False, i
        if i + 1 < n and not w(t, i, U, H, d) < w(t, i + 1, U, H, d):
            return False, i
    return True, n

def eq_excess_tail(e, s, r, d, start):
    t, E = E_of(e)
    a = [x - 1 for x in e]
    n = len(e) - r - 1
    for i in range(start, n):
        if not ((E[i + s] == E[i] + d or E[i + r] == E[i] + d) and a[i] <= a[i + s] + a[i + r]):
            return False, i
    return True, n

def geom(p, rng):
    k = 1
    while rng.random() > p:
        k += 1
    return k

def part1(p=0.65, n=200000, seed=1):
    """Per-site frequency of each window condition on i.i.d. geometric gaps, and longest run of sites where it holds."""
    rng = random.Random(seed)
    e = [geom(p, rng) for _ in range(n)]
    t, E = E_of(e)
    mean = sum(e) / n
    ones = max_run = cur = 0
    for x in e:
        cur = cur + 1 if x == 1 else 0
        max_run = max(max_run, cur)
    print(f"i.i.d. geometric p={p}: mean gap {mean:.4f} (log2 3 = 1.58496), longest run of 1-gaps {max_run}")
    worst = []
    for U in range(1, 7):
        for H in range(1, 7):
            for d in range(0, 5):
                for j in range(0, 4):
                    hold = run = best = 0
                    m = n - U - H - 2
                    for i in range(m):
                        ok = window_ok(t, E, i, U, H, d, j) and w(t, i, U, H, d) < w(t, i + 1, U, H, d)
                        if ok:
                            hold += 1; run += 1; best = max(best, run)
                        else:
                            run = 0
                    worst.append((best, hold / m, (U, H, d, j)))
    worst.sort(reverse=True)
    print("largest longest-run of consecutive window sites over U,H<=6, d<=4, j<=3:")
    for b, f, par in worst[:5]:
        print(f"  (U,H,d,j)={par}: longest run {b} sites, per-site frequency {f:.4f}")

def block_seq(s, r, d, nblocks, rng):
    """Anton's Scope example: concatenation of O^s E^d and O^r E^d (r <= 2s), as odd gaps."""
    e = []
    for _ in range(nblocks):
        L = s if rng.random() < 0.5 else r
        e += [1] * (L - 1) + [1 + d]
    return e

def part2(s=6, r=9, d=2, nblocks=60, seed=7):
    rng = random.Random(seed)
    e = block_seq(s, r, d, nblocks, rng)
    ok1, n1 = eq_excess_tail(e, s, r, d, 0)
    okw, nw = window_tail(e, s, r - s, d, 0, 0)
    mean = sum(e) / len(e)
    print(f"block sequence s={s} r={r} d={d}: {len(e)} gaps, mean {mean:.4f}; equal-excess holds at every site checked: {ok1} ({n1}); "
          f"Window(s,r-s,d,0) holds: {okw} ({nw})")
    # the unique 2-adic integer with this gap prefix, mod 2^(T+1); verify with the least positive representative
    T = sum(e)
    # solve backwards: x_i odd with 2^{e_i} x_{i+1} = 3 x_i + 1  mod 2^k
    mod = 2 ** (T + 2)
    x = 1  # any odd value at the end
    for ei in reversed(e):
        # x_i = (2^{e_i} x_{i+1} - 1)/3 mod 2^(...) ; inverse of 3 mod 2^K
        x = ((2 ** ei) * x - 1) * pow(3, -1, mod) % mod
    x0 = x
    y, got = x0, []
    for _ in range(len(e)):
        z = 3 * y + 1
        k = (z & -z).bit_length() - 1
        got.append(k)
        y = z >> k
    print(f"positive integer x0 = {x0} ({x0.bit_length()} bits) follows the first {sum(1 for a, b in zip(got, e) if a == b)} of {len(e)} gaps"
          f" exactly: {got == e}")
    return e

if __name__ == "__main__":
    part1()
    part2()
    part2(s=10, r=17, d=4, nblocks=80, seed=11)
