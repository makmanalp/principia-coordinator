"""Extra exact checks for the exit-form note: reload formula and the size of the -1 collapse. Stdlib only.

  C8  reload formula: for odd m = 5, 7 (mod 8) let lam_m be the 2-adic integer with 3^lam_m = -1/m.
      Then v2(3^r m + 1) = 1 if r != lam_m (mod 2), else 2 + v2(r - lam_m); for m = 1, 3 (mod 8) it is 1 or 2.
  C9  offsets in the basin of -1 with |u| <= 2^k against the distinct forms (t, -1) they produce.
  C10 the odd-count bound on the known cycles and the gap bound d >= (h - sigma)/3 + 10 of Theorem 1.

Run: python3 -I checks2.py
"""

from __future__ import annotations

PREC = 64
MOD = 1 << PREC


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def dlog3(c: int) -> int:
    """lam mod 2^(PREC-2) with 3^lam = c (mod 2^PREC), for c = 1 or 3 (mod 8)."""
    lam = 0 if c % 8 == 1 else 1
    # invariant: 3^lam = c mod 2^(j+2) with lam known mod 2^j; lift bit j
    for j in range(1, PREC - 2):
        if (pow(3, lam, MOD) - c) % (1 << (j + 3)) != 0:
            lam += 1 << j
        assert (pow(3, lam, MOD) - c) % (1 << (j + 3)) == 0
    return lam


def c8() -> None:
    n = 0
    longest = (0, 0, 0)
    for m in range(-4095, 4096, 2):
        if m % 8 in (5, 7):
            lam = dlog3((-pow(m, -1, MOD)) % MOD)
            for r in range(0, 300):
                if m == -1 and r == 0:
                    continue  # 3^0 * (-1) + 1 = 0: the state y = -1, next state 0 (x = -1)
                got = v2(3**r * m + 1)
                want = 1 if (r - lam) % 2 else 2 + v2((r - lam) % (1 << (PREC - 2)))
                assert got == want, (m, r, got, want)
                n += 1
                if got - 1 > longest[0]:
                    longest = (got - 1, m, r)
        else:
            for r in range(0, 300):
                assert v2(3**r * m + 1) in (1, 2), (m, r)
                n += 1
    print(
        f"C8  reload formula: {n} pairs (m, r), odd |m| < 4096, r < 300, all exact; longest next run {longest[0]} at m = {longest[1]}, r = {longest[2]}"
    )


def c9() -> None:
    def t_map(x: int) -> int:
        return (3 * x + 1) >> 1 if x & 1 else x >> 1

    print("C9  basin of -1: offsets against distinct forms (t, -1) at clocks b <= B")
    print(
        "    bits   B    basin offsets (entered by B)   pairs (b,u) at v=-1   distinct forms (t,-1)"
    )
    for k, big_b in ((10, 200), (14, 300), (18, 400)):
        lim = 1 << k
        entered = 0
        pairs = 0
        ts: set[int] = set()
        for u in range(-lim, 0):
            x = u
            t = 0
            b = 0
            while x != -1 and b < big_b and x < 0:
                if x & 1:
                    t += 1
                x = t_map(x)
                b += 1
                if x in (-5, -17):
                    break
            if x == -1:
                entered += 1
                pairs += big_b - b + 1
                ts.update(range(t, t + big_b - b + 1))
        print(f"    {k:4d}  {big_b:3d}  {entered:28d}   {pairs:19d}   {len(ts):21d}")


def c10() -> None:
    """Theorem 1: on the cycles, k consecutive steps have at most k*o/l + (l - o) <= 2k/3 + 4 odd ones;
    post-entry forms with v != -1 and sigma <= h/2 have d = h + 2 - t >= (h - sigma)/3 + 10."""

    def t_map(x: int) -> int:
        return (3 * x + 1) >> 1 if x & 1 else x >> 1

    cyc17 = [-17]
    x = t_map(-17)
    while x != -17:
        cyc17.append(x)
        x = t_map(x)
    cycles = [[0], [1, 2], [-5, -7, -10], cyc17]
    on_cycle = {-1} | {z for c in cycles for z in c}
    for c in cycles:
        ln, odd = len(c), sum(z & 1 for z in c)
        for start in c:
            x, cnt = start, 0
            for k in range(1, 200):
                cnt += x & 1
                x = t_map(x)
                assert (
                    cnt * ln <= k * odd + (ln - odd) * ln and 3 * cnt <= 2 * k + 12
                ), (start, k, cnt)
    n = 0
    for h in (400, 700, 1001):
        for u in range(-4096, 4097):
            x, t, sig = u, 0, -1
            for b in range(h - 18):
                if sig < 0 and x in on_cycle:
                    sig = b
                if sig >= 0 and x != -1 and 2 * sig <= h:
                    n += 1
                    assert 3 * (h + 2 - t) >= (h - sig) + 30, (h, u, b)
                if sig < 0:
                    assert 2 * (h + 2 - t) > h + 4 or 2 * b >= h, (h, u, b)
                t += x & 1
                x = t_map(x)
    print(
        f"C10 cycle odd-count bound on the four cycles (k < 200) and d >= (h - sigma)/3 + 10: {n} post-entry pairs, |u| <= 4096, h = 400, 700, 1001, no violation"
    )


if __name__ == "__main__":
    c8()
    c9()
    c10()
