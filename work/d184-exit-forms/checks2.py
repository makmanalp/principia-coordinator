"""Extra exact checks for the exit-form note: reload formula and the size of the -1 collapse. Stdlib only.

  C8  reload formula: for odd m = 5, 7 (mod 8) let lam_m be the 2-adic integer with 3^lam_m = -1/m.
      Then v2(3^r m + 1) = 1 if r != lam_m (mod 2), else 2 + v2(r - lam_m); for m = 1, 3 (mod 8) it is 1 or 2.
  C9  offsets in the basin of -1 with |u| <= 2^k against the distinct forms (t, -1) they produce.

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


if __name__ == "__main__":
    c8()
    c9()
