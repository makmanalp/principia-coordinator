"""S52 price-one checks (Pandoro193). Stdlib only, exact integers.

World 3x+d: T(n) = n/2 (n even), (3n+d)/2 (n odd). Invariant shift: n+d
(odd step multiplies n+d by 3/2). "Price" of n: d_d(n) = (n+d) stripped of
all factors 2 and 3. Z = least price over rejected n; Z = 1 iff some
2^j - d (equivalently some 3^b - d) is rejected.
Rejected = not in the class (grand orbit) of 1.
"""

from __future__ import annotations

import sys


def step(n: int, d: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


def cycle_key(n: int, d: int, cap: int = 10**6) -> int:
    """Least element of the cycle the forward orbit of n enters (0 if none found)."""
    seen: dict[int, int] = {}
    i = 0
    while n not in seen:
        seen[n] = i
        n = step(n, d)
        i += 1
        if i > cap:
            return 0
    c = n
    lo = n
    n = step(n, d)
    while n != c:
        lo = min(lo, n)
        n = step(n, d)
    return lo


def price(n: int, d: int) -> int:
    y = n + d
    while y % 2 == 0:
        y //= 2
    while y % 3 == 0:
        y //= 3
    return y


def reaches_one_31(n: int) -> int:
    """3x+1: number of shortcut steps to reach 1 (raises if > cap)."""
    s = 0
    while n != 1:
        n = n >> 1 if n % 2 == 0 else (3 * n + 1) >> 1
        s += 1
        if s > 10**7:
            raise RuntimeError("cap")
    return s


def check_31(bmax: int) -> None:
    worst = (0, 0)
    for b in range(1, bmax + 1):
        s = reaches_one_31(2**b - 1)
        if s / b > worst[0]:
            worst = (s / b, b)
    print(flush=True)
    print(f"3x+1: every 2^b-1, 1<=b<={bmax}, reaches 1 (max steps/b = {worst[0]:.2f} at b={worst[1]})")
    # pairing lemma: b odd => 2^b-1 and 2^(b+1)-1 meet
    for b in range(1, 200, 2):
        x, y = 2**b - 1, 2 ** (b + 1) - 1
        assert step(step(step(3**b - 1, 1), 1), 1) is not None
        # T^b(2^b-1) = 3^b-1 ; T^(b+1)(2^(b+1)-1) = 3^(b+1)-1
        u = x
        for _ in range(b):
            u = step(u, 1)
        assert u == 3**b - 1
        v = y
        for _ in range(b + 1):
            v = step(v, 1)
        assert v == 3 ** (b + 1) - 1
        # 3^b-1 -> (3^b-1)/2 (odd) -> (3^(b+1)-1)/4 ; 3^(b+1)-1 -> /2 -> /2
        assert step(step(u, 1), 1) == (3 ** (b + 1) - 1) // 4 == step(step(v, 1), 1)
    print("pairing lemma (b odd: 2^b-1 ~ 2^(b+1)-1, meet after b+2 steps) checked b<200")


def control(d: int, nmax: int, bmax: int) -> None:
    one = cycle_key(1, d)
    rej_units = 0
    units = 0
    m = None
    zmin: tuple[int, int] | None = None
    for n in range(1, nmax + 1):
        if n % 2 == 0 or n % 3 == 0 or n % abs(d) == 0 and abs(d) > 1:
            continue
        units += 1
        if cycle_key(n, d) != one:
            rej_units += 1
    for n in range(1, nmax + 1):
        if abs(d) > 1 and n % abs(d) == 0:
            continue  # multiples of d form a scaled copy of 3x+1; no 3x+1 analog
        if cycle_key(n, d) != one:
            if m is None:
                m = n
            p = price(n, d)
            if zmin is None or p < zmin[0]:
                zmin = (p, n)
    # first rejected 2^j - d (j with 2^j - d > 0)
    first_j = None
    for j in range(1, 200):
        v = 2**j - d
        if v > 0 and cycle_key(v, d) != one:
            first_j = j
            break
    hits = 0
    tot = 0
    first_b = None
    for b in range(1, bmax + 1):
        v = 3**b - d
        if v <= 0:
            continue
        tot += 1
        if cycle_key(v, d) != one:
            hits += 1
            if first_b is None:
                first_b = b
    print(
        f"3x{d:+d}: class-of-1 key {one}; least rejected m={m}; least price Z={zmin[0] if zmin else None} "
        f"(at n={zmin[1] if zmin else None}); first rejected 2^j-d: j={first_j}"
        f" ({2**first_j - d if first_j else None}); rejected unit share (n<={nmax}) {rej_units/units:.3f};"
        f" 3^b-d rejected for {hits}/{tot} b<={bmax} (first b={first_b})"
    )


if __name__ == "__main__":
    bmax = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    check_31(bmax)
    for d in (5, -1, 11, 13, 7):
        control(d, 20000, 300)
