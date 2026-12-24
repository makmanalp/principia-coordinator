"""Independent finite check for (R_U) at large offsets (part think-a4c3c6092230).

Written from the statement, stdlib only, exact integers.  Usage:
    python3 -I check.py [seed]
Sections: A identities, B meetings on constructed Live inputs, C separation / early window,
D explicit margins, N negative control.
"""

from __future__ import annotations

import random
import sys
from fractions import Fraction as Fr
from math import ceil, log2

LOG23 = log2(3)


def T(x: int) -> int:
    return x >> 1 if x % 2 == 0 else (3 * x + 1) >> 1


def grid_w0(h: int) -> int:
    return 17 * pow(pow(2, h, 243), -1, 243) % 243


def source(h: int, w: int) -> tuple[int, int, int]:
    k, rem = divmod((1 << h) * w - 17, 243)
    assert rem == 0
    big_b = 10 + 144 * k
    return big_b, 4 * big_b - 1, 3 ** (h + 2) * w - 1


def is_live(n: int) -> bool:
    x = n
    for _ in range(n.bit_length()):
        x = T(x)
        if x < n:
            return False
    return True


def w_from_parities(h: int, J: int, bits: list[int]) -> int:
    """The grid w whose V has the given first J parities (triangular lifting on x, w = w0' + 243 x)."""
    base = grid_w0(h)
    lo = 243 << J
    base += ((lo - base + 242) // 243) * 243
    x = 0
    c3 = 3 ** (h + 2)
    for i in range(J):
        y = c3 * (base + 243 * x) - 1
        for _ in range(i):
            y = T(y)
        if y % 2 != bits[i]:
            x += 1 << i
    w = base + 243 * x
    assert lo <= w < 2 * lo
    return w


def section_a(rng: random.Random) -> None:
    for _ in range(300):
        h = rng.randrange(3, 40)
        J = rng.randrange(1, 60)
        w = grid_w0(h) + 243 * rng.randrange(1 << J, 1 << (J + 1))
        big_b, n, v_top = source(h, w)
        x = 9 * big_b - 1
        for _ in range(h + 4):
            x = T(x)
        y = n
        for _ in range(h + 6):
            y = T(y)
        assert x == v_top == y
        assert n >= 1 << (h + J + 9)
    cnt = 0
    for b in range(0, 25):
        w = rng.randrange(1, 10**9)
        for u in range(-1500, 1501):
            z, x, t = (w << b) + u, u, 0
            for j in range(b + 1):
                assert z == (3**t * w << (b - j)) + x
                assert (abs(x) + 1) * 2**t <= 3**t * (abs(u) + 1)
                if j < b:
                    t += x % 2
                    z, x = T(z), T(x)
                cnt += 1
    print(
        f"A: tower identities 300 inputs; exit form + signed growth bound {cnt} triples (|u|<=1500, b<=24): PASS"
    )


def section_b(
    rng: random.Random, h: int, U: int, want: int, D: int, b_top: int | None = None
) -> dict[str, int]:
    J = 4 * h
    m = ceil((J - log2(243 / 64) - (LOG23 - 1) * h - 1) / LOG23)
    s = m + D
    stats = dict(
        live=0,
        pairs=0,
        tie=0,
        tie_vm1=0,
        tie_other=0,
        far=0,
        pre=0,
        early=0,
        bad=0,
        tried=0,
    )
    while stats["live"] < want:
        stats["tried"] += 1
        bits = [1] * s + [0] * (J - s)
        rng.shuffle(bits)
        w = w_from_parities(h, J, bits)
        big_b, n, v_top = source(h, w)
        if not is_live(n):
            continue
        stats["live"] += 1
        orbit: dict[int, int] = {}
        x = 9 * big_b - 1
        for i in range(h + J + 10):
            orbit.setdefault(x, i)
            x = T(x)
        s_v = [0]
        x = v_top
        for _ in range(J + 6):
            s_v.append(s_v[-1] + x % 2)
            x = T(x)
        for b in range(0, (h - 19 if b_top is None else b_top) + 1):
            for u in range(-U, U + 1):
                stats["pairs"] += 1
                z, x, t = (w << b) + u, u, 0
                for _ in range(b):
                    t += x % 2
                    x = T(x)
                d = h + 2 - t
                zz, s_x = z, 0
                for j in range(h + J + 6):
                    i = orbit.get(zz)
                    if i is not None:
                        break
                    if j >= b:
                        s_x += zz % 2
                    zz = T(zz)
                else:
                    continue
                # first meeting T^i(9B-1) = T^j z ; s_x = S_l(X) for l = j-b when j >= b
                if i >= h + 4:
                    ip = i - (h + 4)
                    if j < b:
                        stats["early"] += 1
                        stats["bad"] += 1
                        print("  EARLY meeting", h, w, b, u, i, j)
                    else:
                        l = j - b
                        g = d + s_v[ip] - s_x
                        if ip == l and g == 0:
                            stats["tie"] += 1
                            stats["tie_vm1" if x == -1 else "tie_other"] += 1
                        elif 2 * (l - ip) > h:
                            stats["far"] += 1
                        else:
                            stats["bad"] += 1
                            print("  BAD meeting", h, w, b, u, i, j)
                else:
                    k = j + h + 4 - i
                    r = k - b
                    xx, s_r = (3**t) * w + x, 0
                    for _ in range(r):
                        s_r += xx % 2
                        xx = T(xx)
                    if (
                        k <= h + J + 5
                    ):  # V = T^k z inside the post-exit rectangle: clocks (i', l) = (0, r)
                        ok = (
                            xx == v_top
                            and r >= 0
                            and ((r == 0 and d == s_r) or 2 * r > h)
                        )
                        stats["far" if ok and r else "tie" if ok else "bad"] += 1
                    else:
                        ok = xx == v_top and J < r <= h + J + d + 7 and s_r > d
                        ok = ok and abs(Fr(3 ** (s_r - d), 2**r) - 1) <= Fr(1, 2**h)
                        stats["pre" if ok else "bad"] += 1
                    if not ok:
                        print("  BAD pre-exit meeting", h, w, b, u, i, j)
    return stats


def closeness(max_m: int) -> list[int]:
    """c[M] = the largest h' with 2^h' * |3^Q - 2^M| <= 2^M over Q >= 1 (so Sep fails at (h, M) iff h <= c[M])."""
    c = [0] * (max_m + 1)
    q, p3 = 1, 3
    for big_m in range(1, max_m + 1):
        p2 = 1 << big_m
        while 3 * p3 < p2:
            q, p3 = q + 1, 3 * p3
        dist = min(abs(p3 - p2), abs(3 * p3 - p2))
        if q > 1:
            dist = min(dist, abs(p3 // 3 - p2))
        c[big_m] = (
            big_m
            - dist.bit_length()
            + (1 if dist == 1 << (dist.bit_length() - 1) else 0)
        )
    return c


def section_c(h_max: int) -> None:
    c = closeness(5 * h_max + 400 * 14)
    worst = max(range(13, len(c)), key=lambda i: c[i])
    print(
        f"C: closeness bits c(M) for M <= {len(c) - 1}: max over M >= 13 is {c[worst]} at M = {worst}"
    )
    for cw in (20, 100, 200, 400):
        bad = [
            h
            for h in range(2, h_max + 1)
            if any(
                c[big_m] >= h
                for big_m in range(
                    max(1, 5 * h - cw * ceil(log2(h))), 5 * h + cw * ceil(log2(h)) + 1
                )
            )
        ]
        print(f"   J=4h, window {cw}L: Sep fails for h in {bad} (2 <= h <= {h_max})")
    # early window: 0 < |3^Q - 2^M| <= 2^-21 (2(J+5) + U + 1), M <= h + J, U = h^8
    hits = [
        h
        for h in range(2, h_max + 1)
        if any(
            big_m - c[big_m] <= log2(8 * h + 11 + h**8) - 20
            for big_m in range(4 * h, 5 * h + 1)
        )
    ]
    print(
        f"   early window (U = h^8, any M in [4h, 5h]): near-coincidences at h in {hits}"
    )


def section_d() -> None:
    def ok(h: int, U: int) -> bool:
        J = 4 * h
        c1 = Fr(J + 5, 2 ** (h + 1)) + Fr((U + 2) * 3**h, 8866 * 4**h) < 1
        c2 = (16 * (J + 5) + 8 * Fr(3, 2) ** (h + J + 5) * (U + 2)) * 2 ** (
            h // 2 + 1
        ) < 2 ** (h + J + 9)
        c3 = (Fr(3, 2) ** (2 * h + J + 9) * (U + 2) + 1) * 2**h <= 3 ** (
            h + 2
        ) * 243 * 2**J
        return c1 and c2 and c3

    for expo in (1, 2, 8, 64):
        bad = [h for h in range(21, 3000) if not ok(h, h**expo)]
        print(
            f"D: margins (C1)-(C3) at U = h^{expo}, J = 4h: last failing h in [21, 3000) = {max(bad) if bad else None}"
        )
    bad = [h for h in range(21, 3000) if not ok(h, 2 ** (h // 16))]
    print(f"   at U = 2^(h/16): last failing h = {max(bad) if bad else None}")
    for expo in (1, 2, 4, 8):
        worst = Fr(-100)
        for h in range(64, 200001, 997):
            J, U, L = 4 * h, h**expo, ceil(log2(h))
            br = max(
                2 * (J + 5) + (1.5**j) * (U + 1)
                for j in range(0, 400)
                if 2 * (J + 5) / 2**j + 0.75**j * (U + 1) >= 2**21 or j == 0
            )
            worst = max(worst, Fr(log2(br) - 7 - max(1, 2.4095 * expo) * L))
        print(
            f"   A = {expo}: max over sampled h of W - max(1, 2.41A) L = {float(worst):.2f}"
        )


def section_n(rng: random.Random) -> None:
    h, J = 24, 96
    # broken input: the hypothesis |u| <= U dropped
    bits = [1] * 60 + [0] * 36
    rng.shuffle(bits)
    w = w_from_parities(h, J, bits)
    _, _, v_top = source(h, w)
    u = (v_top << 9) - (w << 3)
    zz = (w << 3) + u
    for _ in range(9):
        zz = T(zz)
    ip, l = 0, 6
    rejected = zz == v_top and ip != l and 2 * (l - ip) <= h
    print(
        f"N: |u| <= U dropped: w = {w}, b = 3, u = 2^9 V - 2^3 w meets V at clocks (i', l) = (0, 6): rejected = {rejected}"
    )
    assert rejected


def main() -> None:
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 191
    rng = random.Random(seed)
    section_a(rng)
    section_c(6000)
    section_d()
    section_n(rng)
    for h, U, want, D in (
        (21, 2000, 40, 4),
        (24, 600, 60, 4),
        (30, 150, 30, 5),
        (40, 40, 12, 6),
    ):
        st = section_b(rng, h, U, want, D)
        print(
            f"B: h={h} J={4 * h} |u|<={U} (h^{log2(U) / log2(h):.2f}) D={D}: {st}",
            flush=True,
        )
    for h, U, want, D in ((21, 300, 40, 4), (24, 100, 40, 4), (30, 30, 20, 5)):
        st = section_b(rng, h, U, want, D, b_top=h - 1)
        print(
            f"B2 (non-vacuity, donors b <= h-1, so d >= 3): h={h} |u|<={U}: {st}",
            flush=True,
        )


if __name__ == "__main__":
    main()
