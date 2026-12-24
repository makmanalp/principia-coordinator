"""CONTROLS row 1 for n-141b239d75: two-level cycles of 3x+c (c = 2^S - 3^K
reduced; rational 3x+1 cycles are the same objects scaled by 1/c).
Checks which steps of the note survive verbatim and which use c = 1.
Stdlib, exact integers. usage: python3 -I worlds.py [samples]"""
from __future__ import annotations

import math
import random
import sys
from math import gcd


def cycle(S: int, K: int, h: list[int]) -> tuple[list[int], int] | None:
    sig = S / K
    t = [math.floor(i * S / K) - h[i] for i in range(K)] + [S - h[0]]
    e = [t[i + 1] - t[i] for i in range(K)]
    if min(e) < 1:
        return None
    c = 2**S - 3**K
    E = [sum(e[:i]) for i in range(K)]
    x0 = sum(3 ** (K - 1 - i) * 2 ** E[i] for i in range(K))
    xs = [x0]
    for i in range(K - 1):
        nx, r = divmod(3 * xs[-1] + c, 2 ** e[i])
        assert r == 0
        xs.append(nx)
    assert (3 * xs[-1] + c) == 2 ** e[-1] * xs[0]
    g = gcd(c, *xs)
    xs = [x // g for x in xs]
    c //= g
    if any(x % 2 == 0 for x in xs) or len(set(xs)) < K:
        return None  # not a primitive odd cycle of least period K
    _ = sig
    return xs, c


def check(S: int, K: int, h: list[int]) -> dict[str, object] | None:
    r = cycle(S, K, h)
    if r is None:
        return None
    xs, c = r
    F = [0] * K
    Y = [0] * K
    for i in range(K):
        j = i * S % K
        F[j] = 2 ** (1 - h[i])
        Y[j] = F[j] * xs[i]

    def Yx(j: int) -> int:  # extension Y_{j+K} = 2 Y_j
        q, rr = divmod(j, K)
        return Y[rr] * 2**q

    def Fx(j: int) -> int:
        q, rr = divmod(j, K)
        return F[rr] * 2**q

    # recurrence 2^b Y_{Tj} = 3 Y_j + c F_j (identity, any c)
    for j in range(K):
        b = (j + S) // K
        assert 2**b * Y[(j + S) % K] == 3 * Y[j] + c * F[j]
    D = [Yx(j + 1) - Yx(j) for j in range(K + 1)]
    E = [D[j + 1] - D[j] for j in range(K)]
    convex = min(E) >= 0
    # V_r recurrence and the block congruence on retained ranks
    vrec = True
    for j in range(K - 8):
        b = (j + S) // K
        jp = (j + S) % K
        if jp > K - 8:
            continue
        for rr in (3, 7):
            V = Yx(j + rr) - Yx(j) - rr * (Yx(j + 1) - Yx(j))
            Vp = Yx(jp + rr) - Yx(jp) - rr * (Yx(jp + 1) - Yx(jp))
            g = (Fx(j + rr) - Fx(j)) - rr * (Fx(j + 1) - Fx(j))
            vrec &= 2**b * Vp == 3 * V + c * g
    m = min(xs)
    Lam = S * math.log(2) - K * math.log(3)
    return {
        "c": c,
        "convex": convex,
        "Vrec": vrec,
        "m_over_K/(3Lam)": m / (K / (3 * Lam)) if Lam > 0 else None,
        "m_over_cK/(3Lam)": m / (abs(c) * K / (3 * Lam)) if Lam > 0 else None,
        "Vneg": min(
            Yx(j + 7) - Yx(j) - 7 * D[j] for j in range(K - 7)
        ) < 0,
    }


def main() -> None:
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    rng = random.Random(397)
    for S, K in ((65, 41), (84, 53), (46, 29), (19, 12)):
        tot = conv = vrec = vneg = bad1 = 0
        mx_ratio = 0.0
        c1 = 0
        for _ in range(n):
            h = [rng.randint(0, 1) for _ in range(K)]
            h[0] = 0
            r = check(S, K, h)
            if r is None:
                continue
            tot += 1
            conv += r["convex"]
            vrec += r["Vrec"]
            vneg += r["Vneg"]
            c1 += abs(r["c"]) == 1
            x = r["m_over_K/(3Lam)"]
            if x is not None and x >= 1:
                bad1 += 1
            y = r["m_over_cK/(3Lam)"]
            if y is not None:
                mx_ratio = max(mx_ratio, y)
        print(
            f"(S,K)=({S},{K}) sigma={S/K:.4f}: cycles={tot} c=±1:{c1} "
            f"V-recurrence holds:{vrec}/{tot}  convex(E>=0):{conv}/{tot} "
            f"some V7<0:{vneg}  m>=K/(3Lam) (c=1 bound fails):{bad1}  "
            f"max m/(cK/3Lam)={mx_ratio:.3f}"
        )


if __name__ == "__main__":
    main()
