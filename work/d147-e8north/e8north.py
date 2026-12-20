"""E8 north under the two-key rule (Dingus147, 20 Dec 2026). Stdlib, exact integers; run: python3 -I e8north.py

World d: odd step x -> (3x+d)/2^a.  Scaled units X = x/d put every world on the single map 3X+1 on rationals
with odd denominator; world d is the set (1/d)Z with the sign of d.

T1  cycle table: lap (n odd steps, A halvings), D = 2^A - 3^n, exact identity min*D = d*P, sign(D) = sign(d).
T2  pole test (anton, n-052644d92d): first lap count L and depth N = n*L at which the cycle enters the cap,
    2^(A L) >= (N+1) 3^N for d > 0 (definite reading), 3^N >= (N+1) 2^(A L) for d < 0 (mirrored reading).
T3  sign census: all cycles of 3x+d, d in DS, starts <= START: sign(2^A-3^n) = sign(d); order inequalities at
    the class minimum M along its orbit: d>0: (2^k-3^q) M <= d P_k ; d<0: (3^q-2^k) M >= |d| P_k.
T4  point test (Kolpakov n-a73b1db906; coefficients as in uimspeedrun n-013785faef): D/N^3 at the least failure N of
    merged labels, including the label "everything except the class of the balanced cycle" in 3x+13.
T5  gap lemma: no integer start of word w lies in (-P_w/3^n, 0); in (1/5)Z some do.
"""

from __future__ import annotations

import itertools
import json
import math
from fractions import Fraction

START = 3000
DS = [-1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31]


def odd_step(x: int, d: int) -> tuple[int, int]:
    y, a = 3 * x + d, 0
    while y % 2 == 0:
        y //= 2
        a += 1
    return y, a


def odd_part(x: int) -> int:
    while x % 2 == 0:
        x //= 2
    return x


def cycle_from(x: int, d: int, cap: int = 10**6) -> list[int] | None:
    """Odd cycle reached from odd x > 0 (None if the orbit leaves the positives or exceeds cap steps)."""
    seen: dict[int, int] = {}
    orbit: list[int] = []
    for _ in range(cap):
        if x <= 0:
            return None
        if x in seen:
            return orbit[seen[x] :]
        seen[x] = len(orbit)
        orbit.append(x)
        x, _a = odd_step(x, d)
    return None


def lap(cyc_min: int, d: int) -> tuple[int, int, int]:
    """(n, A, P) for the lap starting at cyc_min: 2^A y = 3^n x + d P."""
    x, P, dd, n = cyc_min, 0, 1, 0
    while True:
        x, a = odd_step(x, d)
        P, dd, n = 3 * P + dd, dd << a, n + 1
        if x == cyc_min:
            return n, dd.bit_length() - 1, P


def balanced_cycle(A: int, n: int) -> tuple[int, int]:
    """Balanced (Christoffel) word with n odd letters among A shortcut steps: (d, cycle minimum) with gcd removed."""
    w = [((i + 1) * n) // A - (i * n) // A for i in range(A)]
    D = 2**A - 3**n
    pts: list[int] = []
    for rot in range(A):
        r = w[rot:] + w[:rot]
        b = 0
        for e, bit in enumerate(r):
            if bit:
                b = 3 * b + 2**e
        pts.append(b)
    g = D
    for p in pts:
        g = math.gcd(g, p)
    d = D // g
    m = min(p // g for p in pts if (p // g) % 2 == 1)
    y, steps = m, 0
    while True:  # verify: a genuine cycle of 3x+d with n odd steps
        y, _a = odd_step(y, d)
        steps += 1
        if y == m:
            break
        assert steps <= n, "not a cycle"
    assert steps == n
    return d, m


def first_cap_lap(n: int, A: int, positive: bool) -> int:
    """Least L with rho^L >= n L + 1, rho = 2^A/3^n (positive) or 3^n/2^A (negative); exact integer test."""
    lr = abs(A * math.log(2) - n * math.log(3))
    L = 1
    while lr * L < math.log(n * L + 1) - 1e-6:
        L += max(1, int((math.log(n * L + 1) - lr * L) / lr / 2))
    L = max(1, L - 3)

    def ok(L: int) -> bool:
        big, small = (
            (1 << (A * L), 3 ** (n * L)) if positive else (3 ** (n * L), 1 << (A * L))
        )
        return big >= (n * L + 1) * small

    while not ok(L):
        L += 1
    assert L == 1 or not ok(L - 1)
    return L


def sigma3(n: int) -> int:
    s, i = 0, 1
    while i * i <= n:
        if n % i == 0:
            s += i**3
            if i * i != n:
                s += (n // i) ** 3
        i += 1
    return s


def coeff(n: int) -> int:
    """E8 half-root coefficient c(n) = 16 (-1)^(n+1) (sigma3(n) - 16 sigma3(n/4))."""
    v = sigma3(n) - (16 * sigma3(n // 4) if n % 4 == 0 else 0)
    return 16 * v if n % 2 else -16 * v


def theta_check(nmax: int) -> int:
    """Mismatches of coeff against (theta4^2 theta3^6 + theta3^2 theta4^6)/2 in x^(2n), n <= nmax."""
    m = 2 * nmax + 1
    t3, t4 = [0] * m, [0] * m
    k = 0
    while k * k < m:
        t3[k * k] += 1 if k == 0 else 2
        t4[k * k] += (1 if k == 0 else 2) * (-1) ** k
        k += 1

    def mul(a: list[int], b: list[int]) -> list[int]:
        c = [0] * m
        for i, ai in enumerate(a):
            if ai:
                for j in range(m - i):
                    if b[j]:
                        c[i + j] += ai * b[j]
        return c

    def power(a: list[int], e: int) -> list[int]:
        r = [1] + [0] * (m - 1)
        for _ in range(e):
            r = mul(r, a)
        return r

    s1, s2 = mul(power(t4, 2), power(t3, 6)), mul(power(t3, 2), power(t4, 6))
    return sum(1 for n in range(1, nmax + 1) if (s1[2 * n] + s2[2 * n]) != 2 * coeff(n))


def class_table(d: int, limit: int) -> dict[int, int]:
    """odd x <= limit -> minimum of the cycle its orbit reaches (0 if it leaves the positives)."""
    out: dict[int, int] = {}
    for x in range(1, limit + 1, 2):
        path: list[int] = []
        y = x
        while y not in out:
            if y <= 0:
                break
            c = None
            if len(path) > 64 and len(path) % 64 == 0:
                c = cycle_from(y, d)
            if c is not None:
                mn = min(c)
                for z in c:
                    out[z] = mn
                break
            path.append(y)
            y, _a = odd_step(y, d)
        mn = out.get(y, 0)
        for z in path:
            out[z] = mn
    return out


def point_test(d: int, good: set[int], limit: int) -> tuple[int, float]:
    """Least failure N of the label 'reaches a cycle with minimum in good' and D/N^3 at y = 1/N."""
    table = class_table(d, limit)
    bad_odd = [x for x in range(1, limit + 1, 2) if table[x] not in good]
    N = bad_odd[0]
    top = min(limit, 12 * N)
    total = 0.0
    for u in bad_odd:
        if u > top:
            break
        n = u
        while n <= top:
            total += coeff(n) * math.exp(-2 * math.pi * n / N)
            n *= 2
    return N, total / N**3


def main() -> None:
    res: dict[str, object] = {}
    # T1 + T2
    worlds: list[tuple[str, int, int]] = [
        ("3x-1", -1, 1),
        ("3x-1", -1, 5),
        ("3x-1", -1, 17),
        ("3x+5", 5, 19),
        ("3x+5", 5, 23),
        ("3x+5", 5, 187),
        ("3x+5", 5, 347),
    ]
    for A, n in ((8, 5), (65, 41), (485, 306)):
        d, m = balanced_cycle(A, n)
        worlds.append((f"W({A},{n})", d, m))
    rows = []
    for name, d, m in worlds:
        n, A, P = lap(m, d)
        D = 2**A - 3**n
        assert m * D == d * P, (name, m)
        xs = Fraction(P, D)
        L = first_cap_lap(n, A, d > 0)
        rows.append(
            {
                "world": name,
                "log2|d|": round(math.log2(abs(d)), 2),
                "min": m if m < 10**9 else f"2^{math.log2(m):.2f}",
                "n": n,
                "A": A,
                "sign_D": "+" if D > 0 else "-",
                "sign_d": "+" if d > 0 else "-",
                "xstar_den": xs.denominator
                if xs.denominator < 10**9
                else f"2^{math.log2(xs.denominator):.2f}",
                "min/|d|": round(m / abs(d), 3),
                "lattice": "E8" if d > 0 else "II(4,4)",
                "cap_lap_L": L,
                "cap_depth_N": n * L,
            }
        )
    res["T1_T2"] = rows
    # T3
    census = {
        "cycles": 0,
        "sign_ok": 0,
        "classes": 0,
        "prefix_checks": 0,
        "prefix_fail": 0,
        "lap_supercritical_dneg": [],
    }
    for d in DS:
        table = class_table(d, START)
        mins = sorted({v for v in table.values() if v > 0})
        for cm in mins:
            n, A, P = lap(cm, d)
            census["cycles"] += 1
            census["sign_ok"] += int((2**A - 3**n > 0) == (d > 0))
            if d < 0:
                census["lap_supercritical_dneg"].append([cm, A, n, 2**A, 3**n])
            M = min(x for x, v in table.items() if v == cm and x <= START)
            census["classes"] += 1
            x, Pk, dd, q, seen_cm = M, 0, 1, 0, 0
            while seen_cm < 2:  # along the orbit of M until two full laps of the cycle
                x, a = odd_step(x, d)
                Pk, dd, q = 3 * Pk + dd, dd << a, q + 1
                seen_cm += int(x == cm)
                census["prefix_checks"] += 1
                good = (
                    (dd - 3**q) * M <= d * Pk if d > 0 else (3**q - dd) * M >= -d * Pk
                )
                census["prefix_fail"] += int(not good)
    res["T3"] = census
    # T4
    res["theta_mismatches_n<=300"] = theta_check(300)
    pt = []
    for name, d, good in (
        ("3x-1 {1}", -1, {1}),
        ("3x-1 {1,5}", -1, {1, 5}),
        ("3x+5 {1,5,19,23}", 5, {1, 5, 19, 23}),
        ("3x+5 {1,5,19,23,187}", 5, {1, 5, 19, 23, 187}),
    ):
        N, r = point_test(d, good, 6000)
        pt.append({"label": name, "N": N, "D/N^3": round(r, 5)})
    t13 = class_table(13, 6000)
    mins13 = sorted({v for v in t13.values()})
    _d, bal = balanced_cycle(8, 5)
    N, r = point_test(13, set(mins13) - {bal}, 6000)
    pt.append(
        {
            "label": f"3x+13 all classes but the balanced one (cycle min {bal}); classes {mins13}",
            "N": N,
            "D/N^3": round(r, 5),
        }
    )
    res["T4"] = pt
    # T5
    gap_int, gap_fifth, words = 0, 0, 0
    for n in range(1, 7):
        for gaps in itertools.product(range(1, 2 * n + 1), repeat=n):
            A = sum(gaps)
            if A > 2 * n:
                continue
            words += 1
            P, dd = 0, 1
            for a in gaps:
                P, dd = 3 * P + dd, dd << a
            inv = pow(3**n, -1, dd)
            x0 = (-P * inv) % dd  # integer starts: X = x0 mod 2^A
            gap_int += int(
                3**n * (x0 - dd) + P > 0
            )  # greatest negative start inside (-P/3^n, 0)?
            m0 = (-5 * P * inv) % dd  # starts m/5: 3^n m + 5P = 0 mod 2^A
            gap_fifth += int(3**n * (m0 - dd) + 5 * P > 0)
    res["T5"] = {
        "words_depth<=6": words,
        "words_with_integer_in_gap": gap_int,
        "words_with_fifth_in_gap": gap_fifth,
    }
    print(json.dumps(res, indent=1, default=str))


if __name__ == "__main__":
    main()
