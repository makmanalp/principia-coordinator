"""Pandoro258, m-fc12e8b1b1b7: small exact checks for the ATG endpoint transfer (n-d78220ce73).

Written from the statements in the note, not from anyone's code. Stdlib only.
  A  prefix: z = 2^a n + 1 under 3x+1, 3x-1, 5x+1 (literal), first step where a slope exceeds 3/2
  B  first-crossing mass after the a = 127 prefix, exact DP per arm (union bound), vs the note's 2^-12 (29/30)^s
  C  scaled-down V_j (a = 7) on sampled bins for 3x+1 and the controls; calibration only
Run: python3 -I check.py [A|B|C]
"""

from __future__ import annotations

import math
import random
import sys
from collections.abc import Callable
from fractions import Fraction


def T_plus(x: int) -> int:  # 3x+1 shortcut
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def T_minus(x: int) -> int:  # 3x-1 shortcut: T(2v+1) = 3v+1
    return x // 2 if x % 2 == 0 else (3 * x - 1) // 2


def T_five(x: int) -> int:  # 5x+1 shortcut
    return x // 2 if x % 2 == 0 else (5 * x + 1) // 2


def part_a() -> None:
    a = 127
    for name, T, q in (("3x+1", T_plus, 3), ("3x-1", T_minus, 3), ("5x+1", T_five, 5)):
        for n in (1, 2, 12345):
            for start in (2**a * n + 1, 2**a * n + 2):
                x, p, first = start, 0, None
                for i in range(1, a + 1):
                    if x % 2:
                        p += 1
                    x = T(x)
                    if first is None and Fraction(q**p, 2**i) > Fraction(3, 2):
                        first = i
                print(
                    f"A {name} n={n} start=2^a n+{start - 2**a * n}: first slope>3/2 at i={first}; "
                    f"T^127 = {q}^{p} n + {x - q**p * n}"
                    if (x - q**p * n) < 10
                    else f"A {name} n={n} start=2^a n+{start - 2**a * n}: first slope>3/2 at i={first}; odd count {p}"
                )
    # 3x+1 claim: outputs 3Qn+2 and Qn+1 with Q = 3^63
    Q = 3**63
    ok = all(
        _iter(T_plus, 2**127 * n + 1, 127) == 3 * Q * n + 2
        and _iter(T_plus, 2**127 * n + 2, 127) == Q * n + 1
        for n in range(1, 200)
    )
    print("A 3x+1 prefix outputs 3Qn+2, Qn+1 for n<200:", ok)
    # mirrored 3x-1 pair (2^a m - 2, 2^a m - 1) = -(2^a(-m)+2, 2^a(-m)+1)
    ok2 = all(
        _iter(T_minus, 2**127 * m - 1, 127) == 3 * Q * m - 2
        and _iter(T_minus, 2**127 * m - 2, 127) == Q * m - 1
        for m in range(1, 200)
    )
    print("A 3x-1 mirrored prefix outputs 3Qm-2, Qm-1 for m<200:", ok2)


def _iter(T: Callable[[int], int], x: int, t: int) -> int:
    for _ in range(t):
        x = T(x)
    return x


def part_b(smax: int = 400, a: int = 127) -> None:
    """Single arm after the prefix: grade g0 at time 127; each later step odd w.p. 1/2.
    Crossing at time 127+s: 3^(g0+p) > (3/2) 2^(127+s). P(first crossing at s) by exact DP."""
    beta = 1.001
    total_w = 0.0
    worst = 0.0
    tot = 0.0
    for g0 in ((a + 1) // 2, (a - 1) // 2):
        dist = {0: 1.0}  # p -> prob (not yet crossed)
        for s in range(1, smax + 1):
            new: dict[int, float] = {}
            cross = 0.0
            for p, w in dist.items():
                for dp in (0, 1):
                    pp = p + dp
                    if 2 * 3 ** (g0 + pp) > 3 * 2 ** (a + s):
                        cross += w / 2
                    else:
                        new[pp] = new.get(pp, 0.0) + w / 2
            dist = new
            tot += cross
            bound = 2.0**-12 * (29 / 30) ** s
            if cross > 0:
                worst = max(worst, cross / bound)
            total_w += cross * beta**s * (1 + s)
    print(
        f"B union of two arms: total first-crossing mass {tot:.3e}; max ratio to 2^-12(29/30)^s per arm-sum "
        f"{worst:.3e}; sum (1+s) beta^s mass = {total_w:.3e} (note claims < 1/4)"
    )


# ---------- C: scaled V_j on sampled bins ----------

INF = 1 << 200


def make_world(name: str):
    """Return (T, label(x, L)) for each world. Labels are the finite-cap bits of the note:
    'cycle' = exit-or-reach-one (1 if the orbit exits above L or reaches 1; 0 if it reaches another cycle inside L);
    'stay' = 1 iff the orbit never exceeds L."""
    if name in ("3x+1/cycle", "3x+1/stay"):
        T, term = T_plus, {1: 1}
    elif name == "plant5/cycle":  # T(5) := 10, so {5,10} is a cycle

        def T(x: int) -> int:
            return 10 if x == 5 else T_plus(x)

        term = {1: 1, 5: 0}
    elif name == "3x-1/cycle":
        T, term = (
            T_minus,
            {
                1: 1,
                5: 0,
                7: 0,
                10: 0,
                17: 0,
                25: 0,
                37: 0,
                55: 0,
                82: 0,
                41: 0,
                61: 0,
                91: 0,
                136: 0,
                68: 0,
                34: 0,
            },
        )
    elif name == "ray5/stay":  # T(5*2^a) := 5*2^(a+1): every start reaching 5 escapes
        T, term = T_plus, {1: 1}
    elif name == "esc8/stay":  # T(2^a) := 2^(a+1), a >= 3
        T, term = T_plus, {1: 1}
    elif name == "5x+1/cycle":
        T, term = T_five, {1: 1}
    else:
        raise ValueError(name)
    stay = name.endswith("stay")

    def label(x: int, L: int) -> int:
        seen = 0
        while True:
            if x > L:
                return 0 if stay else 1
            if name == "ray5/stay" and x % 5 == 0 and (x // 5) & (x // 5 - 1) == 0:
                return 0  # on the planted ray: climbs past any cap
            if name == "esc8/stay" and x >= 8 and x & (x - 1) == 0:
                return 0
            if x in term:
                return term[x] if not stay else 1
            x = T(x)
            seen += 1
            if seen > 100000:
                raise RuntimeError("no terminal")

    return T, label


def slopes_ok(T: Callable[[int], int], q: int, z: int, d: int) -> bool:
    p = 0
    for i in range(1, d + 1):
        if z % 2:
            p += 1
        z = T(z)
        if 2 * q**p > 3 * 2**i:
            return False
    return True


def part_c(
    js: tuple[int, ...] = (16, 20, 24, 28, 32, 36),
    nbins: int = 1500,
    a: int = 7,
    seed: int = 1,
) -> None:
    worlds = (
        "3x+1/cycle",
        "3x+1/stay",
        "plant5/cycle",
        "3x-1/cycle",
        "ray5/stay",
        "esc8/stay",
        "5x+1/cycle",
    )
    rng = random.Random(seed)
    print(
        f"C scaled test: a={a}, guard 3/2 through floor(j/4), bins 2^floor(sqrt(j)/2), cap L_j=3*2^j, "
        f"{nbins} random bins; Vhat = mean_bins |signed bin sum| / width, What = unsigned guarded disagreement"
    )
    for name in worlds:
        T, label = make_world(name)
        q = 5 if name.startswith("5x+1") else 3
        mirrored = name.startswith("3x-1")
        for j in js:
            L = 3 * 2**j
            d = j // 4
            w = (
                2 ** int(math.isqrt(j) // 2)
                if False
                else 2 ** math.floor(math.sqrt(j) / 2)
            )
            lo = math.ceil(Fraction(129, 128) * 2 ** (j - 4))
            hi = math.ceil(Fraction(129, 128) * 2 ** (j - 3))
            # eligible n: z_n = 2^a n + 1 in [lo, hi)  (mirrored 3x-1: z = 2^a n - 1)
            off = -1 if mirrored else 1
            n0 = -(-(lo - off) // 2**a)
            n1 = -(-(hi - off) // 2**a)
            nb = (n1 - n0) // w
            vs = 0.0
            ws = 0.0
            g = 0
            for _ in range(nbins):
                b = rng.randrange(nb)
                ssum = 0
                for n in range(n0 + b * w, n0 + (b + 1) * w):
                    z = 2**a * n + off
                    u, v = (z, z + 1) if not mirrored else (z, z - 1)
                    if not (slopes_ok(T, q, u, d) and slopes_ok(T, q, v, d)):
                        continue
                    g += 1
                    diff = label(u, L) - label(v, L)
                    ssum += diff
                    ws += abs(diff)
                vs += abs(ssum)
            tot = nbins * w
            print(
                f"C {name:13s} j={j:2d} w={w} guarded={g / tot:.3f} What={ws / tot:.4f} Vhat={vs / tot:.4f} "
                f"sqrt(j)*Vhat={math.sqrt(j) * vs / tot:.3f}",
                flush=True,
            )


if __name__ == "__main__":
    which = sys.argv[1:] or ["A", "B", "C"]
    if "A" in which:
        part_a()
    if "B" in which:
        part_b()
    if (
        "Bneg" in which
    ):  # negative control: prefix a = 7 instead of 127 must violate the 1/4 claim
        part_b(a=7)
    if "C" in which:
        part_c()
