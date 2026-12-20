"""Negative controls for rows.py: planted wrong properties and the catalogue's own 'sees 3x+1' rows must come out
as failing on the real cycles of 3x+5 / 3x-1.  Stdlib only.  Usage: python3 controls.py [--N 16]"""

from __future__ import annotations

import argparse
from collections.abc import Callable

from rows import class_min, fmt, verdict
from worlds import Cycle, World, build_world, step

Prop = Callable[[World, Cycle], bool]


def valleys(c: Cycle) -> int:
    """Local minima of the cyclic sequence (odd points whose cyclic predecessor is even)."""
    return sum(1 for i, x in enumerate(c.points) if x % 2 and c.points[i - 1] % 2 == 0)


def is_circuit(c: Cycle) -> bool:
    w = c.word
    runs = sum(1 for i in range(len(w)) if w[i] != w[i - 1])
    return runs == 2  # one run of odd steps, one run of even steps


PLANTED: dict[str, tuple[str, Prop]] = {
    "P1 least member of an extra class is 1 mod 4 (wrong residue)": (
        "planted",
        lambda w, c: class_min(w, c.m) % 4 == 1,
    ),
    "P2 K15 with 2^(n+1): points sharing n parity steps differ by >= 2^(n+1)": (
        "mutated constant",
        lambda w, c: k15_mut(c, w.d),
    ),
    "P3 C03 with (3m)^o: 2^A m^o <= (3m)^o": (
        "mutated constant",
        lambda w, c: 2**c.A * c.m**c.k <= (3 * c.m) ** c.k,
    ),
    "P4 K16 without 'least': every class member below 2^12 is odd": (
        "dropped hypothesis",
        lambda w, c: all(n % 2 for n, t in w.cls.items() if t == c.m and n < 2**12),
    ),
    "P5 K06 with residue 20d+1 mod 27": (
        "mutated constant",
        lambda w, c: any(x % 27 == (20 * w.d + 1) % 27 for x in c.points),
    ),
    "F1 C05 (catalogue F row): not a circuit": (
        "catalogue F row",
        lambda w, c: not is_circuit(c),
    ),
    "F2 C06 (catalogue F row): at least 14 valleys": (
        "catalogue F row",
        lambda w, c: valleys(c) >= 14,
    ),
    "F3 C10 (catalogue F row): max > 4.15 min (shortcut map)": (
        "catalogue F row",
        lambda w, c: 100 * max(c.points) > 415 * c.m,
    ),
    "F4 C01/K01 (catalogue F row): all points exceed 2^27": (
        "catalogue F row",
        lambda w, c: c.m > 2**27,
    ),
}


def k15_mut(c: Cycle, d: int) -> bool:
    L = c.A
    for i in range(L):
        for j in range(i + 1, L):
            n = 0
            while n < 3 * L and c.word[(i + n) % L] == c.word[(j + n) % L]:
                n += 1
            if abs(c.points[i] - c.points[j]) < 2 ** (n + 1):
                return False
    return True


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, default=16)
    a = ap.parse_args()
    W = {d: build_world(d, 2**a.N) for d in (5, -1)}
    assert step(19, 5) == 31
    caught = 0
    for name, (kind, prop) in PLANTED.items():
        per = {}
        for d, w in W.items():
            bad = [c.m for c in w.extra() if not prop(w, c)]
            per[f"3x{d:+d}"] = fmt(not bad, f"witness cycle minima {bad}")
        r = verdict(per, kind)
        hit = r["verdict"] == "refuted" or any(
            v.startswith("fails") for v in per.values()
        )
        caught += hit
        print(f"{'CAUGHT' if hit else 'MISSED'}  {name} [{kind}]  {per}")
    print(
        f"{caught}/{len(PLANTED)} controls caught (each must fail in at least one world)"
    )


if __name__ == "__main__":
    main()
