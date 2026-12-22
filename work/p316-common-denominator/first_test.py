"""First test of Prompt 04 (Pandoro316, own stdlib code).

Part A: take Dingus172's periodic-rational witness set (built by our own work/d172-integrality/blind_set.py,
imported, not copied) at level k, floor F, and ask what survives a COMMON denominator:
  - reduced denominators d_r of a_r/D_r, how many distinct, bits of L = lcm(d_r);
  - which witnesses are UNITS in the common stratum L (numerator a_r*L/d_r prime to L), i.e. d_r == L;
  - the mass the witness set carries in stratum L: (#unit witnesses) / (phi(L) * #admissible classes),
    using the exact fact that each class mod 2^k of the ratio octave [L 2^k, L 2^(k+1)) holds phi(L) units.
Part B (common denominator, chosen freely but fixed): for each d < 3000 prime to 6, all unit cycles of T_d
(from Dingus172's exhaustive census file; complete for cycles meeting ratio octave k when 2^(k+1) <= 300),
the set of admissible classes r mod 2^k hit by a periodic unit x with x/d in [2^k, 2^(k+1)), x/d == r in Z_2,
and whole cycle >= F d. Report the best coverage over d.
"""

from __future__ import annotations

import os
import sys
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "d172-integrality"))
from blind_set import verify, witness  # noqa: E402


def phi(n: int) -> int:
    out, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            out -= out // p
        p += 1
    if m > 1:
        out -= out // m
    return out


def T(x: int, d: int) -> int:
    return (3 * x + d) // 2 if x & 1 else x // 2


def part_a(k: int, F: int) -> None:
    rows = []
    for r in range(1 << k):
        w = witness(r, k, F)
        if w is None:
            continue
        a, D, S, K = w
        assert verify(a, D, S, K, r, k, F)
        g = gcd(a, D)
        rows.append((r, a // g, D // g, a, D, S, K))
    dens = [x[2] for x in rows]
    L = 1
    for dr in dens:
        L = L * dr // gcd(L, dr)
    units = [x[0] for x in rows if x[2] == L]
    print(f"A k={k} F={F}: witnesses {len(rows)}; distinct reduced denominators {len(set(dens))}; "
          f"max bits {max(d.bit_length() for d in dens)}; lcm bits {L.bit_length()}; "
          f"units in common stratum L: {len(units)}")
    # mutated control: numerator over D+2 must fail verification (as in blind_set)
    bad = sum(verify(x[3], x[4] + 2, x[5], x[6], x[0], k, F) for x in rows)
    print(f"  broken control: a/(D+2) verifies on {bad} of {len(rows)} rows (expect 0)")


def cycle_pts(m: int, d: int) -> list[int]:
    pts, x = [m], T(m, d)
    while x != m:
        pts.append(x)
        x = T(x, d)
    return pts


def part_b(k: int, F: int, census: str) -> None:
    adm = {r for r in range(1 << k) if witness(r, k, F) is not None}
    best: list[tuple[int, int, int]] = []
    tot_hits = 0
    for line in open(census):
        f = line.split()
        d, m = int(f[0]), int(f[1])
        if gcd(m, d) != 1 or m < F * d:
            continue
        hit = set()
        dinv = pow(d, -1, 1 << k)
        for x in cycle_pts(m, d):
            if (d << k) <= x < (d << (k + 1)):
                hit.add((x * dinv) % (1 << k))
        hit &= adm
        if hit:
            tot_hits += 1
            best.append((len(hit), d, m))
    # aggregate per d
    perd: dict[int, set[int]] = {}
    for line in open(census):
        f = line.split()
        d, m = int(f[0]), int(f[1])
        if gcd(m, d) != 1 or m < F * d:
            continue
        dinv = pow(d, -1, 1 << k)
        s = perd.setdefault(d, set())
        for x in cycle_pts(m, d):
            if (d << k) <= x < (d << (k + 1)):
                r = (x * dinv) % (1 << k)
                if r in adm:
                    s.add(r)
    cov = sorted(((len(s), d) for d, s in perd.items() if s), reverse=True)
    nz = len(cov)
    print(f"B k={k} F={F}: admissible classes {len(adm)}; worlds d<3000 with >=1 covered class: {nz}; "
          f"best coverage per single d: {cov[:5]}; union over all d: "
          f"{len(set().union(*perd.values()))}")


if __name__ == "__main__":
    census = os.path.join(HERE, "..", "d172-integrality", "scan_d3000_r300.txt")
    for k, F in ((6, 4), (7, 4), (8, 4)):
        part_a(k, F)
    for k, F in ((6, 4), (7, 4)):
        part_b(k, F, census)
