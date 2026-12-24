"""Pandoro395: additive energy of the model set and the deletion lower bound for Sidon subsets.

Model set: residues mod 3^n of all admissible F-words for a Sturmian clock window.
Claims checked exactly for small n: (i) a+b == c+d (mod 3^n) iff digitwise F-sums agree,
so the mod-3^n energy is 15^t 6^(n-2t) (t = gap-1 pairs inside the window);
(ii) no 2a == c+d with c != d (no doubles).  Then the first-moment deletion bound
|Sidon| >> N^(4/3) E^(-1/3) gives the exponent e_del below.
"""

from __future__ import annotations

import math
from itertools import product

A = math.log2(3)


def pattern_energy(patterns: list[tuple[int, ...]]) -> int:
    from collections import Counter

    c = Counter(tuple(x + y for x, y in zip(p, q)) for p in patterns for q in patterns)
    return sum(v * v for v in c.values())


def model(n: int, S: int, K: int):
    bw = [((i + 1) * S) // K - (i * S) // K for i in range(n)]
    words = []
    for fw in product((1, 2), repeat=n):
        if any(bw[k] == 1 and fw[k] == 2 and fw[k + 1] == 1 for k in range(n - 1)):
            continue
        words.append(fw)
    mod = 3**n
    vals = []
    for fw in words:
        Bk, s = 0, 0
        for k in range(n):
            s += 3 ** (n - 1 - k) * pow(2, Bk) * fw[k]
            Bk += bw[k]
        vals.append(s * pow(pow(2, Bk, mod), -1, mod) % mod)
    t = sum(1 for k in range(n - 1) if bw[k] == 1)
    return vals, mod, t


def main() -> None:
    e_pair = pattern_energy([(1, 1), (1, 2), (2, 2)])
    e_single = pattern_energy([(1,), (2,)])
    print(f"pattern energies: pair {e_pair}, singleton {e_single}")
    for n in (6, 7, 8, 9):
        vals, mod, t = model(n, 485, 306)
        from collections import Counter

        c = Counter((x + y) % mod for x in vals for y in vals)
        E = sum(v * v for v in c.values())
        sset = set(vals)
        doubles = sum(1 for a in vals for cc in vals if cc != a and (2 * a - cc) % mod in sset and (2 * a - cc) % mod != cc)
        print(f"n={n} N={len(vals)} t={t} E_mod={E} predicted 15^t 6^(n-2t)={15**t * 6**(n - 2*t)} doubles={doubles}")
    two_a = 2 - A
    lam_N = 3 ** two_a * 2 ** (2 * A - 3)
    lam_E = 15 ** two_a * 6 ** (2 * A - 3)
    e_del = (4 / 3 * math.log2(lam_N) - 1 / 3 * math.log2(lam_E)) / A
    c0 = math.log2(lam_N) / A
    print(f"growth N {lam_N:.6f}, energy {lam_E:.6f}; c0={c0:.6f}; deletion exponent e_del={e_del:.6f}; 2 e_del={2*e_del:.6f}")
    print(f"order: 1/6={1/6:.6f} < c0/2={c0/2:.6f} < e_del={e_del:.6f} < r=0.319704; class: c0={c0:.6f} < 2e_del={2*e_del:.6f} < 2r=0.639409")


if __name__ == "__main__":
    main()
