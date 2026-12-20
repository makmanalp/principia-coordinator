"""Independent check of the rational separation certificates of n-12d3667ecd (Pandoro207).

Written from the statement, not from the note's script.  For x = a/q (q odd) and depth-3 columns
2^3 n + r in world 3x+d:
  (1) the column's form 3^t n + y is evaluated at x; its T_d-orbit over Q_(odd) is followed exactly
      (Fraction) until a cycle; the odd frequency of the cycle is reported;
  (2) independently, the forms are driven by the 2-adic digits of x with the literal engine of
      work/d154-noncomm/multichain.py (step_literal), and the grade (exponent of 3) after l digits is
      compared with t + (number of odd steps of the rational orbit up to l); l <= LMAX.
  (3) the minimum pairwise grade gap at l = LMAX and its ratio to l are printed.
Usage: cert.py            (the five certificates plus mutated controls)
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "d154-noncomm"))
from multichain import normal_form, step_literal  # noqa: E402

LMAX = 600


def parity(v: Fraction) -> int:
    assert v.denominator % 2 == 1
    return v.numerator % 2


def T(v: Fraction, d: int) -> Fraction:
    return (3 * v + d) / 2 if parity(v) else v / 2


def orbit_cycle(v: Fraction, d: int, cap: int = 100000) -> tuple[int, int, int]:
    seen: dict[Fraction, int] = {}
    seq = []
    while v not in seen:
        if len(seq) > cap:
            raise RuntimeError("no cycle")
        seen[v] = len(seq)
        seq.append(v)
        v = T(v, d)
    pre = seen[v]
    loop = seq[pre:]
    return pre, len(loop), sum(parity(z) for z in loop)


def digits(x: Fraction, n: int) -> list[int]:
    out = []
    for _ in range(n):
        e = parity(x)
        out.append(e)
        x = (x - e) / 2
    return out


def check(d: int, rs: list[int], x: Fraction) -> tuple[list[Fraction], int, bool]:
    forms = [normal_form(d, 3, r) for r in rs]
    freqs, odd_counts = [], []
    for t, y in forms:
        v = 3**t * x + y
        pre, per, odd = orbit_cycle(v, d)
        freqs.append(Fraction(odd, per))
        cnt, w = [t], v
        for _ in range(LMAX):
            cnt.append(cnt[-1] + parity(w))
            w = T(w, d)
        odd_counts.append(cnt)
    # literal engine on the 2-adic digits of x
    cur = list(forms)
    agree = True
    for l, e in enumerate(digits(x, LMAX), start=1):
        cur = [step_literal(f, e, d) for f in cur]
        for i, f in enumerate(cur):
            if f[0] != odd_counts[i][l]:
                agree = False
    g = [f[0] for f in cur]
    gap = min(abs(g[i] - g[j]) for i in range(len(g)) for j in range(i + 1, len(g)))
    distinct_forms = len(set(cur)) == len(cur)
    return freqs, gap, agree and distinct_forms


def main() -> None:
    cases = [
        (1, [0, 3, 5], Fraction(-3), "cert"),
        (1, [0, 3, 6], Fraction(-3), "cert"),
        (1, [3, 5, 6], Fraction(-7), "cert"),
        (-1, [0, 3, 5, 6], Fraction(4, 3), "cert"),
        (1, [0, 1, 2, 7], Fraction(-8, 3), "cert"),
        # mutated inputs that must NOT certify
        (1, [0, 3, 5, 6], Fraction(-3), "mutant: add residue 6 back (exceptional four)"),
        (1, [0, 1, 2, 7], Fraction(-8, 5), "mutant: denominator 3 -> 5"),
        (1, [0, 1, 2, 7], Fraction(8, 3), "mutant: sign flipped"),
        (5, [0, 3, 5, 6], Fraction(4, 3), "world 3x+5 at 4/3"),
    ]
    for d, rs, x, tag in cases:
        freqs, gap, ok = check(d, rs, x)
        sep = len(set(freqs)) == len(freqs)
        print(f"3x{d:+d} {rs} x={x}: freqs={[str(f) for f in freqs]} all-different={sep} "
              f"min grade gap at l={LMAX}: {gap} (gap/l={gap / LMAX:.3f}) engine-agrees={ok}  [{tag}]")


if __name__ == "__main__":
    main()
