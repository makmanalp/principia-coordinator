"""Single-letter, residue-preserving, pure-letter repairs of Jack's model 2 (n-14de2be0a4) that remove its forbidden
window [40,72): rebuild the chain, recheck the whole inverse tree of X_250 (price cap H) for cheaper units, and report
the inherited visitor's heights and the A-budget (A_0 = 200).  Usage: python3 -I repair.py <H>"""

from __future__ import annotations

import sys
from fractions import Fraction as R
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from models import LET, W2, build  # noqa: E402
from trace import search  # noqa: E402


def main() -> None:
    H = int(sys.argv[1])
    w0 = [int(c) for c in W2]
    for i in range(40, 72):
        for c in range(6):
            if c == w0[i] or LET[c][:2] != LET[w0[i]][:2]:
                continue
            w = w0[:i] + [c] + w0[i + 1 :]
            A = R(200)
            ok = True
            for k in w:
                _, _, d, C = LET[k]
                A = (3 * A - ((1 << d) - 2 - C)) / (1 << d)
                ok &= A > 0
            try:
                m = build(f"repair {i}:{w0[i]}->{c}", w, R(200), R(3, 256), 199)
            except AssertionError:
                print(f"  {i}:{w0[i]}->{c}: visitor Z goes negative (rejected step)")
                continue
            cheap, ties = search(m, H)
            print(f"  {i}:{w0[i]}->{c}: A>0 {ok}; cheaper units {len(cheap)} (latest phase {max((t for t, _, _ in cheap), default=None)}); "
                  f"Z min {min(m.hZ)} end {m.hZ[-1]} max {max(m.hZ)}")


if __name__ == "__main__":
    main()
