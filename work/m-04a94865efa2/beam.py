"""Does the backward-closure test leave room for a climbing visitor?  A small beam on pure matched letters 0-5
(Jack's alternative 2), keeping only words with NO cheaper unit in the inverse tree of the last chain point over
the last L letters (price cap H) -- the window test that kills both of Jack's models -- and maximizing the
height of an inherited visitor Z (coordinates v = 2^h X + a, own transport written from the definition).
The 'A > 0' budget is tracked with A_0 = 200 as in n-14de2be0a4; the joint test (3) of n-1c99f3c9e2 is NOT run.
Computed, stdlib, heuristic search (a survivor is a candidate, not a certified witness).

Usage: python3 -I beam.py <steps> <width> <L> <H> [seed]
"""

from __future__ import annotations

import random
import sys
from fractions import Fraction as R
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from models import LET  # noqa: E402
from window import realize, tree_top  # noqa: E402

PURE = [0, 1, 2, 3, 4, 5]


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def transport(h: int, a: int, d: int, C: int) -> tuple[int, int] | None:
    """v = 2^h X + a, 2^d X' = 3X + 1 - C.  3v+1 = 2^(h+d) X' + A.  None if the step would need X' (gap >= h+d with
    an odd remainder: price would go negative or be undetermined)."""
    A = (1 << h) * (C - 1) + 3 * a + 1
    if A != 0 and v2(A) < h + d:
        e = v2(A)
        return h + d - e, A >> e
    b = A >> (h + d) if A else 0
    if (b & 1) == 0:  # X' odd, X' + b odd: gap exactly h + d
        return 0, b
    return None


def main() -> None:
    steps, width, L, H = (int(x) for x in sys.argv[1:5])
    rng = random.Random(int(sys.argv[5]) if len(sys.argv) > 5 else 7)
    # state: (word, Z=(h,a), A)
    beam = [([], (8, 51399), R(200))]
    killed_window = 0
    for _ in range(steps):
        cand = []
        for word, (h, a), A in beam:
            r = LET[word[-1]][1] if word else 2
            for c in PURE:
                x3, _, d, C = LET[c]
                if x3 != r:
                    continue
                z = transport(h, a, d, C)
                if z is None:
                    continue
                b = (1 << d) - 2 - C
                A2 = (3 * A - b) / (1 << d)
                if A2 <= 0:
                    continue
                cand.append((word + [c], z, A2))
        rng.shuffle(cand)
        cand.sort(key=lambda s: -s[1][0])
        nb = []
        for s in cand:
            w = s[0][-L:]
            neg = tree_top(w, realize(w, rng), H)[1] if L else []
            if neg:
                killed_window += 1
                continue
            nb.append(s)
            if len(nb) >= width:
                break
        if not nb:
            print(f"beam died after {len(beam[0][0])} letters; window kills {killed_window}")
            return
        beam = nb
    best = beam[0]
    hs = []
    h, a = 8, 51399
    for c in best[0]:
        _, _, d, C = LET[c]
        z = transport(h, a, d, C)
        assert z is not None
        h, a = z
        hs.append(h)
    print(f"steps {steps} width {width} L {L} H {H}: survivor Z height end {hs[-1]}, min {min(hs)}, max {max(hs)}; "
          f"digit density {sum(LET[c][2] for c in best[0]) / steps:.3f}; window kills {killed_window}")
    print("word:", "".join(map(str, best[0])))


if __name__ == "__main__":
    main()
