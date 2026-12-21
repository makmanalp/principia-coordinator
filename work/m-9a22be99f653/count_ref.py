"""Independent second path for the first test (Pandoro257, m-9a22be99f653).

Reuses only work/p249-second-rays/greedy.py (Fraction arithmetic on the RAW map x -> (q x + c)/2^e, no
normalisation, no size bound) and recounts, by brute force over all words of length K (no pruning, no
locality assumption), the trunks whose every launch is clean.  With c = -1 this is the raw 3x-1 control.

python3 -I count_ref.py SETTING K q c
"""

from __future__ import annotations

import itertools
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "p249-second-rays"))
sys.path.insert(0, HERE)
from count import alphabet  # noqa: E402
from greedy import words_to  # noqa: E402


def gap(H: int, q: int) -> list[int]:
    return [2, H - 1] if q == 3 else [H + 1]


def all_launches_clean(spec: list[tuple[int, int]], q: int, c: int) -> bool:
    for j in range(len(spec)):
        x = Fraction(-c, q - 2)
        t = 0
        for H, k in spec[j:]:
            for e in gap(H, q) + [1] * k:
                x = (q * x + c) / 2**e
                t += 1
                if words_to(x, q, c, nmin=t + 1):
                    return False
    return True


def main() -> None:
    setting, K, q, c = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    alph = alphabet(setting)
    t0 = time.time()
    counts = []
    for k in range(1, K + 1):
        counts.append(
            sum(
                all_launches_clean(list(w), q, c)
                for w in itertools.product(alph, repeat=k)
            )
        )
    print(f"ref {setting} q={q} c={c} counts={counts} {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
