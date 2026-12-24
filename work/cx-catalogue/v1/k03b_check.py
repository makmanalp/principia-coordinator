"""K03b check (mem_survivors shape): a cycle minimum m >= 2^K has no coefficient stop at depth <= K.
Literal (threshold 2^K) and transferred (threshold |d| 2^K) over the word bed (A <= 16) and the real cycles.
Stdlib. Usage: python3 -I k03b_check.py"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "replay"))
from worlds import parity_coeff_stop, word_bed  # noqa: E402


def main() -> None:
    bed = word_bed(16)
    lit = trans = n = 0
    first_lit = first_tr = None
    for c in bed:
        if c.m == abs(c.d) or c.m <= 1:
            pass
        n += 1
        for scale, tag in ((1, "lit"), (abs(c.d), "tr")):
            K = (c.m // scale).bit_length() - 1
            if K < 1:
                continue
            h = parity_coeff_stop(c.word, K)
            if h:
                if tag == "lit":
                    lit += 1
                    first_lit = first_lit or (c.d, c.m, K, h)
                else:
                    trans += 1
                    first_tr = first_tr or (c.d, c.m, K, h)
    print(
        f"bed cycles {n}; literal violations {lit} first {first_lit}; transferred violations {trans} first {first_tr}"
    )


if __name__ == "__main__":
    main()
