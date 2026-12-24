"""CONTROLS row 1 for n-f892b33831 s.2: on two-level cycles of 3x+c (worlds.py),
check across actual blocks (clock words 12122 / 1212122 on the rank orbit) that
  2^t V_end = 3^l V_start + c R(v)      (so z = y - d holds only after scaling by c)
  each realized four-row word lies in the superset (rows nondecreasing across clock 1)
  V_3, V_7 >= 0 at block joins (the c = 1 input via convexity).
usage: python3 -I worlds402.py [samples]"""
from __future__ import annotations

import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from worlds import cycle  # noqa: E402

TYPES = {(1, 2, 1, 2, 2): 5, (1, 2, 1, 2, 1, 2, 2): 7}


def run(S: int, K: int, h: list[int]) -> tuple[int, int, int, int, int] | None:
    r = cycle(S, K, h)
    if r is None:
        return None
    xs, c = r
    F, Y = [0] * K, [0] * K
    for i in range(K):
        j = i * S % K
        F[j] = 2 ** (1 - h[i])
        Y[j] = F[j] * xs[i]
    # orbit of ranks starting at 0, one lap
    ranks, clocks = [], []
    j = 0
    for _ in range(K):
        ranks.append(j)
        clocks.append((j + S) // K)
        j = (j + S) % K
    blocks = ok_id = ok_sup = vneg = tested = 0
    ends = [i for i in range(1, K) if clocks[i - 1] == 2 and clocks[i] == 2]
    for a, b in zip(ends, ends[1:]):
        st, en = a + 1, b + 1  # block = dates st..b
        word = tuple(clocks[st:en])
        if word not in TYPES or en >= K:
            continue
        blocks += 1
        rs = ranks[st:en + 1]
        if max(rs) > K - 8:
            continue
        tested += 1
        l, t = len(word), sum(word)
        V = lambda q, rr: Y[q + rr] - Y[q] - rr * (Y[q + 1] - Y[q])  # noqa: E731
        R3 = R7 = 0
        sup = True
        for i in range(l):
            q = rs[i]
            X = {rr: F[q + rr] - F[q] for rr in (1, 3, 7)}
            wgt = 3 ** (l - 1 - i) * 2 ** sum(word[:i])
            R3 += wgt * (X[3] - 3 * X[1])
            R7 += wgt * (X[7] - 7 * X[1])
            if word[i] == 1 and i + 1 < l:
                q2 = rs[i + 1]
                sup &= all(F[q + rr] <= F[q2 + rr] for rr in (0, 1, 3, 7))
        q0, q1 = rs[0], rs[-1]
        ok = all(
            2**t * V(q1, rr) == 3**l * V(q0, rr) + c * Rr
            for rr, Rr in ((3, R3), (7, R7))
        )
        ok_id += ok
        ok_sup += sup
        vneg += min(V(q0, 3), V(q0, 7)) < 0
    return c, blocks, tested, ok_id, ok_sup if True else 0, vneg  # type: ignore[return-value]


def main() -> None:
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    rng = random.Random(402)
    for S, K in ((65, 41), (46, 29), (149, 94), (84, 53), (233, 147)):
        agg = [0, 0, 0, 0, 0, 0]
        for _ in range(n):
            h = [0]
            for i in range(1, K):
                gap = (i * S) // K - ((i - 1) * S) // K
                h.append(rng.randint(0, 1) if gap - 1 + h[-1] >= 1 else 0)
            r = run(S, K, h)
            if r is None:
                continue
            c, bl, te, oi, os_, vn = r  # type: ignore[misc]
            agg[0] += 1
            agg[1] += abs(c) == 1
            agg[2] += te
            agg[3] += oi
            agg[4] += os_
            agg[5] += vn
        print(f"(S,K)=({S},{K}): cycles={agg[0]} c=±1:{agg[1]} blocks tested={agg[2]} "
              f"identity with c*R holds:{agg[3]} in superset:{agg[4]} some V<0 at block start:{agg[5]}")


if __name__ == "__main__":
    main()
