"""Check Jmax(e, q) >= ceil((e-3)/4) for q not divisible by 3 (3x+1), and the worst ratio Jmax/e."""

from __future__ import annotations

import math


def jmax(q: int, E: int) -> list[int]:
    cur = {q: 0}
    out = [0]
    for _ in range(E):
        nxt: dict[int, int] = {}
        for x, j in cur.items():
            nxt[2 * x] = max(nxt.get(2 * x, -1), j)
            t = 2 * x - 1
            if t % 3 == 0:
                nxt[t // 3] = max(nxt.get(t // 3, -1), j + 1)
        cur = nxt
        out.append(max(cur.values()))
    return out


E = 22
worst = [10**9] * (E + 1)
for q in range(1, 6000):
    if q % 3 == 0:
        continue
    jm = jmax(q, E)
    for e in range(E + 1):
        assert jm[e] >= math.ceil((e - 3) / 4), (q, e, jm[e])
        worst[e] = min(worst[e], jm[e])
print("e, min_q Jmax(e,q) over q<6000, 3∤q, and bound ceil((e-3)/4):")
print([(e, worst[e], max(0, math.ceil((e - 3) / 4))) for e in range(E + 1)])
