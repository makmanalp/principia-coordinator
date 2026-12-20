"""Exact single-k search: least max(V)/V0 over below-60 words with peak alpha >= R.

Branch and bound on the cap: every time an event word is found, the cap drops to
(its max V) - 1, so the final witness minimises max V.  Dominance at equal V:
fewer steps, larger alpha and a raised flag dominate (future options depend only on V).
"""

from __future__ import annotations

import math
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from model import moves  # noqa: E402

L3 = math.log2(3)


def min_event_peak(k: int, cap_ratio: float, depth: int = 60, r_event: float = 400.0,
                   want_below: bool = False):
    v0 = 328 + 1152 * k
    cap = int(cap_ratio * v0)
    lr = math.log2(r_event)
    best = {"cap": cap, "word": None, "maxv": None, "nodes": 0, "below_any": False}
    seen_true: dict[int, int] = {}
    seen_false: dict[int, list[tuple[int, float]]] = {}
    path: list[tuple[str, int]] = []

    def dominated(v: int, f: int, la: float, flag: bool) -> bool:
        g = seen_true.get(v)
        if g is not None and g <= f:
            return True
        if flag:
            seen_true[v] = f
            return False
        lst = seen_false.setdefault(v, [])
        for (f2, a2) in lst:
            if f2 <= f and a2 >= la:
                return True
        lst[:] = [(f2, a2) for (f2, a2) in lst if not (f <= f2 and la >= a2)]
        lst.append((f, la))
        return False

    def dfs(v: int, f: int, t: int, q: int, flag: bool, maxv: int) -> None:
        best["nodes"] += 1
        if f == depth:
            return
        for name, d, qq, nv in moves(v):
            if nv % 3 == 0 and nv >= v0:
                continue  # dead and not below
            if nv > best["cap"]:
                continue
            nt, nq = t + d + qq, q + qq
            la = nt - nq * L3
            nflag = flag or la >= lr
            nmax = max(maxv, nv)
            path.append((name, qq))
            if nv < v0:
                best["below_any"] = True
                if nflag:
                    best["cap"] = nmax - 1
                    best["word"] = list(path)
                    best["maxv"] = nmax
            elif not dominated(nv, f + 1, la, nflag):
                dfs(nv, f + 1, nt, nq, nflag, nmax)
            path.pop()

    sys.setrecursionlimit(10000)
    dfs(v0, 0, 0, 0, False, v0)
    return best


if __name__ == "__main__":
    k = int(sys.argv[1])
    cap = float(sys.argv[2])
    b = min_event_peak(k, cap)
    v0 = 328 + 1152 * k
    print(k, "nodes", b["nodes"], "below_any", b["below_any"],
          "minmaxV/V0", None if b["maxv"] is None else b["maxv"] / v0, b["word"])
