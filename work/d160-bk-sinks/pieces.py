"""Cyclic words built from the certified returns of anton's HLScopePrice (n-f7f666212a) to the chart
S(x) = (11x - 13)/9.  For a cyclic concatenation w = u_1..u_m the outputs give w' = v_1..v_m with the same
(P,K) and x' = S(x) at piece boundaries, so integrality passes (denominator 9).  Questions:
  is w -> w' a universal (linear, 2,3-smooth) arrow in the odd or even row?  does the minimum fall?  is w a sink
  of the universal graph (out/sinks_P_K.txt)?
usage: pieces.py PMAX"""
from __future__ import annotations

import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ringlib import adj_rows_mod, bareiss_solve, strip6, useq
from descent import canon, is_primitive, values

HERE = os.path.dirname(os.path.abspath(__file__))
PIECES = {"2": ("01", "10"), "12": ("101", "011"), "13212": ("100101101", "010111001"),
          "13222": ("1001010101", "0101111000"), "311132": ("00111100101", "11110000011"),
          "311232": ("001110100101", "111101000001"), "321332": ("00101100100101", "11101001010000")}


def arrow(w: str, w2: str, row: str) -> bool:
    P = len(w)
    n = w.count("1") if row == "odd" else P - w.count("1")
    u = useq(w, row, 2 * n)
    d, _ = bareiss_solve([[u[i + j] for j in range(n)] for i in range(n)])
    if d == 0:
        return False
    q = strip6(d)
    if q == 1:
        return True
    adj = adj_rows_mod(w, row, n, q)
    v = useq(w2, row, n)
    return all(sum(a * b for a, b in zip(r, v)) % q == 0 for r in adj)


def rot_to_mark(w: str, row: str) -> str:
    m = "1" if row == "odd" else "0"
    i = w.index(m)
    return w[i:] + w[:i]


def load_reducible(P: int, K: int) -> set[str] | None:
    p = os.path.join(HERE, "out", f"sinks_{P}_{K}.txt")
    if not os.path.exists(p):
        return None
    for line in open(p):
        if line.startswith("REDUCIBLE"):
            return set(line.split()[1:])
    return None


def main() -> None:
    PMAX = int(sys.argv[1])
    names = list(PIECES)
    seen = set()
    rows = []


    def combos(budget: int, prefix: tuple[str, ...] = ()):
        if prefix:
            yield prefix
        for c in names:
            if len(PIECES[c][0]) <= budget:
                yield from combos(budget - len(PIECES[c][0]), prefix + (c,))


    for _ in (0,):
        for combo in combos(PMAX):
            m = len(combo)
            if combo != min(combo[k:] + combo[:k] for k in range(m)):
                continue
            if all(c in ("2", "12") for c in combo):
                continue  # the {110,10} language: linear, see keys.py
            w = "".join(PIECES[c][0] for c in combo)
            w2 = "".join(PIECES[c][1] for c in combo)
            if not is_primitive(w) or canon(w) in seen:
                continue
            seen.add(canon(w))
            P, K = len(w), w.count("1")
            D = 2**P - 3**K
            v, v2 = values(w), values(w2)
            pos, law = 0, True
            for c in combo:
                law &= v2[pos] == (11 * v[pos] - 13) / 9
                pos += len(PIECES[c][0])
            ao = arrow(rot_to_mark(w, "odd"), rot_to_mark(w2, "odd"), "odd")
            ae = arrow(rot_to_mark(w, "even"), rot_to_mark(w2, "even"), "even")
            red = load_reducible(P, K)
            sink = None if red is None else canon(w) not in red
            mn, mn2 = (min(v), min(v2)) if D > 0 else (max(v), max(v2))  # D<0: positive cycle of 3x-1 after x -> -x
            rows.append((P, K, D > 0, "".join(f"({c})" for c in combo), law, is_primitive(w2), ao, ae, float(abs(mn2) / abs(mn)), sink, canon(w), canon(w2)))
    print(f"cyclic piece words with a piece outside {{2,12}}, P <= {PMAX}: {len(rows)}")
    print("value law x' = (11x-13)/9 at every boundary:", sum(r[4] for r in rows), "of", len(rows), "; output primitive:", sum(r[5] for r in rows))
    for sign in (True, False):
        rs = [r for r in rows if r[2] == sign]
        if not rs:
            continue
        print(f"D {'>' if sign else '<'} 0: {len(rs)} words; universal arrow odd row {sum(r[6] for r in rs)}, even row {sum(r[7] for r in rs)}, "
              f"neither {sum(1 for r in rs if not r[6] and not r[7])}; |min| falls {sum(1 for r in rs if r[8] < 1)}, rises {sum(1 for r in rs if r[8] > 1)}; "
              f"ratio range {min(r[8] for r in rs):.4f}..{max(r[8] for r in rs):.4f}")
        known = [r for r in rs if r[9] is not None]
        print(f"   with sink data: {len(known)}; input is a universal SINK: {sum(1 for r in known if r[9])}; "
              f"sink AND min falls AND not a universal arrow: {sum(1 for r in known if r[9] and r[8] < 1 and not r[6] and not r[7])}")
    for r in sorted(rows)[:40]:
        print(f"  ({r[0]},{r[1]}) D>0:{r[2]} {r[3]}: odd-arrow {r[6]}, even-arrow {r[7]}, min ratio {r[8]:.4f}, sink {r[9]}  {r[10]} -> {r[11]}")


if __name__ == "__main__":
    main()
