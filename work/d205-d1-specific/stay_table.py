"""Read stay.c outputs; print for each k: CRT depth, S_m at marks, local decay rates, exponents (stdlib)."""
from __future__ import annotations

import math
import sys

SIG = math.log2(3)
RHO = 3 ** (2 - SIG) * 2 ** (SIG - 3)  # predicted survival per step
rows = []
for path in sys.argv[1:]:
    lines = open(path).read().split("\n")
    for a, b in zip(lines, lines[1:]):
        if a.startswith("k=") and b.startswith("S:"):
            k = int(a.split()[0][2:])
            S = [int(t) for t in b.split()[1:]]
            mx = a.split("max_stay=")[1].split()[0]
            rows.append((k, S, int(mx)))
print(f"rho = {RHO:.5f}; ln(1/rho) = {-math.log(RHO):.4f}; heuristic max stay = ln X / {-math.log(RHO):.4f} = {1 / -math.log(RHO):.3f} ln X")
print("k | l=k/sigma | S_l | S_1.25l | S_1.5l | S_2l | exp at 2l: log_X S | max stay | max/lnX | rate l..1.5l | rate 1.5l..2l | rate CRT (l/2..l)")
for k, S, mx in sorted(rows):
    X = 2.0**k
    l = k / SIG
    def s(m: float) -> int:
        i = round(m)
        return S[i] if i < len(S) else 0
    def rate(a: float, b: float) -> str:
        sa, sb = s(a), s(b)
        if sa <= 0 or sb <= 0 or round(b) == round(a):
            return "-"
        return f"{(sb / sa) ** (1 / (round(b) - round(a))):.4f}"
    ex = f"{math.log(s(2 * l)) / math.log(X):.4f}" if s(2 * l) > 0 else "-inf"
    print(f"{k} | {l:.1f} | {s(l)} | {s(1.25 * l)} | {s(1.5 * l)} | {s(2 * l)} | {ex} | {mx} | {mx / math.log(X):.3f} | {rate(l, 1.5 * l)} | {rate(1.5 * l, 2 * l)} | {rate(l / 2, l)}")
