"""Constructions 2 and 3 (reversal-semigroup.md): ranks r_M, r_L, normalized A, C, the geometric gap C/A <= lambda^p.

Pandoro265, 21 Dec 2026.  From the note's statements only.  Words are odd-to-odd divisor words q_i = 2^(g_i).
 r_M = 2^p;  r_L = number of digit vectors d (0 <= d_i < q_i) with final carry zero under
     c_0 = 0, c_{i+1} = floor((3 c_i + 1 + d_i)/q_i)   (section 3, carry formula);
 A = (2/3)^p,  C = prod(1 - 2^-g_i);  B = sum_i W_i, W_i = P_i 3^(p-1-i);  D = L - M.
On each control we ask: is the closing identity B = m D (B = 0 mod D) true, and do the word-only quantities
(A, C, r_M, r_L, the gap) differ from those of a genuine cycle with the same divisor word?  They cannot: they
are functions of the word.  So any proof of the missing upper A <= e^{o(p)} C must use B = m D or the
genuine step q_i x_{i+1} = 3 x_i + 1 at every date.
"""

from __future__ import annotations

import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from worlds import N92, S20  # noqa: E402

LAM = 0.75 * 1.5 ** (5 / 8)


def gaps_of_lap(states: list[int], planted_next: int) -> tuple[list[int], list[int]]:
    """Odd states along a lap and the halving counts g_i to the next odd state (the lap closes at planted_next)."""
    odd = [x for x in states if x % 2]
    g, cnt, started = [], 0, False
    seq = states + [planted_next]
    for i, x in enumerate(seq[:-1]):
        if x % 2:
            if started:
                g.append(cnt)
            started, cnt = True, 1
        else:
            cnt += 1
    g.append(cnt)  # last odd state to the (planted) return
    return odd, g


def r_L(q: list[int]) -> int:
    dp = {0: 1}
    for qi in q:
        nd: dict[int, int] = {}
        for c, w in dp.items():
            for d in range(qi):
                c2 = (3 * c + 1 + d) // qi
                nd[c2] = nd.get(c2, 0) + w
        dp = nd
    return dp.get(0, 0)


def report(name: str, g: list[int], x0: int | None) -> str:
    p = len(g)
    q = [2**x for x in g]
    s = sum(g)
    L, M = 2**s, 3**p
    D = L - M
    P, B = 1, 0
    for i in range(p):
        B += P * 3 ** (p - 1 - i)
        P *= q[i]
    A = (2 / 3) ** p
    C = math.prod(1 - 2.0**-x for x in g)
    rl = r_L(q)
    closing = f"B mod D = {B % D}" if D > 0 else f"D = {D} <= 0"
    extra = f", B - D*x0 = {B - D * x0}" if (x0 is not None and D != 0) else ""
    return (f"  {name:28s} p={p:3d} s={s:3d} L<= (46/15)^p: {L <= (46 / 15) ** p}; {closing}{extra}; r_M={2**p} r_L={rl}"
            f" (3^(s-p)={3 ** (s - p) if max(g) <= 2 else 'n.a.'}); log(C/A)/p={math.log(C / A) / p:.4f} <= log lambda={math.log(LAM):.4f}: {C / A <= LAM**p}")


def main() -> None:
    out = ["== Constructions 2/3 on the controls (word-only quantities vs the closing identity)"]
    for name, (w, xs) in (("S20 lap (from 9)", S20), ("N92 lap (from 47)", N92)):
        odd, g = gaps_of_lap(xs, xs[0])
        out.append(report(name, g, xs[0]))
        out.append(f"    divisor exponents g = {g if len(g) < 40 else str(g[:20]) + '...'}")
        out.append(report(name + " x3 laps", g * 3, xs[0]))
    out.append(report("anton control (2,4,2,4,4)", [1, 2, 1, 2, 2], None))
    # genuine 3x+1 loop 1 -> 1 (q = 4), the trivial cycle
    out.append(report("trivial loop 1 (q=4), p=5", [2] * 5, 1))
    # swap control: all-odd escaping orbit, all q_i = 2 (genuine law broken at y = 1 mod 4)
    y, ys = 7, []
    for _ in range(40):
        ys.append(y)
        y = (3 * y + 1) // 2 if y % 4 == 3 else (3 * y - 1) // 2
    viol = sum(1 for v in ys if v % 4 == 1)
    out.append(report("swap prefix p=40 (all q=2)", [1] * 40, None))
    out.append(f"    swap: {viol} of 40 dates break q x_(i+1) = 3 x_i + 1 (there 2 x_(i+1) = 3 x_i - 1); escape x_40/x_0 = {ys[-1] / ys[0]:.3e}")
    out.append(f"    genuine 3x+1: a run of p dates with q_i = 2 forces x_0 = -1 mod 2^(p+1); swap keeps q_i = 2 forever")
    print("\n".join(out))


if __name__ == "__main__":
    main()
