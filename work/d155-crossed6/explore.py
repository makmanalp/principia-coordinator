"""Exploration: crossed depth-6 cells via the (d, gamma) walk; Fractions, small j."""
from fractions import Fraction as F
import sys

J = int(sys.argv[1])
sols = []
gmin, gmax = {}, {}

def two_adic_parity(q: F) -> int:
    # q in Z[1/3]: parity of q as a 2-adic integer
    assert q.denominator % 2 == 1
    return (q.numerator * pow(q.denominator, -1, 2)) % 2

def dfs(i: int, d: int, g: F, word: list[str]) -> None:
    # line: v = alpha (u + gamma), alpha = 9*3^d ; beta = alpha*gamma
    alpha = F(9) * F(3) ** d
    if d == -4 and g == 1 and i > 0:
        sols.append((i, "".join(word)))
    if i == J:
        return
    beta = alpha * g
    same = two_adic_parity(beta) == 0
    for pu in (0, 1):
        pv = pu if same else 1 - pu
        if pu == 0 and pv == 0:
            nd, ng = d, g / 2
        elif pu == 0 and pv == 1:
            nd, ng = d + 1, g / 2 + 1 / (6 * alpha)
        elif pu == 1 and pv == 0:
            nd, ng = d - 1, (3 * g - 1) / 2
        else:
            nd, ng = d, (3 * g - 1) / 2 + 1 / (2 * alpha)
        word.append("EO"[pu] + "EO"[pv])
        dfs(i + 1, nd, ng, word)
        word.pop()

dfs(0, 0, F(-1, 9), [])
print(len(sols))
for j, w in sols[:40]:
    m = sum(1 for k in range(0, len(w), 2) if w[k] == "O")
    print(j, m, w)
