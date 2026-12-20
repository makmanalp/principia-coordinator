"""Mazur-type input of Hart's chain, transcribed to the worlds T(x) = x/2 (x even), (m x + d)/2 (x odd).

Lean statement audited (3x+1 only): reachesOneBool_both_pos_upper_density_of_not_collatz, i.e.
  not(NoNontrivialCycle and NoDivergentOrbit) -> both colours of [reaches 1] have positive upper density,
proved from positiveUnitPredecessorMass_fromMazur: for every a > 0 with 3 not dividing a, the set
{n : the orbit of n visits a} has positive lower density.

For each world this script labels every start n in [1, 2X) by its attractor (the minimum of the cycle it
falls into, or 'esc' when the orbit exceeds the escape cap), then prints per dyadic octave [X, 2X):
  - the share of each attractor (the colours of the label 'reaches cycle C');
  - the predecessor share #{n <= X : orbit visits a} / X for a list of targets a (the Mazur analogue).
Written from the statements; no code from the Lean proof.  Stdlib only.
Usage: python3 mazur_worlds.py m d jmax a1 a2 ...
"""

from __future__ import annotations

import sys
from collections import Counter
from collections.abc import Callable

ESC = -1


def make_t(m: int, d: int) -> Callable[[int], int]:
    def t(x: int) -> int:
        return x // 2 if x % 2 == 0 else (m * x + d) // 2

    return t


def attractor(
    n: int,
    t: Callable[[int], int],
    memo: dict[int, int],
    memo_cap: int,
    esc_factor: int,
) -> int:
    """Minimum of the cycle the orbit of n falls into; ESC if it exceeds n * esc_factor."""
    path: list[int] = []
    pos: dict[int, int] = {}
    y = n
    lim = n * esc_factor
    while True:
        if y in memo:
            v = memo[y]
            break
        if y in pos:
            v = min(path[pos[y] :])
            break
        if y > lim:
            v = ESC
            break
        pos[y] = len(path)
        path.append(y)
        y = t(y)
    for z in path:
        if z < memo_cap:
            memo[z] = v
    return v


def visits(
    n: int,
    a: int,
    t: Callable[[int], int],
    memo: dict[int, bool],
    memo_cap: int,
    lim: int,
) -> bool:
    """Does the orbit of n visit a?  Memoised walk; an orbit above lim counts as not visiting."""
    path: list[int] = []
    seen: set[int] = set()
    y = n
    while True:
        if y == a:
            v = True
            break
        if y in memo:
            v = memo[y]
            break
        if y in seen or y > lim:
            v = False
            break
        seen.add(y)
        path.append(y)
        y = t(y)
    for z in path:
        if z < memo_cap:
            memo[z] = v
    return v


def main() -> None:
    m, d, jmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    targets = [int(x) for x in sys.argv[4:]]
    t = make_t(m, d)
    memo: dict[int, int] = {}
    memo_cap = 2 ** (jmax + 4)
    esc_factor = 2**60 if m == 5 else 2**200
    labels: list[int] = [0] * (2 ** (jmax + 1))
    for n in range(1, 2 ** (jmax + 1)):
        labels[n] = attractor(n, t, memo, memo_cap, esc_factor)
    vis: dict[int, list[bool]] = {}
    for a in targets:
        row = [False] * (2 ** (jmax + 1))
        vmemo: dict[int, bool] = {}
        for n in range(1, 2 ** (jmax + 1)):
            row[n] = visits(n, a, t, vmemo, memo_cap, n * 2**60)
        vis[a] = row
    print(f"world {m}x{d:+d}: attractors seen = {sorted(set(labels[1:]))}")
    for j in range(4, jmax + 1):
        X = 2**j
        c = Counter(labels[X : 2 * X])
        shares = ", ".join(
            f"{k if k != ESC else 'esc'}:{v / X:.4f}" for k, v in sorted(c.items())
        )
        pre = ", ".join(f"a={a}:{sum(vis[a][1 : X + 1]) / X:.4f}" for a in targets)
        print(
            f"X=2^{j}: octave shares [{shares}] | pred share n<=X [{pre}]", flush=True
        )


if __name__ == "__main__":
    main()
