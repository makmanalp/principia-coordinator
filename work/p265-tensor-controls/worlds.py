"""Shared control worlds for p265 (Pandoro265, 21 Dec 2026).  Stdlib, exact integers.

Written from the statements in anton's collatz-tensors notes (commit e1243aa), read as text only;
none of that repo's code is imported or run.

Shortcut map in world (q, d):  n even -> n/2,  n odd -> (q n + d)/2.  3x+1 is (3, 1).
Parity word of a lap: one bit per step, 1 = odd.  S = length, K = number of ones.
R(w) = sum over odd dates i of q^(K-1-j_i) 2^(i - ...) : we use the standard closing numerator
    T^S(x) = (q^K x + d R) / 2^S,   so a periodic point is x* = d R / (2^S - q^K).
"""

from __future__ import annotations

from fractions import Fraction


def step(n: int, q: int = 3, d: int = 1) -> int:
    return n // 2 if n % 2 == 0 else (q * n + d) // 2


def closing(word: str, q: int = 3) -> tuple[int, int, int]:
    """(S, K, R) with T_w^S(x) = (q^K x + d R)/2^S for the affine composite of the word."""
    a, b = Fraction(1), Fraction(0)  # x -> a x + b (with d = 1)
    for ch in word:
        if ch == "1":
            a, b = a * q / 2, (b * q + 1) / 2
        else:
            a, b = a / 2, b / 2
    S, K = len(word), word.count("1")
    R = b * 2**S
    assert R.denominator == 1 and a == Fraction(q**K, 2**S)
    return S, K, int(R)


def word_of_orbit(start: int, length: int, q: int = 3, d: int = 1, plant: dict[int, int] | None = None) -> tuple[str, list[int]]:
    plant = plant or {}
    xs, w, x = [], [], start
    for _ in range(length):
        xs.append(x)
        w.append("1" if x % 2 else "0")
        x = plant.get(x, step(x, q, d))
    return "".join(w), xs + [x]


def find_cycles(q: int, d: int, nmax: int, cap: int = 10**30) -> list[tuple[int, str]]:
    """Positive cycles of world (q, d) met by starts < nmax: (minimum, word from the minimum)."""
    seen_min: dict[int, str] = {}
    for n0 in range(1, nmax):
        x, path = n0, {}
        while x not in path and x < cap:
            path[x] = len(path)
            x = step(x, q, d)
        if x >= cap:
            continue
        # x is on a cycle
        cyc, y = [x], step(x, q, d)
        while y != x:
            cyc.append(y)
            y = step(y, q, d)
        m = min(cyc)
        if m not in seen_min:
            w, _ = word_of_orbit(m, len(cyc), q, d)
            seen_min[m] = w
    return sorted(seen_min.items())


def near_cycle(u: int, v: int) -> tuple[str, list[int]]:
    """One-point plant T(u) := v in 3x+1: the lap from v back to u, then the planted step."""
    w, xs, x = [], [], v
    for _ in range(10000):
        xs.append(x)
        w.append("1" if x % 2 else "0")
        if x == u:
            return "".join(w), xs
        x = step(x)
    raise ValueError("u not on the orbit of v")


S20 = near_cycle(20, 9)   # word 10111010, (S,K) = (8,5)
N92 = near_cycle(92, 47)  # (S,K) = (54,34)

if __name__ == "__main__":
    for name, (w, xs) in (("S20", S20), ("N92", N92)):
        S, K, R = closing(w)
        D = 2**S - 3**K
        print(name, w, "S,K =", (S, K), "D =", D, "R =", R, "R mod D =", R % D, "v =", xs[0],
              "R - D v =", R - D * xs[0], "(= 2^S d)")
    print("3x+5 cycles:", find_cycles(3, 5, 2000))
    print("3x-1 cycles:", find_cycles(3, -1, 2000))
    print("5x+1 cycles:", find_cycles(5, 1, 200, cap=10**12))
