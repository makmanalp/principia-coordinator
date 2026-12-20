"""Exact-integer worlds 3x+d (shortcut map) for the catalogue replay. Stdlib only.

T_d(n) = n/2 for even n, (3n+d)/2 for odd n, on positive integers prime to d (d odd, 3 not dividing d).
Two sources of real counterexample objects:
  * brute force in a fixed world (3x+5, 3x-1): every positive start n <= N prime to d is followed to its cycle;
  * the word bed: every primitive parity word w (length A, k odd letters) is a cycle of exactly one world
    d_w = D/g (signed), D = 2^A - 3^k, g = gcd(P(w), D), with integer points P(w)/g prime to d_w (Lagarias 1990).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from functools import lru_cache
from math import gcd


def step(n: int, d: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


@dataclass(frozen=True)
class Cycle:
    d: int
    points: tuple[int, ...]  # orbit order, starting at the minimum

    @property
    def m(self) -> int:
        return self.points[0]

    @property
    def A(self) -> int:
        return len(self.points)

    @property
    def word(self) -> tuple[int, ...]:
        return tuple(x % 2 for x in self.points)

    @property
    def k(self) -> int:
        return sum(self.word)


def cycle_from(x: int, d: int) -> Cycle:
    pts = [x]
    y = step(x, d)
    while y != x:
        pts.append(y)
        y = step(y, d)
    i = pts.index(min(pts))
    return Cycle(d, tuple(pts[i:] + pts[:i]))


@dataclass
class World:
    d: int
    N: int
    cls: dict[int, int] = field(default_factory=dict)  # start -> minimum of its cycle
    cycles: dict[int, Cycle] = field(default_factory=dict)

    def main(self) -> int:
        return self.cls[1]

    def extra(self) -> list[Cycle]:
        return [c for m, c in sorted(self.cycles.items()) if m != self.main()]


def build_world(d: int, N: int, max_steps: int = 10**6) -> World:
    """Follow every start 1..N prime to d to its cycle (exhaustive; raises if an orbit runs too long)."""
    w = World(d, N)
    memo: dict[int, int] = {}
    for n in range(1, N + 1):
        if gcd(n, d) != 1:
            continue
        path: list[int] = []
        seen: set[int] = set()
        x = n
        while x not in memo and x not in seen:
            if x <= 0:
                raise ValueError(
                    f"orbit of {n} left the positive integers in world {d}"
                )
            seen.add(x)
            path.append(x)
            if len(path) > max_steps:
                raise ValueError(f"orbit of {n} longer than {max_steps} in world {d}")
            x = step(x, d)
        if x in memo:
            target = memo[x]
        else:  # closed a new cycle at x
            c = cycle_from(x, d)
            w.cycles[c.m] = c
            target = c.m
        for y in path:
            memo[y] = target
        w.cls[n] = target
    return w


def parity_coeff_stop(word: tuple[int, ...], depth: int) -> int | None:
    """First h <= depth with 3^(odd letters in the first h) < 2^h, along the periodic word; None if none."""
    o = 0
    for h in range(1, depth + 1):
        o += word[(h - 1) % len(word)]
        if 3**o < 2**h:
            return h
    return None


def word_P(word: tuple[int, ...]) -> int:
    """T_d^A(x) = (3^k x + d*P)/2^A along the word (shortcut letters: 1 = odd step)."""
    P = 0
    for t, b in enumerate(word):
        if b:
            P = 3 * P + 2**t
    return P


def primitive_necklaces(A: int) -> list[tuple[int, ...]]:
    """Lexicographically least rotations of primitive binary words of length A (brute force, A <= 20)."""
    out = []
    for v in range(2**A):
        w = tuple((v >> (A - 1 - i)) & 1 for i in range(A))
        rots = [w[i:] + w[:i] for i in range(A)]
        if w == min(rots) and len(set(rots)) == A:
            out.append(w)
    return out


@lru_cache(maxsize=None)
def word_bed(Amax: int) -> tuple[Cycle, ...]:
    """Every cycle (in its own world d_w, d_w != 1, points prime to d_w) of length 2..Amax with >= 1 odd letter."""
    bed = []
    for A in range(1, Amax + 1):
        for w in primitive_necklaces(A):
            k = sum(w)
            if k == 0:
                continue
            D = 2**A - 3**k
            P = word_P(w)
            g = gcd(P, abs(D))
            dw = D // g
            x = P // g  # x (2^A - 3^k) = d P  with d = D/g
            if dw == 1:
                continue  # the trivial cycle of 3x+1 itself
            if dw % 3 == 0:
                continue
            c = cycle_from(x, dw)
            assert c.A == A and c.k == k, (w, dw, x)
            bed.append(c)
    return tuple(bed)
