"""N(w) for a canonical (Lyndon) word: numerator of the cycle value at its first odd input."""
from __future__ import annotations


def numer_rot(w: str, a: int = 3) -> int:
    i = w.index("1")
    r = w[i:] + w[:i]
    ones = [j for j, c in enumerate(r) if c == "1"]
    K = len(ones)
    return sum(a ** (K - 1 - j) * 2**t for j, t in enumerate(ones))
