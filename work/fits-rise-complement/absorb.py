"""Fraction of random Z for which Z-1 and 3^21 Z-1 agree after l shortcut steps (equal clocks),
the variable test of n-609673f8bf.  Z random of 1500 bits so values stay large."""
import random
def T(x: int) -> int:
    return (3 * x + 1) // 2 if x & 1 else x >> 1
rng = random.Random(2026); n = 2000; marks = (100, 200, 400, 700, 1000)
first = []
for _ in range(n):
    Z = rng.getrandbits(1500) | (1 << 1499)
    a, b = Z - 1, 3 ** 21 * Z - 1; hit = None
    for l in range(1, marks[-1] + 1):
        a, b = T(a), T(b)
        if a == b: hit = l; break
    first.append(hit)
for m in marks:
    print(f"l={m}: merged fraction {sum(1 for h in first if h is not None and h <= m) / n:.4f}")
