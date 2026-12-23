"""Pandoro350: part 24 sec. 2 growth-rate integer check, from the note text."""
from __future__ import annotations


def g(jj: int) -> int:
    return (3**jj).bit_length() - 1 if jj >= 0 else -1 - g(-jj)


Mj = [0] * 513
for k in range(513):
    for u in range(4):
        v = [0, 0, 0, 0]
        v[u] = 1
        for i in range(512):
            b = g(i + 1 - k) - g(i - k)
            a, c, d, f = v
            v = [a + c + d + f, a if b == 2 else 0, c, c if b == 2 else 0]
            Mj[i + 1] = max(Mj[i + 1], sum(v))
print("M_512 <= 2^374:", Mj[512] <= 2**374, " all M_j^256 <= 2^(187j+512):", all(Mj[jj] ** 256 <= 2 ** (187 * jj + 512) for jj in range(1, 512)),
      " log2 M_512 =", round(Mj[512].bit_length() - 1, 1))
