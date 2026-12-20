"""For odd j, where does the 3x+1 trajectory of 2^j-1 first meet the union of
trajectories of 2^b-1, b<j?  Reports log2 of the meeting point relative to 2^j
(a uniform algebraic merge, like the pairing lemma, would meet high up)."""

from __future__ import annotations

import math


def traj(n: int) -> list[int]:
    out = [n]
    while n != 1:
        n = n // 2 if n % 2 == 0 else (3 * n + 1) // 2
        out.append(n)
    return out


def main(jmax: int = 120) -> None:
    seen: set[int] = set()
    rows = []
    for j in range(1, jmax + 1):
        t = traj(2**j - 1)
        if j % 2 == 1 and j > 1:
            for i, v in enumerate(t):
                if v in seen:
                    rows.append((j, i, math.log2(v) / j))
                    break
        seen.update(t)
    hi = [r for r in rows if r[2] > 0.5]
    print(f"odd j in 3..{jmax}: {len(rows)} merges; meeting height log2(v)/j: "
          f"min {min(r[2] for r in rows):.3f}, median {sorted(r[2] for r in rows)[len(rows)//2]:.3f}, "
          f"max {max(r[2] for r in rows):.3f}; merges above 2^(j/2): {len(hi)} {hi[:8]}")


if __name__ == "__main__":
    main()
