"""Pandoro350: replay of part 25 sec. 3 (circular schedule) at the three ranks of sec. 2. Own code from the note text."""
from __future__ import annotations

K = 205632218873398596256
S = 325919355854421968365
A = 3800000000
LO, HI = -(-45 * K // 100), -(-51 * K // 100)  # integer s with 0.45K <= s < 0.51K
MS = (0, 2, 4, 7)


def in_base(s: int) -> bool:
    return LO <= s < HI


def h(s: int) -> int:
    hits = []
    for bit, m in enumerate(MS):
        base = (s - m * S) % K
        if in_base(base):
            c = 1 + (base // A) % 15
            hits.append(0 if (c >> bit) & 1 else 1)
    base = (s - 9 * S) % K
    if in_base(base):
        hits.append(base % 2)
    assert len(hits) <= 1, "images overlap"
    return hits[0] if hits else 1


def b(s: int) -> int:
    return 2 if s >= 2 * K - S else 1


def gap(s: int) -> int:
    return b(s) + h(s) - h((s + S) % K)


def history(r: int, n: int = 44) -> str:
    return "".join(str(gap((r - k * S) % K)) for k in range(n, 0, -1))


LISTS = ["11221212211221212212121221212221211311213112",
         "22121212211221212212121221213121211311212221",
         "12121212211221212212121221213112121221213121"]
j, a = 50000000000000000000, 4000000000
for m, want in enumerate(LISTS):
    r = j + m * a
    got = history(r)
    print(f"rank j+{m}a: h={h(r)} history matches: {got == want}  (min gap {min(got)})")
# separation spot-check: ranks differing by a in [A, 14A) have different 38-histories (sampled)
import random
rng = random.Random(350)
bad = 0
for _ in range(300):
    r = rng.randrange(K)
    aa = rng.randrange(A, 14 * A)
    if history(r, 38) == history((r + aa) % K, 38):
        bad += 1
print("separation sample (300 random rank pairs, A<=a<14A): equal 38-histories found:", bad)
