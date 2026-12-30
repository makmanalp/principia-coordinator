"""Search non-periodic two-block concatenations that satisfy a reflected Window(U,H,d,j) with j>=1 at every site."""
import os
import random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from win import window_tail
rng = random.Random(3)
found = []
blocks = []
for L1 in range(2, 9):
    for c1 in range(1, 4):
        for L2 in range(L1, 13):
            for c2 in range(1, 4):
                if (L1, c1) == (L2, c2):
                    continue
                A = [1] * (L1 - 1) + [1 + c1]
                B = [1] * (L2 - 1) + [1 + c2]
                blocks.append((A, B, (L1, c1, L2, c2)))
for A, B, tag in blocks:
    seqs = []
    for k in range(3):
        e = []
        for _ in range(120):
            e += A if rng.random() < 0.5 else B
        seqs.append(e)
    for U in range(1, 13):
        for H in range(1, 13):
            for d in range(0, 6):
                for j in range(1, 5):
                    if all(window_tail(e, U, H, d, j, 0)[0] for e in seqs):
                        mean = sum(seqs[0]) / len(seqs[0])
                        if mean < 1.58496:
                            found.append((tag, (U, H, d, j), round(mean, 4)))
print(len(found), "hits; first 10:")
for f in found[:10]:
    print(" blocks (L1,c1,L2,c2) =", f[0], " Window(U,H,d,j) =", f[1], " mean gap", f[2])
