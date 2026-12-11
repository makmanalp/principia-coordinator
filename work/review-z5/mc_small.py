"""Zabaione5: small Monte Carlo of the non-merged share from gap two (0,-2), t = 100, 300, 1000."""
import random
from fractions import Fraction as F
from pair import step
rnd = random.Random(11); S = 2000; marks = (100, 300, 1000); open_at = {m: 0 for m in marks}
for _ in range(S):
    k, r = 0, F(-2)
    for t in range(1, 1001):
        k, r = step(k, r, rnd.getrandbits(1))
        if k == 0 and r == 0: break
        if t in open_at: open_at[t] += 1
print({m: round(open_at[m]/S, 3) for m in marks}, "samples", S)
