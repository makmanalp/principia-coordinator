"""Pandoro353: CONTROLS row 40 for the part 30 window test: balanced (one-level) words."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import gcd
from small import test_word, cycle_N

for S, K in [(485, 306), (65, 41), (27, 17), (46, 29)]:
    b = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
    e, h = b[:], [0] * K
    Delta = 2**S - 3**K
    N = cycle_N(e, K)
    d0 = Delta // gcd(N[0], Delta)
    okW, D, nW = test_word(S, K, e, h, b, d0)
    ok1, _, n1 = test_word(S, K, e, h, b, 1)
    print(f"({S},{K}) own world d0 = {'Delta' if d0 == Delta else d0} (log2 d0={d0.bit_length()}): "
          f"pass={okW} n={nW};  d=1 reading: pass={ok1} n={n1}")
