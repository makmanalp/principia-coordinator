"""A(m) = longest word from -1 (first exponent >= 2) to 1 - 2^-m under 3x+1, by the greedy; prints m with A(m) >= 3."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as R
from greedy import words_to

a, b = int(sys.argv[1]), int(sys.argv[2])
for m in range(a, b + 1):
    ws = words_to(1 - R(1, 2 ** m), 3, 1)
    lens = [len(w) for w in ws]
    if lens:
        w = max(ws, key=len)
        print(m, lens, ','.join(map(str, w)) if len(w) < 60 else '...', flush=True)
