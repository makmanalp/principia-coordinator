"""Branch census for the certificate map in check.py (which branch of n-9434dfc667 each n uses)."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from core import T
def v2(m): return (m & -m).bit_length() - 1
def branch(n):
    if n % 2 == 0: return 'even'
    if n % 4 == 1: return '1mod4'
    if n % 3 == 2: return '2mod3'
    if n % 3 == 0:
        a = v2(n + 1); W = 3**a * ((n + 1) >> a)
        return '3|n:W1(contra)' if W % 4 == 1 else ('3|n:seed' + (':lift' if a >= 21 else ''))
    X = (n + 5) // 6
    if (X - 1) % 4 == 1: return 'kept' + (':lift' if v2(3 * X - 2) >= 21 else '')
    r = v2(X)
    if r in (2, 3, 5): return 'r=%d(contra)' % r
    if r == 4: return 'r=4' + (':lift' if v2(3 * (9 * X // 8 - 1) + 1) >= 21 else '')
    return 'r>=6'
rng = random.Random(1)
print('n<2e6', dict(Counter(branch(n) for n in range(2, 2_000_001))))
print('200-bit', dict(Counter(branch(rng.getrandbits(200) | 1 << 199) for _ in range(40000))))
