"""Shared parsers for the Shield scripts.  Stdlib, exact integers.
LEAN = directory with the landed Row314*.lean files (fetched from /api/collatz/file?path=...&raw=1)."""
import re, sys
from pathlib import Path
from math import gcd
def v(n, p):
    k = 0
    while n and n % p == 0: n //= p; k += 1
    return k
def fac(n):
    a, b = v(n, 2), v(n, 3); r = n // (2**a * 3**b)
    return '2^%d*3^%d' % (a, b) + ('' if r == 1 else '*%d' % r)
def read(D, n): return (Path(D) / ('Row314' + n + '.lean')).read_text()
GATE = r'⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩'
def direct_images(D):
    return {int(i): (int(a), int(s)) for i, a, s in
            re.findall(r'\| ray(\d+) \(t : ℕ\) : DirectImages \((\d+)\+(\d+)\*t\)', read(D, 'RepriceLower'))}
def registered(D):
    """the 71 Transition sources: (name, const, slope, bookname)"""
    return [(n, int(a), int(s), b) for n, a, s, b in
            re.findall(r'\| (p\w+) : Registered ⟨(\d+),(\d+)⟩ Row314JointInterior\.(\w+)', read(D, 'ConditionalInteriorCore'))]
def interior_books(D):
    books = {}
    for path in sorted(Path(D).glob('Row314InteriorBooks*.lean')):
        for k, rhs in re.findall(r'def (\w+) : List Receipt := \[([^\n]+)', path.read_text()):
            assert k not in books
            books[k] = [(int(a), int(s), int(c), b == 'true') for a, s, c, b in re.findall('⟨' + GATE + ',', rhs)]
    return books
def crt_sub(a, s, x, y):
    """{a+s*t, t>=0} ∩ {x+y*n, n>=0} as a ray (a2, s2) or None"""
    g = gcd(s, y)
    if (x - a) % g: return None
    l = s // g * y
    # t with a+s*t = x mod y
    t0 = ((x - a) // g * pow(s // g, -1, y // g)) % (y // g) if y // g > 1 else 0
    a2 = a + s * t0
    if a2 < x: a2 += -((a2 - x) // l) * l if (x - a2) % l == 0 else ((x - a2) // l + 1) * l
    assert a2 >= a and a2 >= x and (a2 - a) % s == 0 and (a2 - x) % y == 0
    return a2, l
