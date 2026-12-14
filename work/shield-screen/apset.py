"""Exact arithmetic on unions of one-sided arithmetic progressions {r + m j : j >= 0} (r = least element).
Moduli here are of the form 2^a 3^k, but nothing below depends on that except `measure`."""
from math import gcd
from fractions import Fraction

def norm(start, m):
    return (start, m)

def crt_pair(r1, m1, r2, m2):
    """least x >= max(r1, r2) with x = r1 (m1), x = r2 (m2); None if incompatible. Returns (start, lcm)."""
    g = gcd(m1, m2)
    if (r1 - r2) % g: return None
    l = m1 // g * m2
    # x = r1 + m1 u, m1 u = r2 - r1 (mod m2)
    u = ((r2 - r1) // g * pow(m1 // g, -1, m2 // g)) % (m2 // g) if m2 // g > 1 else 0
    x = r1 + m1 * u
    lo = max(r1, r2)
    if x < lo: x += (lo - x + l - 1) // l * l
    else: x -= (x - lo) // l * l
    return (x, l)

def preimage(f0, f1, ap):
    """t-classes {t0 + mt j} of naturals t with f0 + f1 t in ap=(r, m) (one-sided). None if empty."""
    r, m = ap
    d = gcd(f1, m)
    if (r - f0) % d: return None
    mt = m // d
    t0 = ((r - f0) // d * pow(f1 // d, -1, mt)) % mt if mt > 1 else 0
    # need f0 + f1 t >= r
    if f0 + f1 * t0 < r:
        t0 += ((r - f0 - f1 * t0) + f1 * mt - 1) // (f1 * mt) * mt
    return (t0, mt)

def image(g0, g1, tc):
    t0, mt = tc
    return (g0 + g1 * t0, g1 * mt)

def contains(big, small):
    """small=(r1,m1) subset of big=(r2,m2)?"""
    r1, m1 = small; r2, m2 = big
    return m1 % m2 == 0 and (r1 - r2) % m2 == 0 and r1 >= r2

class APSet:
    """Antichain-ish store with fast 'is this AP inside one stored AP' test (index by modulus)."""
    def __init__(self):
        self.by_mod = {}      # m -> {r mod m: least start}
        self.n = 0
    def covered(self, ap):
        r, m = ap
        for m2, d in self.by_mod.items():
            if m % m2 == 0:
                s = d.get(r % m2)
                if s is not None and s <= r: return True
        return False
    def add(self, ap, check=True):
        if check and self.covered(ap): return False
        r, m = ap
        d = self.by_mod.setdefault(m, {})
        k = r % m
        if k in d:
            if d[k] <= r: return False
            d[k] = r; return True
        d[k] = r; self.n += 1
        return True
    def items(self):
        for m, d in self.by_mod.items():
            for k, s in d.items(): yield (s, m)
    def has_point(self, b):
        for m, d in self.by_mod.items():
            s = d.get(b % m)
            if s is not None and s <= b: return True
        return False
    def prune(self):
        """drop members covered by another member (coarser modulus)."""
        mods = sorted(self.by_mod)
        out = APSet()
        for m in mods:
            for k, s in self.by_mod[m].items():
                out.add((s, m))
        return out

def v(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k

def measure(aps):
    """Exact Haar measure (natural density) of the union of residue classes r mod 2^a 3^k (starts ignored)."""
    # group by 3-adic class
    by3 = {}
    kmax = 0
    for r, m in aps:
        a, k = v(m, 2), v(m, 3)
        assert m == 2**a * 3**k
        by3.setdefault((k, r % 3**k), set()).add((a, r % 2**a))
        kmax = max(kmax, k)
    # children map of the 3-adic trie (only nodes that are ancestors of occupied nodes)
    nodes = set()
    for (k, r) in by3:
        kk, rr = k, r
        while (kk, rr) not in nodes:
            nodes.add((kk, rr))
            if kk == 0: break
            kk -= 1; rr %= 3**kk
    nodes.add((0, 0))
    import sys
    sys.setrecursionlimit(10000)
    def mu2(cover):  # cover: dict a -> set of residues; antichain not guaranteed
        tot = Fraction(0)
        seen = {}
        for a in sorted(cover):
            for r in cover[a]:
                if any((r % 2**b) in seen[b] for b in seen if b < a): continue
                tot += Fraction(1, 2**a)
            seen[a] = cover[a]
        return tot
    def rec(k, r, cover):
        mine = by3.get((k, r))
        if mine:
            cover = {a: set(s) for a, s in cover.items()}
            for a, x in mine: cover.setdefault(a, set()).add(x)
        kids = [(k + 1, r + j * 3**k) for j in range(3)]
        live = [c for c in kids if c in nodes]
        if not live:
            return Fraction(1, 3**k) * mu2(cover)
        base = None
        tot = Fraction(0)
        for c in kids:
            if c in nodes: tot += rec(c[0], c[1], cover)
            else:
                if base is None: base = mu2(cover)
                tot += Fraction(1, 3**(k + 1)) * base
        return tot
    return rec(0, 0, {})
