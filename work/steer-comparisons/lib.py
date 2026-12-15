"""Exact-integer helpers for affine Collatz comparisons (stdlib only).
A form is (a, b) meaning n -> a*n + b, n >= 0.  World d: T_d(x) = x/2 (x even), (3x+d)/2 (x odd)."""
from fractions import Fraction

def T(x, d=1):
    return x // 2 if x % 2 == 0 else (3 * x + d) // 2

def forced(form, d=1, maxsteps=None):
    """All forced forward images of a*n+b: [(a_i, b_i)] for i = 0..v2(a) (or maxsteps)."""
    a, b = form
    out = [(a, b)]
    while a % 2 == 0 and (maxsteps is None or len(out) <= maxsteps):
        if b % 2 == 0:
            a, b = a // 2, b // 2
        else:
            a, b = 3 * a // 2, (3 * b + d) // 2
        out.append((a, b))
    return out

def sub(form, K, r):
    a, b = form
    return (a << K, a * r + b)

def merge(f, g, d=1):
    """(i, j) with T^i f = T^j g as affine identities (forced steps), or None."""
    F = {x: i for i, x in enumerate(forced(f, d))}
    for j, x in enumerate(forced(g, d)):
        if x in F:
            return (F[x], j)
    return None

def free_fraction(f, g, K, d=1):
    """Fraction of classes n = r mod 2^K on which the forced chains of f and g meet (tree search)."""
    def rec(f, g, k):
        if merge(f, g, d):
            return Fraction(1)
        if k == 0:
            return Fraction(0)
        return (rec(sub(f, 1, 0), sub(g, 1, 0), k - 1) + rec(sub(f, 1, 1), sub(g, 1, 1), k - 1)) / 2
    return rec(f, g, K)

def smooth23(q):
    """q = Fraction; return (u, v) with q = 2^u 3^v or None."""
    n, m = q.numerator, q.denominator
    u = v = 0
    for p in (2, 3):
        e = 0
        while n % p == 0: n //= p; e += 1
        while m % p == 0: m //= p; e -= 1
        if p == 2: u = e
        else: v = e
    return (u, v) if n == 1 and m == 1 else None

def odd_form(form, d=1):
    return forced(form, d)[-1]

def ctype(f, g, d=1):
    """Normal type of a commensurable pair after pushing both to odd coefficient:
    returns (k, e, mu, rho, swapped): the pair is (y, 3^k y + e) with y = mu*n + rho  (e may be a Fraction
    when the base progression does not absorb the 3-power; then the type is reported on the form level)."""
    fo, go = odd_form(f, d), odd_form(g, d)
    (a, b), (c, dd) = fo, go
    sw = False
    if a > c:
        (a, b), (c, dd), sw = (c, dd), (a, b), True
    q = Fraction(c, a)
    s = smooth23(q)
    if s is None or s[0] != 0:
        return None
    k = s[1]
    e = Fraction(dd) - q * b       # z = 3^k y + e with y = a n + b
    return (k, e, a, b, sw)

def adj_lift(f, g, imax=48):
    """Find m(n) = A n + B with T^i(m) = f and T^j(m+1) = g (or the roles of f, g swapped), forced steps.
    Tries m = 2^i f - 1, 2^i f (and same with g).  Returns dict or None."""
    for (x, y, sw) in ((f, g, False), (g, f, True)):
        for i in range(0, imax):
            for delta in (0, -1):
                m = (x[0] << i, (x[1] << i) + delta)      # delta=0: m = 2^i x, partner m+1 ; delta=-1: m+1 = 2^i x
                partner = (m[0], m[1] + 1) if delta == 0 else m
                ch = forced(partner)
                if y in ch:
                    j = ch.index(y)
                    return dict(m=m, i_first=(i if delta == 0 else j), i_second=(j if delta == 0 else i),
                                first=('f' if (delta == 0) != sw else 'g'), swapped=sw, delta=delta)
    return None

class World:
    """Labels 'reaches the cycle of 1' in world d, or a planted label in world 1."""
    def __init__(self, d=1, avoid=None, cap=200000):
        self.d, self.avoid, self.memo, self.cap = d, avoid, {}, cap
    def P(self, x):
        d, memo = self.d, self.memo
        path, seen = [], set()
        y = x
        while y not in memo:
            if self.avoid is not None and y == self.avoid:
                val = False; break
            if y in seen:                       # closed a cycle
                cyc = path[path.index(y):]
                val = 1 in cyc; break
            if len(path) > self.cap:
                raise RuntimeError('cap %d' % x)
            seen.add(y); path.append(y)
            y = T(y, d)
        else:
            val = memo[y]
        for z in path:
            memo[z] = val
        if self.avoid is not None and x == self.avoid:
            memo[x] = False
        return memo.get(x, val)
