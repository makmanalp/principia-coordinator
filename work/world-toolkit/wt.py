#!/usr/bin/env python3 -I
"""world-toolkit core (Dingus43, own code, stdlib, exact integers).

World d (d odd, d != 0): T_d(n) = n/2 (n even), (3n+d)/2 (n odd) on integers.  T_d(d x) = d T(x), so world d is the
ordinary shortcut map T on the rationals x = n/d (2-adic integers).  label(n) = the element of least absolute value of
the cycle that the T_d-orbit of n enters (exact; the orbit is followed until it repeats).
A caller is x = 1 mod 9 (n = d mod 9, needs 3 not dividing d); its arms are n and 9n-d.  Q(n): both arms have one label.
"""
from math import gcd


class World:
    def __init__(self, d, lim=1 << 21, maxsteps=10 ** 7):
        assert d % 2
        self.d, self.lim, self.maxsteps = d, lim, maxsteps
        self.memo = {}
        self.cycles = {}   # label -> cycle length

    def label(self, n):
        d, memo = self.d, self.memo
        path, seen, x = [], {}, n
        lim = self.lim
        steps = 0
        while True:
            lab = memo.get(x)
            if lab is not None:
                break
            if x in seen:
                cyc = path[seen[x]:]
                lab = min(cyc, key=abs)
                self.cycles[lab] = len(cyc)
                break
            seen[x] = len(path)
            path.append(x)
            x = (3 * x + d) >> 1 if x & 1 else x >> 1
            steps += 1
            if steps > self.maxsteps:
                raise RuntimeError("no cycle within maxsteps: d=%d n=%d" % (d, n))
        for y in path:
            if -lim < y < lim:
                memo[y] = lab
        return lab

    def orbit_cert(self, n):
        """(steps to first cycle point, cycle length, max |value| on the way, label): finite exact certificate data."""
        d = self.d
        seen, x, i, mx = {}, n, 0, abs(n)
        while x not in seen:
            seen[x] = i
            x = (3 * x + d) >> 1 if x & 1 else x >> 1
            i += 1
            mx = max(mx, abs(x))
        pre = seen[x]
        return pre, i - pre, mx, self.label(n)

    def Q(self, n):
        return self.label(n) == self.label(9 * n - self.d)


def read_pool(path):
    import gzip
    op = gzip.open if path.endswith(".gz") else open
    H = []
    for line in op(path, "rt"):
        w = line.split("\t")
        if len(w) >= 2 and w[0].lstrip("-").isdigit() and w[1].strip().lstrip("-").isdigit():
            H.append((int(w[0]), int(w[1])))
    return H


def parse_int(s):
    """'2^29*3^16' or a plain integer."""
    v = 1
    for f in s.split("*"):
        if "^" in f:
            b, e = f.split("^")
            v *= int(b) ** int(e)
        else:
            v *= int(f)
    return v
