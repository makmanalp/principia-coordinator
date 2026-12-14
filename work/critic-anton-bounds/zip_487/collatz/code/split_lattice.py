"""Exact checks for the split-lattice paper, using the standard library only.

This program checks finite algebra and branch identities. In particular the
finite tests cannot establish a uniform moment estimate or the Collatz bound.
"""
from fractions import Fraction as F
from math import gcd
from random import Random
import json

# E8 Cartan diagram with three arms of lengths 1, 2 and 4
PARENT = [-1, 0, 0, 2, 0, 4, 5, 6]


def energy(x):
    return sum(t * t for t in x) - sum(x[i] * x[PARENT[i]] for i in range(1, 8))


def pairing(x, y):
    return 2 * sum(a*b for a, b in zip(x, y)) - sum(
        x[i]*y[PARENT[i]] + y[i]*x[PARENT[i]] for i in range(1, 8)
    )


def gram_determinant():
    units = [tuple(int(i == j) for j in range(8)) for i in range(8)]
    g = [[F(pairing(x, y)) for x in units] for y in units]
    determinant = F(1)
    for i in range(8):
        assert g[i][i] > 0
        determinant *= g[i][i]
        for j in range(i + 1, 8):
            c = g[j][i] / g[i][i]
            g[j] = [a - c*b for a, b in zip(g[j], g[i])]
    assert determinant == 1
    return int(determinant)


def gauss_histogram(q, a, h):
    """Count a Q(v)-<h,v> mod q over all q^8 vectors by tree elimination."""
    b = [pairing(h, tuple(int(i == j) for j in range(8))) for i in range(8)]
    children = [[j for j in range(1, 8) if PARENT[j] == i] for i in range(8)]
    hist = {}
    for i in reversed(range(8)):
        for x in range(q):
            counts = [0]*q
            counts[(a*x*x - b[i]*x) % q] = 1
            for j in children[i]:
                child = [0]*q
                for y in range(q):
                    for t, n in enumerate(hist[j, y]):
                        child[(t - a*x*y) % q] += n
                new = [0]*q
                for r, n in enumerate(counts):
                    for s, m in enumerate(child):
                        new[(r+s) % q] += n*m
                counts = new
            hist[i, x] = counts
    return [sum(hist[0, x][i] for x in range(q)) for i in range(q)]


def gauss_tests(rng):
    count = vectors = 0
    for q in range(2, 12):
        for a in range(1, q):
            if gcd(a, q) != 1:
                continue
            base = gauss_histogram(q, a, (0,)*8)
            assert sum(base) == q**8
            # Check the squared magnitude by the exact autocorrelation.
            # For composite moduli the residual histogram need not be flat.
            corr = [sum(c * base[(i+t) % q] for i, c in enumerate(base)) for t in range(q)]
            corr[0] -= q**8
            # Multiply by (1 - ζ_q^(q/p)) for each prime p|q. This makes
            # every frequency other than the primitive ones vanish.
            for p in (2, 3, 5, 7, 11):
                if q % p == 0:
                    corr = [corr[i] - corr[(i-q//p) % q] for i in range(q)]
            assert not any(corr)
            for _ in range(3):
                h = tuple(rng.randrange(q) for _ in range(8))
                hv = gauss_histogram(q, a, h)
                b = pow(a, -1, q) * energy(h)
                assert hv == [base[(i+b) % q] for i in range(q)]
                count += 1
                vectors += q**8
    return dict(completions=count, vectors_in_histograms=vectors)


def Fsplit(v):
    return energy(v[:8]) - energy(v[8:])


def Bsplit(v, w):
    return pairing(v[:8], w[:8]) - pairing(v[8:], w[8:])


def u(z, data):
    q, v, m = data
    return q, tuple(a - q*b for a, b in zip(v, z)), m - Bsplit(z, v) + q*Fsplit(z)


def scale(s, data):
    q, v, m = data
    return F(q)/s, v, s*m


def form(data):
    q, v, m = data
    return Fsplit(v) - q*m


def lifts(rng):
    def vec(d):
        return tuple(rng.randint(-25, 25) for _ in range(d))
    null = general = 0
    for q in range(1, 129):
        s = 1 << (q.bit_length() - 1)
        for _ in range(4):
            h = vec(8)
            a = vec(8)
            j = tuple(-x + q*y for x, y in zip(h, a))
            v = h+j
            assert Fsplit(v) % q == 0
            m = Fsplit(v)//q
            z = tuple(F(x, 13) for x in vec(16))
            w = tuple(F(x, 7) for x in vec(16))
            for data in [(q, v, m), (q, vec(16), rng.randint(-100, 100))]:
                val = scale(s, u(z, data))
                assert form(val) == form(data)
                assert u(z, u(w, data)) == u(tuple(a+b for a, b in zip(z, w)), data)
                assert val == u(tuple(s*x for x in z), scale(s, data))
                general += 1
                if data[1] == v:
                    assert form(data) == 0
                    assert val[2] == F(s, q)*Fsplit(val[1])
                    null += 1
    return dict(lattice_identities=general, null_lifts=null)


def main():
    rng = Random(12907)
    t = dict(gram_determinant=gram_determinant())
    t.update(gauss_tests(rng))
    t.update(lifts(rng))
    t["power_limit"] = str((F(7, 2) - F(4, 8))/(2 - F(2, 8)))
    assert t["power_limit"] == '12/7'
    print(json.dumps(t, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
