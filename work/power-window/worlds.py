#!/usr/bin/env python3 -I
"""Dingus48: world check of the reduction Q(B(v_k)) <=> '3^(k-2)-1 reaches 1'. Stdlib, exact integers.
World d (odd, coprime to 3 here): T_d(n) = n/2 | (3n+d)/2, caller arms n and 9n - d.
(1) the family exists in world d: n = d*A + S*j with T_d^32(n) = d*A0 + 3^36 j and T_d^32(9n-d) = d*A1 + 3^34 j;
    at j = (2^k - d*A1)/3^34 the upper section is 2^k and the lower is 9*2^k - 16 d -> 9*2^(k-4) - d = T_d^2(2^(k-2) - d),
    and T_d^m(2^m - d) = 3^m - d.  So Q_d(n_k) <=> fate_d(2^(k-2) - d) = fate_d(1).
(2) fate table of 2^m - d for m <= M."""
import sys
A = 126768278387294290; S = 2 ** 32 * 3 ** 16; A0 = 102914323942373318; A1 = 11434924882485926
K0 = 4660752673333329; M34 = 3 ** 34
MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1000

def mk(d):
    def T(n):
        return n // 2 if n % 2 == 0 else (3 * n + d) // 2
    return T

def dlog(target):
    """k mod 2*3^33 with 2^k = target mod 3^34 (lift level by level; 2 is a primitive root)."""
    k = next(x for x in range(6) if pow(2, x, 9) == target % 9)
    for lev in range(3, 35):
        per = 2 * 3 ** (lev - 2)
        c = [k + t * per for t in range(3) if pow(2, k + t * per, 3 ** lev) == target % 3 ** lev]
        assert len(c) == 1
        k = c[0]
    return k

LIM = 1 << 20
for d in (1, -1, 5):
    T = mk(d)
    # (1) sections, pointwise in the world
    for j in (0, 1, 2, 7, 12345, -3):
        x, y = d * A + S * j, 9 * (d * A + S * j) - d
        for _ in range(32):
            x, y = T(x), T(y)
        assert x == d * A0 + 3 ** 36 * j and y == d * A1 + 3 ** 34 * j
    for m in range(1, 80):
        x = 2 ** m - d
        for _ in range(m):
            x = T(x)
        assert x == 3 ** m - d
        if m >= 5:
            low = 9 * 2 ** (m + 2) - 16 * d
            for _ in range(4):
                low = T(low)
            assert low == T(T(2 ** m - d))
    kd = dlog(d * A1)
    assert pow(2, kd, M34) == (d * A1) % M34
    print("world %+d: family n_k = %d*A + S*j, j = (2^k - (%d)*A1)/3^34, k = %d mod 2*3^33 (k odd: %s); thread limit j/d -> -A1/3^34 (the same t0)"
          % (d, d, d, kd, kd % 2 == 1))
    # (2) fates: label = element of least absolute value on the cycle entered
    small = {}
    def fate(n):
        path = []
        while True:
            if abs(n) < LIM:
                if n in small:
                    f = small[n]; break
                path.append(n)
                if len(path) > 1 and n in seen_local:
                    i = path.index(n)
                    f = min(path[i:-1], key=abs); break
                seen_local.add(n)
            n = T(n)
        for p in path:
            small[p] = f
        return f
    seen_local = set()
    f1 = fate(1)
    fs = {}
    seq = []
    for m in range(4, MMAX + 1):
        seen_local = set()
        f = fate(2 ** m - d)
        seq.append(f); fs[f] = fs.get(f, 0) + 1
    odd = [seq[i] for i in range(len(seq)) if (i + 4) % 2 == 1]
    print("  fate of 1: cycle %d; fates of 2^m - (%d), m = 4..%d: %s" % (f1, d, MMAX, sorted(fs.items(), key=lambda t: -t[1])))
    print("  m odd only (the family has k odd, m = k-2 odd): %s" % sorted({f: odd.count(f) for f in set(odd)}.items(), key=lambda t: -t[1]))
    bad = [m for m in range(4, MMAX + 1) if seq[m - 4] != f1]
    print("  Q_d false (fate differs from that of 1) at %d of %d exponents; first: %s" % (len(bad), len(seq), bad[:12]))
    # adjacency: fate(m) = fate(m+1) for which parity of m
    for par in (0, 1):
        agree = sum(1 for m in range(4, MMAX) if m % 2 == par and seq[m - 4] == seq[m - 3])
        tot = sum(1 for m in range(4, MMAX) if m % 2 == par)
        print("  fate(m) = fate(m+1) for m = %d mod 2: %d of %d" % (par, agree, tot))
    # eventual periodicity of the fate sequence in m, periods up to 300, on the second half
    half = seq[len(seq) // 2:]
    per = [p for p in range(1, len(half) // 4 + 1) if all(half[i] == half[i + p] for i in range(len(half) - p))]
    print("  periods p <= %d of the fate sequence on m in (%d, %d]: %s" % (len(half) // 4, 4 + len(seq) // 2, MMAX, per[:5] if per else "none"))
