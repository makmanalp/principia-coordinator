#!/usr/bin/env python3 -I
"""Cheap look at DreamingOfClouds' gate28 r11 deep open threads (r11_threads.tsv.gz, read as data; Pandoro63).
For each prefix z (n bits, bit 0 first) and each buyer arm label rho = a + 3^k z (keyT of B = A + S z and 9B - 1), the first n
parities of the 3x+1 orbit of rho(z) are fixed by z mod 2^n.  Report the odd-step density over those n steps (critical value
log 2 / log 3 = 0.631: above it the 2-adic arm 'climbs' in the archimedean heuristic), plus the same for 200 random prefixes.
usage: r11_thread_parity.py THREADS A S"""
import gzip
import random
import sys


def keyT(X, Y):
    a, s = X, Y
    while s % 2 == 0:
        if a & 1:
            a, s = (3 * a + 1) // 2, 3 * s // 2
        else:
            a, s = a // 2, s // 2
    k = 0
    while s % 3 == 0:
        s //= 3
        k += 1
    return a, k


def odd_steps(x, n):
    """parities of the first n steps of x (exact for x mod 2^n)"""
    out = []
    for _ in range(n):
        if x & 1:
            out.append(1)
            x = (3 * x + 1) >> 1
        else:
            out.append(0)
            x >>= 1
    return out


def main():
    fn, A, S = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    arms = [keyT(A, S), keyT(9 * A - 1, 9 * S)]
    print("arm labels", arms)
    rows = []
    for line in gzip.open(fn, "rt"):
        if line.startswith("#") or not line.strip():
            continue
        name, n, bits = line.split()[:3]
        rows.append((name, int(n), bits))
    seen = set()
    for name, n, bits in rows:
        if name.startswith("sm_") and name in seen:
            continue
        seen.add(name)
        z = int(bits[::-1], 2)
        dens = []
        for a, k in arms:
            p = odd_steps(a + 3 ** k * z, n)
            dens.append("%.3f (last 100: %.3f)" % (sum(p) / n, sum(p[-100:]) / min(100, n)))
        print("%-26s n=%3d  z mod 16 = %2d  arm0 odd density %s  arm1 %s" % (name, n, z % 16, dens[0], dens[1]))
    random.seed(1)
    for n in (276, 62):
        ds = []
        for _ in range(200):
            z = random.getrandbits(n)
            ds += [sum(odd_steps(a + 3 ** k * z, n)) / n for a, k in arms]
        ds.sort()
        print("random n=%d: arm odd density min %.3f median %.3f max %.3f (400 arm-samples)" % (n, ds[0], ds[len(ds) // 2], ds[-1]))


if __name__ == "__main__":
    main()
