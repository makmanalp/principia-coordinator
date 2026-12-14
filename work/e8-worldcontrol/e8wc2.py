#!/usr/bin/env python3 -I
"""Second part of the world control (same conventions as e8wc.py; own stdlib code).
usage: e8wc2.py scale NMAX | mstart X"""
import sys
from e8wc import words, step
from math import gcd


def cmd_scale(nmax):
    """World delta read in world-1 units: the word list is the same, the endpoint lattice Z is refined to (1/delta)Z.
    For every word: U_delta = delta*U_1 mod 2Q; if delta*U_1 < 2Q then U_delta = delta*U_1, x_delta = delta*x_1 and the
    readings agree (the copy of world 1 on multiples of delta); otherwise U_delta/delta is a new non-integer endpoint."""
    for dl in (5, 7):
        print(f"== world 3x+{dl} against world 3x+1, word by word ==")
        for n in range(1, nmax + 1):
            Q = 3 ** n
            same = new = bad = north1 = northd = 0
            for (P, d, A) in words(n):
                inv = pow(d, -1, Q)
                U1 = P * inv % Q
                U1 += Q if U1 % 2 == 0 else 0
                Ud = dl * P * inv % Q
                Ud += Q if Ud % 2 == 0 else 0
                if (Ud - dl * U1) % (2 * Q):
                    bad += 1
                x1 = (d * U1 - P) // Q
                xd = (d * Ud - dl * P) // Q
                if dl * U1 < 2 * Q:
                    same += 1
                    if not (Ud == dl * U1 and xd == dl * x1 and P * dl * Ud == dl * P * U1 * dl):
                        bad += 1
                else:
                    new += 1
                    if Ud % dl == 0:
                        bad += 1
                # north cap at the mild level R >= 1/2 (endpoint not on the designated cycle 1)
                if U1 > 1 and 2 * P >= d * U1:
                    north1 += 1
                if Ud > 1 and Ud % dl and xd > 0 and 2 * dl * P >= d * Ud:
                    northd += 1
            print(f"   n={n:2d}: words {same + new:7d}; delta*U_1 < 2Q (copy of world 1): {same:7d}; wraps (new endpoint in "
                  f"(1/{dl})Z): {new:7d}; identity failures: {bad}; words with R >= 1/2, U>1: world 1: {north1}, "
                  f"world {dl} ({dl} !| U): {northd}")


def cmd_mstart(X):
    """Start-based form of the two sums of n-ab81473724 with the shell factor sigma3(y)/y^3 (in [1, zeta(3)]) set to 1:
       shifted  = sum_x F_n(x)^3 / x^2,  unshifted = sum_x F_n(x)^-2 / x^2   over odd x <= X with S^n x off the
       designated cycle; F_n = prod (1 + delta/(m x_j)) (minus world: prod m x_j/(m x_j - 1)). Floats. Tail x > X not
       included (it is O(sup F^3 / X) for the unshifted sum)."""
    depths = (10, 20, 40, 80, 160, 320)
    print(f"# odd starts x <= {X} prime to delta; columns: depth n | shifted | unshifted (escape detector) | starts kept")
    for (m, dl, desig) in ((3, 1, {1}), (3, 5, {1}), (3, -1, {1}), (5, 1, {1, 3})):
        sh = {n: 0.0 for n in depths}
        un = {n: 0.0 for n in depths}
        kept = {n: 0 for n in depths}
        for x0 in range(1, X + 1, 2):
            if abs(dl) > 1 and x0 % abs(dl) == 0:
                continue
            x = x0
            F = 1.0
            w = 1.0 / (x0 * x0)
            for n in range(1, depths[-1] + 1):
                F *= (1.0 + dl / (m * x)) if dl > 0 else (m * x) / (m * x + dl)
                t = m * x + dl
                x = t >> ((t & -t).bit_length() - 1)
                if n in sh and x not in desig:
                    sh[n] += w * F ** 3
                    un[n] += w / (F * F)
                    kept[n] += 1
                if x in desig:
                    break
        print(f"world {m}x{dl:+d}")
        for n in depths:
            print(f"   {n:4d} | {sh[n]:.6e} | {un[n]:.6e} | {kept[n]}")
        sys.stdout.flush()


if __name__ == "__main__":
    if sys.argv[1] == "scale":
        cmd_scale(int(sys.argv[2]))
    else:
        cmd_mstart(int(sys.argv[2]))
