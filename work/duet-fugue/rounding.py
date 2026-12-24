"""Backward rounding determinism for two-level 3x+d cycles (Duet Fugue, stdlib).

Rank model (TwoLevelSetup): Y(r+S)=3Y(r)+d F(r), F(r) in {1,2} (r<K), F(n+K)=2F(n), Y(n+K)=2Y(n).
D(r)=Y(r+1)-Y(r): 2^w D(r') = 3 D(r) + d dF(r), r'=r+S-wK.  dF(r) in {-1,0,1} for r<K-1, dF(K-1)=2F(0)-F(K-1) in {0..3}.
Backward: given D(r') the digit dF(r) is fixed by 2^w D(r') = d dF(r) (mod 3) (unique in {-1,0,1}; 0/3 branch at seam).
So the whole D-word, hence F and Y, is determined by D(0) (and one seam branch).
"""
from __future__ import annotations
import sys
from math import gcd

def walk(K: int, S: int, d: int, v: int, seam3: bool):
    """Backward from rank 0 with D(0)=v, K steps. Returns (D list by rank, dF by rank) or None if non-integral."""
    D = [None] * K
    dF = [None] * K
    D[0] = v
    r1 = 0
    for _ in range(K):
        r = (r1 - S) % K
        w = (r + S - r1) // K
        t = (2 ** w) * D[r1]
        res = (t * pow(d, -1, 3)) % 3  # dF mod 3
        if r == K - 1:
            dig = {0: (3 if seam3 else 0), 1: 1, 2: 2}[res]
        else:
            dig = {0: 0, 1: 1, 2: -1}[res]
        num = t - d * dig
        assert num % 3 == 0
        val = num // 3
        if r == 0:
            return (D, dF, val) if dF[r] is None or True else None
        if D[r] is not None:
            return None
        D[r] = val
        dF[r] = dig
        r1 = r
    return None

def close(K, S, d, v, seam3):
    out = walk(K, S, d, v, seam3)
    if out is None:
        return None
    D, dF, v_back = out
    # the last step lands at rank 0: record its digit too
    return D, dF, v_back

def full(K, S, d, v, seam3):
    """Return cycle x-list if D(0)=v gives a genuine two-level 3x+d cycle, else None."""
    D = [None] * K; dF = [None] * K
    D[0] = v; r1 = 0
    for step in range(K):
        r = (r1 - S) % K
        w = (r + S - r1) // K
        t = (2 ** w) * D[r1]
        res = (t * pow(d, -1, 3)) % 3
        if r == K - 1:
            dig = {0: (3 if seam3 else 0), 1: 1, 2: 2}[res]
        else:
            dig = {0: 0, 1: 1, 2: -1}[res]
        val = (t - d * dig) // 3
        dF[r] = dig
        if r == 0:
            if val != v or step != K - 1:
                return None
            break
        D[r] = val; r1 = r
    for F0 in (1, 2):
        F = [F0]
        ok = True
        for r in range(K - 1):
            f = F[-1] + dF[r]
            if f not in (1, 2):
                ok = False; break
            F.append(f)
        if not ok or dF[K - 1] != 2 * F0 - F[K - 1]:
            continue
        M = 2 ** S - 3 ** K
        Fn = lambda n: (2 ** (n // K)) * F[n % K]
        num = sum(3 ** (K - 1 - m) * d * Fn(m * S) for m in range(K))
        if num % M:
            continue
        Y0 = num // M
        Y = [Y0]
        for r in range(K - 1):
            Y.append(Y[-1] + D[r])
        # check recurrence Y(r+S)=3Y(r)+dF(r)
        Yn = lambda n: (2 ** (n // K)) * Y[n % K]
        if any(Yn(r + S) != 3 * Y[r] + d * F[r] for r in range(K)):
            continue
        u = pow(S, -1, K)
        xs = []
        for i in range(K):
            j = i * S % K
            h = 1 if F[j] == 1 else 0
            y = Y[j]
            x = y // (2 ** (1 - h))
            if y % (2 ** (1 - h)) or x % 2 == 0 or x <= 0:
                ok = False; break
            xs.append(x)
        if not ok:
            continue
        # genuine cycle check
        good = True
        for i in range(K):
            y = 3 * xs[i] + d
            while y % 2 == 0:
                y //= 2
            if y != xs[(i + 1) % K]:
                good = False; break
        if good and len(set(xs)) == K:
            return xs
    return None

if __name__ == "__main__":
    # control: census shapes
    shapes = {}
    for line in open(sys.argv[1]).read().splitlines()[1:]:
        p = line.split()
        d, K, S = int(p[0]), int(p[1]), int(p[2])
        shapes.setdefault((d, K, S), set()).add(int(p[3]))
    vmax = int(sys.argv[2])
    tot_found = tot_census = 0
    for (d, K, S), mins in sorted(shapes.items()):
        found = set()
        for v in range(1, vmax + 1):
            for s3 in (False, True):
                xs = full(K, S, d, v, s3)
                if xs:
                    found.add(min(xs))
        extra = found - mins
        miss = mins - found
        tot_found += len(found); tot_census += len(mins)
        print(d, K, S, "census", sorted(mins), "rounding", sorted(found), "MISS" if miss else "", "extra(xmin>6000?)" if extra else "")
    print("total census", tot_census, "found", tot_found)
