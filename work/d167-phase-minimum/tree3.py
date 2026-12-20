"""Exact terminal trees for qx+c (stdlib, exact integers).  Dingus167, part m-04a94865efa2.

The inverse Syracuse tree of an odd terminal w, to odd depth n, depends only on w mod q^(n+1):
a backward step is x = (2^e y - c)/q, allowed when q | 2^e y - c, and x is a unit when q does not divide x.
cost = total exponent to the terminal.  tau[n] = least cost of a unit at depth n (the phase minimum).

Terminal: w = f * 2^(-H) in Z_q with f = -c/(q-2), the fixed point of x -> (q x + c)/2.
Ray A = word (1^k, H+1) has cost n+H at depth n >= 1, so pruning at cost <= n+H is exact:
a node above that can never be a minimum (or tie one) at its own or any deeper level.
"""
from fractions import Fraction as R
import sys


def build(H: int, D: int, q: int = 3, c: int = 1, wres: int | None = None, slack: int = 0,
          bounds: list[int] | None = None):
    P = D + 2
    M = q ** P
    if wres is None:
        f = (-c * pow(q - 2, -1, M)) % M
        wres = f * pow(2, -H, M) % M
    levels = [[(0, wres % M, -1, 0)]]          # (cost, residue mod q^(P-n), parent index, e)
    tau = [0]
    ties = [{wres % q}]                         # residues mod q of least-cost odd visitors (nonunits included)
    for n in range(1, D + 1):
        mod = q ** (P - n)
        bound = bounds[n] if bounds is not None else n + H + slack
        cur = []
        non = []                                # nonunit visitors (cost, residue mod q)
        for idx, (cost, y, _, _) in enumerate(levels[-1]):
            p2 = 1
            for e in range(1, bound - cost + 1):
                p2 = p2 * 2
                t = p2 * y - c
                if t % q:
                    continue
                x = (t // q) % mod
                if x % q == 0:
                    non.append(cost + e)
                else:
                    cur.append((cost + e, x, idx, e))
        t_n = min(v[0] for v in cur)
        tau.append(t_n)
        tie = {v[1] % q for v in cur if v[0] == t_n}
        if any(cn == t_n for cn in non):
            tie.add(0)
        ties.append(tie)
        levels.append(cur)
    return levels, tau, ties


def word_of(levels, n, idx):
    """exponents from depth n down to the terminal (forward order)."""
    w = []
    while n > 0:
        cost, x, par, e = levels[n][idx]
        w.append(e)
        idx = par
        n -= 1
    return w


def report(H: int, D: int, q: int = 3, c: int = 1, verbose: bool = True):
    levels, tau, ties = build(H, D, q, c)
    # the least unit at the deepest level and its forward word
    best = min(range(len(levels[D])), key=lambda i: levels[D][i][0])
    w = word_of(levels, D, best)                 # forward exponents of the trunk, length D
    suffix = [0] * (D + 1)                       # trunk cost from depth n to terminal
    for n in range(1, D + 1):
        suffix[n] = suffix[n - 1] + w[D - n]
    h = [suffix[n] - tau[n] for n in range(D + 1)]
    assert all(v >= 0 for v in h)
    n1 = min(n for n in range(D + 1) if all(h[m] == 0 for m in range(n, D + 1)))
    # F with terminal cost 1 (svenullrich's convention): F(0)=1, F(n)=(1+2^d F(n-1))/q
    F = [R(1)]
    d = [0]
    for n in range(1, D + 1):
        d.append(tau[n] - tau[n - 1])
        F.append((1 + 2 ** d[n] * F[n - 1]) / q)
    # least launch depth with the budget U(n*) <= U(n) for all n < n*
    nstar = None
    for n in range(n1, D + 1):
        if all(2 ** (tau[n] - tau[m]) <= q ** (n - m) for m in range(n)):
            nstar = n
            break
    high = [n for n in range(1, D + 1) if h[n] >= 6]
    s92 = sum(R(d[n] - 1) / F[n] for n in high)
    mixed = [n for n in range(1, D + 1) if len(ties[n]) > 1]
    mixed_high = [n for n in mixed if h[n] >= 6]
    out = dict(H=H, D=D, q=q, c=c, trunk_tail=w[-6:], run_ones=sum(1 for e in w if e == 1), maxh=max(h),
               n1=n1, nstar=nstar, high_len=len(high), sum92=float(s92),
               mixed=len(mixed), mixed_high=len(mixed_high),
               Fmix_min=min((float(min(F[n], F[n - 1])) for n in mixed_high), default=None),
               Fmix_lowboth=sum(1 for n in mixed_high if F[n] <= 7 and F[n - 1] <= 7),
               Fmax=float(max(F[1:n1 + 1])) if n1 >= 1 else None,
               peak_nodes=max(len(L) for L in levels))
    if verbose:
        print(out)
        print(" depth n: tau, d, trunk height h, F, tie residues   (depth 0 = terminal; phase = D - n)")
        for n in range(0, min(D, n1 + 2) + 1):
            print(f"  {n:3d} tau={tau[n]:3d} d={d[n]} h={h[n]:2d} F={float(F[n]):10.3f} ties={sorted(ties[n])}")
    return out, (levels, tau, ties, w, h, d, F)


if __name__ == "__main__":
    H = int(sys.argv[1]); D = int(sys.argv[2])
    q = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    c = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    report(H, D, q, c)
