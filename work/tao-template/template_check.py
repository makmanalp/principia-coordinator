#!/usr/bin/env python3 -I
"""Tao-template hypothesis checker (stdlib only).  Dingus45, 13 Dec 2026.

A map of class X(p, Q): T(N) = (q_j N + r_j)/p for N = j mod p*Q, gcd(p,Q)=1, gcd(q_j,p)=1.
For each test map we compute
  (B) the state chain on Z/Q driven by uniform p-adic digits, its stationary law pi, and the
      drift  lambda = sum_s pi(s) (1/p) sum_c log(q_(c,s)/p)      (exact pi, float lambda);
      the entropy/Lyapunov ratio  log p / (lambda + log p)  (>1 iff negative drift);
  (C) the offset ("Syracuse") measure nu_M = stationary law of the same chain on Z/M, and Tao's
      fine-scale oscillation  Osc(M'|M) = sum_Y | nu_M(Y) - (M'/M) nu_M'(Y mod M') |;
  (E) experiment: share of N in a window whose orbit dips below a fixed bound, and basin shares.
Everything here is Computed (exact rationals for pi; floats for nu), nothing is Lean-checked.
"""
import sys, math
from fractions import Fraction as Fr

def mk(p, Q, f):
    """f(j) -> (q, r) for j in range(p*Q)."""
    tab = [f(j) for j in range(p * Q)]
    for j, (q, r) in enumerate(tab):
        assert (q * j + r) % p == 0 and math.gcd(q, p) == 1, (j, q, r)
    return p, Q, tab

MAPS = {
    "3x+1": mk(2, 1, lambda j: (1, 0) if j % 2 == 0 else (3, 1)),
    "3x-1": mk(2, 1, lambda j: (1, 0) if j % 2 == 0 else (3, -1)),
    "3x+5": mk(2, 1, lambda j: (1, 0) if j % 2 == 0 else (3, 5)),
    "5x+1": mk(2, 1, lambda j: (1, 0) if j % 2 == 0 else (5, 1)),
    "GGM p=3,q=4": mk(3, 1, lambda j: (1, 0) if j % 3 == 0 else (4, (-4 * j) % 3)),
    "GGM p=3,q=7": mk(3, 1, lambda j: (1, 0) if j % 3 == 0 else (7, (-7 * j) % 3)),
    "MW (1,5,7)/3?": mk(3, 1, lambda j: [(1, 0), (5, 1), (7, 1)][j % 3]),   # 5*1+1=6, 7*2+1=15
    "MW (1,2,7)/3": mk(3, 1, lambda j: [(1, 0), (2, 1), (7, 1)][j % 3]),   # 2*1+1=3, 7*2+1=15
    "Ouroboros": mk(2, 5, lambda j: (1, 0) if j % 2 == 0 else (j, 1)),
}

def step(m, N):
    p, Q, tab = m
    q, r = tab[N % (p * Q)]
    return (q * N + r) // p

def crt_index(p, Q, c, s):
    for j in range(p * Q):
        if j % p == c and j % Q == s:
            return j

def chain(m, M):
    """transition lists on Z/M (Q | M, gcd(M,p)=1): x -> [(q x + r)/p mod M for each digit c]."""
    p, Q, tab = m
    inv = pow(p, -1, M) if M > 1 else 0
    idx = [[crt_index(p, Q, c, s) for s in range(Q)] for c in range(p)]
    out = []
    for x in range(M):
        row = []
        for c in range(p):
            q, r = tab[idx[c][x % Q]]
            row.append(((q * x + r) * inv) % M if M > 1 else 0)
        out.append(row)
    return out

def stationary_exact(m):
    p, Q, tab = m
    tr = chain(m, Q)
    # power iterate exactly then solve by Gauss on (P^T - I) with normalisation
    A = [[Fr(0)] * Q for _ in range(Q)]
    for x in range(Q):
        for y in tr[x]:
            A[y][x] += Fr(1, p)
    for i in range(Q):
        A[i][i] -= 1
    A[-1] = [Fr(1)] * Q
    b = [Fr(0)] * (Q - 1) + [Fr(1)]
    n = Q
    for i in range(n):
        piv = next(k for k in range(i, n) if A[k][i] != 0)
        A[i], A[piv] = A[piv], A[i]; b[i], b[piv] = b[piv], b[i]
        for k in range(n):
            if k != i and A[k][i] != 0:
                f = A[k][i] / A[i][i]
                A[k] = [a - f * c for a, c in zip(A[k], A[i])]
                b[k] -= f * b[i]
    return [b[i] / A[i][i] for i in range(n)]

def drift(m):
    p, Q, tab = m
    pi = stationary_exact(m)
    lam = 0.0
    for s in range(Q):
        for c in range(p):
            q, _ = tab[crt_index(p, Q, c, s)]
            lam += float(pi[s]) / p * math.log(q / p)
    return pi, lam

def nu(m, M, iters):
    p = m[0]
    tr = chain(m, M)
    v = [1.0 / M] * M
    for _ in range(iters):
        w = [0.0] * M
        for x in range(M):
            vx = v[x] / p
            if vx:
                for y in tr[x]:
                    w[y] += vx
        v = w
    return v

def osc(vM, M, vm, Mp):
    return sum(abs(vM[y] - vm[y % Mp] * Mp / M) for y in range(M))

def experiment(m, lo, n, bound, cap=10**40, maxit=20000):
    hit = esc = 0
    for N in range(lo, lo + n):
        x = N
        for _ in range(maxit):
            if x <= bound:
                hit += 1; break
            if x > cap:
                esc += 1; break
            x = step(m, x)
    return hit / n, esc / n

def basins(m, hi, cap=10**40, maxit=100000):
    """share of N <= hi by the minimum of the cycle reached (or 'esc')."""
    memo, cnt = {}, {}
    for N in range(1, hi + 1):
        x, path = N, []
        lab = None
        seen = set()
        while lab is None:
            if x in memo: lab = memo[x]; break
            if x > cap or len(path) > maxit: lab = "esc"; break
            if x in seen:
                i = path.index(x); lab = min(path[i:]); break
            seen.add(x); path.append(x); x = step(m, x)
        for y in path:
            if y <= 4 * hi: memo[y] = lab
        cnt[lab] = cnt.get(lab, 0) + 1
    return {k: round(v / hi, 4) for k, v in sorted(cnt.items(), key=lambda kv: -kv[1])}

if __name__ == "__main__":
    print("== (B) drift ==")
    for name, m in MAPS.items():
        pi, lam = drift(m)
        p = m[0]
        ratio = math.log(p) / (lam + math.log(p)) if lam + math.log(p) > 0 else float("inf")
        print(f"{name:14s} pi={[str(x) for x in pi]} lambda={lam:+.5f} geo-mean={math.exp(lam):.5f} entropy/Lyapunov={ratio:.4f}")
    print("== (C) fine-scale oscillation of the offset measure, Osc(M/q | M) ==")
    for name, q, top in [("3x+1", 3, 9), ("3x+5", 3, 9), ("5x+1", 5, 6), ("GGM p=3,q=4", 2, 13), ("GGM p=3,q=7", 7, 5)]:
        m = MAPS[name]; prev = None; outs = []
        for n in range(1, top + 1):
            M = q ** n
            v = nu(m, M, 40 + 12 * n)
            if prev is not None:
                outs.append(f"{osc(v, M, prev, M // q):.4f}")
            prev = v
        print(f"{name:14s} q={q}: n=2..{top}: " + " ".join(outs))
    m = MAPS["Ouroboros"]
    grids = [(105, 5), (315, 105), (525, 105), (735, 105), (1575, 525), (1575, 315), (3675, 525), (4725, 1575), (7875, 1575), (11025, 1575), (33075, 11025), (33075, 4725)]
    cache = {}
    for M, Mp in grids:
        for z in (M, Mp):
            if z not in cache: cache[z] = nu(m, z, 700)
        print(f"Ouroboros      Osc({Mp} | {M}) = {osc(cache[M], M, cache[Mp], Mp):.4f}")
    print("== (E) experiment: share of N in [10^7, 10^7+3000) dipping below 1000 / escaping above 10^40 ==")
    for name, m in MAPS.items():
        print(f"{name:14s}", experiment(m, 10**7, 3000, 1000))
    print("== (E') basin shares for N <= 30000 (label = least element of the cycle reached) ==")
    for name in ["3x+1", "3x-1", "3x+5", "Ouroboros"]:
        print(f"{name:14s}", basins(MAPS[name], 30000))
