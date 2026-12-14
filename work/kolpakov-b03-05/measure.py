"""Exact density tools for unions of residue classes j = j0 mod jp (Fractions, recursive splitting by primes).
Pandoro93.  items = (j0, jp, label)."""
import sys
from math import gcd
from fractions import Fraction
from collections import defaultdict
sys.setrecursionlimit(20000)
def compat(j0, jp, r, N): return (r - j0) % gcd(jp, N) == 0
def nextp(its, N):
    jp = min(it[1] for it in its if N % it[1])
    q = jp // gcd(jp, N)
    for p in (2, 3, 5, 7):
        if q % p == 0: return p
    p = 11
    while q % p: p += 2
    return p
def union(its, r=0, N=1):
    if not its: return Fraction(0)
    if any(N % it[1] == 0 for it in its): return Fraction(1, N)
    p = nextp(its, N); tot = Fraction(0)
    for k in range(p):
        r2 = r + N * k; N2 = N * p
        sub = [it for it in its if compat(it[0], it[1], r2, N2)]
        if sub: tot += union(sub, r2, N2)
    return tot
def solerec(its, r, N, sole, multi):
    if not its: return
    full = set(it[2] for it in its if N % it[1] == 0)
    if len(full) >= 2: multi[0] += Fraction(1, N); return
    part_iss = set(it[2] for it in its if N % it[1])
    if len(full) == 1:
        x = next(iter(full)); others = [it for it in its if it[2] != x]
        u = union(others, r, N); sole[x] += Fraction(1, N) - u; multi[0] += u; return
    if len(part_iss) == 1:
        sole[next(iter(part_iss))] += union(its, r, N); return
    p = nextp(its, N)
    for k in range(p):
        r2 = r + N * k; N2 = N * p
        sub = [it for it in its if compat(it[0], it[1], r2, N2)]
        if sub: solerec(sub, r2, N2, sole, multi)

def count_hist(its, r=0, N=1, acc=None):
    """exact density of {j : exactly k labels cover j} for k = 1, >=2 (label = issuer class)"""
    if acc is None: acc = defaultdict(Fraction)
    if not its: return acc
    full = set(it[2] for it in its if N % it[1] == 0)
    if len(full) >= 2: acc['>=2'] += Fraction(1, N); return acc
    labs = set(it[2] for it in its)
    if len(labs) == 1: acc['1'] += union(its, r, N); return acc
    if len(full) == 1:
        x = next(iter(full)); u = union([it for it in its if it[2] != x], r, N)
        acc['1'] += Fraction(1, N) - u; acc['>=2'] += u; return acc
    p = nextp(its, N)
    for k in range(p):
        r2 = r + N * k; N2 = N * p
        sub = [it for it in its if compat(it[0], it[1], r2, N2)]
        if sub: count_hist(sub, r2, N2, acc)
    return acc
