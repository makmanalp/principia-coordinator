"""Rebuild SignedPacketRuns charts: Chart (a,q,d,c): q*y+d = a*v+c; packet edge p=8,u=9,h=3."""
import sys
from math import gcd

def T(y): return (3*y+1)//2 if y % 2 else y//2

def step(f, b):
    a, q, d, c = f
    r = ((8 - (a*b + d) % 8) * q) % 8
    y, s = r, 1
    for _ in range(3):
        if y % 2: s *= 3
        y = T(y)
    z = y
    if (9*q) % s: return None
    gq = 9*q//s
    K = 8*z - s*r
    num = a*b - 9*(c - d) - gq*K
    if num % 8 or gq % 2 == 0: return None
    diff = num//8  # gd - gc
    g = (a, gq, diff, 0) if diff >= 0 else (a, gq, 0, -diff)
    return g, r

def valid(f, g, b, r):
    a, q, d, c = f; ga, gq, gd, gc = g
    y, s = r, 1
    for _ in range(3):
        if y % 2: s *= 3
        y = T(y)
    z, m, p, u = y, 8, 8, 9
    return (q > 0 and gq % 2 == 1 and r < m and p*gq*s*a == q*m*ga*u and
            p*(gq*q*m*z + gq*s*c + q*m*gd) == p*(gq*q*s*r + gq*s*d + q*m*gc) + q*m*ga*b)

def closure(start, z, o):
    """states (chart,last,wait); BFS over legal digits."""
    L, todo = [], [start]
    while todo:
        s = todo.pop(0)
        if s in L: continue
        L.append(s)
        f, last, wait = s
        for b in (0, 1):
            if wait == 0 or last == b:
                g, r = step(f, b)
                assert valid(f, g, b, r)
                nw = wait - 1 if last == b else (z if b == 0 else o) - 1
                if last == b and wait == 0: nw = 0
                todo.append((g, b, nw))
    return L
