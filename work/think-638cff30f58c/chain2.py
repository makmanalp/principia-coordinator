# merge chain in exact rationals; checks for think-638cff30f58c
import random, sys, math
from fractions import Fraction as Fr
from collections import deque
def odd2(r): return r.numerator % 2 == 1          # 2-adic parity of r in Z[1/3]
def step(e, r, b):
    """returns (e', r', kind, M): kind 'E' even step, 'A' odd step away from 0, 'T' odd step toward 0"""
    if not odd2(r):
        return (e, 3*r/2, 'E', Fr(3,2)) if b == 0 else (e, (r + 1 - Fr(1, 3)**e)/2, 'E', Fr(1,2))
    if b == 0: e2, r2 = e+1, (r+1)/2
    else:      e2, r2 = e-1, Fr(3,2)*(r - Fr(1,3)**e)
    return (e2, r2, 'A', Fr(1,2)) if abs(e2) > abs(e) else (e2, r2, 'T', Fr(3,2))
def rho(e, r): return abs(r) * (Fr(3)**min(e, 0))
def U(u): return 3*u//2 if u % 2 == 0 else (u+1)//2
if __name__ == '__main__':
    random.seed(7)
    # (1) chain vs direct 2-adic orbits, and the one-step inequality rho' <= M rho + 1/2, and integrality of p
    P = 900; n = 0
    for it in range(300):
        k = random.randrange(1, 12); A = random.getrandbits(P)
        u = A; v = A * pow(3**k, -1, 1 << P) % (1 << P); e, r = k, Fr(0)
        for t in range(400):
            Mod = 1 << (P - t)
            # v = 3^-e u + r  (mod 2^(P-t))
            lhs = (v * 3**max(e,0) * r.denominator) % Mod
            rhs = ((u * 3**max(-e,0) * 3**max(e,0) // 3**max(e,0) if e <= 0 else u) * r.denominator + r.numerator * 3**max(e,0)) % Mod if e >= 0 else None
            if e >= 0: assert lhs == rhs, (it, t)
            else: assert (v - (3**(-e)) * u - r) % Mod == 0 and r.denominator == 1
            assert (r * 3**max(e,0)).denominator == 1
            b = u & 1
            e2, r2, kind, M = step(e, r, b)
            assert rho(e2, r2) <= M * rho(e, r) + Fr(1,2)
            assert (kind == 'E') == (u % 2 == v % 2)
            e, r = e2, r2; u = U(u) % (Mod >> 1); v = U(v) % (Mod >> 1); n += 1
            if (e, r) == (0, 0): break
    print('checked', n, 'steps: relation v=3^-e u+r, integrality of 3^max(e,0) r, rho<=M rho+1/2, even step iff same parity')
    # (2) absorbing words from the 23 arrival states (1, p/3), |p| <= 11
    def find(e0, r0, maxdepth=40, cap=400000):
        q = deque([(e0, r0, '')]); seen = {(e0, r0)}
        while q:
            e, r, w = q.popleft()
            if (e, r) == (0, 0): return w
            if len(w) >= maxdepth: continue
            for b in (0, 1):
                e2, r2, _, _ = step(e, r, b)
                if (e2, r2) not in seen and abs(e2) <= 8 and rho(e2, r2) <= 60:
                    seen.add((e2, r2)); q.append((e2, r2, w + str(b)))
            if len(seen) > cap: return None
        return None
    for p in range(-11, 12):
        w = find(1, Fr(p, 3)); print('p=%3d' % p, 'word', w, 'len', None if w is None else len(w))
