#!/usr/bin/env python3
"""chain.py (Dingus137) -- the pair-state automaton and the equal-clock joint induction, stdlib only.

World d (default 1): T(n) = n/2 or (3n+d)/2.  A pair (X, Y) is in state (e, D):
    e >= 0 :  Y = 3^e X - D      (base X)
    e <  0 :  X = 3^-e Y - D     (base Y)
One step of T on both coordinates maps the state by a rule that only reads the parity bit of X
(step(), checked against direct iteration by selftest()).  For x uniform mod 2^k the parity bits of X are
iid fair, so the state sequence is a Markov chain driven by fair bits: the 'transfer operator'.

Equal-clock joint induction over the low set Sigma(E, Dmax) = {|e| <= E, |D| <= Dmax}: the cylinder of
x mod 2^k is CLOSED at clock j <= k when the pair (X_j, Y_j) is merged, or is in a state of Sigma and has
smaller rank than (x, y).  Ranks (asymptotic in x, exact comparisons of powers of 2 and 3):
    min : the smaller coordinate drops       prod : the product X*Y drops      max : the larger drops
"""
import sys, random, math
from collections import defaultdict

def step(e, D, beta, d=1):
    """state after one T-step on both coordinates; beta = parity of X."""
    if e >= 0:
        m = e
        py = beta ^ (D & 1)          # parity of Y = 3^e X - D
        pbase, poth = beta, py
    else:
        m = -e
        # X = 3^m Y - D  =>  parity X = parity Y xor parity D
        py = beta ^ (D & 1)
        pbase, poth = py, beta
    if pbase == poth:
        if pbase == 0: return (e, D // 2)
        return (e, (3 * D + d * (3 ** m - 1)) // 2)
    if pbase == 1:                   # base odd, other even: exponent drops
        if m >= 1:
            D2 = (D + d * 3 ** (m - 1)) // 2
            m2 = m - 1
            if m2 == 0:
                # relation other = base - D2 with exponent 0; convention e = 0: Y = X - D
                return (0, D2) if e >= 0 else (0, -D2)
            return (m2, D2) if e >= 0 else (-m2, D2)
        # m == 0 (e == 0): Y = X - D, X odd, Y even -> X' = 3 Y' - D'' , D'' = -(3D+d)/2, base becomes Y
        return (-1, -(3 * D + d) // 2)
    # base even, other odd: exponent rises
    D2 = (3 * D - d) // 2
    if e >= 0: return (m + 1, D2)
    return (-(m + 1), D2)

def T(n, d=1): return n // 2 if n % 2 == 0 else (3 * n + d) // 2

def state_of(X, Y, e):
    return (e, 3 ** e * X - Y) if e >= 0 else (e, 3 ** (-e) * Y - X)

def selftest(d=1, trials=3000, steps=60):
    rng = random.Random(1)
    for _ in range(trials):
        e0 = rng.randint(0, 4); D0 = rng.randint(-30, 30)
        x = rng.getrandbits(90) + 10 ** 6; y = 3 ** e0 * x - D0
        X, Y, a, b = x, y, 0, 0; st = (e0, D0)
        for j in range(steps):
            beta = X & 1
            st = step(st[0], st[1], beta, d)
            a += X & 1; b += Y & 1
            X, Y = T(X, d), T(Y, d)
            e = e0 + b - a
            assert st == state_of(X, Y, e), (x, y, j, st, state_of(X, Y, e))
    return True

def closed(e0, a, b, j, e, D, E, Dmax, rank):
    """is the pair at clock j (odd counts a for X, b for Y; state (e, D)) a valid call/merge?  start state (e0>=0, .)"""
    if e == 0 and D == 0: return True
    if abs(e) > E or abs(D) > Dmax: return False
    p2 = 1 << j
    if rank == 'min':   # start min = x.  now min = X if e >= 0 else Y (Y ~ 3^(e0+b) x / 2^j)
        return (3 ** a < p2) if e >= 0 else (3 ** (e0 + b) < p2)
    if rank == 'max':   # start max = y ~ 3^e0 x. now max = Y if e >= 0 else X
        return (3 ** b < p2) if e >= 0 else (3 ** a < 3 ** e0 * p2)
    if rank == 'prod':
        return 3 ** (a + b) < p2 * p2
    raise ValueError

def exact(e0, D0, K, variants, d=1):
    """exact open shares by DP over (a, e, D) with multiplicities; variants: list of (E, Dmax, rank).
    returns dict variant -> list of open counts for k = 0..K (out of 2^k)."""
    out = {}
    for v in variants:
        E, Dmax, rank = v
        cur = {(0, e0, D0): 1}; res = [1]
        for j in range(1, K + 1):
            nxt = defaultdict(int)
            for (a, e, D), c in cur.items():
                for beta in (0, 1):
                    e2, D2 = step(e, D, beta, d)
                    a2 = a + beta; b2 = a2 + e2 - e0
                    if closed(e0, a2, b2, j, e2, D2, E, Dmax, rank): continue
                    nxt[(a2, e2, D2)] += c
            cur = nxt; res.append(sum(cur.values()))
        out[v] = res
    return out

def terras(K):
    """open counts for 'x has not dropped below itself by clock k' (stopping time > k)."""
    cur = {0: 1}; res = [1]
    for j in range(1, K + 1):
        nxt = defaultdict(int)
        for a, c in cur.items():
            for beta in (0, 1):
                a2 = a + beta
                if 3 ** a2 < (1 << j): continue
                nxt[a2] += c
        cur = nxt; res.append(sum(cur.values()))
    return res

def mc(e0, D0, K, N, variants, seed=7, d=1, marks=None):
    """Monte Carlo survival counts at the marks for each variant (first closure time per sample)."""
    rng = random.Random(seed)
    marks = marks or [10, 20, 30, 40, 60, 80, 120, 160, 240, 320, 480, 640, 960, 1280, 1920, 2560]
    marks = [m for m in marks if m <= K]
    surv = {v: [0] * len(marks) for v in variants}
    ehist = defaultdict(int)
    for n in range(N):
        e, D, a = e0, D0, 0
        alive = list(variants); first = {}
        bits = rng.getrandbits(K)
        for j in range(1, K + 1):
            beta = (bits >> (j - 1)) & 1
            e, D = step(e, D, beta, d); a += beta; b = a + e - e0
            if abs(D) <= 4000 or (e == 0):
                still = []
                for v in alive:
                    if closed(e0, a, b, j, e, D, v[0], v[1], v[2]): first[v] = j
                    else: still.append(v)
                alive = still
                if not alive: break
        for v in variants:
            f = first.get(v, K + 1)
            for i, m in enumerate(marks):
                if f > m: surv[v][i] += 1
    return marks, surv

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'selftest':
        for d in (1, -1, 5): print('world', d, selftest(d))
    elif cmd == 'exact':
        e0, D0, K = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); d = int(sys.argv[5]) if len(sys.argv) > 5 else 1
        V = [(3, 20, 'min'), (3, 20, 'prod'), (3, 20, 'max'), (6, 1000, 'min'), (40, 10 ** 30, 'min')]
        r = exact(e0, D0, K, V, d); t = terras(K)
        print('# exact equal-clock open share, start (e,D)=(%d,%d), world %d' % (e0, D0, d))
        print('# k  terras ' + ' '.join('%s' % (v,) for v in V))
        for k in range(1, K + 1):
            print(k, '%.5f' % (t[k] / 2 ** k), ' '.join('%.5f' % (r[v][k] / 2 ** k) for v in V), ' ratio', ' '.join('%.4f' % (r[v][k] / (2 * r[v][k - 1]) if r[v][k - 1] else 0) for v in V))
    elif cmd == 'mc':
        e0, D0, K, N = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); d = int(sys.argv[6]) if len(sys.argv) > 6 else 1
        V = [(1, 2, 'min'), (3, 20, 'min'), (3, 20, 'prod'), (3, 20, 'max'), (6, 1000, 'min'), (6, 1000, 'prod'), (12, 4000, 'min'), (12, 4000, 'prod')]
        marks, s = mc(e0, D0, K, N, V, d=d)
        print('# MC equal-clock survival, start (%d,%d), N=%d, world %d' % (e0, D0, N, d))
        print('# k ' + ' '.join('%s' % (v,) for v in V))
        for i, m in enumerate(marks):
            print(m, ' '.join('%.5f' % (s[v][i] / N) for v in V), '  s*sqrt(k):', ' '.join('%.3f' % (s[v][i] / N * math.sqrt(m)) for v in V))
