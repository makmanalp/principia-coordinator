#!/usr/bin/env python3
"""Stdlib reference twin of b01_forest.c (same DFS, same record lines, same summary on stderr).

usage: python3 -I b01_forest.py GRAPH.json --forms OUT            write the forms file for the C program
       python3 -I b01_forest.py GRAPH.json H P C [--emit]         forest in the subtree r = C mod 2^P
       python3 -I b01_forest.py GRAPH.json --witness J H [FLOOR35.json]   pair and both endpoints (n=0, n=1) on j = J + 2^H n;
                                                                  with FLOOR35.json also the ticket path and prices
       python3 -I b01_forest.py GRAPH.json --first J [LIMIT]      first paying clock of the natural number J
                                                                  (or 'never': every form has entered 1,2 unpaid)
A record line is "j 2^h h": on j + 2^h n, EVERY natural n, some left and some right form have the same
image after h shortcut steps (same intercept and same slope).  Only minimal classes with h > 29 are printed.
"""
import sys, json
def load(p):
    G = json.loads(open(p).read()); R0, RS = G['r']
    forms = [tuple(f) for f in G['left']] + [tuple(f) for f in G['right']]
    return G, R0, RS, forms, len(G['left'])
def expo(a):
    e = 0
    while a % 3 == 0: a //= 3; e += 1
    assert a == 1
    return e
def child(st, c):
    out = []
    for A, e in st:
        v = A + (3**e if c else 0)
        out.append(((3*v+1) >> 1, e+1) if v & 1 else (v >> 1, e))
    return out
def meets(st, nL):
    R = set(st[nL:])
    for i in range(nL):
        if st[i] in R: return i
    return -1
def forest(G, R0, RS, forms, nL, H, P, C, emit, out=sys.stdout, err=sys.stderr):
    st = [(b, expo(a)) for a, b in forms]
    minimal = [0]*(H+2); stats = {'openH': 0, 'open29': 0}
    closed = 0 if meets(st, nL) >= 0 else -1; rho = 0
    for h in range(P):
        if closed >= 0: break
        c = (C >> h) & 1; rho |= c << h; st = child(st, c)
        if meets(st, nL) >= 0: closed = h+1
    def dfs(rho, h, st):
        if h == 29: stats['open29'] += 1
        if h == H: stats['openH'] += 1; return
        for c in (0, 1):
            r2 = rho | (c << h); s2 = child(st, c)
            if meets(s2, nL) >= 0:
                minimal[h+1] += 1
                if h+1 > 29 and emit:
                    m = 1 << (h+1)
                    out.write('%d %d %d\n' % ((r2-R0)*pow(RS, -1, m) % m, m, h+1))
            else: dfs(r2, h+1, s2)
    if closed >= 0: err.write('prefix r=%d mod 2^%d already paid at clock %d\n' % (C, P, closed))
    else: dfs(rho, P, st)
    err.write('summary H=%d prefix r=%d mod 2^%d\n' % (H, C, P))
    for h in range(H+1):
        if minimal[h]: err.write('minimal[%d] %d\n' % (h, minimal[h]))
    err.write('open at %d: %d\n' % (H, stats['openH']))
    if H >= 29: err.write('open at 29: %d\n' % stats['open29'])
def Tk(n, k):
    for _ in range(k): n = (3*n+1)//2 if n & 1 else n//2
    return n
def witness(R0, RS, forms, nL, j, h):
    ends = lambda f: (Tk(f[0]*(R0+RS*j)+f[1], h), Tk(f[0]*(R0+RS*(j+(1 << h)))+f[1], h))
    right = {}
    for f in forms[nL:]: right.setdefault(ends(f), f)
    for f in forms[:nL]:
        e = ends(f)
        if e in right: return {'j': j, 'modulus': 1 << h, 'clock': h, 'left': list(f), 'right': list(right[e]), 'endpoint_n0': e[0], 'endpoint_n1': e[1]}
    return None
B0, B1 = 127132253902162, 507227047723008
def certificate(G, R0, RS, forms, nL, j, h, floor35):
    """witness plus the ticket path buyer port -> left form, right form -> buyer port, and the price
    D < 2^30 B of every ticket used at n = 0 and n = 1 (both are affine in n, so this pays every n)."""
    w = witness(R0, RS, forms, nL, j, h)
    if w is None: return None
    F = json.loads(open(floor35).read()); adj = {}
    for k, (tick, u, v) in enumerate(G['edges']):
        assert F[k][1] == tick
        adj.setdefault(tuple(u), []).append((tuple(v), k)); adj.setdefault(tuple(v), []).append((tuple(u), k))
    def path(src, dst):
        prev = {src: None}; q = [src]
        for u in q:
            for v, k in adj.get(u, []):
                if v not in prev: prev[v] = (u, k); q.append(v)
        out = []; u = dst
        while prev[u] is not None: out.append(prev[u][1]); u = prev[u][0]
        return out[::-1]
    used = path((243, 398), tuple(w['left'])) + path((9, -17), tuple(w['right']))
    tickets = []
    for k in used:
        (D0, D1), tick = F[k]; ok = True
        for n in (0, 1):
            jj = j + (n << h); ok &= 0 < D0+D1*jj < 2**30*(B0+B1*jj)
        tickets.append({'ticket': tick, 'D': [D0, D1], 'edge': G['edges'][k][1:], 'price_below_2^30B_at_n0_n1': ok})
    w['buyer_ports_clock_33'] = {'T^33(B)=243r+398': [243, 398], 'T^33(9B-1)=9r-17': [9, -17]}
    w['tickets'] = tickets; w['all_prices_ok'] = all(t['price_below_2^30B_at_n0_n1'] for t in tickets)
    return w
def first(R0, RS, forms, nL, j, limit=100000):
    """first clock at which the class of the natural number j is paid; None if never (decided exactly)"""
    r = R0+RS*j; st = [(a*r+b, expo(a)) for a, b in forms]   # value at n = 0 and slope exponent
    for h in range(limit+1):
        if meets(st, nL) >= 0: return h
        if all(v in (1, 2) for v, e in st):
            # every form is on the cycle 1,2: (value, exponent) pairs move in lockstep, so check one more clock
            s2 = [(((3*v+1) >> 1, e+1) if v & 1 else (v >> 1, e)) for v, e in st]
            return h+1 if meets(s2, nL) >= 0 else None
        st = [(((3*v+1) >> 1, e+1) if v & 1 else (v >> 1, e)) for v, e in st]
    raise RuntimeError('limit')
if __name__ == '__main__':
    a = sys.argv[1:]; G, R0, RS, forms, nL = load(a[0])
    if a[1] == '--forms':
        open(a[2], 'w').write('%d %d %d %d\n' % (nL, len(forms)-nL, R0, RS) + ''.join('%d %d\n' % f for f in forms))
    elif a[1] == '--witness':
        print(json.dumps(certificate(G, R0, RS, forms, nL, int(a[2]), int(a[3]), a[4]) if len(a) > 4 else witness(R0, RS, forms, nL, int(a[2]), int(a[3]))))
    elif a[1] == '--first':
        print(first(R0, RS, forms, nL, int(a[2]), int(a[3]) if len(a) > 3 else 100000))
    else:
        sys.setrecursionlimit(10000)
        forest(G, R0, RS, forms, nL, int(a[1]), int(a[2]), int(a[3]), '--emit' in a)
