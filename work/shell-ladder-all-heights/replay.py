"""Exact-integer replay of the V-independent far-half chains found by symb.py.
usage: replay.py Vhi per a1 a2 ...   (reads cand_<a>.json, writes chain_<a>.json)
For each a, each chain (min-V0 chain and shortest chain), each V in V0..Vhi, `per` random w on the far half:
 n = (2^V w - 1)/3^Gam odd, 2^a n = 46 mod 162, B = 82+288k, U = 9B-1;
 each helper x: integer, Bottom row as claimed, x = 1 mod 9, 0 < x < B;
 each arm: T^(steps)(arm) equals the claimed ladder point exactly; then canonical ends of consecutive arms coincide."""
import sys, json, random
from fractions import Fraction as F
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import symb
def T(x): return (3*x+1)//2 if x & 1 else x//2
def Tn(x, k):
    for _ in range(k): x = T(x)
    return x
def canon(kind, i, s, V, w):
    """integer the ladder point flows to (far half)"""
    if kind == 'P':
        j = (V-s)//2; x = 1 + 3**i*(1 << (V-s))*w
        y = Tn(x, 2*j); assert y == 1 + 3**(i+j)*(1 << (V-s-2*j))*w
        return ('P', y)
    x = 3**i*(1 << (V-s))*w - 1
    y = Tn(x, V-s); assert y == 3**(i+V-s)*w - 1
    if y % 4 == 0: return ('M', y//4)
    y2 = Tn(y, 2); assert 4*y2 == 3**(i+V-s+1)*w - 1
    return ('M', y2)
def pt(kind, i, s, V, w):
    v = F(3)**i*(1 << (V-s))*w + (1 if kind == 'P' else -1)
    assert v.denominator == 1; return int(v)
random.seed(7)
Vhi, per = int(sys.argv[1]), int(sys.argv[2])
for a in map(int, sys.argv[3:]):
    Gam = a//2+1; r81 = symb.r81_of(a)
    cands = [(p, q, c) for p, q, c, k in json.load(open(f"cand_{a}.json"))]
    E = symb.prep(a, cands); chains = []
    for vb in range(4, 61):
        path, _ = symb.solve(E, vb)
        if path is not None and (not chains or len(path) < len(chains[-1][1])): chains.append((vb, path))
    if not chains: print(f"a={a}: NO CHAIN"); continue
    out = []
    for vb, path in chains:
        V0 = max(max(h[4][4], h[5][4]) for h in path); V0 = max(V0, 3)
        M = 3**(Gam+4); cres = (1 + 3**Gam*r81) % M; tot = 0
        for V in range(V0, Vhi+1):
            wres = cres*pow(2**V, -1, M) % M; done = 0
            while done < per:
                w = wres + M*random.randrange(0, 10**6)
                if w % 2 == 0 or (pow(3, V, 4)*w) % 4 != 1: continue
                done += 1; X = (1 << V)*w; n = (X-1)//3**Gam
                assert 3**Gam*n + 1 == X and n % 2 == 1 and (2**a*n - 46) % 162 == 0
                k = (2**a*n - 46)//162; B = 82 + 288*k; U = 9*B - 1
                assert Tn(B, a+6) == 1 + X//4 and Tn(U, a+5) == 3*X//2 - 1
                ends = [canon('P', 0, 2, V, w)]
                for (p, q, c, row, lo, up) in path:
                    x = F(2)**p*F(3)**q*n + F(c); assert x.denominator == 1; x = int(x)
                    assert symb.rowof(x) == row and x % 9 == 1 and 0 < x < B
                    pair = []
                    for arm, info in ((x, lo), (9*x-1, up)):
                        kind = info[0][0]
                        assert Tn(arm, info[1]+info[2]) == pt(kind, info[3], info[4], V, w)
                        pair.append(canon(kind, info[3], info[4], V, w))
                    assert ends[-1] in pair, (a, V, w)
                    ends.append(pair[1] if pair[0] == ends[-1] else pair[0])
                assert ends[-1] == canon('M', 1, 1, V, w)
                tot += 1
        desc = [dict(p=p, q=q, c=c, row=row, lo=[lo[0][0], lo[3], lo[4], lo[1]+lo[2]], up=[up[0][0], up[3], up[4], up[1]+up[2]]) for (p, q, c, row, lo, up) in path]
        out.append(dict(a=a, V0=V0, helpers=desc))
        print(f"a={a} V0={V0} helpers={len(path)}: replay OK on {tot} parents, V={V0}..{Vhi}")
        for d in desc: print(f"    row {d['row']}: x = 2^{d['p']}*3^({d['q']})*n + ({d['c']});  x -> {d['lo'][0]}({d['lo'][1]},{d['lo'][2]}) in {d['lo'][3]} steps;  9x-1 -> {d['up'][0]}({d['up'][1]},{d['up'][2]}) in {d['up'][3]} steps")
    json.dump(out, open(f"chain_{a}.json", "w"))
