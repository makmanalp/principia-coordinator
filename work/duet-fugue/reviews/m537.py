"""Replay of 537728d8 finite controls (own stdlib code)."""
from itertools import product
def T(x): return (3*x+1)//2 if x & 1 else x//2
def check(m, k, L=30):
    N = k*L; s = (7*L)//6; p = 0.7
    xs = [m]; bits = []
    for _ in range(N):
        bits.append(xs[-1] & 1); xs.append(T(xs[-1]))
    J = [0]
    for b in bits: J.append(J[-1] + b)
    ok_band = all(p*t <= J[t] <= p*t + N**(2/3) for t in range(N+1))
    rows = [J[(i+1)*L] - J[i*L] for i in range(k)]
    def B(a, l): return 2**l * xs[a+l] - 3**(J[a+l]-J[a]) * xs[a]
    rel_pairs = 0; pairs = 0
    ivals = [(a, l) for l in range(L, N+1) for a in range(0, N-l+1)]
    for (a1, l1) in ivals:
        for (a2, l2) in ivals:
            if a2 < a1 + l1: continue   # disjoint, ordered
            pairs += 1
            B1, B2 = B(a1, l1), B(a2, l2)
            for c1, c2 in product(range(-4, 5), repeat=2):
                if (c1, c2) == (0, 0): continue
                if abs(c1*B1 + c2*B2) <= 4: rel_pairs += 1
    rel_tri = 0; tris = 0
    for l in range(L, N//3+1):
        for a in range(0, N-3*l+1):
            tris += 1
            Bs = [B(a, l), B(a+l, l), B(a+2*l, l)]
            for cs in product(range(-4, 5), repeat=3):
                if cs == (0, 0, 0): continue
                if abs(sum(c*b for c, b in zip(cs, Bs))) <= 4: rel_tri += 1
    return dict(bitlen=m.bit_length(), N=N, excess=N-m.bit_length(), s=s, band=ok_band, rows=rows,
                pairs=pairs, pair_relations=rel_pairs, triples=tris, triple_relations=rel_tri,
                growth=min(xs[t]/(2**(0.109*t)*m) for t in range(N+1)))
print(check(31078047, 2))
print(check(31738788460512671, 3))
