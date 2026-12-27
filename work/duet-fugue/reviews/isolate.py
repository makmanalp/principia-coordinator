"""Control for 090311a5: find c mod 2^K such that the K-step affine forms (3^a, T^K(c+j)) of x+j (x = 2^K t + c) coincide for all j in J
and differ from that of x. Own stdlib script; T on all integers (Python floor semantics: T(y)=y/2 even, (3y+1)/2 odd)."""
import sys
def T(y): return y // 2 if y % 2 == 0 else (3 * y + 1) // 2
def form(y, K):
    a = 0
    for _ in range(K):
        if y % 2: a += 1
        y = T(y)
    return (a, y)
def search(J, Kmax=22):
    for K in range(1, Kmax + 1):
        for c in range(1 << K):
            f = [form(c + j, K) for j in J]
            if all(g == f[0] for g in f) and form(c, K) != f[0]:
                return K, c, f[0], form(c, K)
    return None
for J in ([1], [-1], [-1, 1], [1, 2], [-2, -1, 1, 2], [1, 2, 3], [5], [1, 2, 3, 4], [-3, -2, -1, 1, 2, 3]):
    r = search(J)
    print('J =', J, '->', r if r else 'none found up to K=22', flush=True)
