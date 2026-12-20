"""Independent replay (Pandoro236) of the certificate constants in n-1c99f3c9e2, written from the note's prose."""
from fractions import Fraction as Q

# (x mod 3, y mod 3, d, q, needs preceding d == 1)
L = [(1,2,1,0,0),(2,2,1,0,0),(1,1,2,0,0),(2,1,2,0,0),(1,2,2,2,0),(1,1,3,2,0),
     (1,1,2,-6,0),(2,1,2,6,0),(2,1,2,-6,1),(2,2,2,14,1),(2,1,3,-4,1),(2,1,3,14,1)]
def bval(k): x,y,d,q,t = L[k]; return 2**d - 2 - q

def gap(k, h, N):
    d = L[k][2]; B = 3*N - 1 + 2**h * bval(k)
    if B == 0: return None
    e = 0
    while B % 2 == 0: B //= 2; e += 1
    if not (1 <= e <= h + d): return None
    return (h + d - e, B)

def test3(S, F):
    a = max(Q(1-N, 2**h) for h,N in S)
    b = max(Q(3*N - 2*2**h - 1, 3*2**h) for h,N in S)
    return 1 + a + b < F

def advance(state, k):
    """state = (x mod 3 of current visitor, previous digit, launch set, F upper bound)"""
    x0, prev, S, F = state
    x,y,d,q,t = L[k]
    if x != x0 or (t and prev != 1): return None
    if k >= 6: F = min(F, Q(7))
    if not test3(S, F): return None
    T = {(0,1)}
    for h,N in S:
        u = gap(k,h,N)
        if u is None: return None
        T.add(u)
    F2 = (3*F - 1) / 2**d
    if not test3(T, F2): return None
    return (y, d, frozenset(T), F2)

def alive(state, n):
    if n == 0: return True
    return any((s := advance(state, j)) is not None and alive(s, n-1) for j in range(12))

blocks = []
def grow(word, state, c):
    if c > 0:
        if alive(state, 2): blocks.append((word, state))
        return
    assert len(word) < 12
    D = sum(L[k][2] for k in word)
    for k in range(12):
        s = advance(state, k)
        if s is not None:
            grow(word + (k,), s, c + Q(2**D, 3**len(word)) * bval(k))

for k in (7,9,11):
    s = advance((L[k][0], 1, frozenset({(0,1)}), Q(7)), k)
    if s is not None: grow((k,), s, Q(bval(k)))

print("blocks", len(blocks), "by first letter", {f: sum(1 for w,_ in blocks if w[0]==f) for f in (7,9,11)},
      "maxlen", max(len(w) for w,_ in blocks))
for w,_ in blocks:
    if w[0] != 7: print("  non-7 block", w)

def stats(w):
    r = Q(1); c = mass = exm = 0; ex = 0
    for k in w:
        d = L[k][2]; c += r*bval(k); mass += r; exm += r*(d-1); ex += d-1; r *= Q(2**d, 3)
    # trailing zero letters: at most one 4 (d=2) then 0/1 (d=1); r grows by 2^d/3
    # mass of zeros: r*(1 + 4/3*(1 + 2/3 + ...)) = r*(1+4) = 5r ; excess mass r (one letter 4)
    return c, mass + 5*r, exm + r, ex + 1

paid = [w for w,_ in blocks] + [(k,) for k in range(12) if bval(k) > 0]
print("positive singletons", [k for k in range(12) if bval(k) > 0])
print("min c", min(stats(w)[0] for w in paid))
mr = max(stats(w)[1]/stats(w)[0] for w in paid); er = max(stats(w)[2]/stats(w)[0] for w in paid)
print("max mass/c", mr, float(mr), " max excess/c", er, float(er), " max excess", max(stats(w)[3] for w in paid))
# E-increment factor with exact mass ratio and heights >= 6: (1 - mr/64)/3
inc = (1 - mr/64)/3
print("exact E-increment factor", inc, float(inc), "vs 1/6")
print("tight interior bound", er/inc, float(er/inc), " +14 =", float(er/inc + 14))
print("paper interior bound with 13 and 1/6:", 13*6, "+14 =", 92)
