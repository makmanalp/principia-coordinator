"""Item 1 of the audit of n-587ae2061b: replay the 28 rows / 35 returns, both orientations.
Own code (Pandoro49) from the prose; the row data are copied from the note as data."""
import sys; sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else '.')
from core import T, adv, v2, orbit_to_one, phi
from math import lcm
rows=[[25,6,0,0,[14,2,2,0]],[45,7,0,0,["split",1,[88,8,0,0],[68,6,1,0]]],[229,8,0,0,["split",1,[228,8,0,0],[688,8,1,0]]],[133,8,0,0,["split",1,[17024,15,0,0],[1600,10,1,0]]],[405,10,0,0,["split",1,[25920,16,0,0],[4864,12,1,0]]],[373,9,0,0,[1529152,21,0,0]],[949,10,0,0,["split",1,[30368,15,0,0],[5696,11,1,0]]],[437,11,0,0,["split",1,[216,10,0,0],[109,9,0,0]]],[1461,11,0,0,[8768,12,1,0]],[65,6,1,0,[696,11,-1,0]],[129,6,1,0,[22064,15,-1,0]],[29,7,1,0,[320128,22,-1,0]],[157,7,1,0,["split",1,[836,11,-1,0],[944,8,1,0]]],[285,7,1,0,[380,9,-1,0]],[193,8,1,0,[580,8,1,0]],[577,8,1,0,[162,3,2,0]],[385,9,1,0,[197376,18,0,0]],[769,9,1,0,[2308,9,1,0]],[1153,10,1,0,[3460,10,1,0]],[1537,10,1,0,[65604,17,-1,0]],[1,11,1,1,[4609,9,1,0]],[3073,11,1,0,[486,2,4,0]],[5761,11,1,0,[983312,20,-1,0]],[8833,12,1,0,[1863,5,3,0]],[14977,13,1,0,[89868,14,1,0]],[27265,14,1,0,[15337,10,2,0]],[2689,15,1,0,[2555,7,5,0]],[51841,15,1,0,[3460,0,7,1]]]

def kval(x):
    """k of n-587ae2061b for odd x=1 mod 4; None if outside the residual (N not 1,11 mod 16)."""
    z = 3*x+1; a = v2(z); v = z >> a; N = 3**(a+1)*v
    if N % 16 == 1: return a+1
    if N % 16 == 11: return a+2
    return None

def arms(X, S, steps):
    """weighted endpoints of S(X+S t): [(A,B,cost)] for i=0,1 (cost = odd prefix + 2i)."""
    out = []
    for i in (0, 1):
        A, B, o, mn = adv(X*9**i + 2*i, S*9**i, steps)
        out.append((A, B, o + 2*i, mn))
    return out

def rank_key(cost, ph, h, xval):  # lexicographic rank (o+2i+Phi, Phi, h, x) with common offsets removed
    return (cost + ph, ph, h, xval)

log = []; nret = 0; worst = []
for (x0, e, b, t0, proof) in rows:
    S = 3**b << e
    assert 0 < x0 <= S and x0 % 4 == 1 and phi(x0) == 1
    x = x0 + S*t0
    U, V = arms(x, S, e)
    tiny = min(U[0], V[0]) <= 2
    # if any endpoint <=2 at the first t, the input itself must be checked directly
    if tiny:
        for y in (x, 9*x+2): assert orbit_to_one(y) is not None
        assert U[0]+U[1] > 2 and V[0]+V[1] > 2
    tstart = 1 if tiny else 0
    if t0:  # earlier exception x0 itself
        for y in (x0, 9*x0+2): assert orbit_to_one(y) is not None
    opts = [((U, V), proof, 'direct')]
    if proof[0] == 'split':
        _, idx, L, H = proof
        vA, vB, vc, _ = V
        assert (vA-2) % 3 == 0 and vB % 3 == 0
        w = ((vA-2)//3, vB//3)
        # neighbour lemma needs w>=4 at every used t
        assert w[0] + w[1]*tstart >= 4
        opts = [((U, (w[0], w[1], vc-1, None)), L, 'L:w'), ((U, (3*vA+2, 3*vB, vc+1, None)), H, 'H:3Z+2')]
    for (pair, (y, f, p, j), tag) in opts:
        s = 3**(b+p) << f
        assert b+p >= 0 and y > 0
        Y = arms(y, s, f)
        for i in (0, 1):
            A, B, c, _ = pair[i]
            A2, B2, c2, _ = Y[i ^ j]
            assert (A, B) == (A2, B2), (x0, tag, i)
            assert A + B*tstart > 2          # contact > 2 on every used t
            assert c - c2 == p, (x0, tag, i, c, c2, p)
        # strict rank drop in BOTH orientations (i = successful arm of x), every residue of t mod 64
        for i in (0, 1):
            ci = pair[i][2]; cj = Y[i ^ j][2]
            for tt in range(64):
                X = x + S*tt; Yv = y + s*tt
                kx = rank_key(ci, phi(X), e, X)
                ky = rank_key(cj, phi(Yv), f, Yv)
                assert ky < kx, (x0, tag, i, tt, kx, ky)
            # the x-coordinate is only reached when e==f; then need y < x for all t: check slopes
            if ci+1 == cj+phi(y) and phi(y) == 1 and e == f:
                assert s <= S and y < x
        nret += 1
        log.append((x0, e, b, t0, tag, y, f, p, j, phi(y)))

# coverage: rows partition exactly the odd x with k in 3..7, period lcm
mod = lcm(*(3**b << e for _, e, b, _, _ in rows))
cov = {}
for (x0, e, b, t0, _) in rows:
    st = 3**b << e
    for z in range(x0, mod+1, st):
        assert z not in cov; cov[z] = x0
need = {x for x in range(1, mod+1, 2) if x % 4 == 1 and kval(x) is not None and kval(x) <= 7}
assert set(cov) == need, (len(cov), len(need))
# k-class is constant on each row class (check several lifts)
for (x0, e, b, t0, _) in rows:
    st = 3**b << e
    ks = {kval(x0 + st*t) for t in range(200)}
    assert len(ks) == 1 and 3 <= min(ks) <= 7
print('rows', len(rows), 'returns', nret, 'period', mod, 'covered', len(cov))
from collections import Counter
print('p distribution', Counter(r[7] for r in log), 'phi(y)', Counter(r[9] for r in log))
if __name__ == "__main__":
    for r in log: print(r)
