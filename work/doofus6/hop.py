# one-hop helper search from caller H(w)=571723570+301989888 w on affine families w = r + M u  (M = 2^d 3^m)
import json, sys, math
H0, HS = 571723570, 301989888
D = json.load(open('<repo>/work/footprints/donors.json'))
def group(lst):
    g = {}
    for S, C in lst: g.setdefault(S, set()).add(C % S)
    return g
TIERS = {'I': group(D['InteriorDonors']), 'E': group(D['ExtraCheap']), 'F': group(D['Foot'])}
def v(n, p):
    e = 0
    while n % p == 0: n //= p; e += 1
    return e
def fwd(a, b, maxk=10**9):
    """forced forward affine forms of a*u+b"""
    out = [(a, b)]
    while a % 2 == 0 and len(out) <= maxk:
        if b % 2 == 0: a, b = a // 2, b // 2
        else: a, b = 3 * a // 2, (3 * b + 1) // 2
        out.append((a, b))
    return out
def merged(r, M):
    X = fwd(HS * M, H0 + HS * r); Y = fwd(9 * HS * M, 9 * (H0 + HS * r) - 1)
    for k in range(min(len(X), len(Y))):
        if X[k] == Y[k]: return k
    return None
def back(start, kmax_ratio_ok):
    """all integral backward affine forms from start=(a,b) with at most A steps; yields (a,b,steps)"""
    st = [(start[0], start[1], 0)]
    A = kmax_ratio_ok
    while st:
        a, b, n = st.pop()
        yield a, b, n
        if n >= A: continue
        st.append((2 * a, 2 * b, n + 1))
        if a % 3 == 0 and (2 * b - 1) % 3 == 0:
            b2 = (2 * b - 1) // 3
            if b2 % 2 == 1: st.append((2 * a // 3, b2, n + 1))
def search(r, M, extra=0, tiers=('I', 'E', 'F')):
    """returns (hits, leads). hit=(tier,S,C,orient,k,a,k2,a2,ca,cb); lead=(tier,S,C,rho,mod,orient,k,a)"""
    Ha, Hb = HS * M, H0 + HS * r
    X = fwd(Ha, Hb); Y = fwd(9 * Ha, 9 * Hb - 1)
    dX = {f: k for k, f in reversed(list(enumerate(X)))}; dY = {f: k for k, f in reversed(list(enumerate(Y)))}
    hits = []; leads = []; seen = set()
    for orient, src, other in (('direct', X, dY), ('crossed', Y, dX)):
        for k, f in enumerate(src):
            for ca, cb, a in back(f, k + extra):
                if a > k + extra: continue
                if cb % 288 != 82 or ca % 288: continue
                if (orient, ca, cb) in seen: continue
                seen.add((orient, ca, cb))
                if ca > Ha or cb >= Hb: continue
                for t in tiers:
                    if t == 'F' and not (ca * 2**30 <= Ha and cb * 2**30 < Hb): continue
                    if t != 'F' and cb % 2304 != 2098: continue
                    for S, Cs in TIERS[t].items():
                        g = math.gcd(ca, S)
                        if g == S:
                            if cb % S in Cs:
                                # second arm
                                Z = fwd(9 * ca, 9 * cb - 1)
                                ok = None
                                for j, z in enumerate(Z):
                                    if z in other: ok = (other[z], j); break
                                if ok:
                                    raised = (ca % 9437184 == 0 and cb % 9437184 == 6010930)
                                    hits.append((t, S, cb % S, orient, k, a, ok[0], ok[1], ca, cb, raised))
                        else:
                            for C in Cs:
                                if (C - cb) % g == 0:
                                    mod = S // g
                                    rho = ((C - cb) // g * pow(ca // g, -1, mod)) % mod
                                    leads.append((t, S, C, rho, mod, orient, k, a, ca, cb))
    return hits, leads
if __name__ == '__main__':
    words = [(0, 8), (18, 32), (10, 64), (90, 128), (186, 256), (14, 16), (61, 256), (3, 4)]
    comp = [r for r in range(256) if not any(r % m == a for a, m in words)]
    print('complement residues mod 256:', len(comp))
    for a, m in words: print('word', a, m, 'merge clock', merged(a, m))
    print('complement residues already merged at depth 8:', [r for r in comp if merged(r, 256) is not None])
