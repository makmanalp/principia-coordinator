# chain.py -- Dingus114. The relation chain behind W (7) = HE (13), own derivation, stdlib.
# State (k, c), k >= 0: the two arms satisfy  B = 3^k A + c  with A Haar-uniform on Z_2 given the past.
# One fresh fair bit e = parity of A per step (world d: T_d(y) = y/2 or (3y+d)/2):
#   e=0: c even -> (k, c/2);            c odd -> (k+1, (3c+d)/2)
#   e=1, k>=1: c odd -> (k-1, (c-d*3^(k-1))/2);   c even -> (k, (3c-d*3^k+d)/2)
#   e=1, k=0:  c even -> (0, 3c/2);     c odd -> arms swap, (1, (d-3c)/2)
# (0,0) is absorbing = equal counts and equal values. Start (h, u).
# Modes:  exact h u t [d]   exact tail by dynamic programming over states (Fractions as integer weights)
#         mc T scale        Monte Carlo to large T
import sys, math, random
def step(k, c, e, d=1):
    if e == 0:
        return (k, c >> 1) if c % 2 == 0 else (k+1, (3*c+d) >> 1)
    if k >= 1:
        return (k-1, (c - d*3**(k-1)) >> 1) if c % 2 else (k, (3*c - d*3**k + d) >> 1)
    return (0, (3*c) >> 1) if c % 2 == 0 else (1, (d-3*c) >> 1)
def exact(h, u, t, d=1):
    cur = {(h, u): 1}; out = []
    for i in range(t+1):
        alive = sum(w for s, w in cur.items() if s != (0, 0))
        out.append((i, alive, 2**i))
        if i == t: break
        nxt = {}
        for s, w in cur.items():
            if s == (0, 0): continue
            for e in (0, 1):
                s2 = step(s[0], s[1], e, d); nxt[s2] = nxt.get(s2, 0) + w
        cur = nxt
    return out
def mc(h, u, trials, T, seed, d=1):
    rng = random.Random(seed); gb = rng.getrandbits
    ts = [2**j for j in range(4, T.bit_length())]; cnt = [0]*len(ts); maxk = 0
    p3 = [3**j for j in range(0, 20000)]
    for _ in range(trials):
        k, c, i = h, u, 0; tau = T+1
        while i < T:
            if k == 0 and c == 0: tau = i; break
            bits = gb(64)
            for _b in range(64):
                e = bits & 1; bits >>= 1
                if e == 0:
                    if c & 1: k += 1; c = (3*c+d) >> 1
                    else: c >>= 1
                elif k >= 1:
                    if c & 1: k -= 1; c = (c - d*p3[k]) >> 1
                    else: c = (3*c - d*p3[k] + d) >> 1
                else:
                    if c & 1: k = 1; c = (d-3*c) >> 1
                    else: c = (3*c) >> 1
                i += 1
                if k == 0 and c == 0: tau = i; break
                if i >= T: break
            else:
                if k > maxk: maxk = k
                continue
            break
        for j, tt in enumerate(ts):
            if tau > tt: cnt[j] += 1
    norm = 1+h+math.sqrt(math.log(2+abs(u)/3**h))
    us = str(u) if abs(u) < 10**7 else "~2^%d" % abs(u).bit_length()
    print("world %+d h=%d u=%s trials=%d norm=%.3f" % (d, h, us, trials, norm))
    print("   t: Pr(tau>t)*sqrt(1+t) [/norm]: " + "  ".join("2^%d: %.2f [%.2f]" % (tt.bit_length()-1, c_/trials*math.sqrt(1+tt), c_/trials*math.sqrt(1+tt)/norm) for tt, c_ in zip(ts, cnt)))
    print("   unmerged at last t: %d of %d" % (cnt[-1], trials), flush=True)
if __name__ == "__main__":
    if sys.argv[1] == "exact":
        h, u, t = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); d = int(sys.argv[5]) if len(sys.argv) > 5 else 1
        for i, a, n in exact(h, u, t, d):
            if i % 4 == 0 or i == t: print("i=%d unmerged=%d/2^%d = %.6f" % (i, a, i, a/n))
    else:
        T = int(sys.argv[2]); scale = int(sys.argv[3]); which = sys.argv[4]
        if which == "adj":
            mc(0, 1, 4*scale, T, 7)
        else:
            cases = [(0,3),(0,2**20),(0,10**6+1),(0,10**30+7),(0,2**200+1),(2,1),(5,1),(5,3**5*1000+1),(5,-(3**5)*10**9-2),(20,1),(20,3**20*10**6+5),(40,1)]
            for j,(h,u) in enumerate(cases): mc(h, u, scale, T, 100+j)
