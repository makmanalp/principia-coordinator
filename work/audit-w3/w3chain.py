# w3chain.py -- Dingus118 (audit of W §§8-18, anton n-94f0448673). Stdlib, exact integers. Our own code;
# the pair chain `step` is imported from work/audit-w/chain.py (Dingus114): state (k,c) means B = 3^k A + c.
# Replays of the finite claims of W §10 (the only place where two separated paths are decoupled):
#   ident : Y_H = 3^h Y_L + u with integer u;  u = 2^(-l) C_H (mod 3^h) when p_H >= h;  (p, C) determines the word.
#   mass  : exact law of (h,u) after l steps from (h0,u0); largest mass times 3^h; law of u mod 2^b given h.
#   block : S = sum over the next b steps of eps1*eps2 (= +1 iff the two parities agree); E S, E S^2, tail,
#           against b independent fair signs. Worlds d = 1, 5, -1 (T_d(y) = y/2 or (3y+d)/2).
import sys, os, random, math
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'audit-w'))
from chain import step
def T(y, d): return y >> 1 if y % 2 == 0 else (3*y + d) >> 1
def ident(d, trials=20000, seed=1):
    rng = random.Random(seed); bad = [0, 0, 0]; used = 0
    for _ in range(trials):
        l = rng.randint(1, 40); h0 = rng.randint(0, 12); u0 = rng.randint(-50, 50)
        XL = rng.getrandbits(90) + 1; XH = 3**h0 * XL + u0
        yl, yh, pl, ph, st = XL, XH, 0, 0, (h0, u0); A = 0      # A = which arm (0 = lower start, 1 = higher start) is the chain's A
        for i in range(l):
            e = (yl, yh)[A] & 1; pl += yl & 1; ph += yh & 1; yl, yh = T(yl, d), T(yh, d); st = step(st[0], st[1], e, d)
            a, bb = (yl, yh) if A == 0 else (yh, yl)
            if bb != 3**st[0] * a + st[1]:
                A = 1 - A; a, bb = bb, a
                if bb != 3**st[0] * a + st[1]: bad[0] += 1; break
        h = h0 + ph - pl
        if st[0] != abs(h): bad[0] += 1
        if h >= 0 and ph >= h:
            used += 1; CH = yh * 2**l - 3**ph * XH; u = yh - 3**h * yl
            if CH < 0 and d > 0: bad[1] += 1
            if (2**l * u - CH) % 3**h: bad[1] += 1
    # injectivity of word -> (p, C) for all words of length l <= 14 (C = sum over odd steps, built by the recursion)
    for l in range(1, 15):
        seen = set()
        for w in range(2**l):
            p, C = 0, 0
            for i in range(l):
                if (w >> i) & 1: p += 1; C = 3*C + d * 2**i     # numerator: after i steps value = (3^p x + C)/2^i
            seen.add((p, C))
        if len(seen) != 2**l: bad[2] += 1
    print(f"ident d={d:+d}: {trials} cases; chain-state mismatches {bad[0]}; congruence u=2^-l C_H mod 3^h failures {bad[1]} (in {used} cases with p_H>=h>=0); (p,C)->word non-injective lengths {bad[2]} (l<=14)")
def law(h0, u0, l, d):
    cur = {(h0, u0): 1}
    for i in range(l):
        nxt = {}
        for s, w in cur.items():
            if s == (0, 0): nxt[s] = nxt.get(s, 0) + 2*w; continue
            for e in (0, 1):
                s2 = step(s[0], s[1], e, d); nxt[s2] = nxt.get(s2, 0) + w
        cur = nxt
    return cur
def mass(h0, u0, l, d, b=4):
    cur = law(h0, u0, l, d); tot = 2**l
    # draft: (h,u) has mass <= sum over p_H of (#C in one class mod 3^h below the affine bound) * 2^-l
    big = max([w for s, w in cur.items() if s != (0, 0) and 3**s[0] >= tot] or [0])       # words per state when 3^h >= 2^l
    sm = max([(w * 3**s[0] / tot, s) for s, w in cur.items() if s != (0, 0) and 3**s[0] < tot] or [(0, None)])
    byh = {}
    for (h, u), w in cur.items():
        if (h, u) == (0, 0): continue
        byh.setdefault(h, {}); byh[h][u % 2**b] = byh[h].get(u % 2**b, 0) + w
    worst = 0.0; hs = 0
    for h, dd in byh.items():
        if 3**h < 4**b: continue
        th = sum(dd.values())
        if th * 64 < tot: continue            # only gaps carrying at least 1/64 of the mass
        hs += 1; worst = max(worst, max(dd.get(r, 0) * 2**b / th for r in range(2**b)))
    merged = cur.get((0, 0), 0) / tot
    print(f"mass d={d:+d} start (h,u)=({h0},{u0}) l={l}: states {len(cur)}; merged share {merged:.4f}; most words on one state with 3^h>=2^l: {big}; max mass*3^h with 3^h<2^l: {sm[0]:.2f} at {sm[1]}; "
          f"max over h (3^h>=4^{b}, {hs} gaps) and r of Pr(u=r mod 2^{b} | h)*2^{b} = {worst:.3f}")
def block(h0, u0, l, b, d, hmin):
    cur = law(h0, u0, l, d); tot = 2**(l + b)
    st = {}; used = 0
    for s, w in cur.items():
        if s == (0, 0) or s[0] < hmin: continue
        st[(s, 0)] = w; used += w
    for i in range(b):
        nxt = {}
        for (s, S), w in st.items():
            S2 = S + (1 if s[1] % 2 == 0 else -1)
            if s == (0, 0):
                key = (s, S2); nxt[key] = nxt.get(key, 0) + 2*w; continue
            for e in (0, 1):
                key = (step(s[0], s[1], e, d), S2); nxt[key] = nxt.get(key, 0) + w
        st = nxt
    Z = used * 2**b; m1 = sum(S * w for (s, S), w in st.items()) / Z; m2 = sum(S*S * w for (s, S), w in st.items()) / Z
    thr = b**0.75; tail = sum(w for (s, S), w in st.items() if abs(S) > thr) / Z
    ind = sum(math.comb(b, j) for j in range(b + 1) if abs(2*j - b) > thr) / 2**b
    print(f"block d={d:+d} start ({h0},{u0}) l={l} b={b} gap>={hmin}: share used {used/2**l:.4f}; E S/b = {m1/b:+.4f}; E S^2/b = {m2/b:.4f} (independent: 1); "
          f"Pr(|S|>b^0.75) = {tail:.4f} (independent: {ind:.4f})")
if __name__ == '__main__':
    for d in (1, 5, -1): ident(d)
    for d in (1, 5):
        for (h0, u0) in ((0, 1), (2, 7), (6, 1), (10, 5)):
            mass(h0, u0, 16, d)
    for d in (1, 5):
        for (h0, u0, hmin) in ((0, 1, 0), (0, 1, 3), (2, 7, 0), (6, 1, 5), (10, 5, 5), (10, 77, 5)):
            block(h0, u0, 12, 8, d, hmin)
