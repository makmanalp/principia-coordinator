# lemmas.py -- Dingus114. Exact-integer replays of each step in HE sections 12-14 (the proof of W (7)).
# stdlib only; uses chain.step (own derivation of the relation chain). Runtime about one minute.
import math, random, sys
sys.path.insert(0, '.')
from chain import step
def v2(n):
    n = abs(n); v = 0
    while n % 2 == 0: n //= 2; v += 1
    return v
def T(y, d=1): return (3*y+d)//2 if y % 2 else y//2
def dp(start, t, d=1, stop=None):
    """exact law after each step; stop(state) -> absorbed. returns list of surviving mass (integer weights /2^i)."""
    cur = {start: 1}; out = [1.0]
    for i in range(1, t+1):
        nxt = {}
        for s, w in cur.items():
            for e in (0, 1):
                s2 = step(s[0], s[1], e, d)
                if stop(s2): continue
                nxt[s2] = nxt.get(s2, 0) + w
        cur = nxt; out.append(sum(cur.values())/2**i)
    return out, cur
print("== L1 (HE s12): v2(3^a - 1) <= 2 + v2(a), a = 1..4096")
print("   violations:", sum(1 for a in range(1, 4097) if v2(3**a-1) > 2+v2(a)),
      " equality 1 (a odd) / 2+v2(a) (a even):", all(v2(3**a-1) == (1 if a % 2 else 2+v2(a)) for a in range(1, 4097)))
print("== L2 (HE s12): from gap a, Pr(no movement in the next r steps) is 0 or 2^(v-r), v = v2(3^a-1)")
rng = random.Random(5); bad = 0; tested = 0; worst = 0.0
for a in range(1, 17):
    v = v2(3**a-1)
    for _ in range(40):
        c = rng.randrange(-3**a*50, 3**a*50)
        surv, _ = dp((a, c), 12, stop=lambda s, a=a: s[0] != a)
        for r in range(1, 13):
            tested += 1
            pr = surv[r]
            if pr > 2.0**(v-r)+1e-15: bad += 1
            if r >= v and not (pr == 0.0 or abs(pr-2.0**(v-r)) < 1e-15): bad += 1
        # mean wait <= v+2
        worst = max(worst, sum(surv[:12])/(v+2))
print("   tested %d (a<=16, 40 offsets each, r<=12), violations %d; max (truncated mean wait)/(v+2) = %.3f" % (tested, bad, worst))
print("== L3 (HE s13): from gap a>=1, Pr(counts not equal within t steps)*sqrt(1+t)/a, exact, t<=18")
for d in (1, 5):
    mx = 0; arg = None
    for a in (1, 2, 3, 4, 6, 8):
        for c in list(range(-40, 41)) + [rng.randrange(-3**a*10**6, 3**a*10**6) for _ in range(20)]:
            surv, _ = dp((a, c), 18, d, stop=lambda s: s[0] == 0)
            for t in range(19):
                val = surv[t]*math.sqrt(1+t)/a
                if val > mx: mx = val; arg = (a, c, t)
    print("   world %+d: max = %.4f at (a,c,t)=%s" % (d, mx, arg))
print("== L4 (HE s13): from equal counts with offset r, first positive return sigma: max_r Pr(sigma>t)*sqrt(1+t), exact, t<=18")
for d in (1, 5):
    mx = 0; arg = None
    for r in list(range(-300, 301)) + [2**40, 2**40+1, 3**30, -(10**12)-1]:
        if r == 0: continue
        surv, _ = dp((0, r), 18, d, stop=lambda s: s[0] == 0)
        # surv[t] = Pr(k != 0 at all steps 1..t) = Pr(sigma > t)
        for t in range(1, 19):
            val = surv[t]*math.sqrt(1+t)
            if val > mx: mx = val; arg = (r, t)
    print("   world %+d: max = %.4f at (r,t)=%s   (even r: sigma = 1)" % (d, mx, arg))
print("== L5 (HE s13): constants. a_s = (1+3^s)/2^(1+s)")
a = lambda s: (1+3**s)/2**(1+s)
print("   a_0.1 = %.6f, a_0.5 = %.6f; -ln a_0.1 = %.5f; delay needs C0 >= s/(-ln a_s) = %.2f (natural log)" % (a(.1), a(.5), -math.log(a(.1)), .1/-math.log(a(.1))))
print("   one-step identity E lambda_1^s = a_s exactly; sup E sqrt(Gamma) <= c/(1-a_0.5) = %.2f with c = sqrt(1/2)/2" % ((math.sqrt(.5)/2)/(1-a(.5))))
print("== L6 (HE s13): merging blocks, ordinary shortcut. Pair (y, y+r), r>0, prescribed class of y")
bad = 0; n = 0
for r in range(1, 3001):
    for kk in range(0, 40):
        if r % 2 == 0:
            y = 2*kk; A, B = T(y), T(y+r); ok = (B-A == r//2)
        elif r == 1:
            y = 8*kk+4; A, B = T(T(T(y))), T(T(T(y+1))); ok = (A == B)
        elif r % 4 == 1:
            y = 4*kk+1; A, B = T(T(y)), T(T(y+r)); ok = (B-A == (3*r+1)//4) and (y % 2 + T(y) % 2 == (y+r) % 2 + T(y+r) % 2)
        else:
            y = 4*kk+2; A, B = T(T(y)), T(T(y+r)); ok = (B-A == (3*r-1)//4) and (y % 2 + T(y) % 2 == (y+r) % 2 + T(y+r) % 2)
        n += 1; bad += (not ok)
print("   %d (r,y) instances, r<=3000: failures %d" % (n, bad))
def blocks(r):
    nb = bits = 0
    while r:
        if r % 2 == 0: r //= 2; bits += 1
        elif r == 1: r = 0; bits += 3
        elif r % 4 == 1: r = (3*r+1)//4; bits += 2
        else: r = (3*r-1)//4; bits += 2
        nb += 1
    return nb, bits
mb = max((blocks(r), r) for r in range(1, 10**6+1))
print("   offsets r <= 10^6 all reach 0; most blocks %d and most prescribed bits %d (r=%d); chance >= 2^-bits" % (mb[0][0], max(blocks(r)[1] for r in range(1, 10**5)), mb[1]))
print("== L6' control 3x+5: same blocks")
ok1 = [T(T(T(8*k+4, 5), 5), 5) == T(T(T(8*k+5, 5), 5), 5) for k in range(50)]
print("   r=1, y=4 mod 8: merged in", sum(ok1), "of 50 cases")
_, cur = dp((0, 1), 18, 5, stop=lambda s: False)
print("   all %d states (k,c) reachable from (0,1) in 18 steps have 5 not dividing c: %s" % (len(cur), all(c % 5 for (k, c) in cur)))
_, cur = dp((0, 5), 18, 5, stop=lambda s: False)
print("   from (0,5): state (0,0) reachable: %s  (offsets in 5Z do fuse)" % ((0, 0) in cur))
print("== L6'' control 3x-1: block at r=1 is y = 3 mod 8")
print("   merged in", sum(T(T(T(8*k+3, -1), -1), -1) == T(T(T(8*k+4, -1), -1), -1) for k in range(50)), "of 50; exact tail equal to 3x+1:",
      dp((0, 1), 16, -1, stop=lambda s: s == (0, 0))[0] == dp((0, -1), 16, 1, stop=lambda s: s == (0, 0))[0])
print("== L7 (HE s13): drift E|r'|^s <= a_s |r|^s + C at s = 1/10 (Monte Carlo on the chain, sigma capped at 20000 steps)")
rng = random.Random(11); s = 0.1
for r in (1, 3, 1001, 10**6+1, 10**12+1, 10**24+1, 10**48+1, 2**40):
    tot = 0.0; capped = 0; N = 3000
    for _ in range(N):
        k, c = 0, r; i = 0
        while True:
            k, c = step(k, c, rng.getrandbits(1)); i += 1
            if k == 0: break
            if i >= 20000: capped += 1; break
        if k == 0: tot += abs(c)**s
    print("   r=%-26d E|r'|^s ~ %.4f   a_s|r|^s = %.4f   difference %.4f   (capped %d/%d)" % (r, tot/N, a(s)*abs(r)**s, tot/N-a(s)*abs(r)**s, capped, N))
