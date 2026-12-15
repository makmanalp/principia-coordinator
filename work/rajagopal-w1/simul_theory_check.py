"""Checks of the paper proof in n-34099f0ffc (activation budget, local drift). Dingus97.
Stdlib, exact integers / Fractions (floats only for ln and sqrt, margins printed). Written from the note's prose.
Usage: python3 -I simul_theory_check.py [chain] [udrop] [adrift] [policy] [vdrift] [poly] [pert] [greedy]
"""
import sys, math, random
from fractions import Fraction as Fr
from math import comb

def v2(x): return (x & -x).bit_length() - 1 if x else 10 ** 9
def T(x): return (3 * x + 1) >> 1 if x & 1 else x >> 1
def vk(k): return v2(3 ** k - 1)
def u_(k, c):
    if k == 0: return 0
    v = vk(k); r = v2(c)
    return r if r < v else v + 1
def M_(k): return 0 if k == 0 else vk(k) + 1

def children(k, c):
    """two children of relative state Y = 3^k X + c (k>=0, c integer), canonical (k>=0; at k=0 c>=0)."""
    out = []
    for x in (0, 1):
        y = (x + c) & 1
        k2 = k + y - x
        if k2 >= 0:
            num = 3 ** y * c + y - 3 ** k2 * x
            assert num % 2 == 0; c2 = num // 2
        else:  # k=0, x=1, y=0: Y' = X'/3 + c', c' = (c - 1/3)/2 ; swap: X' = 3Y' - 3c'
            assert k == 0
            k2 = 1; c2 = Fr(1 - 3 * c, 2); assert c2.denominator == 1; c2 = int(c2)
        if k2 == 0 and c2 < 0: c2 = -c2
        out.append((k2, c2))
    return out

def part_chain():
    """the transition formula against concrete affine forms X = a + 3^e W, Y = 3^k X + c."""
    random.seed(1); bad = 0; n = 0
    for _ in range(20000):
        k = random.randrange(0, 9); c = random.randrange(-5000, 5000); a = random.randrange(0, 5000); e = random.randrange(0, 6)
        if k == 0 and c < 0: c = -c
        A = [a, e]; B = [3 ** k * a + c, e + k]
        got = set()
        for w in (0, 1):
            f = []
            for (ia, ie) in (A, B):
                val = ia + 3 ** ie * w
                if val & 1: f.append((Fr(3 * ia + 1 + 3 ** (ie + 1) * w, 2), ie + 1))
                else: f.append((Fr(ia + 3 ** ie * w, 2), ie))
            (xa, xe), (ya, ye) = f
            assert xa.denominator == 1 and ya.denominator == 1
            kk = ye - xe
            if kk < 0: (xa, xe), (ya, ye) = (ya, ye), (xa, xe); kk = -kk
            cc = ya - 3 ** kk * xa
            if kk == 0 and cc < 0: cc = -cc
            got.add((kk, int(cc)))
        n += 1; bad += got != set(children(k, c))
    print(f"chain: transition formula vs concrete affine pairs: {n - bad}/{n} agree")

def part_udrop():
    bad = n = 0
    for k in range(1, 81):
        for c in list(range(-600, 601, 2)) + [random.randrange(-2 ** 90, 2 ** 90) * 2 for _ in range(50)] + [0, 2 ** 70, 3 ** k - 1, 2 * (3 ** k - 1)]:
            if c & 1: continue
            ch = children(k, c); n += 1
            bad += not (all(kk == k for kk, _ in ch) and sum(u_(k, cc) for _, cc in ch) == 2 * u_(k, c) - 2)
    print(f"udrop: even c, k=1..80: children stay at k and u sums to 2u-2: {n - bad}/{n}")
    print("       M_j <= 4(j+1) for j<=4000:", all(M_(j) <= 4 * (j + 1) for j in range(1, 4001)),
          "; sum_{j<=k} M_j <= 4k for k<=4000:", all(s <= 4 * k for k, s in zip(range(1, 4001), __import__('itertools').accumulate(M_(j) for j in range(1, 4001)))))

def lnR(k, c):
    return 0.5 * (math.log(abs(c)) - k * math.log(3)) if c else -math.inf
def Rf(k, c):
    return math.exp(lnR(k, c)) if c else 0.0
def harm(k, _c={}):
    if k not in _c: _c[k] = sum(1.0 / j for j in range(1, k + 1))
    return _c[k]
def A_(k, c): return 100 * harm(k) + (3 * u_(k, c) + Rf(k, c)) / (k + 1000) ** 3

def sample_states(kmax, seed=2, per=40):
    random.seed(seed)
    for k in range(0, kmax + 1):
        cs = list(range(-40, 41))
        for lg in (20, 60, 100, 101, 140, 300):
            cs += [random.randrange(-2 ** lg, 2 ** lg) for _ in range(per // 6)]
        # radius-large states: |c| ~ 3^k * 2^lg (lg capped so floats hold)
        for lg in (10, 60, 99, 101, 110, 200, 1000, 1900):
            cs += [random.choice((-1, 1)) * (3 ** k * 2 ** lg + random.randrange(2 ** lg)) for _ in range(4)]
        for c in cs:
            if k == 0 and c < 0: c = -c
            yield k, c

def part_adrift():
    worst_pos = -1e9; worst0 = -1e9; n = 0; worst_state = None
    for k, c in sample_states(400):
        if k == 0 and c == 0: continue
        ch = children(k, c); m = sum(A_(*s) for s in ch) / 2; a = A_(k, c); n += 1
        if k > 0:
            # relative slack: mean A' - A should be <= 0
            d = m - a
            if d > worst_pos: worst_pos, worst_state = d, (k, c if abs(c) < 10 ** 6 else f"~2^{abs(c).bit_length()}")
        else:
            worst0 = max(worst0, m - (0.99 * a + 125))
    print(f"adrift: {n} states, k<=400. max(mean A' - A) at k>0 = {worst_pos:.3e} at {worst_state} (claim <= 0)")
    print(f"        max(mean A' - .99A - 125) at k=0 = {worst0:.3f} (claim <= 0)")
    # ln step at zero
    lo = 256 * math.log((1 + 0.99 * (2 ** 50 / 1e9) + 125) / (1 + 2 ** 50 / 1e9)); hi = 256 * math.log(126)
    print(f"        256 ln((1+.99A+125)/(1+A)) at A=2^50/1e9: {lo:.3f} (claim <= -2); sup over A>=0: {hi:.1f} (claim < 1300)")

_L = {}
def pol_len(k, c):
    """policy length l; None when (k,c) is not a policy state."""
    path = []
    while True:
        if (k, c) in _L: l = _L[(k, c)]; break
        if k == 0 and c == 0: l = 0; break
        if k == 0:
            assert c > 0
            path.append((k, c)); (k, c) = (0, c // 2) if c % 2 == 0 else (1, (3 * c + 1) // 2)
        elif k == 1 and c > 0:
            path.append((k, c)); (k, c) = (1, c // 2) if c % 2 == 0 else (0, (c - 1) // 2)
        else:
            return None
    for s in reversed(path):
        l += 1; _L[s] = l
    return l

def part_policy():
    bad = 0; worst = 0.0; notchild = 0
    for c in range(1, 200001):
        l = pol_len(0, c); worst = max(worst, l / math.log2(1 + c)); bad += l > 8 * math.log2(1 + c)
    random.seed(4); mx = 0
    for _ in range(20000):
        c = random.randrange(1, 2 ** 100 + 1); l = pol_len(0, c); mx = max(mx, l); bad += l > 8 * math.log2(1 + c)
    # every policy step is one of the two children of the chain
    for k, c in [(0, c) for c in range(1, 3000)] + [(1, c) for c in range(1, 3000)]:
        l = pol_len(k, c)
        ok = any(pol_len(*s) == l - 1 for s in children(k, c))
        notchild += not ok
    print(f"policy: l <= 8 log2(1+c): violations {bad}; max l/log2(1+c) for c<=2e5: {worst:.3f}; max l over 20000 random c<=2^100: {mx} (claim <= 808)")
    print(f"        policy successor is a child of the chain: failures {notchild}/5998")

def p_(k, c):
    if k == 0 or (k == 1 and c > 0):
        return Fr(1, 4 ** pol_len(k, c))
    return Fr(0)
def W_(k, c):
    return Fr(256 * math.log1p(A_(k, c))) + 2 ** 1630 * (1 - p_(k, c))
def D_(k): return 2 * sum((k - j) * (1 + M_(j - 1) + M_(j + 1)) for j in range(1, k))
def V_(J, k, c): return J * (k + W_(k, c)) + u_(k, c) - D_(k)

def part_vdrift():
    for J in (256, 1024, 4096):
        bar = J // 64; worst = None; n = 0; neg = 0; lowV = 0; wz = None; wpos = None
        for k, c in sample_states(bar - 1, seed=J):
            if k == 0 and c == 0: continue
            ch = children(k, c); V = V_(J, k, c)
            d = (V_(J, *ch[0]) + V_(J, *ch[1])) / 2 - V; n += 1
            if worst is None or d > worst: worst = d
            lowV += V < Fr(J * k, 2)
            if k == 0:
                dw = (W_(*ch[0]) + W_(*ch[1])) / 2 - W_(k, c)
                if wz is None or dw > wz: wz = dw
            else:
                dw = (W_(*ch[0]) + W_(*ch[1])) / 2 - W_(k, c)
                if wpos is None or dw > wpos: wpos = dw
        atbar = min(V_(J, bar, c) for c in (0, 1, 2, -7, 3 ** bar, 2 ** 200)) >= Fr(J * J, 128)
        print(f"vdrift J={J} barrier {bar}: {n} live states below barrier; max mean dV = {float(worst):.4f} (claim <= -1); V<Jk/2 cases {lowV}; "
              f"max mean dW at k=0: {float(wz) if abs(wz) < 10**300 else -math.inf:.3f} (claim <= -2); at k>0: {float(wpos):.3e} (claim <= 0); V(barrier) >= J^2/128: {atbar}")
    print("        D(k) <= 18k^2 for k<=300:", all(D_(k) <= 18 * k * k for k in range(0, 301)), "; W(0,0) =", float(W_(0, 0)))

# ---------- polynomials ----------
def peval(P, x): 
    r = 0
    for a in reversed(P): r = r * x + a
    return r
def pder(P): return [i * a for i, a in enumerate(P)][1:]
def shift(P, p, s):
    """coefficients of P(p + 2^s x) in x."""
    n = len(P); out = [0] * n
    for i, a in enumerate(P):
        for j in range(i + 1):
            out[j] += a * comb(i, j) * p ** (i - j) * (1 << (s * j))
    return out
def vd(P, p, s):
    F = shift(pder(P), p, s)
    v = min(v2(a) for a in F if a)
    d = max(j for j, a in enumerate(F) if a and v2(a) == v)
    return v, d
def beta(P, p, s):
    v, d = vd(P, p, s); return 2 * v + 4 * d + 2 + (v + 1 - s)

def rand_poly(deg, rng):
    while True:
        P = [rng.randrange(-40, 41) for _ in range(deg + 1)]
        if P[deg]: return P

def part_poly():
    rng = random.Random(5); n = 0; bad = [0, 0, 0, 0]; incr = 0; act_bad = 0; ex = None; maxwait = 0
    polys = [rand_poly(d, rng) for d in (1, 2, 2, 3, 3, 4, 4, 5) for _ in range(12)] + [[0, 0, 0, 1], [0, 12, 0, 1], [0, 0, 1], [3, 0, 0, 0, 2], [0, 0, 0, 0, 0, 1], [7, 4, 2]]
    for P in polys:
        for s in range(0, 7):
            for p in range(1 << s):
                v, d = vd(P, p, s)
                if s > v: continue            # already active: no waiting step
                n += 1
                ch = [vd(P, p + (b << s), s + 1) for b in (0, 1)]
                bad[0] += any(vb < v for vb, _ in ch)
                bad[1] += sum(vb - v for vb, _ in ch) > d
                bad[2] += sum(db for _, db in ch) > d
                mb = sum(beta(P, p + (b << s), s + 1) for b in (0, 1)) / 2 - beta(P, p, s)
                bad[3] += mb > -d / 2 - 1 + 1e-12
                for b, (vb, db) in enumerate(ch):
                    if vb + db > v + d:
                        incr += 1
                        if ex is None: ex = (P, p, s, (v, d), b, (vb, db))
                    if s + 1 > vb: act_bad += vb != s   # first activation has s_child = v_child + 1
    print(f"poly: {n} waiting prefixes (s<=v, s<=6) of {len(polys)} polynomials: violations of v_b>=v: {bad[0]}, sum(v_b-v)<=d: {bad[1]}, sum d_b<=d: {bad[2]}, mean d(beta) <= -d/2-1: {bad[3]}")
    print(f"      first activation at s=v+1 violated: {act_bad}")
    print(f"      'v+d never increases along a single path before activation': {incr} increases; first: P={ex[0]} prefix p={ex[1]} s={ex[2]} (v,d)={ex[3]} child {ex[4]} (v,d)={ex[5]}")
    for P, nm in (([0, 0, 0, 1], 'u^3'), ([0, 12, 0, 1], 'u^3+12u')):
        print(f"      {nm} along p=0: (s, v, d, beta) =", [(s,) + vd(P, 0, s) + (beta(P, 0, s),) for s in range(0, 6)])
    # Q structure and Z bijection at first activation
    okQ = okZ = nq = 0
    for P in polys:
        for s in range(1, 6):
            for p in range(1 << s):
                v, d = vd(P, p, s)
                if v != s - 1: continue
                Sh = shift(P, p, s); Sh[0] = 0
                if any(a % (1 << (s + v)) for a in Sh): nq += 1; continue
                Q = [a >> (s + v) for a in Sh]; nq += 1
                okQ += (Q[1] & 1 == 1) and all(a % 2 == 0 for a in Q[2:])
                H = 3 + s + v; m = 6; mod = 1 << (H + m + 2)
                Zs = set()
                for x in range(1 << m):
                    e = 66 * (1 << (s + v)) * peval(Q, x)
                    Zs.add(((pow(3, e % (mod >> 2), mod) - 1) % mod >> H) % (1 << m))
                okZ += len(Zs) == 1 << m
    print(f"      at first activation: Q integral, odd linear, even higher: {okQ}/{nq}; Z bijective on residues mod 2^6: {okZ}/{nq}")

def cleared(a, H):
    """T^H(a) and odd count."""
    o = 0
    for _ in range(H):
        o += a & 1; a = T(a)
    return a, o

def part_pert():
    """exact perturbation identity and initial relative state bounds on materialisable cases."""
    rng = random.Random(6); n = okid = okk = okc = okint = 0; worst = 0.0
    polys = [[c, 1] for c in (0, 5, 8, 37)] + [[3, 0, 1], [1, 2, 1], [0, 12, 0, 1], [2, 1, 0, 1], [5, 3, 2], [0, 0, 0, 1]]
    for P in polys:
        for s in range(1, 5):
            for p in range(1 << s):
                v, d = vd(P, p, s)
                if v != s - 1: continue
                H = 3 + s + v
                for (m, j, f, n0) in ((1, 4, 66, 804), (17, 0, 42, 517)):
                    t0 = peval(P, p)
                    if t0 < 0: continue
                    N = n0 + f * t0
                    arms0 = (3 ** (N + j) - m, 3 ** N - 1)
                    st = [cleared(a, H) for a in arms0]
                    for x in (1, 2, 5):
                        t = peval(P, p + (x << s))
                        if t < t0 or t > 3000: continue
                        Zx = (3 ** (f * (t - t0)) - 1); assert Zx % (1 << H) == 0; Zx >>= H
                        for idx, jj in ((0, j), (1, 0)):
                            real = cleared(3 ** (n0 + jj + f * t) - (m if idx == 0 else 1), H)[0]
                            n += 1; okid += real == st[idx][0] + 3 ** (N + jj + st[idx][1]) * Zx
                    # relative state
                    (xa, xo), (ya, yo) = st
                    ex, ey = N + j + xo, N + yo
                    k = abs(ex - ey)
                    lo, hi = (xa, ya) if ex <= ey else (ya, xa)
                    c = hi - 3 ** k * lo
                    okk += k <= 4 + H; okint += 1
                    ratio = abs(c) / 3 ** k / 1.5 ** H if c else 0.0
                    worst = max(worst, ratio); okc += ratio <= 36
    print(f"pert: exact identity T^H(arm(x)) = T^H(arm(0)) + 3^(N+o) Z(x): {okid}/{n}; relative states {okint}: k<=4+H: {okk}, |c|/3^k <= 36(3/2)^H: {okc} (max ratio {worst:.3f})")

# ---------- greedy end-to-end ----------
REQ = ((1, 4, 66, 804), (17, 0, 42, 517))
USE_POLICY = True
def state(P, p, s, req):
    """None if waiting, else (k, c) relative state after the H fixed steps (independent of the Q/Z formalism)."""
    v, d = vd(P, p, s)
    if s <= v: return None
    m, j, f, n0 = req; H = 3 + s + v; mod = 1 << H
    e = (n0 + f * peval(P, p)) % (mod >> 2) if H > 2 else 0
    z = pow(3, e, mod)
    (xa, xo), (ya, yo) = cleared(3 ** j * z - m, H), cleared(z - 1, H)
    k = j + xo - yo
    c = xa - 3 ** k * ya if k >= 0 else ya - 3 ** (-k) * xa
    return abs(k), c

class Req:
    """one request (pair of arms) followed incrementally along the prefix; same quantities as state()."""
    def __init__(self, P, req): self.P, self.req, self.act = P, req, False
    def child(self, p, s):
        """request at the prefix (p, s) reached from self's prefix by one more bit."""
        r = Req(self.P, self.req); m, j, f, n0 = self.req
        v, d = vd(self.P, p, s)
        if s <= v:
            r.beta = 2 * v + 4 * d + 2 + (v + 1 - s); return r
        H = 3 + s + v; mod = 1 << H
        z = pow(3, (n0 + f * peval(self.P, p)) % (mod >> 2), mod)
        r.act = True; r.H = H; r.z = z
        if not self.act:
            (r.xa, xo), (r.ya, yo) = cleared(3 ** j * z - m, H), cleared(z - 1, H)
            r.xo, r.yo, r.xp, r.yp = xo, yo, 3 ** (j + xo), 3 ** yo
        else:
            assert H == self.H + 1 and (z - self.z) % (1 << self.H) == 0
            dl = (z - self.z) >> self.H
            X = self.xa + self.xp * dl; Y = self.ya + self.yp * dl
            r.xo, r.xp = (self.xo + 1, self.xp * 3) if X & 1 else (self.xo, self.xp)
            r.yo, r.yp = (self.yo + 1, self.yp * 3) if Y & 1 else (self.yo, self.yp)
            r.xa, r.ya = T(X), T(Y)
        return r
    def kc(self):
        k = self.req[1] + self.xo - self.yo
        c = self.xa - 3 ** k * self.ya if k >= 0 else self.ya - 3 ** (-k) * self.xa
        return abs(k), c
    def done(self): return self.act and self.req[1] + self.xo == self.yo and self.xa == self.ya
    def score(self):
        if not self.act: return 40.0 * self.beta + 60
        k, c = self.kc()
        if k == 0 and c == 0: return 0.0
        g = math.log(3 ** k + abs(c)) / math.log(3)      # effective gap: log_3(3^k + |c|)
        base = (g + 6) ** 2
        # near zero a plain gap score cycles (0,1) <-> (1,-1) forever; the note's policy length l repairs this
        if USE_POLICY and abs(c) < 1 << 40 and (k == 0 or (k == 1 and c > 0)):
            return min(base, 8.0 * pol_len(k, abs(c) if k == 0 else c))
        return base

def greedy(polys, maxbits=1500, policy=True):
    global USE_POLICY
    USE_POLICY = policy
    p = 0; s = 0
    cur = [Req(P, r) for P in polys for r in REQ]
    while s < maxbits:
        ch = [[q if q.act and q.done() else q.child(p + (b << s), s + 1) for q in cur] for b in (0, 1)]
        tot = [sum(q.score() for q in ch[b]) for b in (0, 1)]
        b = 0 if tot[0] <= tot[1] else 1
        p += b << s; s += 1; cur = ch[b]
        if all(q.act and q.done() for q in cur): return p, s
    return None, s

def verify(polys, p, s, lifts=3, seed=9):
    """independent check in the style of certificate I: residue of 3^exponent, step until equal forms."""
    rng = random.Random(seed); ok = True; mx = 0
    K = 2 * s + 8
    for P in polys:
        for (m, j, f, n0) in REQ:
            hs = set()
            for _ in range(lifts):
                u = p + (rng.getrandbits(64) << s)
                e = (n0 + f * peval(P, u)) % (1 << (K - 2))
                z = pow(3, e, 1 << K)
                x, y, k = 3 ** j * z - m, z - 1, j; h = None
                for i in range(K + 1):
                    if k == 0 and x == y: h = i; break
                    k += (x & 1) - (y & 1); x, y = T(x), T(y)
                hs.add(h)
            ok &= len(hs) == 1 and None not in hs
            if None not in hs: mx = max(mx, max(hs))
    return ok, mx

def part_greedy():
    rng = random.Random(8)
    sets = []
    for m in (4, 8, 16):
        sets.append((f"offsets 0..{m-1}", [[c, 1] for c in range(m)]))
        sets.append((f"{m} random 200-bit offsets", [[rng.getrandbits(200), 1] for _ in range(m)]))
        sets.append((f"offsets i*2^60, i<{m}", [[i << 60, 1] for i in range(m)]))
        sets.append((f"offsets 1+i*2^300+random 2^900 multiple, i<{m}", [[1 + (i << 300) + (rng.getrandbits(50) << 900), 1] for i in range(m)]))
    sets.append(("u^2, u^2+1, u^3, u^3+12u, u+5, 3u^4+2", [[0, 0, 1], [1, 0, 1], [0, 0, 0, 1], [0, 12, 0, 1], [5, 1], [2, 0, 0, 0, 3]]))
    sets.append(("u^2+c, c=0..7", [[c, 0, 1] for c in range(8)]))
    p, s = greedy([[0, 1], [1, 1]], maxbits=400, policy=False)
    print("greedy WITHOUT the policy term, offsets 0,1:", "finished at %d bits" % s if p is not None else "not finished in 400 bits: cycles (0,1) <-> (1,-1) (plain gap score; shows why the note adds 2^1630(1-p))")
    for name, polys in sets:
        p, s = greedy(polys)
        if p is not None and len(polys) <= 8:   # cross-check the incremental states against the from-scratch state()
            assert all(state(P, p, s, r) == (0, 0) for P in polys for r in REQ)
        if p is None: print(f"greedy {name}: not finished in {s} bits (heuristic only; says nothing about the theorem)"); continue
        ok, mx = verify(polys, p, s)
        # negative control: flip a low bit of the class
        okn, _ = verify(polys, p ^ 2, s)
        print(f"greedy {name}: all {2*len(polys)} requests merged on a class mod 2^{s}; independent replay on 3 lifts: {ok} (max clock {mx} <= 2s+3 = {2*s+3}: {mx <= 2*s+3}); class with bit 1 flipped passes: {okn}", flush=True)

def part_worlds():
    """controls 1/12/16: the same two pairs in 3x+d worlds, random 3000-bit z (merger half only)."""
    rng = random.Random(12); zs = [rng.getrandbits(3000) | 1 for _ in range(40)]
    for d in (1, -1, 5, 7, 13):
        res = []
        for (m, j) in ((1, 4), (17, 0)):
            cnt = 0
            for z in zs:
                x, y, k = 3 ** j * z - m, z - 1, j
                for h in range(3001):
                    if k == 0 and x == y: cnt += 1; break
                    k += (x & 1) - (y & 1)
                    x = (3 * x + d) >> 1 if x & 1 else x >> 1
                    y = (3 * y + d) >> 1 if y & 1 else y >> 1
            res.append(cnt)
        print(f"worlds d={d:3d}: pair (3^(N+4)-1, 3^N-1) [offset 80] merges {res[0]}/40; pair (3^N-17, 3^N-1) [offset 16] merges {res[1]}/40 within 3000 steps")

if __name__ == '__main__':
    for a in (sys.argv[1:] or ['chain', 'udrop', 'adrift', 'policy', 'vdrift', 'poly', 'pert', 'greedy', 'worlds']):
        globals()['part_' + a]()
