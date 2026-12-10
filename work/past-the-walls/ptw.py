"""Past the -1 walls: exact checks at row 314 (Dunderpate, exploration).
Labels (ThreeSourceNormalForms.src314): L = 1 + 2^a n, U = 1 + 2^(a+4) n, 46+162z = 2^a n, n odd, n = r81 mod 81.
Wall point nu = -3^(-Gam), Gam = floor((a+3)/2).  Shell coordinate: 3^Gam n + 1 = 2^V w.
usage: ptw.py shell | basins | enum aLo aHi kmax capmul | dist a... | mirror a Vmax"""
import sys, os, math, json
from fractions import Fraction as F

def T(x):  # shortcut map on Z or on rationals with odd denominator
    if isinstance(x, int): return (3*x+1)//2 if x & 1 else x//2
    return (3*x+1)/2 if x.numerator & 1 else x/2
def r81_of(a): return 46 * pow(pow(2, a, 81), -1, 81) % 81
def v2(x):
    v = 0
    while x % 2 == 0: x //= 2; v += 1
    return v
def cyc(x, lim=100000):
    """limit cycle (its minimum in absolute value) of a rational with odd denominator"""
    x = F(x); seen = {}
    for i in range(lim):
        if x in seen: 
            c = [x]; y = T(x)
            while y != x: c.append(y); y = T(y)
            return min(c, key=abs)
        seen[x] = i; x = T(x)
    return None
def merge(x, y, lim=3000):
    """first common value of two integer orbits (steps_x, steps_y) or None"""
    sx = {}; 
    for i in range(lim):
        sx.setdefault(x, i); x = T(x)
    for j in range(lim):
        if y in sx: return sx[y], j
        y = T(y)
    return None

def shell():
    # normal form: a even: U ~ 2^V w - 1, L ~ 1 + 2^(V-2) w ; a odd: U ~ 2^(V+1) w - 1, L ~ 1 + 9*2^(V-6) w
    bad = 0; tot = 0; mx = 0
    for a in range(1, 26):
        Gam = (a+3)//2; r = r81_of(a)
        for n in range(r if r % 2 else r+81, 162*4000, 162):
            N = 3**Gam*n + 1; V = v2(N); w = N >> V
            if a % 2 == 0:
                if V < 2: continue
                u2 = (1 << V)*w - 1; l2 = 1 + (1 << (V-2))*w
            else:
                if V < 6: continue
                u2 = (1 << (V+1))*w - 1; l2 = 1 + 9*(1 << (V-6))*w
            U = 1 + (1 << (a+4))*n; L = 1 + (1 << a)*n
            # forced identities: orbits must coincide after a bounded number of steps (a+V+8)
            def same(x, y):
                ox = [x]; oy = [y]
                for _ in range(a+V+12): ox.append(T(ox[-1])); oy.append(T(oy[-1]))
                return bool(set(ox[-14:]) & set(oy))
            tot += 1
            if not (same(U, u2) and same(L, l2)): bad += 1
            mx = max(mx, V)
    print(f"shell normal form: {tot} cofactors tested (a=1..25), failures {bad}, largest V seen {mx}")

def basins():
    for a in range(1, 26):
        Gam = (a+3)//2; nu = F(-1, 3**Gam)
        U = 1 + 2**(a+4)*nu; L = 1 + 2**a*nu; B = (U+1)/9
        print(f"a={a} Gam={Gam} cycle(U(nu))={cyc(U)} cycle(L(nu))={cyc(L)} cycle(B(nu))={cyc(B)} B(nu)={B}")
    # row 303: lower X_(a-1), upper X_(a+1), nu = -3^(-floor(a/2))
    out = []
    for a in range(4, 27):
        nu = F(-1, 3**(a//2)); out.append((a, str(cyc(1 + 2**(a+1)*nu)), str(cyc(1 + 2**(a-1)*nu))))
    print("row 303 (a, cycle upper, cycle lower):", out)

W1 = 3641; W = {0: 1, 1: W1, 2: W1**2, 3: 3073*W1**2, 4: 2308*3073*W1**2, 5: 24583*2308*3073*W1**2}
def weight(c):
    """exact TriplingNineStackedThree.rank weight of a parent c = 1 mod 9, from c mod 64"""
    ch = 152*W[5]
    if c & 1: return 1 if c % 16 == 11 else ch
    m = c % 16
    if m == 10: return W[5]
    if m == 14: return W[4]
    if m in (2, 4): return 1 if c % 32 in (18, 20) else ch
    if m == 6: return W[3] if c % 32 == 22 else ch
    if m == 8: return W[2] if c % 64 == 56 else ch
    if m == 12: return W[1] if c % 64 == 12 else ch
    return ch
def mod2k(q, k): return q.numerator * pow(q.denominator, -1, 1 << k) % (1 << k)
def halv_to_m1(y, D):
    h = 0
    while y != -1:
        if y > -1: return False
        if y.numerator & 1: y = (3*y+1)/2
        else:
            y = y/2; h += 1
            if h > D: return False
    return h == D

def grade(a):
    """k + E - (halvings before first reaching -1) for the label U = 1 + 2^(a+4) n at nu (wnest's fact (b))"""
    Gam = (a+3)//2; y = 1 + 2**(a+4)*F(-1, 3**Gam); h = 0
    while y != -1:
        if y.numerator & 1: y = (3*y+1)/2
        else: y = y/2; h += 1
    return a + 4 - h

def enum(a, emin, rw, capmul, fix=True):
    """all helper values h(nu) (any row) with an arm on the U root at nu and M <= capmul * 2^(a+4)/9.
    returns list of (ratio = weight*M/cap, weight, mu, eps, arm, h)"""
    Gam = (a+3)//2; nu = F(-1, 3**Gam); cap = F(2**(a+4), 9); capx = cap*capmul
    res = []; tested = 0; eps = emin
    while True:
        M3 = F(3)**eps
        mumax = math.floor(math.log2(capx / M3)) + 1
        while F(2)**mumax * M3 > capx: mumax -= 1
        gr = grade(a) if fix else Gam
        mumin = gr - 2 - eps
        if mumax < mumin:
            if eps >= 0: break
            eps += 1; continue
        for mu in range(mumin, mumax+1):
            M = F(2)**mu * M3
            w = 1 + M*(nu - rw)
            den = w.denominator; x = 0
            while den % 2 == 0: den //= 2; x += 1
            j = (-w.numerator * pow(9*den, -1, 1 << x)) % (1 << x) if x else 0
            h0 = w + F(9*j, 1 << x)
            for arm in (0, 1):
                D = mu + eps + 2*arm - gr
                if D < 0: continue
                lo = F(-2**D); hi = F(-1)
                if arm == 1: lo = (lo+1)/9; hi = (hi+1)/9
                h = h0 + 9*math.ceil((lo - h0)/9)
                while h <= hi:
                    tested += 1
                    if halv_to_m1(h if arm == 0 else 9*h-1, D):
                        wt = weight(mod2k(h, 6))
                        res.append((wt*M/cap, wt, mu, eps, arm, h))
                    h += 9
        eps += 1
    return tested, res

def run_enum(alo, ahi, kmax, capmul):
    for a in range(alo, ahi+1):
        r = r81_of(a)
        for k in range(kmax+1):
            tested = 0; paid = []; best = None; anyrow = 0
            for t in range(3**k):
                te, res = enum(a, -2-k, r + 81*t, capmul)
                tested += te
                for c in res:
                    if c[1] == 1 and c[0]*capmul <= capmul and False: pass
                    if c[0] < 1: paid.append(c)
                    if c[2] is not None and F(2)**c[2]*F(3)**c[3]*9 <= 2**(a+4): anyrow += 1
                    if best is None or c[0] < best[0]: best = c
            b = None if best is None else (float(best[0]), "w=%d" % best[1] if best[1] < 10**6 else "w>1e6", best[2], best[3], best[4], str(best[5]))
            for c in sorted(paid)[:4]: print("   PAID", float(c[0]), c[1], "mu,eps,arm", c[2], c[3], c[4], "h(nu)", c[5], "c0", c[5] - F(2)**c[2]*F(3)**c[3]*F(-1, 3**((a+3)//2)))
            print(f"a={a} grade={grade(a)} k={k} tested={tested} reach(-1,D) at weight-1 price, any row={anyrow} paid at exact weight={len(paid)} cheapest (weight*M*9/2^(a+4), w, mu, eps, arm, h(nu))={b}", flush=True)

def dist(alist):
    here = os.path.dirname(os.path.abspath(__file__))
    for a in alist:
        d = json.load(open(os.path.join(here, "..", "row314-low", "cert", f"t{a}.json")))
        Gam = (a+3)//2; Vn = d["V_next"]
        closed = {}; 
        for c in d["closed"]:
            V = c["V"]; s = v2(3**Gam*c["r"] + 1)
            s = min(s, V+1)   # s = V+1 means the class contains nu (never closed)
            closed[s] = closed.get(s, 0) + F(1, 2**V)
        row = []
        for s in range(1, Vn-1):
            row.append("%d:%.3f" % (s, float(closed.get(s, 0) * 2**s)))
        print(f"a={a} depth<={Vn-1} closed share inside shell V (V:share) " + " ".join(row), flush=True)

def mirror(a, Vmax):
    # negative cofactors in the class of nu: w < 0 in the ternary class; compare limit cycles of the two labels
    Gam = (a+3)//2; r = r81_of(a); mod = 3**(Gam+4)
    out = []
    for V in range(8, Vmax+1):
        # 3^Gam n + 1 = 2^V w, n = r mod 81, n odd (automatic for w odd... n parity: 2^V w - 1 odd) ; w odd
        target = (3**Gam * r + 1) * pow(2**V, -1, mod) % mod
        w = target - mod; found = None; cnt = 0; fails = 0
        while cnt < 60:
            if w % 2:
                if a % 2 == 0: u = (1 << V)*w - 1; l = 1 + (1 << (V-2))*w
                else: u = (1 << (V+1))*w - 1; l = 1 + 9*(1 << (V-6))*w
                cu = cyc(u); cl = cyc(l); cnt += 1
                if cu != cl:
                    fails += 1
                    if found is None: found = (w, str(cu), str(cl))
            w -= mod
        out.append((V, found, f"{fails}/60"))
    print(f"a={a}: per shell V: (V, first negative w with different limit cycles (w, cycle U, cycle L), failures among first 60 negative odd w)")
    for o in out: print("  ", o)

if __name__ == "__main__":
    c = sys.argv[1]
    if c == "shell": shell()
    elif c == "basins": basins()
    elif c == "enum": run_enum(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]))
    elif c == "dist": dist([int(x) for x in sys.argv[2:]])
    elif c == "mirror": mirror(int(sys.argv[2]), int(sys.argv[3]))
