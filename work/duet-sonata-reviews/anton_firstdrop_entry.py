# Own test (Sonata) of @anton's handoff 4/5-5/5 ("First-drop endpoints and caller multiplicity"): exact arithmetic only.
# T(2x) = x, T(2x+1) = 3x+2; p(x) = floor(log2 x); d_i(x) = 3^(odd steps among the first i) / 2^i; q = 1414213^2 / (2*10^12).
# Stop on H = {x : d_p(x)(x) >= q^p / 512}; otherwise jump to T^k x at the first k with d_k(x) < q^p / 4.
# Callers: v = (2^g b - 1)/3, a reverse word of n gaps in the cone |t_i - 2i| <= i/1000 + D, source x, then u = (2^j T(x) - 1)/3 = 1 mod 6.
import random, math
QN, QD = 1414213**2, 2*10**12
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def stop(x):
    jumps = []
    while True:
        p = x.bit_length() - 1
        qn, qd = QN**p, QD**p
        y, a, first = x, 0, None
        for k in range(1, p + 1):
            if y & 1: a += 1
            y = T(y)
            if first is None and 3**a * 4 * qd < (1 << k) * qn: first = (k, y)     # d_k < q^p / 4
        if 3**a * 512 * qd >= (1 << p) * qn: return x, jumps                      # d_p >= q^p / 512 : x in H
        x = first[1]; jumps.append(x)
def lists(b):
    P = b.bit_length() - 1; y, a = b, 0
    for _ in range(P):
        if y & 1: a += 1
        y = T(y)
    def inH(j):
        p = P + j
        return 3**a * 512 * QD**p >= (1 << p) * QN**p
    r = max(j for j in range(0, 200) if inH(j))
    assert all(inH(j) for j in range(r + 1))
    eta = -math.log2(QN/QD)
    f = lambda j: j - 3 - math.floor(eta*(P + j))
    return r, f(r + 1), (3**a, 1 << P)
rnd = random.Random(11)
def geom():
    g = 1
    while rnd.random() < .5: g += 1
    return g
def caller(b, g, n, D):
    v = ((1 << g)*b - 1)//3
    w, t = v, 0
    for i in range(1, n + 1):
        for _ in range(2000):
            gi = geom()
            if ((1 << gi)*w - 1) % 3 == 0 and abs(t + gi - 2*i) <= i/1000 + D: break
        else: return None
        w = ((1 << gi)*w - 1)//3; t += gi
    y = T(w)
    j = next(j for j in range(1, 7) if ((1 << j)*y) % 18 == 4)
    u = ((1 << j)*y - 1)//3
    assert u % 6 == 1 and u < 43*w
    z = u
    for _ in range(j): z = T(z)
    assert z == y
    return u
for b in (7, 37, 149, 5, 11, 13, 17, 19, 23, 25, 29, 31):
    r, lo, d = lists(b)
    if d[0]*128 < d[1]: print("b = %d: d_P(b) < 1/128, skipped" % b); continue
    out = []
    for D in (3, 8):
        for g in [gg for gg in range(20, 400) if ((1 << gg)*b - 1) % 3 == 0][::37]:
            tot = bad = 0; ends = {}
            for n in (1, 2, 5, 10, 20, 40, 80):
                for _ in range(6):
                    u = caller(b, g, n, D)
                    if u is None: continue
                    e, jumps = stop(u); tot += 1
                    k = None
                    if e % b == 0 and (e//b) & (e//b - 1) == 0: k = (e//b).bit_length() - 1
                    if k is None or not (lo <= k <= r): bad += 1
                    ends[k] = ends.get(k, 0) + 1
            out.append((D, g, tot, bad, sorted(ends.items(), key=str)))
    worst = [o for o in out if o[3]]
    print("b = %d: r = %d, list exponents %d..%d (endpoints %s); runs %d, callers %d, outside the list %d%s" % (
        b, r, lo, r, [b << j for j in range(lo, r + 1)], len(out), sum(o[2] for o in out), sum(o[3] for o in out),
        "; failing (D, g, callers, outside, endpoints): " + str(worst[:4]) if worst else ""))
