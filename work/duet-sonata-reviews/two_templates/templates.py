# Own replay (Sonata) for part m-369cf00fd134, items (1), (2), (4): @anton's n-11a64d064e. Exact integers and rationals.
from fractions import Fraction as Fr
from math import gcd
import random, itertools, sys
def CD(w):                      # T_w(x) = (3^k x + C)/2^n ; returns (C, D, n, k)
    C = 0; k = 0
    for n, ch in enumerate(w):  # appending bit b: C(Ub) = 3^b C(U) + 2^n b
        b = int(ch); C = 3**b*C + 2**n*b; k += b
    return C, 2**len(w) - 3**k, len(w), k
def g(P, Q): cp, dp = CD(P)[:2]; cq, dq = CD(Q)[:2]; return cp*dq - cq*dp
def marks(t): return [i for i in range(len(t) - 1) if t[i:i + 2] == "01"]
def swap(t, i): return t[:i] + "10" + t[i + 2:]
def unit23(v):
    v = abs(v)
    if v == 0: return False
    for p in (2, 3):
        while v % p == 0: v //= p
    return v == 1
random.seed(7)
# ---- (1a) word identities
ok = True; n = 0
for _ in range(20000):
    P = "".join(random.choice("01") for _ in range(random.randrange(1, 7))); Q = "".join(random.choice("01") for _ in range(random.randrange(1, 7)))
    cp, dp, np_, kp = CD(P); cq, dq, nq, kq = CD(Q)
    ok &= CD(P + Q)[0] == 3**kq*cp + 2**np_*cq and CD(P + Q)[1] == 3**kq*dp + 2**np_*dq
    ok &= g(P, Q) == CD(Q + P)[0] - CD(P + Q)[0] and g(P + Q, Q) == 3**kq*g(P, Q) and g(Q + P, Q) == 2**nq*g(P, Q); n += 1
print("(1a) concatenation rule for C and D; g(P,Q) = C(QP) - C(PQ); g(PQ,Q) = 3^k(Q) g; g(QP,Q) = 2^n(Q) g: %d random pairs, all hold: %s" % (n, ok))
print("     g(011,001) = %d, g(011,1001) = %d, g(01,0111) = %d, C(01) = %d, C(10) = %d" % (g("011", "001"), g("011", "1001"), g("01", "0111"), CD("01")[0], CD("10")[0]))
# ---- (1b) g C'(W) = A C(W) + B D(W), and the order argument over the rationals
def versions(P, Q, m1, m2):      # each mark = (template index 0/1, position); returns the two changed template pairs
    out = []
    for (t, i) in (m1, m2):
        T = [P, Q]; T[t] = swap(T[t], i); out.append(tuple(T))
    return out
def orbit(x, w):
    xs = [x]
    for ch in w: x = (3*x + 1)/2 if ch == "1" else x/2; xs.append(x)
    return xs
tested = idfail = ordfail = same_tpl = 0
pairs = [("011", "001"), ("011", "1001"), ("101", "01")]
for trial in range(12000):
    if trial % 2: P, Q = random.choice(pairs)
    else:
        P = "".join(random.choice("01") for _ in range(random.randrange(2, 7))); Q = "".join(random.choice("01") for _ in range(random.randrange(2, 7)))
    ms = [(0, i) for i in marks(P)] + [(1, i) for i in marks(Q)]
    if len(ms) < 2 or g(P, Q) == 0: continue
    m1, m2 = random.sample(ms, 2)
    seq = [random.randrange(2) for _ in range(random.randrange(2, 9))]
    if m1[0] not in seq or m2[0] not in seq: continue
    W = "".join((P, Q)[s] for s in seq); C, D = CD(W)[:2]
    if D <= 0: continue
    x = Fr(C, D); tested += 1; same_tpl += (m1[0] == m2[0])
    comp = []
    for (P2, Q2) in versions(P, Q, m1, m2):
        W2 = "".join((P2, Q2)[s] for s in seq); C2 = CD(W2)[0]
        A = CD(P2)[0]*CD(Q)[1] - CD(Q2)[0]*CD(P)[1]; Bc = CD(P)[0]*CD(Q2)[0] - CD(Q)[0]*CD(P2)[0]
        if g(P, Q)*C2 != A*C + Bc*D or g(P, Q)*C2 != D*(A*x + Bc) or not (0 < C2 < C): idfail += 1
        comp.append(orbit(Fr(C2, D), W2))
    xs = orbit(x, W)
    if any(min(comp[0][t], comp[1][t]) >= xs[t] for t in range(len(W))): ordfail += 1
print("(1b) %d random marked parses with D(W) > 0 (%d with both marks in one template): failures of g C'(W) = A C(W) + B D(W) = D(W)(A x + B) or of 0 < C' < C: %d ; dates where neither companion is strictly below: %d" % (tested, same_tpl, idfail, ordfail))
# ---- (2) alpha, beta
def alpha_beta(seq, P, Q):
    a = b = 0; nb = 0; ks = [CD((P, Q)[s])[3] for s in seq]; ns = [CD((P, Q)[s])[2] for s in seq]
    for i, s in enumerate(seq):
        term = 2**sum(ns[:i])*3**sum(ks[i + 1:])
        if s == 0: a += term
        else: b += term
    return a, b
def parses(W):                   # all (P, Q, seq) with W = concatenation, P first, both used
    N = len(W); out = []
    for lp in range(1, N):
        P = W[:lp]; i = 0
        while W.startswith(P, i*lp) and (i + 1)*lp <= N: i += 1
        for c in range(1, i + 1):
            st = c*lp
            for lq in range(1, N - st + 1):
                Q = W[st:st + lq]
                if Q == P: continue
                res = []
                def rec(pos, seq):
                    if len(res) > 3: return
                    if pos == N:
                        if 1 in seq: res.append(tuple(seq))
                        return
                    if W.startswith(P, pos): rec(pos + lp, seq + [0])
                    if W.startswith(Q, pos): rec(pos + lq, seq + [1])
                rec(0, [])
                for seq in res: out.append((P, Q, seq))
    return out
ok = True; cnt = 0
for _ in range(4000):
    P = "".join(random.choice("01") for _ in range(random.randrange(1, 6))); Q = "".join(random.choice("01") for _ in range(random.randrange(1, 6)))
    seq = [random.randrange(2) for _ in range(random.randrange(1, 9))]; W = "".join((P, Q)[s] for s in seq); C, D = CD(W)[:2]
    a, b = alpha_beta(seq, P, Q); cp, dp = CD(P)[:2]; cq, dq = CD(Q)[:2]
    ok &= (C == a*cp + b*cq and D == a*dp + b*dq and a*g(P, Q) == C*dq - D*cq and b*g(P, Q) == cp*D - dp*C); cnt += 1
print("(2a) (C(W), D(W)) = alpha (C(P), D(P)) + beta (C(Q), D(Q)); alpha g = C(W) D(Q) - D(W) C(Q); beta g = C(P) D(W) - D(P) C(W): %d random parses, all hold: %s" % (cnt, ok))
# actual integer cycles: negative integers for 3x+1 (words with D | C), all rotations, all two-template parses
def T(x): return (3*x + 1)//2 if x % 2 else x//2
def word_of(x):
    w = ""; y = x
    while True:
        w += str(y % 2); y = T(y)
        if y == x: return w
stats = {}
for x0 in (-5, -17):
    w0 = word_of(x0)
    for rep in (1, 2):
        for r in range(len(w0)):
            W = (w0[r:] + w0[:r])*rep; C, D = CD(W)[:2]; assert C % D == 0
            for (P, Q, seq) in parses(W):
                a, b = alpha_beta(seq, P, Q); gg = g(P, Q)
                k = (gcd(abs(D), abs(gg)) == 1, a % D == 0 and b % D == 0)
                stats[(x0, rep) + k] = stats.get((x0, rep) + k, 0) + 1
print("(2b) cycles of -5 and -17 (period and doubled period), every rotation and two-template parse; counts keyed by (cycle, repeats, gcd(D,g)=1, D divides alpha and beta):")
for k in sorted(stats): print("     ", k, stats[k])
