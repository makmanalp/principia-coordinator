# Own code (Sonata), part m-830ec9150d52: details of a flagged cycle (exact integers) and the smaller cycle the theorem promises.
import sys
from math import gcd
def CD(w):
    C = 0; k = 0
    for n, ch in enumerate(w):
        b = int(ch); C = 3**b*C + 2**n*b; k += b
    return C, 2**len(w) - 3**k, len(w), k
def parse(w, P, Q):
    N = len(w); fail = set()
    def rec(pos, seq):
        if pos == N: return seq
        if pos in fail: return None
        for t, T in ((0, P), (1, Q)):
            if w.startswith(T, pos):
                r = rec(pos + len(T), seq + [t])
                if r is not None: return r
        fail.add(pos); return None
    return rec(0, [])
def T(x, q): return x//2 if x % 2 == 0 else (3*x + q)//2
def cyc(x, q):
    out = [x]; y = T(x, q)
    while y != x: out.append(y); y = T(y, q)
    return out
q, mn, word = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
N = len(word); C, D, _, K = CD(word); a = D//gcd(D, q)
assert q*C == D*mn
best = None
for r in range(N):
    w = word[r:] + word[:r]
    for lp in range(1, N):
        P = w[:lp]; reps = 0
        while w.startswith(P, reps*lp) and (reps + 1)*lp <= N: reps += 1
        for c in range(1, reps + 1):
            st = c*lp
            for lq in range(1, N - st + 1):
                Q = w[st:st + lq]
                if Q == P: continue
                seq = parse(w, P, Q)
                if not seq or len(seq) < 3 or 0 not in seq or 1 not in seq: continue
                h = l = 0; nb = 0; ka = K
                for t in seq:
                    Tm = (P, Q)[t]; ka -= Tm.count("1"); term = 2**nb*3**ka
                    if t: l += term
                    else: h += term
                    nb += len(Tm)
                assert CD(w)[0] == h*CD(P)[0] + l*CD(Q)[0] and CD(w)[1] == h*CD(P)[1] + l*CD(Q)[1]
                d = a//gcd(a, gcd(h, l)); m = P.count("01"); n = Q.count("01")
                if m + n > d and (best is None or (m + n - d) > best[0]): best = (m + n - d, r, w, P, Q, seq, h, l, d, m, n)
_, r, w, P, Q, seq, h, l, d, m, n = best
g = CD(P)[0]*CD(Q)[1] - CD(Q)[0]*CD(P)[1]
print("q = %d, minimum %d, N = %d, K = %d, D(W) = %d, a = %d" % (q, mn, N, K, D, a))
print("rotation by %d: W = %s = %s with P = %s, Q = %s" % (r, w, " ".join("PQ"[t] for t in seq), P, Q))
print("h = %d, l = %d, gcd(a, h, l) = %d, d = %d ; marks 01: %d in P, %d in Q ; g(P,Q) = %d, gcd(D(W), g) = %d, gcd(a, g) = %d" % (h, l, gcd(a, gcd(h, l)), d, m, n, g, gcd(D, abs(g)), gcd(a, abs(g))))
# all nontrivial cycles of 3x+q with the same (N, K) found below the minimum
small = []
for s in range(1, mn):
    x = s; k = 0; ok = False
    for i in range(N):
        k += x & 1; x = T(x, q)
        if x < s: break
    else: ok = (x == s and k == K)
    if ok and min(cyc(s, q)) == s and len(cyc(s, q)) == N: small.append(s)
print("minima of cycles with the same (N, K) below it:", small)
