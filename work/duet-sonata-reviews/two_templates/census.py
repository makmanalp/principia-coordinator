# Own code (Sonata), part m-369cf00fd134, items (2) and (4). Uses templates.py functions (own file).
import sys, itertools
from math import gcd
sys.argv = ["x"]
import importlib.util, io, contextlib
spec = importlib.util.spec_from_file_location("tpl", "" + __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "templates.py") + "")
tpl = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(tpl)
CD, g, marks, parses, alpha_beta, unit23, word_of = tpl.CD, tpl.g, tpl.marks, tpl.parses, tpl.alpha_beta, tpl.unit23, tpl.word_of
# (2c) a parse of the -17 cycle with gcd(D, g) = 1 whose g has a prime p >= 5: repeat the period r times so that p divides D(U^r)
U0 = word_of(-17); found = None; gs = set()
for r in range(len(U0)):
    U = U0[r:] + U0[:r]; C, D = CD(U)[:2]
    for (P, Q, seq) in parses(U):
        gg = g(P, Q)
        if gcd(abs(D), abs(gg)) == 1:
            gs.add(gg)
            if not unit23(gg) and found is None: found = (U, P, Q, seq, gg)
print("(2c) -17 cycle: values of g over parses with gcd(D, g) = 1:", sorted(gs))
if found:
    U, P, Q, seq, gg = found; N, K = CD(U)[2:]
    v = abs(gg)
    for p in (2, 3):
        while v % p == 0: v //= p
    p = next(q for q in range(5, v + 1) if v % q == 0)
    r = next(r for r in range(1, 2000) if (2**(r*N) - 3**(r*K)) % p == 0)
    W = U*r; Cw, Dw = CD(W)[:2]; a, b = alpha_beta(seq*r, P, Q)
    print("     example: U = %s, P = %s, Q = %s, g = %d, prime %d, repeats r = %d: D(U^r) divides C: %s ; divides alpha: %s ; divides beta: %s ; gcd(D(U^r), g) = %d" % (U, P, Q, gg, p, r, Cw % Dw == 0, a % Dw == 0, b % Dw == 0, gcd(abs(Dw), abs(gg))))
# (4) the five (N, K) of the critic: membership of each primitive necklace in E3, ECS, E1
def necklaces(N, K):
    seen = set(); out = []
    for ones in itertools.combinations(range(N), K):
        w = "".join("1" if i in ones else "0" for i in range(N))
        rots = [w[i:] + w[:i] for i in range(N)]; m = min(rots)
        if m in seen: continue
        seen.add(m)
        if len(set(rots)) == N: out.append(m)
    return out
def in_E3(w):
    N = len(w)
    for r in range(N):
        u = w[r:] + w[:r]
        if u[-1] != "0": continue
        runs = [len(t) for t in u[:-1].split("0")]
        if any(j not in (1, 2, 3) for j in runs): return False
        L = len(runs); s = "".join(map(str, runs))
        if any(runs[i] == 3 and runs[(i + 1) % L] != 1 for i in range(L)): return False
        return "3121" not in (s*5)
    return False
def in_ECS(w):                      # blocks QV and QQV with |QQV| <= N; two boundaries at different places of the period that reach each other
    N = len(w); w3 = w*3
    for i in range(N):
        for a in range(1, N):
            Q = w3[i:i + a]
            for b in range(1, N - 2*a + 1):
                V = w3[i + a:i + a + b]; B1 = Q + V; B2 = Q + Q + V
                nxt = {}
                for s in range(N):
                    e = []
                    if w3.startswith(B1, s): e.append((s + len(B1)) % N)
                    if w3.startswith(B2, s): e.append((s + len(B2)) % N)
                    if e: nxt[s] = e
                # reach sets
                for s in nxt:
                    seen = set(); st = list(nxt[s])
                    while st:
                        t = st.pop()
                        if t in seen: continue
                        seen.add(t); st.extend(nxt.get(t, []))
                    if s in seen and len(seen) > 1 and any(t != s and t in nxt for t in seen): 
                        # need y != s with s -> y -> s
                        for y in seen:
                            if y == s: continue
                            seen2 = set(); st2 = list(nxt.get(y, []))
                            while st2:
                                t = st2.pop()
                                if t in seen2: continue
                                seen2.add(t); st2.extend(nxt.get(t, []))
                            if s in seen2: return True
    return False
def in_E1(w):                       # returns (some marked parse with g = +-2^a 3^b, some marked parse with gcd(D(W), g) = 1)
    N = len(w); D = CD(w)[1]; u23 = any_ = False
    for r in range(N):
        u = w[r:] + w[:r]
        for (P, Q, seq) in parses(u):
            if len(marks(P)) + len(marks(Q)) < 2: continue
            gg = g(P, Q)
            if gg == 0: continue
            if unit23(gg): u23 = True
            if gcd(abs(D), abs(gg)) == 1: any_ = True
        if u23 and any_: break
    return u23, any_
for (N, K) in ((8, 5), (11, 7), (13, 8), (14, 9), (16, 10)):
    nk = necklaces(N, K); c = dict(u23=0, e1=0, e3=0, ecs=0, left=0); left = []
    for w in nk:
        a, b = in_E1(w); e3 = in_E3(w); ecs = in_ECS(w)
        c["u23"] += a; c["e1"] += b; c["e3"] += e3; c["ecs"] += ecs
        if not (b or e3 or ecs): c["left"] += 1; left.append(w)
    print("(4) N = %d, K = %d, D = %d: primitive necklaces %d ; marked parse with g = +-2^a 3^b: %d ; marked parse with gcd(D, g) = 1: %d ; runs 1,2,3 family: %d ; QV/QQV family: %d ; in none: %d ; first of those: %s" % (N, K, 2**N - 3**K, len(nk), c["u23"], c["e1"], c["e3"], c["ecs"], c["left"], left[:4]))
