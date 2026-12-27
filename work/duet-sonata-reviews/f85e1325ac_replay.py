# Own replay for n-f85e1325ac (Sonata). Tiles S=(p=4,M=3,E={0,1}), P=(p=8,M=9,E={0,2,5}).
# rows (delta,z)=(b-a, a-2b+c) distinct. (A,Z)_{WT} = p_T (A,Z)_W + M_W (delta_T, z_T).
import sys, itertools, math
from collections import Counter, defaultdict
T = {'S': (4, 3, (0, 1)), 'P': (8, 9, (0, 2, 5))}
def rows(t):
    E = T[t][2]
    return sorted({(b-a, a-2*b+c) for a in E for b in E for c in E})
def brute(word):
    recs = [(0, 0)]; pW = 1; MW = 1
    for t in word:
        p, M, _ = T[t]
        recs = [(p*A + MW*d, p*Z + MW*z) for (A, Z) in recs for (d, z) in rows(t)]
        pW *= p; MW *= M
    groups = defaultdict(Counter)
    for A, Z in recs: groups[Z % pW][A % pW] += 1
    Q = 0; mx = 0
    for r, c in groups.items():
        # energy = sum over s of (number of ordered pairs with sum s)^2
        sums = Counter()
        items = list(c.items())
        for a1, m1 in items:
            for a2, m2 in items: sums[(a1+a2) % pW] += m1*m2
        e = sum(v*v for v in sums.values()); Q += e; mx = max(mx, e)
    return len(recs), Q, mx
def dvecs(t):
    c = Counter()
    R = rows(t)
    for r1 in R:
        for r2 in R:
            for r3 in R:
                for r4 in R:
                    c[(r1[1]-r4[1], r2[1]-r4[1], r3[1]-r4[1], r1[0]+r2[0]-r3[0]-r4[0])] += 1
    p = T[t][0]; byres = defaultdict(list)
    for d, m in c.items(): byres[tuple(x % p for x in d)].append((d, m))
    return byres
DV = {t: dvecs(t) for t in T}
def dp(word):
    st = {(0, 0, 0, 0): 1}
    for t in reversed(word):
        p, M, _ = T[t]; new = defaultdict(int); by = DV[t]
        for v, w in st.items():
            key = tuple((-M*x) % p for x in v)
            for d, m in by.get(key, ()):
                nv = tuple((M*x + y)//p for x, y in zip(v, d))
                new[nv] += w*m
        st = new
    return len(st), sum(st.values())
if __name__ == "__main__":
    for w in ("S", "P", "SP", "PS", "SPP", "SPPP"):
        n, Q, mx = brute(w); ns, Qd = dp(w)
        print(w, "records", n, "Q brute", Q, "Q dp", Qd, "max_r E", mx, "log3 max %.4f" % (math.log(mx)/math.log(3)))
    qS = brute("S")[1]; qP = brute("P")[1]
    print("product check: Q_SP=%d <= Q_S*Q_P=%d ; Q_SPP=%d <= %d" % (brute("SP")[1], qS*qP, brute("SPP")[1], qS*qP*qP))
    for name, w in (("AC", "SPP"+"SPPPSPP"), ("CA", "SPPPSPP"+"SPP")):
        ns, Qd = dp(w); print(name, "final states", ns, "Q", Qd, "log3 %.4f" % (math.log(Qd)/math.log(3)), flush=True)
