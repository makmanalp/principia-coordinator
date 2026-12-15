"""Claims (2)/(3): (a) exact first-visit row counts N_d(y,n,A) (odd unit starts first visiting y at step A
with n odd inputs) in worlds 3x+d, by inverse BFS; compare (1/n) ln N with the claimed rate
f(a) = a ln a - (a-1) ln(a-1) - ln 3 (a = A/n; G = ln(4/3) at a = 2).
(b) world check of (2): pairs (S, 9S-d), S = 9j+1, with simultaneous first visits to a target on a cycle,
odd counts differing by 2."""
import math, sys
def f(a): return a*math.log(a) - (a-1)*math.log(a-1) - math.log(3)

def row_counts(d, y, A, nset):
    # level i: dict value -> list of odd counts (multiset via dict of (k)->count)
    cur = {y: {0: 1}}
    for i in range(1, A + 1):
        nxt = {}
        for v, ks in cur.items():
            preds = [(2*v, 0)]
            if (2*v - d) % 3 == 0:
                x = (2*v - d)//3
                if x > 0: preds.append((x, 1))
            for x, o in preds:
                if x == y: continue  # first visit: no earlier passage through y
                dd = nxt.setdefault(x, {})
                for k, c in ks.items():
                    kk = k + o
                    # prune: need some n in nset reachable
                    if kk > max(nset) or kk + (A - i) < min(nset): continue
                    dd[kk] = dd.get(kk, 0) + c
        cur = {x: ks for x, ks in nxt.items() if ks}
    out = {n: 0 for n in nset}
    for x, ks in cur.items():
        if x % 2 == 1 and x % 3 != 0:
            for k, c in ks.items():
                if k in out: out[k] += c
    return out

if sys.argv[1] == "rows":
    d, y, nmax = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    print(f"world 3x{d:+d}, target {y}: N(y,n,2n), (1/n)ln N vs G={math.log(4/3):.4f}")
    for n in range(4, nmax + 1, 2):
        N = row_counts(d, y, 2*n, {n})[n]
        print(f"  n={n:3d} A={2*n:3d} N={N:9d} (4/3)^n={(4/3)**n:9.1f} ratio={N/(4/3)**n:7.3f} rate={math.log(N)/n if N else float('nan'):.4f}")
elif sys.argv[1] == "noncentral":
    d, y, n = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    for A in range(int(1.9*n), int(2.45*n) + 1, 2):
        N = row_counts(d, y, A, {n})[n]
        print(f"  n={n} A={A} a={A/n:.3f} N={N} rate={math.log(N)/n if N else float('nan'):.4f} f(a)={f(A/n):.4f}")
elif sys.argv[1] == "pairs":
    d, y, J, cap = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    def fv(x):
        h = 0
        for s in range(cap):
            if x == y: return s, h
            if x & 1: x = (3*x + d) >> 1; h += 1
            else: x >>= 1
        return None
    hits = 0; run = best = 0; ex = None
    for j in range(J):
        S = 9*j + 1
        a, b = fv(S), fv(9*S - d)
        if a and b and a[0] == b[0] and a[1] == b[1] + 2:
            hits += 1; run += 1; best = max(best, run)
            if ex is None: ex = (S, a, b)
        else: run = 0
    print(f"world 3x{d:+d} target {y}: {hits}/{J} indices j<{J} with S=9j+1, 9S-({d}) first visiting {y} simultaneously with counts (n, n-2); longest run {best}; first {ex}")
