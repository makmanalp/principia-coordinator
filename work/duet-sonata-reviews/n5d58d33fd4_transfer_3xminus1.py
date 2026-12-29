# Own numerical test (Sonata) of the transfer D_{F,G}(X) <= C (1 + D_{A,B}(C' X)) of supplement H (n-5d58d33fd4).
# D_{A,B}(X) = sum of 1/n over 1 <= n <= X with b(A(n)) = 1 and b(B(n)) = 0, b an invariant Boolean label.
# (1) 3x+1, b = "reaches 1": every value in range reaches 1, so every D is 0 (vacuous).
# (2) 3x-1 (T(x) = x/2, (3x-1)/2): three known cycles, through 1, 5 and 17. Labels: b_c = "ends in the cycle through c". Here the
#     disagreement sets have positive density, so D grows like log X for every pair; the transfer predicts bounded ratios.
import sys, math, itertools
import numpy as np
X = int(sys.argv[1])
forms = [(0, 1), (1, 1), (1, 2), (2, 2), (2, 5), (4, 17), (3, 4)]          # (p, h): n -> 3^p n + h
LIM = 3**4 * X + 18
def classes_minus(lim):
    # cls[m] in {1, 5, 17} for 1 <= m < lim under 3x-1, by descent below the start
    cls = np.zeros(lim, dtype=np.int8)
    for c, cyc in ((1, [1]), (5, [5, 7, 10]), (17, [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34])):
        for v in cyc: cls[v] = c
    for v in range(1, 200):
        x = v; path = []
        while cls[x] == 0 if x < lim else True:
            path.append(x); x = x // 2 if x % 2 == 0 else (3*x - 1)//2
        for y in path:
            if y < lim: cls[y] = cls[x]
    CH = 1 << 22
    for s in range(200, lim, CH):
        m = np.arange(s, min(s + CH, lim), dtype=np.int64); cur = m.copy(); act = np.arange(len(m)); land = np.zeros(len(m), dtype=np.int64)
        while len(act):
            c = cur[act]; c = np.where(c & 1 == 1, (3*c - 1) >> 1, c >> 1); cur[act] = c
            done = c < m[act]; land[act[done]] = c[done]; act = act[~done]
        res = np.zeros(len(m), dtype=np.int8); pending = np.arange(len(m))
        while len(pending):
            l = land[pending]; old = l < s
            res[pending[old]] = cls[l[old]]
            inn = pending[~old]; ready = res[l[~old] - s] != 0
            res[inn[ready]] = res[land[inn[ready]] - s]
            pending = np.nonzero(res == 0)[0]
        cls[s:s + len(m)] = res
    return cls
cls = classes_minus(LIM)
n = np.arange(1, X + 1, dtype=np.int64); inv = 1.0/n
print("3x-1, X = %d: densities of the three basins among m < %d: %s" % (X, LIM, {c: round(float((cls[1:] == c).mean()), 4) for c in (1, 5, 17)}))
vals = {f: cls[3**f[0]*n + f[1]] for f in forms}
cuts = [X//1000, X//100, X//10, X]
for c in (1, 5):
    D = {}
    for A, B in itertools.permutations(forms, 2):
        mask = (vals[A] == c) & (vals[B] != c); cs = np.cumsum(np.where(mask, inv, 0.0))
        D[(A, B)] = [float(cs[k - 1]) for k in cuts]
    ratios = []
    for (F, G), (A, B) in itertools.permutations(D, 2):
        ratios.append((D[(F, G)][-1]/(1 + D[(A, B)][-1]), (F, G), (A, B)))
    worst = max(ratios); least = min(D.values(), key=lambda v: v[-1]); most = max(D.values(), key=lambda v: v[-1])
    print("label 'ends in the cycle through %d': %d ordered pairs of forms ; D(X) ranges from %.3f to %.3f ; D grows per decade by between %.3f and %.3f ; largest D_{F,G}(X)/(1 + D_{A,B}(X)) over all pairs of pairs: %.3f at (F,G) = %s, (A,B) = %s" % (
        c, len(D), least[-1], most[-1], min(v[-1] - v[-2] for v in D.values()), max(v[-1] - v[-2] for v in D.values()), worst[0], worst[1], worst[2]))
    for k in range(len(cuts)):
        r = max(D[fg][k]/(1 + D[ab][k]) for fg in D for ab in D if fg != ab)
        print("    X = %d: largest ratio %.3f" % (cuts[k], r))
