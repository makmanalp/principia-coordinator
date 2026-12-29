# Own replay (Sonata) of the table on p. 7 of supplement E (n-d232be5e45): over all 2^t words W (the next t decisions from X),
# which admit an equality D_5(W) = D_s(V), |V| = t, s in {1, 5, 7, 10}, with p = J(W) - J(V)?
# B_V = sum over odd positions i of 2^i 3^(number of odd positions after i); D_s(V) = B_V - s 3^J(V).
# Rows: (a) s = 1 and p = 0; (b) any s with p = 0, excluding (5, W); (c) sufficient for 16 y < m: s = 1, or p <= -3, or (s = 10 and
# p <= -2); (d) sufficient for y < m: s = 1 or p <= 0, excluding (5, W); (e) any match other than (5, W).
# Claimed at t = 26: 15,400,840 / 37,763,052 / 40,306,363 / 53,852,541 / 60,656,957.
import sys, numpy as np
t = int(sys.argv[1]); n = 1 << t
J = np.zeros(1, dtype=np.int8); B = np.zeros(1, dtype=np.int64)
# build with position 0 as the LOWEST index bit: appending position i as a new high bit. With "odd inputs after i" in the exponent,
# appending an odd step at the end multiplies all earlier terms by 3 and adds 2^i.
for i in range(t):
    J = np.concatenate([J, J + 1]); B = np.concatenate([B, 3*B + (1 << i)])
pow3 = np.array([3**k for k in range(t + 1)], dtype=np.int64)
P3 = pow3[J]
D5 = B - 5*P3
fa = np.zeros(n, dtype=bool); fb = np.zeros(n, dtype=bool); fc = np.zeros(n, dtype=bool); fd = np.zeros(n, dtype=bool); fe = np.zeros(n, dtype=bool)
widx = np.arange(n, dtype=np.int64); maxmult = 0
for s in (1, 5, 7, 10):
    Ds = B - s*P3
    order = np.argsort(Ds, kind="stable"); Dsorted = Ds[order]; del Ds
    left = np.searchsorted(Dsorted, D5, side="left")
    k = 0
    while True:
        pos = left + k; ok = pos < n; ok[ok] = Dsorted[pos[ok]] == D5[ok]
        if not ok.any(): break
        maxmult = max(maxmult, k + 1)
        w = widx[ok]; vidx = order[pos[ok]]
        p = J[w].astype(np.int64) - J[vidx].astype(np.int64)
        nonid = ~((s == 5) & (vidx == w)) if s == 5 else np.ones(len(w), dtype=bool)
        fe[w[nonid]] = True
        fb[w[nonid & (p == 0)]] = True
        if s == 1: fa[w[p == 0]] = True
        c = nonid & ((s == 1) | (p <= -3) | ((s == 10) & (p <= -2)))
        fc[w[c]] = True
        d = nonid & ((s == 1) | (p <= 0))
        fd[w[d]] = True
        k += 1
    del order, Dsorted, left
print("t = %d, %d words: (a) %d (%.2f%%) ; (b) %d (%.2f%%) ; (c) %d (%.2f%%) ; (d) %d (%.2f%%) ; (e) %d (%.2f%%) ; largest number of V per (W, s): %d" % (
    t, n, fa.sum(), 100*fa.sum()/n, fb.sum(), 100*fb.sum()/n, fc.sum(), 100*fc.sum()/n, fd.sum(), 100*fd.sum()/n, fe.sum(), 100*fe.sum()/n, maxmult))
missed = ~fd
print("missed by (d): %d ; of these with some nonidentical match (positive displacement only): %d ; with none: %d" % (missed.sum(), (missed & fe).sum(), (missed & ~fe).sum()))
