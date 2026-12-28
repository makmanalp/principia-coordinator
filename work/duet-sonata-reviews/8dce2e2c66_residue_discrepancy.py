# Own numerics (Sonata) for claim (1) of F. Franz's n-8dce2e2c66: residue discrepancy of the payment counts on the ordinary graph cut at N.
# Ordinary map F(x) = x/2 (even), 3x+1 (odd) on 1..N. A start x <= R = N pays at its first exterior site z = 3m+1 > N, or, if it never
# exits, at its first entrance to the retained cycle {1, 4, 2} (always at 4, from 8); starts on the cycle pay nothing.
# L_z = number of starts paying at z; L_z(p, a) = those with x = a mod 3^p.
# Statistic: D(P) = sqrt( sum_z [ max_{p <= P, a} |3^p L_z(p, a) - L_z| / R ]^2 ), with and without the home row z = 4.
# Hand case N = 16: start 3: 3 -> 10 -> 5 -> 16 -> 8 -> 4: pays at 4. Start 7: 7 -> 22 > 16: pays at 22. Start 11 -> 34: pays at 34.
import sys, numpy as np
def payments(N):
    x = np.arange(1, N + 1, dtype=np.int64); pay = np.zeros(N, dtype=np.int64)
    cur = x.copy(); idx = np.arange(N)
    on = np.isin(cur, [1, 2, 4]); idx, cur = idx[~on], cur[~on]          # starts on the cycle pay nothing
    while len(idx):
        nxt = np.where(cur & 1 == 1, 3*cur + 1, cur >> 1)
        out = nxt > N; pay[idx[out]] = nxt[out]
        home = ~out & (nxt == 4); pay[idx[home]] = 4
        keep = ~out & ~home; idx, cur = idx[keep], nxt[keep]
    return pay
p = payments(16); assert p[3 - 1] == 4 and p[7 - 1] == 22 and p[11 - 1] == 34 and p[1 - 1] == 0
print("r, N = 4^r, paying starts / N, home share L_4 / N, D(1), D(2), D(3) over all z | the same without z = 4 | largest single term (site) at P = 3 without z = 4")
for r in range(5, int(sys.argv[1]) + 1):
    N = 4**r; pay = payments(N); x = np.arange(1, N + 1, dtype=np.int64)
    sel = pay > 0; sites, inv = np.unique(pay[sel], return_inverse=True); xs = x[sel]
    tot = np.bincount(inv, minlength=len(sites)).astype(np.float64)
    best = np.zeros(len(sites)); out = []
    for P in (1, 2, 3):
        q = 3**P
        cnt = np.bincount(inv*q + (xs % q), minlength=len(sites)*q).reshape(len(sites), q).astype(np.float64)
        best = np.maximum(best, np.abs(q*cnt - tot[:, None]).max(axis=1))
        out.append(best.copy())
    home = sites == 4
    D_all = [float(np.sqrt(((b/N)**2).sum())) for b in out]; D_no = [float(np.sqrt(((b[~home]/N)**2).sum())) for b in out]
    i = int(np.argmax(np.where(home, 0, out[2])))
    print(r, N, "%.4f" % (sel.sum()/N), "%.4f" % (tot[home][0]/N), " ".join("%.5f" % v for v in D_all), "|", " ".join("%.5f" % v for v in D_no), "| %.5f (%d)" % (out[2][i]/N, sites[i]), flush=True)
