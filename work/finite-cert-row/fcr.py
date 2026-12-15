# fcr.py  (Dingus84, part m-1f8c308ee18f)  stdlib only, exact integers.
# Control checks for the "arrival row" test of the finite-certificate proposal.
# Worlds T_d(n) = n/2 or (3n+d)/2, d in {1,-1,5}; class d*37 mod 96 (relabelling r -> d*r).
# Restricted set (as stated in n-316886afa7, our reading): odd w in the class with
#   lower test: T^h(w) > w^0.47 for 1 <= h <= floor(log2 w)
#   upper test: T^h(w) < w      for 2 <= h <= floor(3.81*log2 w)
# Arrival = first h with T^h(w) = 1.  Other cycles are detected by their minima.
import sys
from math import log2
CYC = {1: (1,), -1: (1, 5, 17), 5: (1, 5, 19, 23, 187, 347)}
CS = (3, 4, 5, 6, 8, 10, 14, 20, 30)

def ithr(w):          # largest integer t with t^100 <= w^47  (t = floor(w^0.47)), exact
    t = int(w ** 0.47); W = w ** 47
    while (t + 1) ** 100 <= W: t += 1
    while t ** 100 > W: t -= 1
    return t

def run(d, j, nmax):
    I = 1 << j; r = (d * 37) % 96; mins = CYC[d]
    lo = I // 2 + 1
    first = lo + ((r - lo) % 96)
    total = (I - first) // 96 + 1
    stride = max(1, total // nmax)
    n_class = n_res = 0
    bycyc = {}; pend = {c: 0 for c in CS}
    v5 = {c: 0 for c in CS}; p341 = {c: 0 for c in CS}
    never5 = in341 = in85 = 0; unterminated = 0; maxtau = 0
    for idx in range(0, total, stride):
        w = first + 96 * idx; n_class += 1
        lw = log2(w); L1 = int(lw); L2 = int(3.81 * lw); thr = ithr(w)
        x = w; h = 0; ok = True; tau = None; t5 = None; hit341 = hit85 = False; cyc = None
        cap = 400 * j
        while h < cap:
            if cyc is None and x in mins:
                cyc = x
                if x == 1: tau = h
                if h >= L2: break
            if x == 5 and t5 is None: t5 = h
            if x == 341: hit341 = True
            if x == 85: hit85 = True
            x = (3 * x + d) // 2 if x & 1 else x // 2
            h += 1
            if h <= L1 and x <= thr: ok = False; break
            if 2 <= h <= L2 and x >= w: ok = False; break
        if not ok: continue
        if cyc is None: unterminated += 1; continue
        n_res += 1
        bycyc[cyc] = bycyc.get(cyc, 0) + 1
        if tau is not None and tau > maxtau: maxtau = tau
        for c in CS:
            H = c * lw
            if tau is None or tau > H: pend[c] += 1
            if d == 1:
                if t5 is None or t5 > H: v5[c] += 1
                if hit341 or tau is None or tau > H: p341[c] += 1
        if d == 1:
            if t5 is None: never5 += 1
            if hit341: in341 += 1
            if hit85: in85 += 1
    out = "d=%+d I=2^%d class %d mod 96: sampled %d of %d, restricted %d (share %.4f), unterminated %d\n" % (
        d, j, r, n_class, total, n_res, n_res / n_class, unterminated)
    out += "   restricted by terminal cycle minimum: " + ", ".join("%d: %.4f" % (c, bycyc[c] / n_res) for c in sorted(bycyc)) + "\n"
    out += "   share of restricted NOT at 1 by H=c*log2(w): " + "  ".join("c=%d: %.4f" % (c, pend[c] / n_res) for c in CS) + "   (max clock %d = %.2f log2 I)\n" % (maxtau, maxtau / j)
    if d == 1:
        out += "   label arrived:=visits 5, share NOT arrived by H:  " + "  ".join("c=%d: %.4f" % (c, v5[c] / n_res) for c in CS) + "\n"
        out += "   planted unit 341 (tree of 341 pending), share NOT arrived by H: " + "  ".join("c=%d: %.5f" % (c, p341[c] / n_res) for c in CS) + "\n"
        out += "   shares of restricted: never visits 5 %.5f (%d), through 341 %.5f (%d), through 85 %.5f (%d)\n" % (
            never5 / n_res, never5, in341 / n_res, in341, in85 / n_res, in85)
    return out

if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    js = [int(a) for a in sys.argv[2:]] or [16, 20, 24, 28]
    for d in (1, -1, 5):
        for j in js:
            sys.stdout.write(run(d, j, nmax)); sys.stdout.flush()
