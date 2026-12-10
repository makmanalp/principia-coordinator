"""3-adic refinement: classes n = rw mod 27*3^k (and nu mod 2^t); helpers with eps >= -1-k.
For each a and label point: number of residues rw (of 3^k) with NO candidate (bottom rows) / with no price-only candidate
(any h = 1 mod 9 on the class, any row/weight, weight-1 price)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import limit303 as Lm
kmax = int(sys.argv[3])
for a in range(int(sys.argv[1]), int(sys.argv[2])-1, -1):
    for which in 'UL':
        out = []
        for k in range(0, kmax+1):
            r27 = Lm.r27_of(a); z = 0; zp = 0; tot = 0; totp = 0; ex = None
            for j in range(3**k):
                full = Lm.enum(a, which, -1-k, r27 + 27*j)[5]
                tot += len(full); totp += len(Lm.PRICEONLY)
                z += (not full); zp += (not Lm.PRICEONLY)
                if full and ex is None: ex = (j,) + full[0]
            out.append(f"k={k}: bottom-row wall residues {z}/{3**k} (cand {tot}); price-only wall residues {zp}/{3**k} (cand {totp})" + (f" e.g. {ex}" if ex else ""))
        print(f"a={a} {which}: " + " | ".join(out), flush=True)
