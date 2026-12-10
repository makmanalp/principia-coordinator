"""3-adic refinement: classes n = rw mod 81*3^k (and nu mod 2^t); helpers with eps >= -2-k.
For each a: number of residues rw (of 3^k) with NO candidate at the U point (one such residue is a wall for 3-depth <= k)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import limit314 as Lm
kmax = int(sys.argv[3])
for a in range(int(sys.argv[1]), int(sys.argv[2])-1, -1):
    out = []
    for k in range(0, kmax+1):
        r81 = Lm.r81_of(a); z = 0; tot = 0; ex = None
        for j in range(3**k):
            full = Lm.enum(a, 'U', -2-k, r81 + 81*j)[4]
            tot += len(full)
            if not full: z += 1
            elif ex is None: ex = (j,) + full[0]
        out.append(f"k={k}: wall residues {z}/{3**k}, candidates {tot}" + (f" e.g. {ex}" if ex and k <= 1 else ""))
    print(f"a={a} U: " + " | ".join(out), flush=True)
