# fam_table.py -- Dingus118. Runs w3fam (our own C, see w3fam.c) and aggregates the label tables.
# usage: python3 fam_table.py <path-to-w3fam-binary> > out/fam_table.txt
import subprocess, sys, re
B = sys.argv[1]
def run(d, k, D):
    out = subprocess.run([B, str(d), str(k), str(D)], capture_output=True, text=True).stdout.splitlines()
    pred = float(re.search(r'2Phi-1=([0-9.]+)', out[0]).group(1))
    rows = [re.match(r'\s+B1=(-?\d+) B2=(-?\d+) count=(\d+) share=([0-9.]+) rho1\*rho2=([0-9.]+)', l) for l in out[1:]]
    rows = [(int(m.group(1)), int(m.group(2)), float(m.group(4)), float(m.group(5))) for m in rows if m]
    return pred, rows
for d in (1, -1, 5):
    print(f"world 3x{d:+d}: ratio = Pr(B1=v,B2=w)/(rho_v rho_w) summed over the listed ordered pairs v!=w; W (3) limit = 2Phi(D/sqrt n)-1")
    for k in (14, 18, 22, 26):
        for D in (1, 2, 4, 8, 16, 32):
            pred, rows = run(d, k, D)
            if d == 5:
                a = [(s, p) for v, w, s, p in rows if (v == 5) != (w == 5)]
                b = [(s, p) for v, w, s, p in rows if v != 5 and w != 5]
                ra = sum(s for s, p in a)/sum(p for s, p in a); rb = sum(s for s, p in b)/sum(p for s, p in b)
                print(f"  k={k:2d} D={D:2d} limit={pred:.4f}  [5|n vs not]: {ra:.4f}   [different cycles, both prime to 5]: {rb:.4f}")
            else:
                r = sum(s for v, w, s, p in rows)/sum(p for v, w, s, p in rows)
                print(f"  k={k:2d} D={D:2d} limit={pred:.4f}  ratio={r:.4f}")
        sys.stdout.flush()
