# ana_pass.py -- Dingus116. Reads the binary written by pass.c and reports how far the joint law of the
# passage values (X, Y) on Eminus is from dominating a multiple of the product mu x nu.
#   R(X,Y) = p(X,Y) / (mu(X) nu(Y)),  p = law of (Pass x, Pass y) for t uniform in Eminus,
#   mu, nu = laws of Pass x, Pass y for t uniform in the whole octave.  m = mu x nu.
# usage: python3 -I ana_pass.py file [minexp]
import sys, array, struct
fn = sys.argv[1]; minexp = float(sys.argv[2]) if len(sys.argv) > 2 else 100.0
with open(fn, 'rb') as f:
    k, L, N, nE = struct.unpack('4Q', f.read(32)); H = L // 2
    mu = array.array('Q'); mu.frombytes(f.read(8 * H))
    nu = array.array('Q'); nu.frombytes(f.read(8 * H))
    p = array.array('I'); p.frombytes(f.read(4 * H * H))
diag = sum(p[i * H + i] for i in range(H))
print(f"k={k} L={L} octave={N} Eminus={nE} ({nE/N:.5f})  diagonal (X=Y) share of Eminus={diag/nE:.5f}")
cells = []          # (R, m) for off-diagonal cells with m > 0
zero_m = 0.0; tot_m = 0.0; big_m = 0.0; bigcells = []
for i in range(H):
    if not mu[i]: continue
    mi = mu[i] / N
    for j in range(H):
        if not nu[j] or i == j: continue
        m = mi * nu[j] / N; c = p[i * H + j]; tot_m += m
        if c == 0: zero_m += m
        lam = nE * m
        if lam >= minexp: big_m += m; bigcells.append((c / lam, m))
print(f"off-diagonal m-mass={tot_m:.5f}; m-mass of cells with p=0: {zero_m:.5f}; m-mass of cells with expected count >= {minexp:g}: {big_m:.5f} ({len(bigcells)} cells)")
bigcells.sort(); acc = 0.0; qs = [0.001, 0.01, 0.05, 0.25, 0.5, 0.75, 0.95, 0.99]; qi = 0; out = []
for r, m in bigcells:
    acc += m
    while qi < len(qs) and acc >= qs[qi] * big_m: out.append(f"{qs[qi]:g}:{r:.3f}"); qi += 1
if bigcells: print("  R quantiles (m-weighted, large cells): " + "  ".join(out) + f"   min={bigcells[0][0]:.3f} max={bigcells[-1][0]:.3f}")
# coarse tables: residues of X and Y modulo M, off-diagonal only
for M in (3, 4, 5, 7, 8, 9, 16, 27):
    a = [0.0] * M; b = [0.0] * M; q = [[0.0] * M for _ in range(M)]
    for i in range(H): a[(i + H) % M] += mu[i] / N; b[(i + H) % M] += nu[i] / N
    for i in range(H):
        ri = (i + H) % M; row = q[ri]; base = i * H
        for j in range(H):
            if i != j and p[base + j]: row[(j + H) % M] += p[base + j] / nE
    rat = [q[u][v] / (a[u] * b[v]) for u in range(M) for v in range(M) if a[u] * b[v] > 1e-9]
    zeros = sum(1 for u in range(M) for v in range(M) if a[u] * b[v] > 1e-9 and q[u][v] == 0.0)
    zm = sum(a[u] * b[v] for u in range(M) for v in range(M) if a[u] * b[v] > 1e-9 and q[u][v] == 0.0)
    print(f"  mod {M:2d}: classes with mass {len(rat):3d}; coarse R min={min(rat):.4f} max={max(rat):.4f}; empty class pairs={zeros} (m-mass {zm:.4f})")
