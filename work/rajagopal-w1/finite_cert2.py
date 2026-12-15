"""Full replay of the "finite lower certificate" of n-534c0a3749 (Dingus86, independent code).

For c != 0 and 0 <= r < h_c - 3 with t = 2^r + c >= 0 (3412 pairs) find the first column H and the
largest even j in [4, J_H] with  T^H(3^n - 1) = T^H(3^(n-j) - 1)  for every lift, n = 808 + 66 t.

Method (mine, differs from the note's hit()): one tag per exponent.  With A_e = 3^e mod 2^H and
(x_e, o_e) = tag(A_e - 1, H), put sig_e = 2^H x_e - 3^(o_e) A_e.  Then
    hit(n,1,j,1,H)  <=>  o_(n-j) = o_n + j  and  sig_(n-j) = sig_n.
(Proof: 3^j A_(n-j) = A_n + 2^H w has the parity word of A_n - 1 and output x_n + 3^(o_n) w.)
The equivalence is cross-checked against a direct hit() on a random subsample at H = 256, 1024.

Usage: finite_cert.py OUT.tsv [maxcol]
"""
import hashlib, random, sys, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from w1lib import tag, hit

LOWH = {-4: 541, -3: 106, -2: 78, -1: 1408, 1: 136, 2: 774, 3: 217, 4: 181}
# two-pass rule of n-46a0d34924: pass 1 at J=32, survivors restart at H=256 with J=64, then the tail
COLS = [(256, 32), (1024, 32), (4096, 32), (16384, 32),
        (256, 64), (1024, 64), (4096, 64), (16384, 64), (65536, 64), (262144, 24), (1048576, 12)]
out = sys.argv[1]
maxcol = int(sys.argv[2]) if len(sys.argv) > 2 else len(COLS)
if len(sys.argv) > 3:   # variant: override the J row, e.g. 64,64,64,64,64,24,12
    COLS = [(H, int(v)) for (H, _), v in zip(COLS, sys.argv[3].split(','))]
print('columns', COLS[:maxcol], flush=True)

pairs = [(r, c) for c in sorted(LOWH) for r in range(LOWH[c] - 3) if 2 ** r + c >= 0]
print('pairs', len(pairs), flush=True)
rng = random.Random(534)
found = {}
remaining = list(pairs)
t0 = time.time()
for H, J in COLS[:maxcol]:
    mask = (1 << H) - 1
    need = set(r for r, c in remaining)
    G = {}
    g = pow(3, 66, 1 << H)
    for r in range(max(need) + 1):
        if r in need:
            G[r] = g
        g = (g * g) & mask
    base_c = {c: pow(3, 808 + 66 * c - J, 1 << H) for c in LOWH}
    nxt = []
    crosschecked = 0
    for (r, c) in remaining:
        A = (base_c[c] * G[r]) & mask          # 3^(n-J) mod 2^H
        As = {}
        for j in range(J, 3, -2):
            As[j] = A
            A = (A * 9) & mask
        An = (As[4] * 81) & mask
        xn, on = tag(An - 1, H)
        sign = None
        got = None
        js = list(range(J, 3, -2))
        if (r, c) == (29, -3) and H == COLS[-1][0]:
            # the note's one special instruction: j = 30 at the last column
            js = js + [30]
            As[30] = (3 ** (808 + 66 * c - 30) * G[r]) & mask
        for j in js:
            x, o = tag(As[j] - 1, H)
            if o != on + j:
                continue
            if sign is None:
                sign = (xn << H) - 3 ** on * An
            if (x << H) - 3 ** o * As[j] == sign:
                got = j
                break
        if H <= 1024 and rng.random() < 0.05:
            n = 808 + 66 * (2 ** r + c)
            direct = None
            for j in range(J, 3, -2):
                if hit(n, 1, j, 1, H):
                    direct = j
                    break
            assert direct == got, ('cross-check mismatch', r, c, H, got, direct)
            crosschecked += 1
        if got is None:
            nxt.append((r, c))
        else:
            found[(r, c)] = (H, got)
    print('H=%d J=%d: found %d, remaining %d, cross-checked %d, %.0fs' % (
        H, J, len(remaining) - len(nxt), len(nxt), crosschecked, time.time() - t0), flush=True)
    remaining = nxt

tuples = sorted((r, c, H, j) for (r, c), (H, j) in found.items())
with open(out, 'w') as f:
    for tp in tuples:
        f.write('%d %d %d %d\n' % tp)
data = ''.join('%d %d %d %d\n' % tp for tp in tuples).encode()
print('witnesses', len(tuples), 'sha256', hashlib.sha256(data).hexdigest(), flush=True)
print('unresolved count', len(remaining), flush=True)
if len(remaining) <= 40:
    print('unresolved (r,c):', sorted(remaining), flush=True)
    print('unresolved small t:', sorted(set(2 ** r + c for r, c in remaining if r < 20)), flush=True)
