"""Replay of n-c40245e41e (1024 consecutive grades; one scale for q=1..512). Dingus97.
Stdlib, exact integers; written from the note's prose, none of the author's code run.
Usage: python3 -I simul_cert_check.py [I] [Ineg] [II] [IIneg] [IIsmall]
"""
import sys, os, hashlib, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from simul_cert_data import A_HEX, Z_HEX

def sha(h): return hashlib.sha256(h.encode()).hexdigest()
def v2(x): return (x & -x).bit_length() - 1

def meet(x, y, k, hmax):
    """first h in 0..hmax with x == y and k == 0 after h shortcut steps on both; None if none."""
    for h in range(hmax + 1):
        if k == 0 and x == y:
            return h
        k += (x & 1) - (y & 1)
        x = (3 * x + 1) >> 1 if x & 1 else x >> 1
        y = (3 * y + 1) >> 1 if y & 1 else y >> 1
    return None

PAIRS = ((1, 4, 66, 804), (17, 0, 42, 517))
NB = 2859

def block(A, idx=range(1024), pairs=PAIRS, nb=NB):
    out = []
    for (m, j, f, n) in pairs:
        hs = []
        for i in idx:
            z = pow(3, n + f * (A + i), 1 << nb)
            hs.append(meet(3 ** j * z - m, z - 1, j, nb))
        out.append(hs)
    return out

def summ(hs):
    bad = [i for i, h in enumerate(hs) if h is None]
    if bad: return f"FAIL at {len(bad)} of {len(hs)} indices (first {bad[:6]})"
    mx = max(hs); return f"all {len(hs)} meet; max {mx} first at i={hs.index(mx)} sum {sum(hs)}"

def part_I():
    A = int(A_HEX, 16)
    print("I. A bits", A.bit_length(), "sha256", sha(A_HEX), "A < 2^2856:", A < 1 << 2856)
    print("   v2(3^66-1), v2(3^42-1) =", v2(3 ** 66 - 1), v2(3 ** 42 - 1), "(lift 2^2856 b keeps z mod 2^2859)")
    for p, hs in zip(PAIRS, block(A)):
        print("   pair", p, summ(hs))
    # lift check: a few b, direct recomputation of z with t = A+i+2^2856 b
    ok = True
    for b in (1, 2, 12345):
        for i in (0, 511, 1023):
            for (m, j, f, n) in PAIRS:
                z0 = pow(3, n + f * (A + i), 1 << NB); z1 = pow(3, n + f * (A + i + (b << 2856)), 1 << NB)
                ok &= z0 == z1
    print("   z unchanged on lifts b=1,2,12345:", ok)
    # all-continuations check: add 2^2859*q to z, the values after the record stay equal
    random.seed(7); ok = True
    for i in (0, 785, 856):
        for (m, j, f, n) in PAIRS:
            z = pow(3, n + f * (A + i), 1 << NB) + (random.getrandbits(300) << NB)
            ok &= meet(3 ** j * z - m, z - 1, j, NB) is not None
    print("   meeting persists for z + 2^2859*random:", ok)

def part_Ineg():
    A = int(A_HEX, 16)
    print("I-neg. controls (expect failures)")
    idx = range(0, 1024, 16)
    for bit in (0, 37, 1000, 2000, 2800, 2855):
        r = block(A ^ (1 << bit), idx)
        print(f"   flip bit {bit} of A, i=0,16,..: pair1 {summ(r[0])} | pair2 {summ(r[1])}")
    r = block(A, range(1024, 1088))
    print("   i=1024..1087 (outside block): pair1", summ(r[0]), "| pair2", summ(r[1]))
    r = block(A, range(-64, 0))
    print("   i=-64..-1 (outside block): pair1", summ(r[0]), "| pair2", summ(r[1]))
    r = block(A, idx, pairs=((1, 4, 66, 805), (15, 0, 42, 517)))
    print("   wrong exponent 805 / wrong m=15: pair1", summ(r[0]), "| pair2", summ(r[1]))
    random.seed(3); R = random.getrandbits(2856)
    r = block(R, idx)
    print("   random 2856-bit A: pair1", summ(r[0]), "| pair2", summ(r[1]))

D = 4757
def table(c, i):
    if c == 5: return (1 + i % 2, 1172 + (i + 1) // 2), (2 - i % 2, 1148 + i // 2)
    return (1 + i % 2, 1454 + (i + 1) // 2), (1 + i % 2, 1404 + (i + 1) // 2)

def vD():
    M = 1 << D
    return (pow(3, 66 << D, 8 * M * M) - 1) >> (D + 3)

def solve_w(z, v):
    M = 1 << D; w = 0; cur = v % M; g = 9 % M   # g = 9^(2^(j-3))
    assert (cur - z) % 8 == 0
    for j in range(3, D):
        if ((cur - z) >> j) & 1:
            w += 1 << (j - 3); cur = cur * g % M
        g = g * g % M
    assert cur == z % M
    return w

def run_II(z, qs, label, cs=(5, 8), verbose=True):
    for c in cs:
        best = (-1, None); tot = 0; fails = []; over = 0
        for q in qs:
            for i in range(4):
                (y0, l0), (y4, l4) = table(c, i)
                h = meet(y0 + 3 ** l0 * q * z, y4 + 3 ** l4 * q * z, l0 - l4, D + v2(q))
                if h is None: fails.append((q, i)); continue
                tot += h
                if h > D: over += 1
                if h > best[0]: best = (h, (q, i))
        print(f"   {label} c={c}: cases {4*len(qs)} fails {len(fails)} {fails[:5]} max {best[0]} at (q,i)={best[1]} sum {tot} delays>D: {over}", flush=True)

def setup_II():
    z = int(Z_HEX, 16); v = vD()
    w = solve_w(z, v)
    return z, v, w

def part_II():
    z, v, w = setup_II()
    print("II. z bits", z.bit_length(), "sha256", sha(Z_HEX), "z%8, v%8 =", z % 8, v % 8)
    print("   w least residue bits", w.bit_length(), "sha256(hex(w))", sha(hex(w)), "w>=2773:", w >= 2773)
    print("   9^w v == z mod 2^D:", pow(9, w, 1 << D) * v % (1 << D) == z, "; also at w+2^4754:", pow(9, w + (1 << 4754), 1 << D) * v % (1 << D) == z)
    # V_r stabilisation: V_{r+1} = V_r + 2^(r+2) V_r^2 so V_r = v mod 2^D for r >= D (checked at r = D+1, D+50 by squaring)
    M2 = 1 << (2 * D + 80); x = pow(3, 66 << D, M2); ok = True
    for r in range(D, D + 51):
        if r in (D + 1, D + 50): ok &= ((x - 1) >> (r + 3)) % (1 << D) == v % (1 << D)
        x = x * x % M2
    print("   V_r = v mod 2^D at r=D+1, D+50:", ok)
    run_II(z, range(1, 513), "full q=1..512")

def part_IIsmall():
    z, v, w = setup_II()
    run_II(z, list(range(1, 65)) + [100, 255, 256, 307, 355, 511, 512], "sample")
    # true-parameter cross-check at small q: Z = q z + M*junk (higher bits arbitrary) must still meet
    random.seed(5)
    for c in (5, 8):
        ok = 0; n = 0
        for q in (1, 2, 3, 6, 64, 307, 355, 512):
            for i in range(4):
                (y0, l0), (y4, l4) = table(c, i)
                Z = q * z % (1 << D) + (random.getrandbits(200) << D)
                n += 1; ok += meet(y0 + 3 ** l0 * Z, y4 + 3 ** l4 * Z, l0 - l4, D) is not None
        print(f"   c={c}: Z = (q z mod 2^D) + 2^D*random meets within D: {ok}/{n}")

def part_IIneg():
    z, v, w = setup_II()
    print("II-neg. controls (expect failures)")
    qs = [1, 2, 3, 5, 8, 64, 307, 355]
    for bit in (3, 100, 2000, 4000):
        run_II(z ^ (1 << bit), qs, f"flip bit {bit} of z")
    run_II(z, [513, 514, 515, 517, 600, 777, 1023, 1025], "q outside 1..512")
    random.seed(11)
    run_II(random.getrandbits(D) | 5, qs, "random z")
    # wrong offset table: use c=5's table rows with c=8's and vice versa is what a wrong offset would give
    for c, lab in ((5, "c=5 table with l0+1"), (8, "c=8 table with l0+1")):
        fails = 0; n = 0
        for q in qs:
            for i in range(4):
                (y0, l0), (y4, l4) = table(c, i)
                n += 1; fails += meet(y0 + 3 ** (l0 + 1) * q * z, y4 + 3 ** l4 * q * z, l0 + 1 - l4, D + v2(q)) is None
        print(f"   {lab}: fails {fails}/{n}")

def part_Itight():
    A = int(A_HEX, 16)
    hs = block(A); late = [[i for i, h in enumerate(r) if h >= 2858] for r in hs]
    r = block(A ^ (1 << 2855))
    fl = [[i for i, h in enumerate(x) if h is None] for x in r]
    print("I-tight. indices with delay >= 2858:", late, "; after adding 2^2855 to A the failing indices are:", fl)

if __name__ == '__main__':
    for p in (sys.argv[1:] or ['I', 'Ineg', 'IIsmall', 'IIneg', 'II']):
        globals()['part_' + p]()
