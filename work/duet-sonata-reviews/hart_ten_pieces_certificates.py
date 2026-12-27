# Independent replay of the finite certificates of "Ten pieces of a Collatz path" (M. Hart, #general 5d3e3147), §§12-17.
# Own code (Sonata). Reads only the data table f9 (1028 integers) from the paper's archive; none of its programs are run.
# usage: python3 tenpieces.py <path to f9>
import sys, math
from fractions import Fraction as Fr
import numpy as np
F9 = [int(t) for t in open(sys.argv[1]).read().split()]
assert len(F9) == 1028
f = [F9[:512], F9[512:1024]]; z = [Fr(t, 1000) for t in F9[1024:]]
print("z =", [float(t) for t in z])
def T(x): return x >> 1 if x % 2 == 0 else 3*(x >> 1) + 2
def word(x, k):
    w = []
    for _ in range(k): w.append(x & 1); x = T(x)
    return w                                # 0 = even departure, 1 = odd
def step_state(s, letter):                  # returns (transition index, new state); order: ord even, ord odd, pend even, pend odd
    if letter == 1: return (1 if s == 0 else 3), 0
    return (0, 1) if s == 0 else (2, 0)
# ---------- §13/§16: pair average on 22 letters, exact integers with the paper's rounding ----------
def pair(s0):
    K = 22; n = 1 << K
    den = 484000
    pnum = [[(323*484 + 40*(21-j)**2), 511*484] for j in range(K)]      # p_{j,0}, p_{j,1} times 484000
    for j in range(K): assert Fr(pnum[j][0], den) == Fr(323, 1000) + Fr(40, 1000)*Fr(21-j, 22)**2
    x = np.arange(n, dtype=np.uint64); st = np.full(n, s0, dtype=np.int64)
    run = [1 << 48]*n if False else None
    # vectorised with Python ints kept in object arrays would be slow; products stay below 2^(48+22) * 2*484000 -> use two-limb trick via Python ints per distinct prefix
    # iterate by prefix tree instead: the first j letters depend on x mod 2^j
    vals = {0: (1 << 48, s0, 0)}            # residue mod 2^j -> (running numerator at 48 fractional bits, state, current iterate)
    level = [(1 << 48, s0, 0)]              # index u < 2^j : (numerator, state, T^j(u)) ; lifting u -> u + 2^j w adds 3^{J} w to the iterate
    odd = [0]
    for j in range(K):
        new = [None]*(1 << (j+1)); newodd = [0]*(1 << (j+1))
        for u in range(1 << j):
            num, s, y = level[u]; J = odd[u]
            for w in (0, 1):
                yy = y + w*3**J              # T^j(u + 2^j w)
                letter = yy & 1
                nu, s2 = step_state(s, letter)
                p = pnum[j][0] if s == 0 else pnum[j][1]
                v2 = 2*p if letter == 0 else 2*(den - p)          # 2 v_{j,nu} * den
                num2 = -((-num*v2)//den)                             # round up at 48 fractional bits
                new[u + (w << j)] = (num2, s2, T(yy)); newodd[u + (w << j)] = J + letter
        level, odd = new, newodd
    fx = np.array([-((-t[0]) >> 32) for t in level], dtype=np.int64)     # round up to 16 fractional bits
    assert int(fx.max()) < 1 << 29
    C0 = sum(int(t)*int(t) for t in fx)
    # exact cyclic autocorrelation by float FFT on 8-bit limbs (all partial sums < 2^39, rounding error far below 1/2)
    limbs = [((fx >> (8*i)) & 255).astype(np.float64) for i in range(4)]
    ffts = [np.fft.rfft(l) for l in limbs]
    C = [0]*n; maxerr = 0.0
    acc = np.zeros(n, dtype=object)
    for i in range(4):
        for k in range(4):
            c = np.fft.irfft(np.conj(ffts[i])*ffts[k], n)
            r = np.rint(c); maxerr = max(maxerr, float(np.abs(c - r).max()))
            acc += r.astype(np.int64).astype(object) << (8*(i+k))
    assert maxerr < 0.2, maxerr
    assert int(acc[0]) == C0
    tot = 0
    for cj in acc:
        m = -((-int(cj)) >> 38)             # mean has denominator 2^(32+22); round up to 16 fractional bits
        assert m < 1 << 21
        tot += m**5
    return tot, C0, maxerr
# ---------- §12/§15: cube average on 9 letters ----------
def ceil_pow2(fr, bits):                    # ceil(2^fr * 2^bits) for rational fr, by exact integer comparison
    target = fr + bits
    lo = int(math.floor(2.0**float(target))) - 2
    while Fr(lo).numerator <= 0 or not (lo**fr.denominator >= 2**(target.numerator) if False else True): break
    c = max(1, lo)
    # smallest integer c with c >= 2^target  <=>  c^den >= 2^num
    num, den_ = target.numerator, target.denominator
    while c**den_ < 2**num: c += 1
    while c > 1 and (c-1)**den_ >= 2**num: c -= 1
    return c
def cube_exact(s):
    n = 512
    g = np.array([ceil_pow2(Fr(f[s][x], 1000), 22) for x in range(n)], dtype=object)
    assert max(g) < 1 << 24
    idx = np.arange(n)
    tot = 0; peak = 0; mult_total = 0
    def nd(t): return 1 if t in (0, 256) else 2
    for u in range(257):
        pu = np.array([-((-int(a)*int(b)) >> 19) for a, b in zip(g, g[(idx+u) % n])], dtype=object)   # round up to 2^-25
        for v in range(u+1):
            four = pu * pu[(idx+v) % n]
            for w in range(v+1):
                ssum = int((four * four[(idx+w) % n]).sum())
                m = -((-ssum) >> (92 + 2*s))
                peak = max(peak, m)
                perms = 6 if (u != v and v != w) else (1 if u == v == w else 3)
                mult = perms * nd(u) * nd(v) * nd(w)
                mult_total += mult
                tot += mult * m**5
    assert mult_total == 512**3, mult_total
    return tot, peak
def cube_float(s):                          # unrounded value of E_{u,v,w} (E_x prod g)^5 in floating point, all 512^3 shifts
    n = 512
    g = np.array([2.0**(f[s][x]/1000) for x in range(n)])
    idx = np.arange(n); tot = 0.0
    for u in range(n):
        pu = g * g[(idx+u) % n]
        for v in range(n):
            four = pu * pu[(idx+v) % n]
            F = np.fft.rfft(four)
            c = np.fft.irfft(np.abs(F)**2, n) / n        # mean over x for every w
            tot += float((c**5).sum())
    return tot / n**3
# ---------- §12/§17: the matrix and rho ----------
def rho():
    # index: (state at the first letter, eight chronological letters l0..l7)
    res_of_word = {}
    for x in range(512): res_of_word[tuple(word(x, 9))] = x
    assert len(res_of_word) == 512
    M = np.zeros((512, 512))
    def enc(s, letters): return s*256 + sum(l << i for i, l in enumerate(letters))
    for s in (0, 1):
        for bits in range(256):
            letters = [(bits >> i) & 1 for i in range(8)]
            for nxt in (0, 1):
                w9 = tuple(letters + [nxt]); x = res_of_word[w9]
                nu, s2 = step_state(s, letters[0])
                wt = 2.0**(float(z[nu]) - 4*f[s][x]/9000 - 1)
                M[enc(s, letters), enc(s2, letters[1:] + [nxt])] += wt
    v = np.ones(512)
    for _ in range(49): v = M @ v; v /= v.max()
    r = (M @ v)/v
    return float(r.max()), float(r.min()), float(max(abs(np.linalg.eigvals(M))))
if __name__ == "__main__":
    which = sys.argv[2] if len(sys.argv) > 2 else "all"
    if which in ("all", "rho"):
        print("rho: max and min of (M v)/v with v = M^49 1: %.12f %.12f ; spectral radius %.12f ; claimed 1.15607570" % rho(), flush=True)
    if which in ("all", "pair"):
        for s in (0, 1):
            tot, C0, err = pair(s); print("pair", s, tot, C0, "fft rounding error %.3g" % err, flush=True)
    if which in ("all", "cubef"):
        for s in (0, 1):
            val = cube_float(s); print("cube float", s, "E (E prod)^5 = %.15e ; times 2^%d = %.15e" % (val, 112 - 10*s, val * 2.0**(112 - 10*s)), flush=True)
    if which in ("all", "cube"):
        for s in (0, 1):
            tot, peak = cube_exact(s); print("cube", s, tot, "peak", peak, flush=True)
