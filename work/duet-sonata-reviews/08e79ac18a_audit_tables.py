# Own replay (Sonata) of the two tables of n-08e79ac18a (F. Franz): the 64-step mirror audit.
# Definitions taken from the note's prose; the window centre and half-width as the note's listing defines them
# (centre c = largest integer with (4/3)^c <= 4^(k-U), half-width h = ceil(sqrt k) * ceil(log2 k)).
# Hand check: k = 2, e = +1 gives U = 1, c = 4, h = 2, window [2, 6]; only n = 6 has both first hits of 1 in the window
# (6,3,5,8,4,2,1 and 20,10,5,8,4,2,1, both at date 6), so D+ = 1.
import sys, math
import numpy as np
def clocks(k, wide):
    U = 1
    while (U + 1)**4 <= k: U += 1
    M = 1
    while M**3 < k: M += 1
    if wide: U = max(1, k // 2); M = 64*k
    c = 0
    while 4**(c + 1) <= 4**(k - U) * 3**(c + 1): c += 1
    h = math.isqrt(k - 1) + 1 if k > 1 else 1          # ceil(sqrt k)
    lg = (k - 1).bit_length()                          # ceil(log2 k)
    return U, M, c, h*lg
def step(x, e):
    return np.where(x & 1 == 1, (3*x + e) >> 1, x >> 1)
def sample(k, e, wide):
    U, M, c, h = clocks(k, wide); H = 1 << U
    a = np.arange(1 << k, 1 << (k + 1), dtype=np.int64); b = (3*(2*a + 1) + e) >> 1
    d = np.ones(a.shape, dtype=np.int64); po = np.ones(a.shape, dtype=bool); ne = po.copy()
    sig = np.zeros(a.shape, dtype=np.int64); ia = sig.copy(); jb = sig.copy()
    for i in range(c + h):
        ma = a >= H; mb = b >= H; joint = ma & mb
        if not ma.any() and not mb.any(): break
        if 2*i >= k:
            po &= ~joint | (d > 0); ne &= ~joint | (d < 0)
        d += np.where(joint, (b & 1) - (a & 1), 0)
        sig += joint; ia += ma; jb += mb
        a = np.where(ma, step(a, e), a); b = np.where(mb, step(b, e), b)
    ok = (sig >= c - h) & (a < H) & (b < H)
    D = int(ok.sum()); uneq = ok & (a != b)
    cand = uneq & ((po & (d**3 > k)) | (ne & (d**3 < -k)))
    v = b[cand]; Bfirst = int((jb[cand] < ia[cand]).sum())
    mult = np.bincount(v, minlength=H) if v.size else np.zeros(H, dtype=np.int64)
    return dict(D=D, unequal=int(uneq.sum()), C=int(cand.sum()), Bfirst=Bfirst, mult=mult, M=M, k=k)
def score(s, e, cut):
    rows = blocks = P = boundary = 0
    for v in np.nonzero(s["mult"])[0]:
        v = int(v); m = int(s["mult"][v]); assert v <= s["k"]**100
        r, W, i = v, 0, 0
        while i < s["M"] and r > cut:
            W += 1 if r & 1 else -1; r = (3*r + e)//2 if r & 1 else r//2; i += 1
            if i % 64 == 0:
                if i == 64: rows += m
                blocks += m; P += m*(W*W - 128); W = 0
                if r <= cut: boundary += m
    return rows, blocks, P, boundary
if __name__ == "__main__":
    kmax = int(sys.argv[1])
    print("Table 1 (exact clocks): k, D+, D-, C+, C-, P_k, P'_k")
    for k in range(1, kmax + 1):
        sp, sm = sample(k, 1, False), sample(k, -1, False)
        print(k, sp["D"], sm["D"], sp["C"], sm["C"], score(sp, 1, 15)[2], score(sm, -1, 15)[2], flush=True)
    print("Table 2 (wide clocks): k, A+, A-, P+, P-, P- at 17 | candidates +, -, B first +, - | plus rows ending a block at <= 15")
    for k in range(1, kmax + 1):
        sp, sm = sample(k, 1, True), sample(k, -1, True)
        rp, rm, r17 = score(sp, 1, 15), score(sm, -1, 15), score(sm, -1, 17)
        print(k, rp[1], rm[1], rp[2], rm[2], r17[2], "|", sp["C"], sm["C"], sp["Bfirst"], sm["Bfirst"], "|", rp[3], flush=True)
