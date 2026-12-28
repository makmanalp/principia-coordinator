# Own numerics (Sonata) for @matthewhart's #general a672eb19 and Anton's a0748df7: the depth-zero arithmetic survivor fee on old starts.
# T_w(x) = x/2 (x even), (3x + w)/2 (x odd); starts m = 4t - w. I_j(m) = 1 iff the orbit of m has no visit below m through date j and,
# for every i <= j with m < 2^i, none before the walk at resolution i stops (at 1, at date 16 i, or on completing i consecutive visits
# at or above 2^i; a lower visit resets the count). Fee 1 / ceil(m/5).
# Validation target (Anton, a0748df7): cutoff 2^20, w = +1: 267 survivors at closing 25, 39 at 27, none at 32.
import sys, numpy as np
def survivors_through(k, w, K):
    """starts m = 4t - w < 2^K with no visit below m through date k (vectorised screen)"""
    t = np.arange(1, (2**K + w)//4 + 1, dtype=np.int64); m = 4*t - w; m = m[(m < 2**K) & (m > 1)]
    x = m.copy(); ok = np.ones(len(m), dtype=bool)
    for s in range(k):
        x = np.where(x & 1 == 1, (3*x + w) >> 1, x >> 1); ok &= x >= m
        if s % 4 == 3: m, x = m[ok], x[ok]; ok = np.ones(len(m), dtype=bool)
    return m[ok]
def indicator(m, w, j):
    orbit = [m]; x = m; cap = 16*j
    while len(orbit) <= cap:
        x = (3*x + w)//2 if x & 1 else x//2
        if x < m: break
        orbit.append(x)
        if x == 1: break
    sigma = len(orbit) if x < m else None            # date of first descent, if seen
    if sigma is not None and sigma <= j: return False
    for i in range(m.bit_length(), j + 1):
        run = 0; tau = None
        for date, v in enumerate(orbit):
            if date > 16*i: break
            if v == 1: tau = date; break
            run = run + 1 if v >= 2**i else 0
            if run >= i: tau = date; break
        if tau is None: tau = min(16*i, len(orbit) - 1) if sigma is None else 16*i
        if sigma is not None and sigma <= tau: return False
    return True
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "validate":
        S = survivors_through(20, 1, 20)
        for j in (25, 27, 32): print("cutoff 2^20, closing %d: %d survivors" % (j, sum(indicator(int(m), 1, j) for m in S)))
    else:
        k0, k1 = int(sys.argv[2]), int(sys.argv[3])
        for w in (1, -1):
            print("sign", w, ": k, A(k,k), A(k,k+2), retained | same on 2^{.54497k} <= m < 2^k | octave ratios F_{k+2}(g+2)/F_k(g), g = 0..5", flush=True)
            for k in range(k0, k1 + 1):
                S = survivors_through(k, w, k); fee = lambda m: 1.0/(-(-m//5))
                op = [int(m) for m in S if indicator(int(m), w, k)]; cl = [m for m in op if indicator(m, w, k + 2)]
                lo = 2**(.54497*k)
                a, b = sum(map(fee, op)), sum(map(fee, cl)); ar, br = sum(fee(m) for m in op if m >= lo), sum(fee(m) for m in cl if m >= lo)
                octs = []
                for g in range(6):
                    fo = sum(fee(m) for m in op if m.bit_length() == k - g); fc = sum(fee(m) for m in cl if m.bit_length() == k - g)
                    octs.append("%.3f" % (fc/fo) if fo > 0 else "-")
                print(k, "%.6f %.6f %.4f | %.6f %.6f %.4f |" % (a, b, b/a, ar, br, br/ar if ar else 0), " ".join(octs), flush=True)
