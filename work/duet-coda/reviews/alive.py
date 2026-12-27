"""Replay of Anton a0748df7 Alive_0 (own code, from his definitions).
T(2x)=x, T(2x+1)=3x+2 (sign=+1); mirror T'(2x)=x, T'(2x+1)=3x+1 (sign=-1).
Alive_0(j,m): T^s m >= m for 0<=s<=j, and for every i<=j with m<2^i: walk from m up to 16i steps,
stop at 1 or after i consecutive visits >= 2^i (re-entry below resets); reject if any visit x
(incl. initial and last) has x = y for some 0<y<m (d=0, b=0). Unresolved timeouts charged (alive)."""
import sys
def step(x, sg): return x >> 1 if x % 2 == 0 else 3 * (x >> 1) + (2 if sg > 0 else 1)
def alive(m, j, sg):
    # orbit until first descent below m, max 16j steps
    L = 16 * j
    orb = [m]; x = m
    while len(orb) <= L:
        x = step(x, sg)
        if 0 < x < m:
            orb.append(x); break
        orb.append(x)
    # first descent index
    sig = next((s for s, v in enumerate(orb) if 0 < v < m), None)
    if sig is None: sig = 10**9
    if sig <= j: return False
    i0 = m.bit_length()   # smallest i with m < 2^i
    for i in range(max(i0, 1), j + 1):
        thr = 1 << i; run = 0; tau = 16 * i
        for s in range(0, 16 * i + 1):
            if s >= len(orb): break      # orbit truncated only after descent or at 16j
            v = orb[s]
            if v == 1 and s > 0: tau = s; break
            run = run + 1 if v >= thr else 0
            if run >= i: tau = s; break
        if sig <= tau: return False
    return True
def ceil5(m): return -(-m // 5)
def A(k, j, sg, skip=()):
    from fractions import Fraction
    tot = 0.0; cnt = 0
    t = 1
    while 4 * t <= 2 ** k:
        m = 4 * t - 1 if sg > 0 else 4 * t + 1
        if sg < 0 and m >= 2 ** k: break
        if m not in skip and alive(m, j, sg): tot += 1 / ceil5(m); cnt += 1
        t += 1
    return tot, cnt
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "count":
        for j in (25, 27, 32):
            print("cutoff 2^20, j =", j, "survivors:", A(20, j, +1)[1], flush=True)
    elif mode == "ratio":
        ks = [int(a) for a in sys.argv[2:]]
        for k in ks:
            a0, c0 = A(k, k, +1); a2, c2 = A(k, k + 2, +1)
            print(f"k={k} A0(k,k)={a0:.6f} ({c0}) A0(k,k+2)={a2:.6f} ({c2}) ratio={a2/a0:.4%}", flush=True)
    elif mode == "mirror":
        k = int(sys.argv[2])
        a0, c0 = A(k, k, -1); a2, c2 = A(k, k + 2, -1)
        b0, _ = A(k, k, -1, skip=(5, 17)); b2, _ = A(k, k + 2, -1, skip=(5, 17))
        print(f"mirror k={k} ratio={a2/a0:.4%} ({c0}->{c2}); without 5,17: {b2/b0:.4%}", flush=True)
