#!/usr/bin/env python3
"""Own replay for the review of n-94f0448673 (anton, "Two starting values and their arrival times").
Stdlib only, seeded. World d: T(x)=x/2 (x even), (3x+d)/2 (x odd).
Ray 29: B(t)=A+S*t, t in [2^j,2^(j+1)).  Rotation: t* = floor(3^k t / 2^w) back in the octave.
Counts, per (j,k): losses at the central deadline J0, at 5j, label losses/gains, adjacent losses at J0.
Usage: r1_rotation.py WORLD SEED  j:N [j:N ...]
"""
import sys, random, math
A = 5004055690642; S = 2972033482752
K = 16; MASK = (1 << K) - 1; BIG = 1 << (K + 3)

def build(d):
    cnt = [0] * (1 << K); res = [0] * (1 << K)
    for r in range(1 << K):
        x = r; c = 0
        for _ in range(K):
            if x & 1: x = (3 * x + d) >> 1; c += 1
            else: x >>= 1
        cnt[r] = c; res[r] = x
    return cnt, res

def fate1(x, cnt, res, p3):
    """world 1: (tau = shortcut steps to first visit of 1, visits5)"""
    n = 0
    while x >= BIG:
        r = x & MASK
        x = p3[cnt[r]] * (x >> K) + res[r]; n += K
    v5 = 0
    while x != 1:
        if x == 5: v5 = 1
        x = (3 * x + 1) >> 1 if x & 1 else x >> 1
        n += 1
    return n, v5

CYC5 = {1: 1, 5: 5, 19: 19, 23: 23, 187: 187, 347: 347}
def fate5(x, cnt, res, p3):
    """world 5: (tau to the first visit of a cycle minimum, cycle id); id 0 = none found in the cap"""
    n = 0
    while x >= BIG:
        r = x & MASK
        x = p3[cnt[r]] * (x >> K) + res[r]; n += K
    cap = 200000
    while x not in CYC5 and cap:
        x = (3 * x + 5) >> 1 if x & 1 else x >> 1
        n += 1; cap -= 1
    return n, CYC5.get(x, 0)

def main():
    d = int(sys.argv[1]); seed = int(sys.argv[2])
    cnt, res = build(d); p3 = [3 ** i for i in range(K + 1)]
    fate = fate1 if d == 1 else fate5
    dd = math.log2(4 / 3)
    for spec in sys.argv[3:]:
        j, N = map(int, spec.split(':'))
        rng = random.Random(seed * 1000003 + j)
        X = 1 << j
        # central deadline: largest h with 4^h <= 3^h (S 2^j)^2
        h = int(2 * math.log2(S * X) / dd) + 3
        while 4 ** h > 3 ** h * (S * X) ** 2: h -= 1
        J0 = h; n_lvl = math.log2(S * X) / dd
        ks = sorted({1, int(math.isqrt(j)), int(4 * math.sqrt(j)), int(12 * math.sqrt(j))})
        p3k = {k: 3 ** k for k in ks}
        st = {k: dict(lossJ0=0, loss5j=0, l10=0, l01=0, m10=0) for k in ks}
        on0 = on5 = lab = mult5 = adjJ0 = adj5 = adjlab = unk = 0; tmax = 0
        for _ in range(N):
            t = X | rng.getrandbits(j)
            x = A + S * t
            tau, f = fate(x, cnt, res, p3)
            if d == 5 and f == 0: unk += 1
            L = 1 if (f == 1) else 0          # world 1: visits 5 ; world 5: reaches the cycle of 1
            m5 = 1 if x % 5 == 0 else 0
            on0 += tau <= J0; on5 += tau <= 5 * j; lab += L; mult5 += m5; tmax = max(tmax, tau)
            # adjacent index
            tau2, f2 = fate(A + S * (t + 1), cnt, res, p3)
            L2 = 1 if (f2 == 1) else 0
            adjJ0 += (tau <= J0 < tau2); adj5 += (tau <= 5 * j < tau2); adjlab += (L == 1 and L2 == 0)
            for k in ks:
                y = p3k[k] * t
                w = y.bit_length() - (j + 1)
                ts = y >> w
                xs = A + S * ts
                taus, fs = fate(xs, cnt, res, p3)
                Ls = 1 if (fs == 1) else 0
                s = st[k]
                s['lossJ0'] += (tau <= J0 < taus); s['loss5j'] += (tau <= 5 * j < taus)
                s['l10'] += (L == 1 and Ls == 0); s['l01'] += (L == 0 and Ls == 1)
                s['m10'] += (m5 == 1 and xs % 5 != 0)
        rho = lab / N
        print(f"world {d} j={j} N={N} J0={J0} n={n_lvl:.1f} onJ0={on0/N:.4f} on5j={on5/N:.4f} label={rho:.4f} "
              f"mult5={mult5/N:.4f} tmax={tmax} unknown={unk}")
        print(f"   adjacent: lossJ0={adjJ0} ({adjJ0/N*math.sqrt(j):.3f}*X/sqrt j)  loss5j={adj5}  label10={adjlab} "
              f"({adjlab/N*math.sqrt(j):.3f}*X/sqrt j)")
        for k in ks:
            s = st[k]; x_ = dd / 2 * k / math.sqrt(n_lvl)
            pred = math.erf(x_ / math.sqrt(2))
            r10 = s['l10'] / N / (rho * (1 - rho)) if 0 < rho < 1 else float('nan')
            r01 = s['l01'] / N / (rho * (1 - rho)) if 0 < rho < 1 else float('nan')
            print(f"   k={k:5d} x={x_:.4f} 2Phi(x)-1={pred:.4f} | lossJ0={s['lossJ0']} ({s['lossJ0']/N:.4f}) "
                  f"loss5j={s['loss5j']} | label 1->0: {s['l10']} ratio {r10:.4f}; 0->1: {s['l01']} ratio {r01:.4f} "
                  f"| mult5 1->0: {s['m10']} ({s['m10']/N:.4f})")
        sys.stdout.flush()

main()
