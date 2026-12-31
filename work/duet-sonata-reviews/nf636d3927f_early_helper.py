# Own check (Sonata) of @alfredrossi's early-helper time bound (#general bf45621e, note n-f636d3927f). Exact rationals.
# T = shortcut; C_t(x) = 2^t 3^(-J_t(x)) (T^t x + 1); G_N = min_x C_N(x); x* = a minimiser with largest T^N x.
# Payment at t = N: W = T^s w = 3^h (Y+1) - b, h >= 1, 1 <= b <= 2^h, Y = T^N x*, R = 2^(s-N) 3^(J_N(x*) + h - J_s(w)) <= 1.
# Claims tested: (i) no payment with s >= N; for s < N, d = N - s, g = J_N(x*) + h - J_s(w):
# (ii) 1/R <= C_N(w)/C_s(w) <= (W + 2^d)/(W + 1); (iii) (1 - R) W <= 3^g - 1 and g > 0; (iv) 3^h (Y+1) (1/R - 1) <= 2^d - b.
from fractions import Fraction as Fr
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def traj(x, n):
    zs, J = [x], [0]
    for _ in range(n): J.append(J[-1] + (zs[-1] & 1)); zs.append(T(zs[-1]))
    return zs, J
def C(zs, J, t): return Fr(2**t * (zs[t] + 1), 3**J[t])
tot = late = bad = used = 0; ex = []; cor = corbad = full = fulleven = 0; tight = 0
for N in range(1, 241):
    cap = min(C(*traj(x0, N), N) for x0 in range(1, 80))          # best trial score from starts 1..79; every candidate has x + 1 <= cap
    if cap > 3000: continue
    used += 1
    best = None
    for x in range(1, int(cap)):
        zs, J = traj(x, N); c = C(zs, J, N)
        if best is None or c < best[0] or (c == best[0] and zs[N] > best[1]): best = (c, zs[N], x, J[N])
    G, Y, xs, JN = best
    for w in range(1, int(G)):
        zs, J = traj(w, N + 8)
        for s in range(0, N + 9):
            W = zs[s]
            h = 1
            while 3**h * (Y + 1) - 2**h <= W:
                b = 3**h * (Y + 1) - W
                if 1 <= b <= 2**h:
                    g = JN + h - J[s]; R = Fr(2)**(s - N) * Fr(3)**g
                    if R <= 1:
                        tot += 1
                        if s >= N: late += 1; ex.append((N, xs, w, s, h, b)); 
                        else:
                            d = N - s; ratio = C(zs, J, N) / C(zs, J, s)
                            ok = (1/R <= ratio <= Fr(W + 2**d, W + 1)) and ((1 - R)*W <= 3**g - 1 if g >= 0 else False) and g > 0 \
                                 and 3**h * (Y + 1) * (1/R - 1) <= 2**d - b
                            if not ok: bad += 1; ex.append((N, xs, w, s, h, b, g, d))
                            # review 130: A = 3^h (Y+1) (2^d/3^g - 1) + b <= 1 + sum_{p<E} 2^p (2/3)^(l_p) <= 2^E, E = d - j,
                            # l_p = odd departures of the helper before its (p+1)-st even departure after the payment
                            par = [zs[v] & 1 for v in range(s, N)]; j = sum(par); E = d - j
                            A = 3**h * (Y + 1) * (Fr(2**d, 3**g) - 1) + b
                            mid, odds, p = Fr(1), 0, 0
                            for bit in par:
                                if bit: odds += 1
                                else: mid += Fr(2**p) * Fr(2, 3)**odds; p += 1
                            cor += 1
                            if not (A <= mid <= 2**E): corbad += 1; ex.append(("cor", N, w, s, h, b, float(A), float(mid), E))
                            if A == mid: tight += 1
                            if 2*A > 2**d: full += 1; fulleven += (j == 0)
                h += 1
print("clocks used (N <= 240, trial score <= 3000): %d" % used); print("review 130: payments tested %d ; violations of A <= middle <= 2^E: %d ; A equal to the middle expression: %d ; payments with A > 2^d / 2: %d, of which all remaining steps even: %d" % (cor, corbad, tight, full, fulleven)); print("qualifying payments %d ; with s >= N: %d ; early payments violating (ii)-(iv): %d ; examples: %s" % (tot, late, bad, ex[:4]))
