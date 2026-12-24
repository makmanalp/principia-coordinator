"""Exact-integer checks of the note's statements on 3x+d cycles with g = gcd(S,K) > 1.

Every statement is checked for every rotation of each cycle (the template is anchored at index 0,
so the level count depends on the rotation).

Input cycles: every cycle of 3x+d (d odd, prime to 3, d <= DMAX) met from odd starts < B, with
gcd(x, d) = 1.  For each cycle with g > 1 and each shift P = t K/g, 0 < t < g (all P with K | P S, K not | P):

 A_d  W_i = 2^{h_i} x_{i+P} - 2^{h_{i+P}} x_i is never 0, takes both signs, and
      at each + to - step (W_i > 0 > W_{i+1}):  delta_i = h_{i+P} - h_i >= 1 and
          r = x_{i+P} - 2^delta x_i satisfies 0 < 3 r < d (2^delta - 1);
      at each - to + step: delta_i <= -1 and r = x_i - 2^{-delta} x_{i+P}, 0 < 3 r < d (2^{-delta} - 1).
 F    if d | 2^{P S/K} - 3^P: every W_i is a multiple of d, and every sign change has |delta_i| >= 3
      (so max|delta| >= 3 and the cycle has at least 4 levels).
 C2   for every p with K not dividing p:  K <= l * #{n < K : e(n+p) != e(n)},  3^l > max x.
      For p a multiple of K/g: e(n+p) != e(n)  iff  h(n+p) + h(n+1) != h(n) + h(n+p+1).
 peak 2^S x^K < (3 x + d 2^L)^K for every state x (L = number of levels), with no coprimality.
 C3   for every w with w S = g (mod K), K not dividing w:
      K <= (T_w + g)(l + 1),  T_w = #{n < K : n S mod K != K - g and h(n+w) != h(n)}.
Negative control: the same checks with the F-conclusion applied to non-F cycles must fail somewhere.
"""
import sys
from math import gcd
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dcycles import cycles, info  # noqa: E402

def check(d, c, st):
    K, S, g, L, F, x, e, h = info(d, c)
    if g == 1:
        return
    st["cycles"] += 1
    j0 = c.index(min(c))
    for j in range(len(c)):      # every anchoring of the template (every rotation of the cycle)
        check_rot(d, c, (j0 + j) % len(c), st)

def check_rot(d, c, j, st):
    K, S, g, L, F, x, e, h = info(d, c, j)
    l = 0
    while 3**l <= max(x): l += 1
    X = lambda i: x[i % K]; H = lambda i: h[i % K]; E = lambda i: e[i % K]
    for t in range(1, g):
        P = t * (K // g)          # every shift with K | P S and K not dividing P
        gp = t
        W = [2**H(i) * X(i + P) - 2**H(i + P) * X(i) for i in range(K)]
        assert all(W), ("zero W", d, x)
        assert min(W) < 0 < max(W)
        inF = (2**(P * S // K) - 3**P) % d == 0
        ch = 0; mind = 99
        for i in range(K):
            dl = H(i + P) - H(i)
            if W[i] > 0 > W[(i + 1) % K]:
                assert dl >= 1
                r = X(i + P) - 2**dl * X(i)
                assert 0 < 3 * r < d * (2**dl - 1), (d, x, i)
                ch += 1; mind = min(mind, dl)
            if W[i] < 0 < W[(i + 1) % K]:
                assert dl <= -1
                r = X(i) - 2**(-dl) * X(i + P)
                assert 0 < 3 * r < d * (2**(-dl) - 1), (d, x, i)
                ch += 1; mind = min(mind, -dl)
        assert ch >= 2
        st["shifts"] += 1
        if inF:
            st["F"] += 1
            assert all(w % d == 0 for w in W)
            assert mind >= 3 and L >= 4, ("F violation", d, x)
            st["F_L"][L] = st["F_L"].get(L, 0) + 1
            if L == 4:
                st["F4"].add((d, K, S, gp, min(x)))
        else:
            if mind <= 2:
                st["nonF_small_delta"] += 1   # negative control: outside F the conclusion fails
    for p in range(1, K):
        cnt = sum(1 for n in range(K) if E(n + p) != E(n))
        assert K <= l * cnt, ("C2", d, x, p)
        if (p * g) % K == 0:    # p a multiple of K/g: the count in level form
            cnt2 = sum(1 for n in range(K) if H(n + p) + H(n + 1) != H(n) + H(n + p + 1))
            assert cnt2 == cnt
            st["C2lev"] += 1
    st["C2"] += K - 1
    # peak bound without coprimality: 2^S x^K < (3x + d 2^L)^K for every state
    for t in x:
        assert 2**S * t**K < (3 * t + d * 2**L)**K, ("peak", d, x)
    st["peak"] += K
    # broken input (negative control): l // 2 in place of l in C2 must fail on some cycle
    for p in range(1, K):
        if K > (l // 2) * sum(1 for n in range(K) if E(n + p) != E(n)):
            st["C2_broken_rejected"] += 1
            st.setdefault("C2_wit", (d, K, S, min(x), p, l))
            break
    for w in range(1, K):
        if (w * S - g) % K: continue
        T = sum(1 for n in range(K) if (n * S) % K != K - g and H(n + w) != H(n))
        assert K <= (T + g) * (l + 1), ("C3", d, x, w)
        if K > T * (l + 1):    # broken input: the g wrap times dropped
            st["C3_broken_rejected"] = st.get("C3_broken_rejected", 0) + 1
            st.setdefault("C3_wit", (d, K, S, min(x), w, T, l))
        st["C3"] += 1

if __name__ == "__main__":
    DMAX = int(sys.argv[1]); B = int(sys.argv[2])
    st = {"cycles": 0, "shifts": 0, "F": 0, "F_L": {}, "F4": set(), "nonF_small_delta": 0, "C2": 0, "C3": 0, "C2lev": 0, "peak": 0, "C2_broken_rejected": 0}
    for d in range(1, DMAX + 1, 2):
        if d % 3 == 0: continue
        for c in cycles(d, B):
            if gcd(c[0], d) != 1: continue
            check(d, c, st)
    print("cycles with g>1:", st["cycles"], " (rotation, shift) pairs:", st["shifts"])
    print("A_d: all pass.  F (rotation, shift) pairs:", st["F"], "by levels:", dict(sorted(st["F_L"].items())))
    print("F-members with exactly 4 levels (d, K, S, t, xmin):", sorted(st["F4"]))
    print("negative control: non-F (rotation, shift) pairs with a sign change at |delta| <= 2:", st["nonF_small_delta"])
    print("C2 instances checked:", st["C2"], "(level form:", st["C2lev"], ") C3 instances checked:", st["C3"])
    print("peak bound (no coprimality) instances:", st["peak"])
    print("negative control: C2 with l//2 in place of l fails on", st["C2_broken_rejected"], "rotations; first (d,K,S,xmin,p,l):", st.get("C2_wit"))
    print("negative control: C3 without the +g fails on", st.get("C3_broken_rejected", 0), "instances; first (d,K,S,xmin,w,T_w,l):", st.get("C3_wit"))
