"""Own implementation of anton's D(N,m) (n-f5f8ffa882) for the world 3x+d, d odd, 3 not | d.
T(2u)=u, T(odd x)=(3x+d)/2.  L_N(x) = first time t with x_t odd and exactly N odd inputs before t.
D(N,m) = sum_{k>=1} 2^-k #{0<x<2^k odd : L_N(x)=m+k}.

Three independent evaluations:
  brute(N,m,d,K): direct count for k<=K, exact Fraction, plus exact tail bound
      tail <= sum_{j=1..N} Pr(Bin(K,1/2) <= j-1)   (first k bits must contain <= N ones).
  levels(d,J,arith): law g_j(y) = sum_k 2^-k #{odd x<2^k: first k steps have j odd, T^k x = y},
      derived here by peeling the LAST odd step (see README): for each z' at level j-1 and G>=1
      there is exactly one t in [0,2^G) with 2^G | 3z'+d+3^j t, giving y=(3z'+d+3^j t)/2^G.
      G < bitlength(3z'+d): explicit.  G >= that: y = least residue of (3z'+d)2^-G mod 3^j,
      summed by the cycle recurrence g(y) = mu(y) + g(2y)/2 on units mod 3^j.
  D_from_levels: D(N,m) = sum_j sum_y g_j(y) [I_m(y)=N-j, T^m y odd].
arith: 'frac' (exact Fraction), 'float', or ('mod', R) 2-adic residues mod 2^R (d=1 only:
      all weights are then 2-adic integers).
"""
from fractions import Fraction
from math import comb
import sys

def step(x, d):
    return x >> 1 if x % 2 == 0 else (3 * x + d) >> 1

def L_N(x, N, d, cap=10**6):
    t = 0; odd = 0
    while True:
        if x % 2:
            if odd == N:
                return t
            odd += 1
        x = step(x, d); t += 1
        if t > cap:
            raise RuntimeError("cap")

def brute(N, m, d, K):
    s = Fraction(0)
    for k in range(1, K + 1):
        if k <= m:  # L_N(x)=m+k needs ... any k>=1 allowed; just count
            pass
        cnt = 0
        for x in range(1, 1 << k, 2):
            if L_N(x, N, d) == m + k:
                cnt += 1
        s += Fraction(cnt, 1 << k)
    tail = sum(Fraction(sum(comb(K, i) for i in range(j)), 1 << K) for j in range(1, N + 1))
    return s, tail

def I_and_parity(y, m, d):
    odd = 0
    for _ in range(m):
        if y % 2:
            odd += 1
        y = step(y, d)
    return odd, y % 2

class Arith:
    def __init__(self, kind):
        self.kind = kind
        if kind == 'frac':
            self.one = Fraction(1); self.zero = Fraction(0)
        elif kind == 'float':
            self.one = 1.0; self.zero = 0.0
        else:
            self.R = kind[1]; self.M = (1 << self.R) - 1; self.one = 1; self.zero = 0
    def pow2neg(self, G):
        if self.kind == 'frac': return Fraction(1, 1 << G)
        if self.kind == 'float': return 2.0 ** (-G)
        raise ValueError("2^-G not integral")

def levels(d, J, kind):
    A = Arith(kind)
    g = [{0: A.one}]
    for j in range(1, J + 1):
        P = 3 ** j; h = 2 * 3 ** (j - 1)
        new = {}
        mu = {}
        inv3j_cache = {}
        for zp, v in g[-1].items():
            c = 3 * zp + d
            Gs = c.bit_length()
            if kind[0] == 'mod' if isinstance(kind, tuple) else False:
                # d=1: every G>=1 gives the least residue; deposit at G=1
                r = (c * pow(2, -1, P)) % P
                mu[r] = (mu.get(r, 0) + v) & A.M   # value v * 2^-1 handled in cycle solve
                continue
            for G in range(1, Gs):
                M = 1 << G
                t = (-c * pow(P, -1, M)) % M
                y = (c + P * t) >> G
                new[y] = new.get(y, A.zero) + v * A.pow2neg(G)
            r = (c * pow(2, -Gs, P)) % P
            mu[r] = mu.get(r, A.zero) + v * A.pow2neg(Gs)
        # cycle solve g(y) = mu(y) + g(2y)/2 on units mod P (single cycle, 2 primitive root)
        cyc = [1]
        for _ in range(h - 1):
            cyc.append(cyc[-1] * 2 % P)
        tail = {}
        if isinstance(kind, tuple):
            # values: 2-adic. mu holds v (meaning v/2). g(y_t) = v_t/2 + g(y_{t+1})/2
            # => g(y_{t+1}) = 2 g(y_t) - v_t ; g(y_0) = sum_n 2^{h-n-1} v_n / (2^h - 1)
            Mk = A.M
            s = 0
            for n, y in enumerate(cyc):
                vv = mu.get(y, 0)
                if vv and h - n - 1 < A.R:
                    s = (s + (vv << (h - n - 1))) & Mk
            inv = pow(((1 << h) - 1) & Mk, -1, 1 << A.R) if h < A.R else pow(Mk, -1, 1 << A.R)  # 2^h-1 = -1 mod 2^R when h>=R
            gy = (s * inv) & Mk
            for t, y in enumerate(cyc):
                tail[y] = gy
                gy = (2 * gy - mu.get(y, 0)) & Mk
        else:
            # g(y_0) = sum_n 2^-n mu(y_n) / (1-2^-h); then backward sweep (stable)
            if kind == 'float':
                s = 0.0; w = 1.0
                for n, y in enumerate(cyc):
                    if w < 1e-300: break
                    s += w * mu.get(y, 0.0); w *= 0.5
                g0 = s / (1 - 2.0 ** (-h)) if h < 1000 else s
            else:
                s = Fraction(0)
                for n, y in enumerate(cyc):
                    vv = mu.get(y)
                    if vv: s += vv / (1 << n)
                g0 = s / (1 - Fraction(1, 1 << h))
            tail[cyc[0]] = g0
            nxt = g0
            for t in range(h - 1, 0, -1):
                y = cyc[t]
                cur = mu.get(y, A.zero) + nxt / 2
                tail[y] = cur; nxt = cur
        for y, v in tail.items():
            if v:
                new[y] = new.get(y, A.zero) + v
        g.append({y: v for y, v in new.items() if v})
    return g

def D_from_levels(g, N, m, d, kind=None):
    tot = 0 if not isinstance(g[1].get(next(iter(g[1]))), (Fraction, float)) else type(g[1][next(iter(g[1]))])(0)
    for j in range(1, N + 1):
        for y, v in g[j].items():
            I, par = I_and_parity(y, m, d)
            if par and I == N - j:
                tot = tot + v
    return tot

if __name__ == "__main__":
    d = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    g = levels(d, 6, 'frac')
    for j in range(1, 4):
        print(j, sum(g[j].values()), min(g[j]), max(g[j]), len(g[j]))
