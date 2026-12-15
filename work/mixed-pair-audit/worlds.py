#!/usr/bin/env python3
"""World controls for the audit of n-d666ffd2cd.  T_d(n)=n/2 or (3n+d)/2 on positive integers.
The point c/d of the mixed-pair space (diagonal, denominator d) is the integer c of world d, and the
literal test V(u)=3^a(u-r)/2^p+b becomes c -> 3^a(c-dr)/2^p+db.  P(n) = n reaches the cycle of 1.
(i) band tests u vs 3^(q+1)u+d, q=Q..Q+k-1, all opposite at once;  (ii) same, restricted to inputs whose
walk 2k_j-j never reaches 2H (uncapped first-passage stop never fires);  (iii) rule E: read all but c
binary digits, compare w=T^p u=3^k z+T^p r0 with y_i=3^(k+i) z+T^p r0, i=1..L."""
import sys
def make(d):
    cyc = {}                          # member -> (cycle id=min, drift per period, period)
    def T(n): return (3*n+d)//2 if n & 1 else n >> 1
    memo = {}
    def label(n):
        path = []
        while n not in memo and n not in cyc:
            path.append(n); n = T(n)
            if len(path) > 4000:      # find the cycle by brute force
                s = n; c = [s]; m = T(s)
                while m != s: c.append(m); m = T(m)
                dr = sum(1 if x & 1 else -1 for x in c)
                for x in c: cyc[x] = (min(c), dr, len(c))
        lab = cyc[n][0] if n in cyc else memo[n]
        for x in path:
            if x < 1 << 22: memo[x] = lab
        return lab
    return T, label, cyc
def never_hits(T, cyc, u, H):
    w = 0; n = u
    while n not in cyc:
        w += 1 if n & 1 else -1; n = T(n)
        if w == 2*H: return False
    cid, dr, per = cyc[n]
    if dr > 0: return False
    for _ in range(per):
        w += 1 if n & 1 else -1; n = T(n)
        if w == 2*H: return False
    return True
def run(d, N):
    T, label, cyc = make(d)
    one = label(1)
    P = lambda n: label(n) == one
    us = [u for u in range(1, N, 2) if u % 3 and (abs(d) == 1 or u % abs(d))]
    dens = sum(P(u) for u in us)/len(us)
    out = ["world 3x%+d: %d odd units u<%d prime to d, P-density %.4f, cycles (min,drift,period): %s" % (d, len(us), N, dens, sorted(set(cyc.values())))]
    for Q, k in ((1, 1), (1, 4), (4, 4), (10, 8), (20, 16)):
        f = fs = 0
        for u in us:
            pu = P(u)
            if all(P(3**(q+1)*u+d) != pu for q in range(Q, Q+k)):
                f += 1
                if never_hits(T, cyc, u, 2): fs += 1
        out.append("  band q=%d..%d: all %d outputs opposite at %.4f of inputs; of these with no first passage 2k_j-j=4: %.4f" % (Q, Q+k-1, k, f/len(us), fs/len(us)))
    nh = sum(never_hits(T, cyc, u, 2) for u in us)/len(us)
    out.append("  inputs whose walk never reaches 2H=4: %.4f" % nh)
    for c, L in ((1, 1), (1, 3), (3, 3), (6, 3)):
        f = n = 0
        for u in us:
            p = u.bit_length()-c
            if p < 4: continue
            z = u >> p; w = u; k = 0
            for _ in range(p):
                k += w & 1; w = T(w)
            pw = P(w); n += 1
            if all(P(w+(3**(k+i)-3**k)*z) != pw for i in range(1, L+1)): f += 1
        out.append("  rule E (clock p=bitlength-%d, i=1..%d): all outputs opposite at %.4f of inputs" % (c, L, f/n))
    return "\n".join(out)
if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    for d in (1, -1, 5):
        print(run(d, N), flush=True)
