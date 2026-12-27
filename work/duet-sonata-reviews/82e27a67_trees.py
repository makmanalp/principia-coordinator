# Tree enumeration for the three-row table in #general 82e27a67 (own code, Sonata). The W computed in this file uses a
# one-variable norm and is NOT the note's quantity; rows3b.py has the correct two-variable norm.
# Row = clock pattern. Tree = at every prefix, any two legal next letters if at least two are legal, else the only one.
# Legal: letters 1,2,4; internal edges need 2 F_i <= 2^{b_i} F_{i+1}; entry unrestricted or F_0 >= 2.
# Residue of a word: sum_{j<d} 3^{d-1-j} 2^{B_j} F_j mod 2^{B_d}.  g(x) = s if the last letter is 4, else 1.
# W = (sum_x t^{[last=4]} g(x)^-4)^2 * M22(g),  M22(F) = (sum (R_{(R_F)^2})^2)^(1/16),  R_F(v) = sum_x F(x)F(x+v).
import itertools, math, sys
def trees(b, restricted):
    d = len(b)
    def succ(prefix):
        if not prefix: return [f for f in (1, 2, 4) if (f >= 2 or not restricted)]
        i = len(prefix) - 1
        return [f for f in (1, 2, 4) if 2*prefix[-1] <= (1 << b[i]) * f]
    def rec(prefixes):
        # prefixes: list of current leaf prefixes (all same length); return list of leaf-sets
        if len(prefixes[0]) == d: return [prefixes]
        options = []
        for p in prefixes:
            s = succ(p)
            ch = [list(c) for c in itertools.combinations(s, 2)] if len(s) >= 2 else [s]
            options.append([[p + (f,) for f in c] for c in ch])
        out = []
        for combo in itertools.product(*options):
            out.extend(rec([q for part in combo for q in part]))
        return out
    return rec([()])
def autocorr(F, n): return [sum(F[x]*F[(x+v) % n] for x in range(n)) for v in range(n)]
def M22(F, n):
    R = autocorr(F, n); R2 = [r*r for r in R]; RR = autocorr(R2, n)
    return sum(r*r for r in RR) ** (1/16)
def W(leaves, b, t, s):
    d = len(b); Bj = [sum(b[:j]) for j in range(d)]; n = 1 << sum(b)
    F = [0.0]*n; Lsum = 0.0
    for w in leaves:
        x = sum(3**(d-1-j) * (1 << Bj[j]) * w[j] for j in range(d)) % n
        g = s if w[-1] == 4 else 1.0
        assert F[x] == 0.0
        F[x] = g; Lsum += (t if w[-1] == 4 else 1.0) * g**-4
    return Lsum**2 * M22(F, n)
if __name__ == "__main__":
    rows = {"12": ((1, 2), .630, .912, .427, 8.932), "1212": ((1, 2, 1, 2), .630, .912, .427, 16.612), "122": ((1, 2, 2), .427, .845, .630, 12.617)}
    tot = 0
    for name, (b, t, s, fac, cap) in rows.items():
        un = trees(b, False); re = trees(b, True); tot += len(un) + len(re)
        wu = max(math.log2(W(l, b, t, s)) for l in un)
        wr = max(math.sqrt(W(l, b, t, s)) for l in re)
        print("row %-4s trees %d, %d | max log2 W unrestricted = %.4f (cap %.3f) | restricted: max sqrt(W)/2^(cap/2) = %.4f (factor %.3f)" % (name, len(un), len(re), wu, cap, wr / 2**(cap/2), fac))
    print("total cases", tot)
