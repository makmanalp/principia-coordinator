# Replay of the L multipliers in n-5f52419557 §4 (own code, Sonata; exact rationals).
# Lift recursion 2^{b} y' = 3 y + f, f = 2^{v2(y)} in {1,2,4}. Units "12" (clocks 1,2; s = 3 bits) and "2" (s = 2).
# A unit's input residue mod 2^{s+1} fixes its letters and the parity of its output. Weights per residue from the rows.
# L transfer on two states (parity of the lift): backward map  c_in[p] = sum over residues of input parity p of w^-4 c_out[q].
from fractions import Fraction as Fr
import math
b0 = Fr(158496250072115, 10**14)
ORD12 = (3, 11, 1, 9, 13, 6, 14, 2, 12); ORD2 = (5, 1, 2, 6, 4)
ROWS = {1: "66044 66583 66497 66370 66351 65973 65080 66079 65888", 3: "65939 66705 66626 66465 66127 66058 65065 65982 65903",
        5: "65868 66625 66742 66380 65855 66264 65290 65973 65870", 7: "66342 66934 67128 66681 65767 66480 66190 65634 65669",
        9: "66362 66987 67145 66640 65783 66413 66204 65612 65679", 10: "65563 65759 65515 64824 66420", 12: "65575 65773 65493 64823 66418"}
ROWS = {k: [Fr(int(x), 65536) for x in v.split()] for k, v in ROWS.items()}
def unit_out(y, clocks, mod):
    # returns output parity if the residue y mod `mod` is legal for this unit, else None
    for i, b in enumerate(clocks):
        if y % 8 == 0: return None
        f = y & -y                       # 2^{v2(y)}, valid since y mod 8 != 0 and we keep >= 3 known bits
        if f > 4: return None
        num = 3*y + f
        if num % (1 << b): return None
        y2 = num >> b; mod >>= b
        if i + 1 < len(clocks):
            y2 %= mod
            if y2 % 8 == 0: return None
            f2 = y2 & -y2
            if 2*f > (1 << b)*f2: return None
        y = y2 % mod if mod > 1 else y2
    return y2 % 2
def legal(clocks):
    s = sum(clocks); mod = 1 << (s+1) + 2    # keep two extra bits so valuations are visible, then project
    out = {}
    for y in range(1, mod):
        q = unit_out(y, clocks, mod)
        r = y % (1 << (s+1))
        if q is None: continue
        out.setdefault(r, set()).add(q)
    return out
L12 = legal((1, 2)); L2 = legal((2,))
print("unit 12 legal residues mod 16:", sorted(L12), " note's list:", sorted(ORD12), " output parities:", {r: sorted(v) for r, v in L12.items()})
print("unit 2  legal residues mod 8 :", sorted(L2), " note's list:", sorted(ORD2), " output parities:", {r: sorted(v) for r, v in L2.items()})

a0 = 65 - 41*b0; c0 = 53*b0 - 84
def frac(x): return x - math.floor(x)
def units(u, n):
    bs = [math.floor(u + (j+1)*b0) - math.floor(u + j*b0) for j in range(n)]
    out = []; j = 0
    while j < n:
        k = math.floor(12*frac(u + j*b0))
        if bs[j] == 1:
            assert j+1 < n and bs[j+1] == 2
            out.append(("12", min(9, 2*k+1))); j += 2
        else:
            out.append(("2", 10 if k < 6 else 12)); j += 1
    return bs, out
def tmat(kind, row):
    order, table = (ORD12, L12) if kind == "12" else (ORD2, L2)
    M = [[Fr(0), Fr(0)], [Fr(0), Fr(0)]]            # M[in parity][out parity]
    for r, w in zip(order, ROWS[row]):
        (q,) = table[r]
        M[r % 2][q] += 1 / w**4
    return M
def back(us, col):
    c = list(col)
    for kind, row in reversed(us):
        M = tmat(kind, row)
        c = [M[p][0]*c[0] + M[p][1]*c[1] for p in (0, 1)]
    return c
for name, u, n, (m, e) in (("53", a0/2, 53, (22748900000, 24)), ("41", a0 + c0/2, 41, (19856400000, 11))):
    bs, us = units(u, n)
    print("return", name, "clocks begin", bs[:3], "end", bs[-2:], "sum", sum(bs), "units:", len(us), "rows used:", sorted({r for _, r in us}))
    for label, col in (("(even, odd) = (1000000, 1241261)", (Fr(1000000), Fr(1241261))), ("(even, odd) = (1241261, 1000000)", (Fr(1241261), Fr(1000000)))):
        c = back(us, col)
        ratios = [c[p]/col[p] for p in (0, 1)]
        mx = max(ratios)
        print("   column", label, ": ratios 2^%.6f, 2^%.6f ; claimed multiplier 2^%.6f ; holds: %s" % (math.log2(ratios[0]), math.log2(ratios[1]), math.log2(m) + e, mx <= m * 2**e))
