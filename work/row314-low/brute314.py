"""Independent brute force of the helper sets (no backward search, no pruning) against treelib.helpers, small a and V."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import lib314 as Lb, confirm314 as C
def T(x): return (3*x+1)//2 if x % 2 else x//2
def brute(root, B0, A):
    rho, c = root; S = (1 << A)*9; out = set()
    for al in range(1, B0):
        m288 = al % 288
        if not (m288 in (244, 82) or al % 144 == 91): continue
        smin = 5 if m288 in (244, 82) else 4
        for arm in (0, 1):
            x = al if arm == 0 else 9*al - 1; o = 0
            for s in range(1, A+1):
                if x % 2: x = (3*x+1)//2; o += 1
                else: x //= 2
                if s < smin or x != rho: continue
                b = c - o - 2*arm
                if b >= 2 and (1 << s) * 3**b <= S: out.add((al, s, b, arm))
    return out
tot = 0; bad = 0; nonempty = 0
for a in range(1, int(sys.argv[1])+1):
    for V in range(0, int(sys.argv[2])+1):
        G = a+4
        nuU = F(-1, 3**((G-1)//2)); nuL = F(-1, 3**((a-1)//2))
        rs = {C.cls(a, nuU, V), C.cls(a, nuL, V)}
        r0 = Lb.r0_of(a)
        rs |= {(r0 + 162*j) for j in range(1 << V)} if V <= 3 else set()
        for r in rs:
            L, U, B0, A = Lb.roots(a, r, V)
            for root in (L, U):
                h1 = set((al, s, b, sd) for (al, s, b, sd, o) in Lb.helpers(root[0], root[1], B0, A))
                h2 = brute(root, B0, A)
                tot += 1; bad += (h1 != h2); nonempty += bool(h2)
print(f"root helper sets compared: {tot}, nonempty: {nonempty}, mismatches: {bad}")
