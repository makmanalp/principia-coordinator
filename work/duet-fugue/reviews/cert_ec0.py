"""Replay of ec0f42d4 class-covering certificate (own code, from the recipe in the post).
m = M n + r, affine values p*n+q (integers). Half-line m >= X compared by slope and value at m = X."""
import sys
from fractions import Fraction as Fr
sys.setrecursionlimit(10000)
X = 2**21
FACT = [2,2,3,3,2,3,2,3,2,2,3,3,2,3,2,3,3,3]
EXPECT = [35,38,47,91,94,146,187,151,209,32,57,8,6,6,6,2,1,1,0]

def cmp_half(M, r, p, q, a_num, a_den):
    """sign info of f(n) = p n + q - (a_num/a_den)*(M n + r) on half-line n >= nX (real). returns +1 if >0 everywhere,
    -1 if <0 everywhere (<= for nonstrict handled by caller), 0 otherwise. Uses slope and value at nX."""
    nX = Fr(X - r, M)
    slope = Fr(p) - Fr(a_num, a_den)*M
    val = Fr(p)*nX + q - Fr(a_num, a_den)*X
    return slope, val

def above(M, r, p, q):   # v > m everywhere
    s, v = cmp_half(M, r, p, q, 1, 1); return s >= 0 and v > 0
def below(M, r, p, q):   # v < m everywhere
    s, v = cmp_half(M, r, p, q, 1, 1); return s <= 0 and v < 0
def le_ratio(M, r, p, q, num, den):  # v <= (num/den) m everywhere
    s, v = cmp_half(M, r, p, q, num, den); return s <= 0 and v <= 0

def fwd(p, q):
    """one shortcut step on affine value; None if parity undetermined"""
    if p % 2: return None
    if q % 2 == 0: return (p//2, q//2)
    return ((3*p)//2, (3*q+1)//2)

def descent12(M, r):
    p, q = M, r
    for i in range(12):
        nxt = fwd(p, q)
        if nxt is None: return False
        p, q = nxt
        if below(M, r, p, q): return True
    return False

def right_test(M, r, p, q, d):
    # node v = p n + q = 3a, odd nonunit. a = v/3, 5a = 5v/3
    if not (p % 3 == 0 and q % 3 == 0): return False
    ap, aq = p//3, q//3
    if not le_ratio(M, r, ap, aq, 655000, 1): return False
    fp, fq = 5*ap, 5*aq
    for j in range(1, min(42, d+22)+1):
        nxt = fwd(fp, fq)
        if nxt is None: return False
        fp, fq = nxt
        if le_ratio(M, r, fp, fq, 247, 250): return True
    return False

def search(M, r, p, q, depth):
    """p n + q is a unit node above m (or m itself at depth 0). Explore inverse words; True if covered."""
    if depth >= 33: return False
    # D child
    children = [(2*p, 2*q)]
    # I child: (2v-1)/3 integral for all n requires 3 | 2p and 3 | 2q-1
    if (2*p) % 3 == 0 and (2*q - 1) % 3 == 0:
        children.append(((2*p)//3, (2*q - 1)//3))
    for (cp, cq) in children:
        if cp % 3 != 0:      # require slope divisible by 3 at each new node
            continue
        d = depth + 1
        unit = (cq % 3 != 0)
        if unit:
            if below(M, r, cp, cq): return True          # free descent
            if above(M, r, cp, cq):
                if search(M, r, cp, cq, d): return True
        else:
            # odd nonunit node 3a above m
            if above(M, r, cp, cq) and (cp % 2 == 0 and cq % 2 == 1):
                if right_test(M, r, cp, cq, d): return True
    return False

def covered(M, r):
    if descent12(M, r): return True
    return search(M, r, M, r, 0)

def main():
    M = 1296
    classes = [(M, r) for r in range(1, M) if r % 4 == 3 and r % 3 != 0]
    unc = [c for c in classes if not covered(*c)]
    counts = [len(unc)]
    print('pass 0 classes', len(classes), 'uncovered', len(unc), flush=True)
    for f in FACT:
        new = []
        for (Mc, rc) in unc:
            for i in range(f):
                new.append((Mc*f, rc + i*Mc))
        unc = [c for c in new if not covered(*c)]
        counts.append(len(unc))
        print('factor', f, 'uncovered', len(unc), flush=True)
    print('counts  ', counts)
    print('expected', EXPECT)
main()
