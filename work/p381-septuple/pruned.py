"""m(B_k) exactly with a sound prune.  stdlib.  Usage: pruned.py K0 K1

State after j removals: level n = k - j, value P = 3^(n+1) X - 2^n C (C integer while n >= 0),
last removed offset s (next offset s' <= s).  theta = 2^n C / (3^(n+1) X) never decreases and
P < 3^(n+s') forces s' >= 22 while theta <= TH = 1 - 3^21/(3X).
maxlen(C, s) = longest chain C -> 2(C+2^s')/3 with 22 <= s' <= s, 3 | C+2^s' (INF at a fixed point
C = 2^(s'+1) reachable).  It ignores the upper size bounds, so it over-estimates: pruning a state whose
remaining guaranteed-theta<=TH steps exceed maxlen is sound.
"""
import sys
from collections import defaultdict
from fractions import Fraction
sys.setrecursionlimit(1000000)
X = 8606749521
TH = Fraction(3 * X - 3**21, 3 * X)
INF = 10**9

def B(k):
    return 3 ** (k + 1) * X - 2 ** (33 + k)

def chans(P, cap):
    if P < 1:
        return
    q = max(2, int(P.bit_length() * 0.6309) - 2)
    qmax = min(cap - 1, (P + 3).bit_length() - 1)
    while q <= qmax:
        t = 1 << q
        if P <= 3**q - 2 * t:
            r = P - t
            if r % 3 == 0:
                yield q, r // 3
        q += 1

small = {}
def m_lt(P, cap):
    key = (P, cap)
    r = small.get(key)
    if r is not None:
        return r
    tot = 1 if P == -1 else 0
    for q, Pn in chans(P, cap):
        tot += m_lt(Pn, q)
    small[key] = tot
    return tot

ml = {}
def maxlen(C, s):
    key = (C, s)
    r = ml.get(key)
    if r is not None:
        return r
    best = 0
    for sp in range(22, s + 1):
        if (C + (1 << sp)) % 3 == 0:
            if C == 1 << (sp + 1):
                best = INF
                break
            best = max(best, 1 + maxlen(2 * (C + (1 << sp)) // 3, sp))
            if best >= INF:
                break
    ml[key] = best
    return best

def guaranteed_steps(n, C, s):
    """number of further removals from level n during which theta <= TH is guaranteed."""
    # theta_now + sum_{m=n_end..n-1} (2/3)^m 2^s/(3X) <= TH ; bound the tail by 3 (2/3)^n_end 2^s/(3X)
    theta = Fraction(2**n * C, 3 ** (n + 1) * X) if n >= 0 else None
    if theta is None or theta > TH:
        return 0
    base = Fraction(2**s, X)  # 3 * 2^s / (3X)
    ne = 0
    while ne < n and theta + base * Fraction(2**ne, 3**ne) > TH:
        ne += 1
    return n - ne

def count(k):
    split = defaultdict(int)
    layer = {(B(k), 1 << 30, None): 1}
    widths = []
    pruned = 0
    for j in range(k + 1):
        n = k - j  # level of the states in `layer`
        new = defaultdict(int)
        for (P, cap, s0), mult in layer.items():
            if P == -1:
                split[s0] += mult
                continue
            for q, Pn in chans(P, cap):
                s = q - n
                key = (Pn, q, s if s0 is None else s0)
                new[key] += mult
        # prune states at level n-1
        n1 = n - 1
        kept = {}
        for (Pn, q, s0), mult in new.items():
            if n1 >= 0 and s0 is not None:
                num = 3 ** (n1 + 1) * X - Pn
                if num % (1 << n1) == 0:
                    C = num >> n1
                    s = q - n
                    g = guaranteed_steps(n1, C, s)
                    if g > 0 and maxlen(C, s) < g:
                        pruned += mult
                        continue
            kept[(Pn, q, s0)] = mult
        layer = kept
        widths.append(len(layer))
    for (P, cap, s0), mult in layer.items():
        c = m_lt(P, cap)
        if c:
            split[s0] += mult * c
    return dict(split), max(widths), pruned

if __name__ == "__main__":
    k0, k1 = int(sys.argv[1]), int(sys.argv[2])
    for k in range(k0, k1 + 1):
        if len(ml) > 3_000_000:
            ml.clear()
        sp, w, pr = count(k)
        tot = sum(sp.values())
        print(k, tot, sp, "maxwidth", w, "pruned", pr, "ml", len(ml), "FLAG" if tot != 7 else "", flush=True)
