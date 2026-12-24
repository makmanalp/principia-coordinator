"""m(B_k) exactly, layered: k+1 removals done breadth-first with (P, cap) dedupe, then a memoised
count on the small remainder (values <= X, shared across k).  stdlib only.  Usage: layered.py K0 K1"""
import sys
from collections import defaultdict
sys.setrecursionlimit(100000)
X = 8606749521

def B(k):
    return 3 ** (k + 1) * X - 2 ** (33 + k)

def chans(P, cap):
    """admissible last channels q < cap of a nonempty canonical word with BOf = P, with parent value."""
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

def count(k):
    layer = {(B(k), 1 << 30): 1}
    split = defaultdict(int)  # by first offset
    # track first offset with the state
    layer = {(B(k), 1 << 30, None): 1}
    widths = []
    for j in range(k + 1):
        new = defaultdict(int)
        for (P, cap, s0), mult in layer.items():
            if P == -1:
                split[s0] += mult
                continue
            for q, Pn in chans(P, cap):
                new[(Pn, q, q - k if s0 is None else s0)] += mult
        layer = new
        widths.append(len(layer))
    for (P, cap, s0), mult in layer.items():
        c = m_lt(P, cap)
        if c:
            split[s0] += mult * c
    return dict(split), max(widths)

if __name__ == "__main__":
    k0, k1 = int(sys.argv[1]), int(sys.argv[2])
    for k in range(k0, k1 + 1):
        sp, w = count(k)
        tot = sum(sp.values())
        print(k, tot, sp, "maxwidth", w, "smallmemo", len(small), "FLAG" if tot != 7 else "", flush=True)
