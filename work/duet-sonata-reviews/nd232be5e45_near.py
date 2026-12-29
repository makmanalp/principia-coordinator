# Own exact test (Sonata) of the first bullet of Anton's note n-d232be5e45 (supplement E) at small q.
# m = 8^q u - 5, Z = 9^q u, X = Z - 5 = T^(3q) m. Which points Z + d, |d| <= WIN, are reached at any time by some 0 < y <= m?
# Exact at all depths: every y > 1 eventually drops below itself, so the set of targets reached from [1, m] is the set of targets seen
# on the segments "y until it first drops below y", over all y <= m (targets lie above m, so a segment that has dropped cannot see
# more than the segment of the smaller start, which is also scanned).
# Hand case q = 1, u = 3: m = 19, Z = 27; 19 -> 29 -> 44 -> 22; y = 7 -> 11 -> 17 -> 26: Z - 1 = 26 is reached from 7; Z - 5 = 22 from 19.
import sys, math
import numpy as np
def reach(m, targets):
    tg = np.array(sorted(targets), dtype=np.int64); hitflag = np.zeros(len(tg), dtype=bool)
    assert tg[0] > m
    y = np.arange(2, m + 1, dtype=np.int64); cur = y.copy(); act = np.arange(len(y))
    while len(act):
        c = cur[act]; c = np.where(c & 1 == 1, (3*c + 1) >> 1, c >> 1); cur[act] = c
        pos = np.searchsorted(tg, c); pos[pos == len(tg)] = 0
        h = tg[pos] == c
        if h.any(): hitflag[np.unique(pos[h])] = True
        act = act[c >= y[act]]
    return {int(t) for t, f in zip(tg, hitflag) if f}
r = reach(19, range(20, 40)); assert 26 in r and 22 in r, r
WIN = int(sys.argv[2]); shift = int(sys.argv[3]) if len(sys.argv) > 3 else 5
print("family m = 8^q u - %d, Z = 9^q u, window |d| <= %d" % (shift, WIN))
for q in [int(a) for a in sys.argv[1].split(",")]:
    umax = max(3, (12*10**6) // 8**q); us = [u for u in range(3, umax + 1) if u % 2 == 1][:400]
    from collections import Counter
    cnt = Counter(); only = 0; n = 0; extra_examples = []
    for u in us:
        m = 8**q * u - shift; Z = 9**q * u
        if Z - WIN <= m: continue
        got = sorted(t - Z for t in reach(m, range(Z - WIN, Z + WIN + 1)))
        n += 1; cnt.update(got)
        ok = set(got) <= {-1, -5, -7, -10}
        only += ok
        if not ok and len(extra_examples) < 3: extra_examples.append((u, got))
    print("q = %d: %d odd u (m up to %d): reached set inside {Z-1, Z-5, Z-7, Z-10}: %d (%.3f) ; (33/32)^q = %.2f ; offsets reached and how often: %s ; examples with others: %s" % (
        q, n, 8**q*us[-1], only, only/n, (33/32)**q, sorted(cnt.items()), extra_examples), flush=True)
