# Own computation (Sonata) for supplement E p. 6: for every odd v < 2^28, the number of odd gaps to 1, i.e. the number of steps
# U(x) = (3x+1)/2^e (odd output) needed to reach 1 (0 for v = 1). Claimed: maximum 359, attained at 226,588,897; sum 8,773,042,696.
# Hand cases: 3 -> 5 -> 1: 2 gaps; 7 -> 11 -> 17 -> 13 -> 5 -> 1: 5 gaps; 27: 41 gaps.
import numpy as np, sys
E = int(sys.argv[1]); NODD = 1 << (E - 1)
cnt = np.zeros(NODD, dtype=np.uint16)          # cnt[i] for the odd number 2 i + 1
CH = 1 << 21
def U(x):
    x = 3*x + 1
    low = x & -x
    return x >> np.round(np.log2(low.astype(np.float64))).astype(np.int64)
for start in range(0, NODD, CH):
    idx = np.arange(start, min(start + CH, NODD), dtype=np.int64); v = 2*idx + 1
    cur = v.copy(); g = np.zeros(len(v), dtype=np.int64); land = np.zeros(len(v), dtype=np.int64)
    act = np.arange(len(v)) if start else np.arange(1, len(v))     # v = 1 has 0 gaps
    while len(act):
        c = U(cur[act]); cur[act] = c; g[act] += 1
        done = c < v[act]
        land[act[done]] = c[done]
        act = act[~done]
    res = np.full(len(v), -1, dtype=np.int64)
    if start == 0: res[0] = 0
    li = land >> 1
    pending = np.nonzero(res < 0)[0]
    while len(pending):
        l = li[pending]; old = l < start
        res[pending[old]] = g[pending[old]] + cnt[l[old]]
        inn = pending[~old]; ready = res[li[inn] - start] >= 0
        res[inn[ready]] = g[inn[ready]] + res[li[inn[ready]] - start]
        pending = np.nonzero(res < 0)[0]
    cnt[start:start + len(v)] = res
assert cnt[1] == 2 and cnt[3] == 5 and cnt[13] == 41, (cnt[1], cnt[3], cnt[13])
mx = int(cnt.max()); arg = int(np.argmax(cnt))
print("odd v < 2^%d: maximum number of odd gaps to 1: %d, first attained at v = %d ; sum of the counts: %d" % (E, mx, 2*arg + 1, int(cnt.sum(dtype=np.int64))))
