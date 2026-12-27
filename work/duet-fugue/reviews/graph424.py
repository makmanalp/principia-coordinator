"""Independent replay of the marked-group graph maxima in Alfred's #general eae52070 (graph of n-ccc442e8c5 s5,
cap 2162688). Reverse pass: max over states of the number of j-edge paths, with ceil(/16) rescaling above 2^44."""
import sys, time, math
import numpy as np

CAP = int(sys.argv[2]) if len(sys.argv) > 2 else 2162688
LET = (1, 2, 4)

def clocks(word):
    out = []
    for ch in word:
        r, n = (0, 359) if ch == "L" else (1, 306)
        out += [(1054 * (i + 1) + r) // 665 - (1054 * i + r) // 665 for i in range(n)]
    return out

def build():
    d = np.arange(CAP + 1, dtype=np.int64)
    idx = -np.ones((3, 3, CAP + 1), dtype=np.int64)
    ids = []
    n = 0
    for ai, a in enumerate(LET):
        for ci, c in enumerate(LET):
            if a == c:
                ok = (d % (2 * a) == 0)
            else:
                mn = min(a, c)
                ok = (d % (2 * mn) == mn)
            ok[0] = False
            sel = np.nonzero(ok)[0]
            idx[ai, ci, sel] = np.arange(n, n + len(sel))
            ids.append((ai, ci, sel))
            n += len(sel)
    return idx, ids, n

def successors(idx, ids, n, b):
    """list of 9 arrays: for each (u,v), the compact target of every state (or n = zero sentinel)."""
    res = []
    for ui, u in enumerate(LET):
        for vi, v in enumerate(LET):
            tgt = np.full(n, n, dtype=np.int64)
            for ai, ci, sel in ids:
                a, c = LET[ai], LET[ci]
                if not (2 * a <= (1 << b) * u and 2 * c <= (1 << b) * v):
                    continue
                num = 3 * sel + c - a
                okm = (num % (1 << b) == 0)
                e = num >> b
                okm &= (e >= 1) & (e <= CAP)
                src = idx[ai, ci, sel]
                t = np.where(okm, idx[ui, vi, np.clip(e, 0, CAP)], -1)
                good = okm & (t >= 0)
                tgt[src[good]] = t[good]
            res.append(tgt)
    return res

if __name__ == "__main__":
    word = sys.argv[1]
    t0 = time.time()
    idx, ids, n = build()
    succ = {b: successors(idx, ids, n, b) for b in (1, 2)}
    del idx
    print("states", n, "built %.0fs" % (time.time() - t0), flush=True)
    cl = clocks(word)
    P = np.ones(n + 1); P[n] = 0.0
    ex = 0
    for b in reversed(cl):
        new = np.zeros(n + 1)
        for tgt in succ[b]:
            new[:n] += P[tgt]
        P = new
        if P.max() > 2.0 ** 44:
            P = np.ceil(P / 16.0); ex += 4
        P[n] = 0.0
    mx = int(P[:n].max())
    j = len(cl)
    lg = (math.log2(mx) + ex) / math.log2(3)
    print(word, "edges", j, "max", mx, "e", ex, "log3/j=%.6f" % (lg / j), "below 3^{.424j}:", lg < .424 * j,
          "exact:", (mx * 2 ** ex) ** 1000 < 3 ** (424 * j), "%.0fs" % (time.time() - t0), flush=True)
