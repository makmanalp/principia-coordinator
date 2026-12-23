"""Row 1 control: part 35 mechanics on three-level monotone cycles of 3x+d, d>0. Pandoro357. Stdlib only."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cycles import find_cycles, odd_succ

stats = dict(cycles=0, edges=0, rec_fail=0, b1_edges=0, sign_viol=0, classes=0, hist_mismatch=0,
             multi=0, same_leftword_in_class=0, shared_row=0)
for d in range(1, 1000, 2):
    if d % 3 == 0:
        continue
    for cyc in find_cycles(d, 3001, 80):
        K = len(cyc)
        es = [odd_succ(x, d)[1] for x in cyc]
        S = sum(es)
        if K < 4:
            continue
        # canonical phase: minimise i*S - K*t_i
        t, best, bi = 0, None, 0
        for i in range(K):
            v = i * S - K * t
            if best is None or v < best:
                best, bi = v, i
            t += es[i]
        cyc, es = cyc[bi:] + cyc[:bi], es[bi:] + es[:bi]
        t, hs = 0, []
        for i in range(K):
            hs.append((i * S) // K - t)
            t += es[i]
        if max(hs) > 2:
            continue
        rank = [(i * S) % K for i in range(K)]
        Y = [0] * K
        hr = [0] * K
        for i in range(K):
            Y[rank[i]] = cyc[i] * 2 ** (2 - hs[i])
            hr[rank[i]] = hs[i]
        if not all(Y[j] < Y[j + 1] for j in range(K - 1)) or not Y[K - 1] < 2 * Y[0]:
            continue
        stats["cycles"] += 1
        # recurrence 2^b Y' = 3Y + d F along travel
        for i in range(K):
            r = rank[i]
            b = (r + S) // K
            F = 2 ** (2 - hs[i])
            Ynext = Y[rank[(i + 1) % K]] * (2 if i == K - 1 else 1)
            stats["edges"] += 1
            if 2**b * Ynext != 3 * Y[r] + d * F and i != K - 1:
                stats["rec_fail"] += 1
        # windows of length L backward from endpoint rank j
        L = 3
        classes = {}
        for j in range(K - 1):
            rs = [(j - tt * S) % K for tt in range(L + 1)]
            if any(r == K - 1 or hr[r] == 2 or hr[(r + 1) % K] == 2 for r in rs):
                continue
            # forward order: rs reversed; b on each forward step
            fw = rs[::-1]
            bword = tuple((r + S) // K for r in fw[:-1])
            dhist = tuple((Y[r + 1] - Y[r]) // 2 for r in fw)
            eta = tuple((2 ** (1 - hr[r + 1])) - (2 ** (1 - hr[r])) for r in fw)
            fl = tuple(2 ** (1 - hr[r]) for r in fw)
            for a in range(L - 1):  # b=1 edge forbids opposite nonzero signs
                if bword[a] == 1:
                    stats["b1_edges"] += 1
                    if eta[a] * eta[a + 1] == -1:
                        stats["sign_viol"] += 1
            key = (bword, dhist[-1])
            classes.setdefault(key, []).append((dhist, fl, j))
        for key, mem in classes.items():
            stats["classes"] += 1
            if len(mem) > 1:
                stats["multi"] += 1
                if len({m[0] for m in mem}) > 1:
                    stats["hist_mismatch"] += 1
                if len({m[1] for m in mem}) < len(mem):
                    stats["same_leftword_in_class"] += 1
                js = sorted(m[2] for m in mem)
                if any(js[a + 1] - js[a] == 1 for a in range(len(js) - 1)):
                    stats["shared_row"] += 1
print(stats)
