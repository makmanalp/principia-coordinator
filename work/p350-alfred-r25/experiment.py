"""Pandoro350: world-1 experiment on random bounded-height words (h in {0,1,2}) at small shapes.
Questions: on words whose long windows are all distinct (Lemma W silent), does the short three-window test fire,
with every pair fitting? Do distinct residues add anything? Does the exact form of Lemma W (one-window bands with a
common scale) imply the three-window test (Prop. A)? Do 4-window common lifts add anything over triples?"""
from __future__ import annotations

import random
import sys
from decimal import Decimal as D

sys.path.insert(0, "<repo>/work/p350-alfred-r25")
from tw import Lap, oddlift


def random_word(S: int, K: int, rng: random.Random, stay: float) -> list[int]:
    b = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
    while True:
        h = [rng.randrange(3)]
        for i in range(K - 1):
            allowed = [v for v in range(3) if v <= h[-1] + b[i] - 1]
            h.append(h[-1] if (h[-1] in allowed and rng.random() < stay) else rng.choice(allowed))
        if h[0] <= h[-1] + b[-1] - 1:
            return [b[i] + h[i] - h[(i + 1) % K] for i in range(K)]


def lifts(r: int, n: int, cap: D) -> list[int]:
    Q, x, out = 2 * 3**n, oddlift(r, n), []
    while x <= cap:
        out.append(x)
        x += Q
    return out


def common(L: Lap, idx: list[int], Rn: list[int], n: int, cap: list[D], lam: D, k: int = 0,
           zlo: D | None = None, zhi: D | None = None) -> bool:
    """Exist lifts X_m = Rn[m] mod Q_n (odd, positive) with all z = X/2^(h+u) in [M e^-Lam, M], M <= Mbound."""
    if k == len(idx):
        return True
    i = idx[k]
    c = cap[i] / L.Mb  # 2^(h+u)
    Q = 2 * 3**n
    lo = D(0) if zlo is None else zhi * (-lam).exp()  # z must be >= max(z) e^-Lam
    hi = L.Mb if zlo is None else min(L.Mb, zlo * lam.exp())
    if lo > hi:
        return False
    x0 = oddlift(Rn[k], n)
    kmin = max(0, int(((lo * c - x0) / Q).to_integral_value(rounding="ROUND_CEILING")))
    x = x0 + kmin * Q
    while x <= hi * c:
        z = D(x) / c
        if common(L, idx, Rn, n, cap, lam, k + 1, z if zlo is None else min(zlo, z), z if zhi is None else max(zhi, z)):
            return True
        x += Q
    return False


def run(S: int, K: int, nwords: int, stay: float, seed: int, maxfire: int = 40, k4: bool = False) -> None:
    rng = random.Random(seed)
    st = dict(words=0, LWsilent=0, DR=0, W1=0, CB=0, T3=0, T3pairs=0, T3pairs_LWsilent=0, T3_LWsilent=0,
              propA_viol=0, C3fail_T3pass=0, C4fail_allC3pass=0, C4tested=0)
    nmin_hist: dict[int, int] = {}
    for _ in range(nwords):
        g = random_word(S, K, rng, stay)
        L = Lap(g, 1)
        lam = L.lam
        cap = [L.cap(i) for i in range(K)]
        nW = 1
        while 2 * 3**nW <= max(cap):
            nW += 1
        R = L.residues(nW)
        win = {tuple(g[(i - k) % K] for k in range(nW, 0, -1)) for i in range(K)}
        lw_silent = len(win) == K
        RW = [oddlift(v, nW) for v in R]
        dr = len(set(RW)) == K
        w1 = all(RW[i] <= cap[i] for i in range(K))
        z = [D(RW[i]) * L.Mb / cap[i] for i in range(K)]
        cb = w1 and max(z) / min(z) <= lam.exp()
        st["words"] += 1
        st["LWsilent"] += lw_silent
        st["DR"] += lw_silent and dr
        st["W1"] += w1
        st["CB"] += cb
        # three-window test at n < nW
        fired, firing = None, []
        for n in range(1, nW):
            Q = 2 * 3**n
            for r in range(K):
                i0 = L.pos_of_rank[r]
                for a in range(1, (K - 1 - r) // 2 + 1):
                    i1, i2 = L.pos_of_rank[r + a], L.pos_of_rank[r + 2 * a]
                    if not (L.h[i0] == L.h[i1] == L.h[i2]):
                        continue
                    pos, B = L.bound(r, a, L.h[i0])
                    if not (pos and B < Q):
                        continue
                    Rs = (oddlift(R[i0], n) - 2 * oddlift(R[i1], n) + oddlift(R[i2], n)) % Q
                    idx = [i0, i1, i2]
                    Rn = [R[i] for i in idx]
                    if not (0 < Rs < B):
                        if fired is None:
                            fired = n
                        if len(firing) < maxfire:
                            firing.append((n, idx, Rn))
                        # Prop A: exact-lift common band at nW on these three windows must fail
                        if common(L, idx, [R[i] for i in idx], nW, cap, lam):
                            st["propA_viol"] += 1
                    elif len(firing) < maxfire and not common(L, idx, Rn, n, cap, lam):
                        st["C3fail_T3pass"] += 1
            if fired is not None:
                break
        if fired is not None:
            st["T3"] += 1
            st["T3_LWsilent"] += lw_silent
            nmin_hist[fired] = nmin_hist.get(fired, 0) + 1
            allpairs = any(all(common(L, [idx[p], idx[q]], [Rn[p], Rn[q]], n, cap, lam) for p, q in ((0, 1), (0, 2), (1, 2)))
                           for n, idx, Rn in firing)
            st["T3pairs"] += allpairs
            st["T3pairs_LWsilent"] += allpairs and lw_silent
        if k4:  # 4-term progressions at the shortest n where triples apply
            for n in range(1, nW):
                Q = 2 * 3**n
                tested = 0
                for r in range(K):
                    for a in range(1, (K - 1 - r) // 3 + 1):
                        idx = [L.pos_of_rank[r + m * a] for m in range(4)]
                        if len({L.h[i] for i in idx}) != 1:
                            continue
                        pos, B = L.bound(r + a, a, L.h[idx[0]])
                        if not (pos and B < Q):
                            continue
                        Rn = [R[i] for i in idx]
                        sub3 = all(common(L, [idx[m] for m in tr], [Rn[m] for m in tr], n, cap, lam)
                                   for tr in ((0, 1, 2), (1, 2, 3), (0, 1, 3), (0, 2, 3)))
                        if sub3:
                            st["C4tested"] += 1
                            tested += 1
                            st["C4fail_allC3pass"] += not common(L, idx, Rn, n, cap, lam)
                        if tested >= 30:
                            break
                    if tested >= 30:
                        break
                if tested:
                    break
    print(f"({S},{K}) stay={stay} n_W~{nW}: {st}  first-firing n: {dict(sorted(nmin_hist.items()))}", flush=True)


if __name__ == "__main__":
    run(65, 41, 200, 0.0, 1)
    run(65, 41, 200, 0.85, 2)
    run(485, 306, 40, 0.0, 3, k4=True)
    run(485, 306, 40, 0.85, 4, k4=True)
