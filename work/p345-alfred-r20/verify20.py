"""Pandoro345: independent replay of @alfredrossi part 20 (n-524e66e087), sections 1-4.

Written from the note's statements only (his code is not used). Exact integers throughout.
Run: python3 -I verify20.py [nsample]
"""
from __future__ import annotations

import math
import random
import sys
from decimal import Decimal, getcontext

X = 2**71
PIN = {0: 0, 35: 54, 48: 77, 52: 82}


def step(x: int) -> tuple[int, int]:
    z = 3 * x + 1
    e = (z & -z).bit_length() - 1
    return z >> e, e


def sec1() -> None:
    print("== section 1: false join")
    g = [math.floor((j + 1) * math.log2(3)) - math.floor(j * math.log2(3)) for j in range(47)]
    # exact check of floors: floor(j log2 3) = largest f with 2^f <= 3^j
    g = [((3 ** (j + 1)).bit_length() - 1) - ((3**j).bit_length() - 1) for j in range(47)]
    D47 = 2 * 3**47
    I_lo, I_hi = X, 64 * X
    for name, gaps, start, end in (
        ("(1,g)", [1] + g, 15724936828367275659943, 33201634258941481806853),
        ("(g,1)", g + [1], 61366337105508075199483, 129568894465284732573641),
    ):
        x, states, ok = start, [start], True
        for e in gaps:
            y, ee = step(x)
            ok &= ee == e
            x = y
            states.append(x)
        inI = all(I_lo <= s <= I_hi for s in states)
        print(f"{name}: 48 gaps reproduced={ok} end matches={x == end} states={len(states)} all in I={inI}")
    y = 129568894465284732573641
    xp = (2 * y - 1) // 3
    assert (2 * y - 1) % 3 == 0
    xe = 33201634258941481806853
    print(f"implied join x'={xp} (note 86379262976856488382427: {xp == 86379262976856488382427})")
    print(f"x'-x = {xp - xe} ; equals D47=2*3^47: {xp - xe == D47}")
    nxt, e = step(xe)
    print(f"true next gap from first endpoint: {e}, next odd {nxt} (note 6225306423551527838785: {nxt == 6225306423551527838785}), in I: {I_lo <= nxt <= I_hi}")
    # second list's shared states vs first list's shared states
    a = [15724936828367275659943]
    for _ in range(48):
        a.append(step(a[-1])[0])
    b = [61366337105508075199483]
    for _ in range(48):
        b.append(step(b[-1])[0])
    # first list states a[1..48] follow g ; second list states b[0..47] follow g
    diffs = [b[k] - a[k + 1] for k in range(48)]
    print(f"shared-site differences b[k]-a[k+1], k=0..47: all nonzero={all(d != 0 for d in diffs)}; "
          f"last one = D47: {diffs[-1] == D47}; first = 2*3^0*? {diffs[0]}")
    # residue claim: n gaps fix last odd mod 2*3^n -- test on the two lists
    print(f"a[48] mod D47 == b[47] mod D47: {a[48] % D47 == b[47] % D47}; mod D48 equal: {a[48] % (2*3**48) == b[47] % (2*3**48)}")
    print(f"width of I < D48: {63 * X < 2 * 3**48}; 63X < 3 D47: {63 * X < 3 * D47}")


def allowed(j: int) -> list[int]:
    if j in PIN:
        return [PIN[j]]
    # 9/16 <= 3^j/2^s <= 16  <=>  9*2^s <= 16*3^j  and  3^j <= 16*2^s
    return [s for s in range(0, 200) if 9 * 2**s <= 16 * 3**j and 3**j <= 16 * 2**s]


ALLOW = {j: allowed(j) for j in range(53)}


def dp_count(a: int, b: int, init: dict[int, int]) -> dict[int, int]:
    cur = dict(init)
    for j in range(a + 1, b + 1):
        nxt: dict[int, int] = {}
        for s in ALLOW[j]:
            v = sum(c for t, c in cur.items() if t < s)
            if v:
                nxt[s] = v
        cur = nxt
    return cur


def tuples(a: int, b: int, s_a: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []

    def rec(j: int, acc: list[int]) -> None:
        if j > b:
            out.append(tuple(acc))
            return
        for s in ALLOW[j]:
            if s > acc[-1]:
                acc.append(s)
                rec(j + 1, acc)
                acc.pop()

    rec(a + 1, [s_a])
    return out


def sec3(nsample: int) -> tuple[int, int]:
    print("== section 3: six hits per prefix")
    for j in (0, 35, 52):
        assert PIN[j] in allowed_noPin(j), j
    pref = dp_count(0, 35, {0: 1})
    npref = pref[54]
    print(f"prefixes s_0..s_35: {npref} (note 6591144067312: {npref == 6591144067312})")
    lo, hi = 243 * X // 128, 35 * X // 16
    assert lo * 128 == 243 * X and hi * 16 == 35 * X
    print(f"x0 window length / 2^55 = {(hi - lo) / 2**55} (note 18944)")
    tails = tuples(35, 52, 54)
    print(f"tails s_35..s_52 (s_48=77): {len(tails)} (note 317559: {len(tails) == 317559})")
    M29 = 2**29
    inv317 = pow(3**17, -1, M29)
    classes = []
    for tl in tails:
        C = sum(3 ** (51 - j) * 2 ** (tl[j - 35] - 54) for j in range(35, 52))
        classes.append(((2**28 - C) * inv317) % M29)
    cset = set(classes)
    print(f"distinct x_35 classes mod 2^29: {len(cset)}; all odd: {all(c & 1 for c in classes)}")
    # spot-check classes by direct simulation on lifted representatives
    rnd = random.Random(345)
    for k in rnd.sample(range(len(tails)), 300):
        x = classes[k] + M29 * rnd.randrange(1, 2**40)
        s = 54
        for j in range(35, 52):
            x, e = step(x)
            s += e
            assert s == tails[k][j - 34], (k, j)
    print("300 random tail classes reproduce their gap lists by direct 3x+1 simulation: ok")
    # t-set: x_35 = v + 2*3^35 t -> t = 3^-35 (x_class - v)/2 mod 2^28; gaps of {3^-35 (c-1)/2}
    M28 = 2**28
    i35 = pow(3**35, -1, M28)
    pts = sorted(((c - 1) // 2 * i35) % M28 for c in classes)
    n = len(pts)
    gk = {}
    for k in (1, 5, 6, 7):
        gk[k] = max((pts[(i + k) % n] - pts[i]) % M28 for i in range(n))
    print(f"max circular distance to k-th following point: {gk} (note 1:10929 5:16506 6:18444 7:20778)")
    L = 18944
    kmin = max(k for k in range(1, 50) if max((pts[(i + k) % n] - pts[i]) % M28 for i in range(n)) <= L) if gk[1] <= L else 0
    print(f"exact minimum over all translates of points in an L={L} window: {kmin}")
    # his form {3^-52 (C-1)/2}: compare gap profile (reflection+translate => same gaps)
    i52 = pow(3**52, -1, M28)
    pts2 = sorted((((sum(3 ** (51 - j) * 2 ** (tl[j - 35] - 54) for j in range(35, 52))) - 1) // 2 * i52) % M28 for tl in tails)
    g2 = {k: max((pts2[(i + k) % n] - pts2[i]) % M28 for i in range(n)) for k in (1, 5, 6, 7)}
    print(f"note's form 3^-52(C-1)/2 gives the same maximal gaps: {g2 == gk}")
    # sampled prefixes: direct hit counts over all 18944 starts
    # uniform prefix sampling via backward DP counts
    counts: list[dict[int, int]] = [{0: 1}]
    for j in range(1, 36):
        counts.append(dp_count(j - 1, j, counts[-1]))
    hist: dict[int, int] = {}
    total_direct = 0
    for it in range(nsample):
        s_list = [54]
        for j in range(34, -1, -1):
            cand = [(t, c) for t, c in counts[j].items() if t < s_list[-1]]
            r = rnd.randrange(sum(c for _, c in cand))
            for t, c in cand:
                if r < c:
                    s_list.append(t)
                    break
                r -= c
        s_list.reverse()
        assert s_list[0] == 0 and len(s_list) == 36
        Cp = sum(3 ** (34 - j) * 2 ** s_list[j] for j in range(35))
        M55 = 2**55
        u = ((2**54 - Cp) * pow(3**35, -1, M55)) % M55
        t0 = -((u - lo) // M55)  # smallest t with u + 2^55 t >= lo
        x0 = u + M55 * t0
        assert lo <= x0 < lo + M55
        x35 = (3**35 * x0 + Cp) >> 54
        assert (3**35 * x0 + Cp) % 2**54 == 0 and x35 & 1
        step35 = 2 * 3**35
        h = 0
        hits = []
        xm = x35 % M29
        sm = step35 % M29
        for t in range(L):
            if xm in cset:
                h += 1
                hits.append(t0 + t)
            xm = (xm + sm) % M29
        assert u + M55 * (t0 + L) >= hi and u + M55 * (t0 + L - 1) < hi
        hist[h] = hist.get(h, 0) + 1
        if it < 40:  # follow every hit directly through all 52 gaps
            for t in hits:
                x = u + M55 * t
                st = [x]
                s = 0
                ss = [0]
                for j in range(52):
                    x, e = step(x)
                    s += e
                    ss.append(s)
                    st.append(x)
                assert ss[:36] == s_list
                assert ss[48] == 77 and ss[52] == 82
                assert all(X <= v < 36 * X for v in st)
                assert min(st) == st[48] and st.count(st[48]) == 1 and st[48] < Decimal("2.73e21")
                for j in range(53):
                    if j != 48:
                        assert 9 * 2 ** ss[j] <= 16 * 3**j <= 256 * 2 ** ss[j]
                total_direct += 1
    print(f"sampled {nsample} uniform prefixes, hits-per-prefix histogram: {dict(sorted(hist.items()))}")
    print(f"{total_direct} hit paths (from 40 prefixes) followed directly through 52 gaps: all states in [X,36X), unique min at 48 < 2.73e21, time constraints ok")
    return npref, kmin


def allowed_noPin(j: int) -> list[int]:
    return [s for s in range(0, 200) if 9 * 2**s <= 16 * 3**j and 3**j <= 16 * 2**s]


def sec4() -> int:
    print("== section 4: merging bound")
    W = {0: 1}
    cuts = [0, 12, 24, 35, 48]
    for a, b in zip(cuts, cuts[1:]):
        n = b - a
        M = 3**n
        table: dict[tuple[int, int], int] = {}
        nl = 0
        for sa, wa in W.items():
            for tp in tuples(a, b, sa):
                nl += 1
                c = sum(3 ** (b - 1 - (a + i)) * 2 ** (tp[i] - sa) for i in range(n))
                R = (c * pow(2, -(tp[-1] - sa), M)) % M
                key = (tp[-1], R)
                table[key] = table.get(key, 0) + wa
        newW: dict[int, int] = {}
        for (u, R), v in table.items():
            newW[u] = max(newW.get(u, 0), v)
        W = dict(sorted(newW.items()))
        print(f"block [{a},{b}]: block lists {nl}, W_{b} = {W}")
    return W[77]


def sec2() -> None:
    print("== section 2: E_l lower bounds")
    getcontext().prec = 80
    S, K = 217976794617, 137528045312
    ln2, ln3 = Decimal(2).ln(), Decimal(3).ln()
    Lam = S * ln2 - K * ln3
    Xd = Decimal(X)
    rho = (3 + 1 / Xd) / 2
    print(f"Lambda = {Lam:.6E}, 3*X*Lambda = {3 * Xd * Lam:.6f}")
    for l in range(1, 6):
        A = sum(rho**d for d in range(l)) / (64 * l)
        E = (3 * Xd * Lam - K * A) / (1 - A)
        print(f"l={l}: A_l={A:.10f} bound E_l > {E:.4f} -> E_l >= {int(E) + 1 if E == int(E) else math.floor(E) + 1}")


if __name__ == "__main__":
    ns = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    sec1()
    sec2()
    npref, kmin = sec3(ns)
    w = sec4()
    tot = kmin * npref
    print(f"== total: {kmin}*{npref} = {tot}; ceil(/{w}) = {-(-tot // w)} (note 166864406768)")
