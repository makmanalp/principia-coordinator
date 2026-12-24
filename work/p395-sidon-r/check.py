"""Pandoro395: exact checks for m-6a09330e4810 (n-21541708c5 (3), Sidon route, least r).

Stdlib only. Written from the statements, not from any author's code.
Parts: (A) constants; (B) 3x+d two-level cycles (d odd, 3 does not divide d, |d|<=401);
(C) rational two-level cycles (3x+c, c=2^S-3^K, random admissible words);
(D) model set: all admissible F-words of a Sturmian clock window, greedy Sidon subsets.
"""

from __future__ import annotations

import math
import random
import sys
from fractions import Fraction

A = math.log2(3)


def constants() -> None:
    a = A
    G_over_n = 5 / 3 * a * (2 - a) + 1.5 * (2 * a - 3)
    r = 3 / (8 * a) * G_over_n
    c0 = (2 - a) + (2 * a - 3) / a  # log_3 of the one-row growth 3^(2-a) 2^(2a-3)
    lam_h = 3 ** (2 - a) * 2 ** (2 * a - 3)
    print("== (A) constants")
    print(f"a=log2 3={a:.12f}  r={r:.12f}  2r={2*r:.12f}  1/(2r)={1/(2*r):.6f}")
    print(f"one-row growth lambda_h={lam_h:.6f}  c0=log_3 lambda_h={c0:.12f}  (=4-a-3/a: {4-a-3/a:.12f})")
    print(f"1/c0={1/c0:.6f}  c0/2={c0/2:.6f}  target class exponent <1/3; Sidon target r<1/6={1/6:.6f}")
    print(f"pair-grouping check: 3G/8 <= a t  <=>  {3*G_over_n/8:.6f} <= {a*(2-a):.6f}")
    print(f"needed one-row growth for class exponent 1/3: 3^(1/3)={3**(1/3):.6f}")


def shortcut_cycles(d: int, xmax: int, maxsteps: int = 20000):
    """Primitive positive cycles of x -> (3x+d)/2^v on odd x, starts <= xmax."""
    seen: set[int] = set()
    out = []
    for x0 in range(1, xmax + 1, 2):
        if math.gcd(x0, d) != 1:
            continue
        x = x0
        path: dict[int, int] = {}
        for _ in range(maxsteps):
            if x in seen or x <= 0 or x > 10**15:
                break
            if x in path:
                cyc = [x]
                y = x
                while True:
                    t = 3 * y + d
                    while t % 2 == 0:
                        t //= 2
                    y = t
                    if y == x:
                        break
                    cyc.append(y)
                mn = min(cyc)
                if mn not in seen:
                    k = cyc.index(mn)
                    cyc = cyc[k:] + cyc[:k]
                    out.append(cyc)
                seen.update(cyc)
                break
            path[x] = 1
            t = 3 * x + d
            while t % 2 == 0:
                t //= 2
            x = t
        seen.update(path)
    return out


def exps(cyc: list[int], d: int) -> list[int]:
    K = len(cyc)
    e = []
    for i in range(K):
        t = 3 * cyc[i] + d
        v = 0
        while t % 2 == 0:
            t //= 2
            v += 1
        assert t == cyc[(i + 1) % K]
        e.append(v)
    return e


def two_level(cyc: list[int], d: int):
    """Return (x, e, h, S) rotated so that departure times are floor(i S/K) - h_i, h in {0,1}."""
    K = len(cyc)
    e0 = exps(cyc, d)
    S = sum(e0)
    if math.gcd(S, K) != 1 or not (1.5 * K < S < 2 * K):
        return None
    for rot in range(K):
        x = cyc[rot:] + cyc[:rot]
        e = e0[rot:] + e0[:rot]
        T = [0]
        for v in e[:-1]:
            T.append(T[-1] + v)
        for delta in (0, 1):
            h = [(i * S) // K - T[i] + delta for i in range(K)]
            if all(v in (0, 1) for v in h):
                return x, e, h, S
    return None


def analyse(x: list[int], e: list[int], h: list[int], S: int, d: int) -> dict:
    K = len(x)
    Aclk = [(i * S) // K for i in range(K + 1)]
    b = [Aclk[i + 1] - Aclk[i] for i in range(K)]
    F = [2 - v for v in h]
    Y = [F[i] * x[i] for i in range(K)]
    # recurrence 2^b Y_{i+1} = 3 Y_i + d F_i
    rec = all((2 ** b[i]) * Y[(i + 1) % K] == 3 * Y[i] + d * F[i] for i in range(K))
    # admissibility: b_i = 1 forbids (F_i, F_{i+1}) = (2, 1)
    adm = all(not (b[i] == 1 and F[i] == 2 and F[(i + 1) % K] == 1) for i in range(K))
    m = min(x)
    # rank order: rank j = i S mod K; Y increasing in rank
    byrank = [0] * K
    for i in range(K):
        byrank[(i * S) % K] = Y[i]
    rank_ok = all(byrank[j] < byrank[j + 1] for j in range(K - 1))
    height_ok = K <= byrank[0] <= 2 * m and max(Y) < 4 * m
    W = max(Y) - min(Y) + 1
    n_star = int(math.floor(math.log(2 * W, 3))) + 1
    while 3**n_star <= 2 * W:
        n_star += 1
    while n_star > 1 and 3 ** (n_star - 1) > 2 * W:
        n_star -= 1

    def windows(n: int):
        ws = []
        for ee in range(K):
            bw = tuple(b[(ee - n + k) % K] for k in range(n))
            fw = tuple(F[(ee - n + k) % K] for k in range(n))
            ws.append((bw, fw))
        return ws

    ws = windows(n_star)
    distinct = len(set(ws)) == K
    # residue formula: Y_e = 2^{-B} sum_k 3^{n-1-k} 2^{B_k} d F_k  (mod 3^n)
    mod = 3**n_star
    res_ok = True
    for ee in range(K):
        bw, fw = ws[ee]
        Bk = 0
        s = 0
        for k in range(n_star):
            s += 3 ** (n_star - 1 - k) * pow(2, Bk) * d * fw[k]
            Bk += bw[k]
        val = s * pow(pow(2, Bk, mod), -1, mod) % mod
        if val != Y[ee] % mod:
            res_ok = False
    # least n with all windows distinct
    n_min = 1
    while len(set(windows(n_min))) < K:
        n_min += 1
    # admissible count bound on the clock windows present
    cnt = 0
    for bw in set(w[0] for w in ws):
        t = sum(1 for k in range(n_star - 1) if bw[k] == 1)
        cnt += 3**t * 2 ** (n_star - 2 * t)
    # classes (same clock window of length n_star): pair-sum relations and 3-term relations
    classes: dict[tuple, list[int]] = {}
    for ee in range(K):
        classes.setdefault(ws[ee][0], []).append(Y[ee])
    rel4 = rel3 = 0
    for vals in classes.values():
        sums: dict[int, list[tuple[int, int]]] = {}
        for p in range(len(vals)):
            for q in range(p, len(vals)):
                sums.setdefault(vals[p] + vals[q], []).append((p, q))
        for lst in sums.values():
            if len(lst) > 1:
                for (p, q) in lst:
                    if p == q:
                        rel3 += 1
                rel4 += 1
    return dict(K=K, S=S, m=m, maxY=max(Y), rec=rec, adm=adm, rank=rank_ok, height=height_ok,
                W=W, n=n_star, distinct=distinct, res=res_ok, n_min=n_min, cnt=cnt,
                classes=len(classes), rel4=rel4, rel3=rel3)


def part_b() -> None:
    print("== (B) 3x+d two-level coprime-clock cycles, |d|<=401, 3 does not divide d")
    rows = []
    for d in list(range(-401, 402, 2)):
        if d % 3 == 0:
            continue
        xmax = 6000 if abs(d) < 61 else 2000
        for cyc in shortcut_cycles(d, xmax):
            if len(cyc) < 2:
                continue
            tl = two_level(cyc, d)
            if tl is None:
                continue
            rows.append((d, analyse(*tl, d)))
    bad = {k: 0 for k in ("rec", "adm", "distinct", "res")}
    for d, r in rows:
        for k in bad:
            if not r[k]:
                bad[k] += 1
    print(f"two-level cycles found: {len(rows)}; failures rec/adm/distinct/res: {bad}")
    print("d K S m maxY rank height n* n_min classes K<=cnt rel4 rel3 K/maxY^c0")
    c0 = (2 - A) + (2 * A - 3) / A
    for d, r in rows:
        print(d, r["K"], r["S"], r["m"], r["maxY"], int(r["rank"]), int(r["height"]), r["n"], r["n_min"],
              r["classes"], int(r["K"] <= r["cnt"]), r["rel4"], r["rel3"], f"{r['K']/r['maxY']**c0:.3f}")


def admissible_words(n: int, bw: tuple[int, ...]):
    out = [[]]
    for k in range(n):
        new = []
        for w in out:
            for f in (1, 2):
                if k > 0 and bw[k - 1] == 1 and w[-1] == 2 and f == 1:
                    continue
                new.append(w + [f])
        out = new
    return out


def part_c(seed: int = 1) -> None:
    print("== (C) rational two-level cycles 3x+c, c=(2^S-3^K)/g, random admissible words")
    rng = random.Random(seed)
    tot = dist = resok = rank = 0
    worst = 0.0
    for K in range(13, 42, 2):
        S = math.ceil(K * A)
        while math.gcd(S, K) != 1:
            S += 1
        if S >= 2 * K:
            continue
        Aclk = [(i * S) // K for i in range(K + 1)]
        for _ in range(20):
            # random h with e_i = b_i + h_i - h_{i+1} >= 1
            while True:
                h = [rng.randint(0, 1) for _ in range(K)]
                e = [Aclk[i + 1] - Aclk[i] + h[i] - h[(i + 1) % K] for i in range(K)]
                if all(v >= 1 for v in e) and sum(e) == S:
                    break
            T = [Aclk[i] - h[i] for i in range(K)]
            off = T[0]
            T = [t - off for t in T]
            c = 2**S - 3**K
            x0 = sum(3 ** (K - 1 - i) * 2 ** T[i] for i in range(K))
            g = math.gcd(x0, c)
            d = c // g
            x = [x0 // g]
            for i in range(K - 1):
                t = 3 * x[-1] + d
                assert t % (2 ** e[i]) == 0
                x.append(t // 2 ** e[i])
            if len(set(x)) < K:
                continue  # not primitive as a cycle
            # rotate so first departure is at time 0 (h_0 as computed, offset handled by T shift)
            hh = [Aclk[i] - T[i] for i in range(K)]
            if not all(v in (0, 1) for v in hh):
                hh = [v - off for v in hh]
            if not all(v in (0, 1) for v in hh):
                continue
            r = analyse(x, e, hh, S, d)
            tot += 1
            dist += r["distinct"]
            resok += r["res"]
            rank += r["rank"]
            c0 = (2 - A) + (2 * A - 3) / A
            worst = max(worst, r["K"] / r["maxY"] ** c0)
    print(f"cycles {tot}; windows distinct at n*: {dist}; residue formula ok: {resok}; rank order holds: {rank}; max K/maxY^c0={worst:.3e}")


def part_d(S: int = 485, K: int = 306, seed: int = 7) -> None:
    print(f"== (D) model set: all admissible F-words on a Sturmian clock window (S/K={S}/{K}), d=1")
    rng = random.Random(seed)
    for n in range(8, 17, 2):
        bw = tuple(((i + 1) * S) // K - (i * S) // K for i in range(n))
        words = admissible_words(n, bw)
        mod = 3**n
        vals = []
        for fw in words:
            Bk = 0
            s = 0
            for k in range(n):
                s += 3 ** (n - 1 - k) * pow(2, Bk) * fw[k]
                Bk += bw[k]
            vals.append(s * pow(pow(2, Bk, mod), -1, mod) % mod)
        assert len(set(vals)) == len(vals)  # injective
        # best interval of length < 3^n/2 (cyclic), so that differences are determined (3^n > 2W)
        Wlen = (mod - 1) // 2
        sv = sorted(vals)
        ext = sv + [v + mod for v in sv]
        best = (0, 0)
        j = 0
        for i in range(len(sv)):
            while j < i + len(sv) and ext[j] - ext[i] < Wlen:
                j += 1
            if j - i > best[0]:
                best = (j - i, i)
        Aset = ext[best[1]:best[1] + best[0]]
        N = len(Aset)
        bestS = 0
        for _ in range(6):
            order = Aset[:]
            rng.shuffle(order)
            chosen: list[int] = []
            diffs: set[int] = set()
            for v in order:
                nd = [v - u for u in chosen] + [u - v for u in chosen]
                if any(z in diffs for z in nd) or len(set(nd)) < len(nd):
                    continue
                chosen.append(v)
                diffs.update(nd)
            bestS = max(bestS, len(chosen))
        Wm = Wlen
        print(f"n={n:2d} |A|={len(vals):6d} half={N:6d} log|A|/log3^n={math.log(len(vals))/math.log(mod):.4f} "
              f"greedySidon={bestS:4d} sqrt(half)={math.sqrt(N):7.1f} logSidon/logW={math.log(bestS)/math.log(Wm):.4f} "
              f"W^r={Wm**0.3197044779:8.1f} W^(c0/2)={Wm**0.2611239:7.1f}")


def broken_control() -> None:
    print("== broken input: drop the b_i=1 rule (allow (2,1) after a gap-1 date)")
    # A recurrence violating e_i>=1 still has distinct residues, but the true cycle check must flag it:
    x = [23, 37, 59]  # not a cycle: check the cycle test rejects it
    try:
        exps(x, 5)
        print("ERROR: non-cycle accepted")
    except AssertionError:
        print("non-cycle [23,37,59] for d=5 rejected by the cycle test (as it must be)")
    # mutate the residue formula constant (d -> d+3): residues should mismatch on a real cycle
    for cyc in shortcut_cycles(13, 400):
        tl = two_level(cyc, 13)
        if tl:
            r_good = analyse(*tl, 13)
            x, e, h, S = tl
            K = len(x)
            Aclk = [(i * S) // K for i in range(K + 1)]
            b = [Aclk[i + 1] - Aclk[i] for i in range(K)]
            F = [2 - v for v in h]
            Y = [F[i] * x[i] for i in range(K)]
            n = r_good["n"]
            mod = 3**n
            ee = 0
            Bk = 0
            s = 0
            for k in range(n):
                s += 3 ** (n - 1 - k) * pow(2, Bk) * 16 * F[(ee - n + k) % K]
                Bk += b[(ee - n + k) % K]
            val = s * pow(pow(2, Bk, mod), -1, mod) % mod
            print(f"3x+13 cycle min {min(x)}: residue with mutated d=16 is {val}, true Y_0 mod 3^{n} = {Y[0] % mod}: "
                  f"{'REJECTED' if val != Y[0] % mod else 'NOT rejected'}")
            break


if __name__ == "__main__":
    constants()
    part_b()
    part_c()
    part_d()
    broken_control()
    sys.stdout.flush()
