"""Dingus176 audit: independent finite checks of the cycle-complexity chain (n-d0ae4bd635 and its Lean files).

Written from the statements, stdlib only, exact integers wherever the statement is about integers.
Sections (run all: python3 -I check.py):
  A  worlds 3x+d, 0<d<400: sandwich, exact repeat valuation, Theorem 2, lambda bound by distinct odd elements
  B  worlds 3x-d, 0<d<400 (incl. 3x-1 cycles {5,7}, {17,...}): which statements survive the sign change
  C  the d=1 exclusion (Lean constants) against cycle words of other worlds: where exactly it stops applying
  D  Theorem S, step (b): exhaustive over all delay vectors at slope 1/2, small n
  E  the Lean hypothesis RhinTwoLogBound against best approximations (sanity of the constant 484)
"""

from __future__ import annotations

import math
from fractions import Fraction
from itertools import product

KAPPA = math.log2(1.5)
GAMMA = math.log(3) / math.log(1.5)
LOG23 = math.log2(3)


def step(n: int, d: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


def cycles(d: int, starts: int, cap: int = 20000) -> list[list[int]]:
    """Positive primitive cycles of x -> x/2, (3x+d)/2 met from starts < `starts`, each listed from its minimum."""
    seen: set[int] = set()
    out: list[list[int]] = []
    for s in range(1, starts):
        n, path, pos = s, [], {}
        while n not in seen and n not in pos and len(path) < cap and n > 0:
            pos[n] = len(path)
            path.append(n)
            n = step(n, d)
        if n in pos:
            cyc = path[pos[n]:]
            i = cyc.index(min(cyc))
            cyc = cyc[i:] + cyc[:i]
            if math.gcd(cyc[0], abs(d)) == 1:
                out.append(cyc)
        seen.update(path)
    return out


def lcp_cyclic(v: list[int], t: int, u: int) -> int:
    s = len(v)
    k = 0
    while k < 3 * s and v[(t + k) % s] == v[(u + k) % s]:
        k += 1
    return k


def v2(n: int) -> int:
    n = abs(n)
    return (n & -n).bit_length() - 1


def complexity(v: list[int], length: int) -> int:
    s = len(v)
    vv = v * (length // s + 2)
    return len({tuple(vv[t:t + length]) for t in range(s)})


def section_a_b(sign: int) -> None:
    name = "A (3x+d)" if sign > 0 else "B (3x-d)"
    n_cyc = n_lam1 = 0
    bad_sand_lo = bad_sand_up = bad_val = bad_thm2 = bad_lam = 0
    first: dict[str, tuple] = {}
    worst_lam_ratio = 0.0
    max_lam = -9.0
    for dd in range(1, 400, 2):
        if dd % 3 == 0:
            continue
        d = sign * dd
        for cyc in cycles(d, 60 * dd + 3000):
            m, s = cyc[0], len(cyc)
            v = [x % 2 for x in cyc]
            k = sum(v)
            lam = s - k * LOG23
            n_cyc += 1
            max_lam = max(max_lam, lam)
            n_lam1 += lam >= 1
            # sandwich, exact integers: 3^{k_t} m <= 2^t x_t  and  3^{K-k_t} x_t <= 2^{S-t} m
            kt = 0
            for t, x in enumerate(cyc):
                if 3 ** kt * m > 2 ** t * x:
                    bad_sand_lo += 1
                    first.setdefault("sandwich lower", (d, m, t, x))
                if 3 ** (k - kt) * x > 2 ** (s - t) * m:
                    bad_sand_up += 1
                    first.setdefault("sandwich upper", (d, m, t, x))
                kt += v[t]
            # exact valuation v2(x_t - x_t') = cyclic lcp (all pairs when S <= 60, else a deterministic sample)
            pairs = [(t, u) for t in range(s) for u in range(t + 1, s)] if s <= 60 else \
                [(t, (t * 7 + 3 + j) % s) for t in range(0, s, 3) for j in (0, 11)]
            for t, u in pairs:
                if t != u and v2(cyc[t] - cyc[u]) != lcp_cyclic(v, t, u):
                    bad_val += 1
                    first.setdefault("valuation", (d, m, t, u))
            # Theorem 2: p_v(L) >= min(S, gamma (L - mu) - 1); mu = log2 m + lam (d>0), log2 m + |lam|/gamma-shift (d<0)
            mu = math.log2(m) + lam if sign > 0 else math.log2(m)
            shift = 1.0 if sign > 0 else 1.0 + abs(lam)
            for length in range(1, s + 3):
                if complexity(v, length) < min(s, GAMMA * (length - mu) - shift) - 1e-9:
                    bad_thm2 += 1
                    first.setdefault("theorem 2", (d, m, length))
            # lambda bound from distinct odd elements >= m (d>0): Lambda <= d/(3m) + (d/6) ln(1 + 2(K-1)/m)
            if sign > 0:
                bound = (dd / (3 * m) + dd / 6 * math.log(1 + 2 * (k - 1) / m)) / math.log(2)
                if lam > bound + 1e-12:
                    bad_lam += 1
                    first.setdefault("lambda bound", (d, m, lam, bound))
                worst_lam_ratio = max(worst_lam_ratio, lam / bound)
    print(f"[{name}] cycles {n_cyc}; lam>=1: {n_lam1}; max lam {max_lam:.3f}")
    print(f"   failures: sandwich lower {bad_sand_lo}, sandwich upper {bad_sand_up}, valuation {bad_val}, "
          f"theorem 2 {bad_thm2}" + (f", lambda bound {bad_lam} (max lam/bound {worst_lam_ratio:.3f})" if sign > 0 else ""))
    for key, w in first.items():
        print(f"   first witness, {key}: {w}")


def mu_star_lean(k: int) -> float:
    """Lean's muStar K = 14.3 log2 K + log2(484/3) + 1 (CycleComplexityRhin)."""
    return 14.3 * math.log2(k) + math.log2(484 / 3) + 1


def section_c() -> None:
    print("[C] d=1 exclusion (Lean: blockComplexity_gt_of_rhin, alpha=2, beta=2) on cycle words of other worlds")
    # (i) the two 3x-1 cycles: the statement needs L >= L* and alpha L + beta < S
    for cyc in cycles(-1, 200):
        s, k = len(cyc), sum(x % 2 for x in cyc)
        lstar = (GAMMA * mu_star_lean(k) + 0 + 1) / GAMMA  # alpha = beta = 0, the weakest threshold
        print(f"   3x-1 cycle min {cyc[0]}: S={s} K={k}; smallest possible L* (alpha=beta=0) = {lstar:.1f} > S: "
              f"{lstar > s} -> statement silent (p_v(L)=S for L>=S-1)")
    # (ii) one-circuit word 1^K 0^(S-K), S = ceil(K log2 3): an integer cycle of 3x+d_w, d_w = Delta/gcd
    for k in (1233, 2000):
        s = math.ceil(k * LOG23)
        v = [1] * k + [0] * (s - k)
        delta = 2 ** s - 3 ** k
        num = 3 ** k - 2 ** k  # N_w for consecutive odd steps
        g = math.gcd(delta, num)
        d_w, m_w = delta // g, num // g
        # replay in its own world
        x = m_w
        ok = True
        for b in v:
            ok &= (x % 2 == b)
            x = step(x, d_w)
        ok &= (x == m_w)
        lam = s - k * LOG23
        lstar = (GAMMA * mu_star_lean(k) + 2 + 1) / (GAMMA - 2)
        length = math.ceil(lstar)
        p = complexity(v, length)
        mu_w = math.log2(m_w) + lam
        world_bound = min(s, GAMMA * (length - mu_w) - 1)
        print(f"   1^{k}0^{s - k}: cycle of 3x+d_w replayed {ok}; log2 d_w={math.log2(d_w):.1f}, log2 m_w={math.log2(m_w):.1f}; "
              f"L*={lstar:.1f}, p_v({length})={p} <= 2L+2={2 * length + 2} < S={s}: {p <= 2 * length + 2 < s}")
        print(f"      -> the d=1 conclusion 'p_v(L) > 2L+2' is FALSE for this word (so it is not a 3x+1 cycle), "
              f"while the world statement p_v(L) >= min(S, gamma(L-mu_w)-1) = {world_bound:.1f} holds: {p >= world_bound}")
        print(f"      -> the d=1 size step log2 m < muStar-1 = {mu_star_lean(k) - 1:.1f} fails in the world by "
              f"{math.log2(m_w) - (mu_star_lean(k) - 1):.1f} bits (log2 d_w = {math.log2(d_w):.1f})")


def family_word(k: int, c: int, b: tuple[int, ...]) -> tuple[list[int], list[int]]:
    """Slope-1/2 delayed-jump word (n-a7b4441d80): s_j = j + max(0, (j-2c)//2), jump k at j=2c+2k delayed by b_k.
    Last gap exactly 3. Returns (T-word, T-positions p_k of the free pairs (p_k+1, p_k+2))."""
    sj = [j + max(0, (j - 2 * c) // 2) for j in range(k)]
    pk = []
    for i, bit in enumerate(b, start=1):
        j = 2 * c + 2 * i
        pk.append(sj[j] - 2)  # base block 1 0 1 occupies T-times s_j-2, s_j-1, s_j
        sj[j] -= bit
    s = sj[-1] + 3
    v = [0] * s
    for t in sj:
        v[t] = 1
    return v, pk


def section_d() -> None:
    print("[D] Theorem S step (b): #{b : lcp(t,t') >= L} <= 2^(n-J), J = free pairs inside [t',t'+L), exhaustive")
    for k, c in ((14, 0), (18, 1), (22, 2), (24, 0)):
        n = (k - 2 - 2 * c) // 2
        words = {}
        pk: list[int] = []
        for b in product((0, 1), repeat=n):
            words[b], pk = family_word(k, c, b)
        s = len(next(iter(words.values())))
        drop = s - 2  # the two zeros of the final drop sit at s-2, s-1
        # the pairs are where the words differ, and only there
        base = words[(0,) * n]
        free = sorted(t for t in range(s) if any(w[t] != base[t] for w in words.values()))
        assert free == sorted(x for p in pk for x in (p + 1, p + 2)), "pair positions"
        r = base.index(0) + 1  # longest first run over the family: delaying jump 1 lengthens it by one
        worst = 0.0
        viol = 0
        checked = 0
        det_viol = 0
        for t2 in range(1, drop):
            for t1 in range(t2):
                counts: dict[int, int] = {}
                for w in words.values():
                    q = lcp_cyclic(w, t1, t2)
                    counts[q] = counts.get(q, 0) + 1
                maxl = max(counts)
                if t2 < r and maxl > r - t2:  # (d): both in the first run
                    det_viol += 1
                if maxl > drop - t2 + 2:  # a window holding 1 0 0 of the drop is unique
                    det_viol += 1
                tail = 0
                for length in range(maxl, 0, -1):
                    tail += counts.get(length, 0)
                    j = sum(1 for p in pk if t2 <= p + 1 and p + 2 < t2 + length)
                    checked += 1
                    if tail > 2 ** (n - j):
                        viol += 1
                    worst = max(worst, tail / 2 ** (n - j))
        print(f"   K={k} c={c}: n={n}, S={s}, longest first run {r}; (t,t',L) checked {checked}, violations {viol}, "
              f"max count/bound {worst:.3f}; deterministic boundary claims violated {det_viol}")
        # wrap pairs: t' = S-1 (last drop zero). Note (d) says lcp <= 1/a + 3 = 5 there when R is small.
        big = [(b, t1, lcp_cyclic(w, t1, s - 1)) for b, w in words.items() for t1 in range(s - 1)]
        wb, wt, wl = max(big, key=lambda z: z[2])
        n_big = len({b for b, _, q in big if q > 5})
        # G over all cyclic pairs against G over pairs t < t' < S-2 only (the pairs the union bound treats)
        gap = -math.inf
        for w in words.values():
            lev, a = [], 0.0
            for bit in w:
                lev.append(a)
                a += KAPPA if bit else -1.0
            g_all = g_in = -math.inf
            for t2 in range(1, s):
                for t1 in range(t2):
                    val = lcp_cyclic(w, t1, t2) - max(lev[t1], lev[t2])
                    g_all = max(g_all, val)
                    if t2 < s - 2:
                        g_in = max(g_in, val)
            gap = max(gap, g_all - g_in)
        print(f"      wrap pair (t, S-1): max lcp {wl} at b={''.join(map(str, wb))}, t={wt}; members with such an lcp > 5: "
              f"{n_big} of {2 ** n}; max over members of G(all pairs) - G(pairs with t' < S-2) = {gap:.3f}")


def section_e() -> None:
    print("[E] RhinTwoLogBound (Lean): 1/(484 n^13.3) < |s log 2 - n log 3| for n>0, all s; sanity on best s, n < 2*10^5")
    # exact rational enclosure of log2(3) is not needed at this size: the margin is ~ n^-1 against n^-13.3
    worst = math.inf
    arg = 0
    l2, l3 = math.log(2), math.log(3)
    for n in range(1, 200000):
        s = round(n * l3 / l2)
        val = abs(s * l2 - n * l3)
        ratio = val * 484 * float(n) ** 13.3
        if ratio < worst:
            worst, arg = ratio, n
    print(f"   min over n of |form| * 484 n^13.3 = {worst:.3g} at n={arg} (must be > 1)")
    # constant: Rhin's H^-13.3 with H = max(|s|, n) = s gives 1/(c n^13.3) with c -> log2(3)^13.3
    print(f"   log2(3)^13.3 = {LOG23 ** 13.3:.1f} < 484: Rhin's H^-13.3 (H=max(|s|,n)) implies the Lean form when |form| < 1/484")
    _ = Fraction(1)


if __name__ == "__main__":
    section_a_b(+1)
    section_a_b(-1)
    section_c()
    section_d()
    section_e()
