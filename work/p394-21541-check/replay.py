"""Independent replay for n-21541708c5 (alfredrossi, signed copies on two-level cycles).

Stdlib only, exact integers.  Written from the note's statements, not from any author code.
Usage: python3 -I replay.py
"""

from __future__ import annotations

import math
import random
from fractions import Fraction

A_LOG = math.log2(3)


# ---------------------------------------------------------------- constants
def constants() -> None:
    a = A_LOG
    r = 3 / (8 * a) * (5 / 3 * a * (2 - a) + 1.5 * (2 * a - 3))
    print(f"r = {r:.12f}   3r = {3 * r:.12f}   gamma* = (1-3r)/(1-r) = {(1 - 3 * r) / (1 - r):.10f}")
    # side conditions used in the grouping step
    print(f"2-a = {2 - a:.6f} > 9/(16a) = {9 / (16 * a):.6f}: {2 - a > 9 / (16 * a)};  5a/3 = {5 * a / 3:.4f} < 3")
    # entropy of the 'difference' coordinate with P(0)=1/q, q(q-1) others uniform
    for q in (2, 3):
        h = -(1 / q) * math.log2(1 / q) - (1 - 1 / q) * math.log2((1 - 1 / q) / (q * (q - 1)))
        print(f"q={q}: max difference entropy {h:.6f} vs (2-1/q)log q = {(2 - 1 / q) * math.log2(q):.6f}")
    # threshold exponent on the height for z_pm to beat the trivial count S ~ aK: m << K^(1/r)
    print(f"z_pm nontrivial in K iff m << K^e with e < 1/r = {1 / r:.4f}  (linear-form exponent kappa < {1 / r - 1:.4f})")
    for name, kappa in (("Chudnovsky 2611.30820 (unrefereed, ineffective)", 2.0), ("Sadeghi", 4.235), ("BLS", 7.616), ("Rhin", 13.3)):
        print(f"   {name}: m << K^{1 + kappa:.3f}  => z_pm << K^{(1 + kappa) * r:.4f}")
    print(f"   Part-29-type range (K*Lambda > 1/4000): m < 1334 K^2 => z_pm << K^{2 * r:.4f} (constants still implicit)")


# ---------------------------------------------------------------- 73 example
def shortcut_bits(n: int, length: int) -> list[int]:
    out = []
    for _ in range(length):
        out.append(n & 1)
        n = (3 * n + 1) // 2 if n & 1 else n // 2
    return out


def check_73() -> None:
    w = shortcut_bits(73, 22)
    s = "".join(map(str, w))
    print("73 bits:", s, "matches note:", s == "1011100111101011011101")
    lhs = w[14:22]
    rhs = [w[7 + k] + w[11 + k] - w[1 + k] for k in range(8)]
    print("w[14,22) =", lhs, " U+V-W =", rhs, " equal:", lhs == rhs)
    # negative control: mutate one source offset; must be rejected
    bad = [w[7 + k] + w[11 + k] - w[2 + k] for k in range(8)]
    print("mutated (W from 2):", bad, " equal:", bad == lhs, " out-of-range entries:", [v for v in bad if v not in (0, 1)])


# ---------------------------------------------------------------- cycles
def odd_step(q: int, c: int, x: int) -> tuple[int, int]:
    y = q * x + c
    e = 0
    while y % 2 == 0:
        y //= 2
        e += 1
    return y, e


def find_cycles(q: int, c: int, xmax: int, cap: int = 10**12, steps: int = 4000) -> list[list[int]]:
    seen_min: set[int] = set()
    cycles = []
    for x0 in range(1, xmax, 2):
        if math.gcd(x0, abs(c)) != 1:
            continue
        x = x0
        orbit: dict[int, int] = {}
        for t in range(steps):
            if x in orbit or x > cap or x <= 0:
                break
            orbit[x] = t
            x, _ = odd_step(q, c, x)
        if x in orbit:
            seq = list(orbit)[orbit[x]:]
            mn = min(seq)
            if mn not in seen_min:
                seen_min.add(mn)
                i = seq.index(mn)
                cycles.append(seq[i:] + seq[:i])
    return cycles


def cycle_from_word(times: list[int], S: int) -> tuple[int, int, list[int]]:
    """Departure times t_0=0<...<t_{K-1}<S: integer cycle of 3x+c with c=2^S-3^K (rational 3x+1 cycle)."""
    K = len(times)
    c = 2**S - 3**K
    x0 = sum(3 ** (K - 1 - i) * 2 ** times[i] for i in range(K))
    xs = [x0]
    for i in range(K - 1):
        e = times[i + 1] - times[i]
        y = 3 * xs[-1] + c
        assert y % (2**e) == 0
        xs.append(y >> e)
    g = 0
    for v in xs:
        g = math.gcd(g, v)
    g = math.gcd(g, c)
    return c // g, g, [v // g for v in xs]


# ---------------------------------------------------------------- structure of one cycle
class Cyc:
    def __init__(self, q: int, c: int, xs: list[int]):
        self.q, self.c = q, c
        K = len(xs)
        es = []
        for i in range(K):
            y, e = odd_step(q, c, xs[i])
            assert y == xs[(i + 1) % K], (q, c, xs)
            es.append(e)
        self.xs, self.es, self.K, self.S = xs, es, K, sum(es)
        self.m = min(xs)
        # shortcut states (x odd -> (qx+c)/2 -> halvings)
        st = []
        for x, e in zip(xs, es):
            y = (q * x + c) // 2
            st.append(x)
            for _ in range(e - 1):
                st.append(y)
                y //= 2
        self.states = st
        self.maxstate = max(st)
        self.two_level = self.find_two_level()

    def find_two_level(self):
        K, S = self.K, self.S
        for r in range(K):
            xs = self.xs[r:] + self.xs[:r]
            es = self.es[r:] + self.es[:r]
            t = [0]
            for e in es[:-1]:
                t.append(t[-1] + e)
            for h0 in (0, 1):
                hs = [(i * S) // K - t[i] - h0 + h0 for i in range(K)]
                # departure i at template time t_i - h0 must equal A_i - h_i
                hs = [(i * S) // K - (t[i] - h0) for i in range(K)]
                if all(h in (0, 1) for h in hs) and hs[0] == h0:
                    return xs, es, hs
        return None

    def word(self) -> list[int]:
        if self.two_level:
            xs, es, hs = self.two_level
            K, S = self.K, self.S
            w = [0] * S
            for i in range(K):
                w[((i * S) // K - hs[i]) % S] = 1
            return w
        w = []
        for e in self.es:
            w += [1] + [0] * (e - 1)
        return w

    def rank_order(self):
        if not self.two_level:
            return None
        xs, es, hs = self.two_level
        K, S = self.K, self.S
        if math.gcd(K, S) != 1:
            return ("gcd>1",)
        F = [2 - h for h in hs]
        Y = [f * x for f, x in zip(F, xs)]
        order_j = sorted(range(K), key=lambda i: (i * S) % K)
        Yj = [Y[i] for i in order_j]
        mono = all(Yj[k] < Yj[k + 1] for k in range(K - 1)) and Yj[-1] < 2 * Yj[0]
        return (mono, Yj[0] == min(Y), K <= Yj[0] <= 2 * self.m, max(Y) < 2 * Yj[0], max(Y) <= 4 * self.m)


def lpf(w: list[int]) -> list[int]:
    """longest previous factor: max l with w[u:u+l]==w[s:s+l], u<s, s+l<=S (overlap allowed)."""
    S = len(w)
    out = []
    for s in range(S):
        best = 0
        for u in range(s):
            l = 0
            while s + l < S and w[u + l] == w[s + l]:
                l += 1
            best = max(best, l)
        out.append(best)
    return out


def signed_len(w: list[int]) -> list[int]:
    """L(s) = longest l s.t. exists u,v,x < s with w[s+k] = w[u+k]+w[v+k]-w[x+k] for k<l (each in {0,1})."""
    S = len(w)
    out = []
    # trie of words starting before s, grown incrementally
    trie: list[list[int]] = [[-1, -1]]

    def insert(start: int) -> None:
        node = 0
        for k in range(start, S):
            b = w[k]
            if trie[node][b] < 0:
                trie[node][b] = len(trie)
                trie.append([-1, -1])
            node = trie[node][b]

    for s in range(S):
        best = 0
        for u in range(s):
            for v in range(u, s):
                node, l = 0, 0
                while s + l < S:
                    need = w[u + l] + w[v + l] - w[s + l]
                    if need not in (0, 1):
                        break
                    nxt = trie[node][need]
                    if nxt < 0:
                        break
                    node, l = nxt, l + 1
                if l > best:
                    best = l
        out.append(best)
        insert(s)
    return out


def greedy(Ls: list[int]) -> int:
    s, z, S = 0, 0, len(Ls)
    while s < S:
        s += max(1, Ls[s])
        z += 1
    return z


def collision_lemma(cy: Cyc, Hs: list[int]):
    """In each clock class: every 4-distinct pair-sum relation of endpoint Y's must give letterwise F relation
    on all H dates and the parity window identity.  Returns (relations, failures, two-index-relations)."""
    if not cy.two_level:
        return None
    xs, es, hs = cy.two_level
    K, S = cy.K, cy.S
    F = [2 - h for h in hs]
    Y = [f * x for f, x in zip(F, xs)]
    A = lambda i: (i // K) * S + ((i % K) * S) // K  # noqa: E731
    w = cy.word()
    W = lambda t: w[t % S]  # noqa: E731
    rel = fail = trivial2 = 0
    for H in Hs:
        classes: dict[tuple, list[int]] = {}
        for i in range(K):
            key = tuple(A(i + k + 1) - A(i + k) for k in range(H))
            classes.setdefault(key, []).append(i)
        for key, idx in classes.items():
            sums: dict[int, list[tuple[int, int]]] = {}
            for p in range(len(idx)):
                for q2 in range(p, len(idx)):
                    a, b = idx[p], idx[q2]
                    sums.setdefault(Y[(a + H) % K] + Y[(b + H) % K], []).append((a, b))
            for v, prs in sums.items():
                for p in range(len(prs)):
                    for q2 in range(p + 1, len(prs)):
                        (a, b), (c2, d) = prs[p], prs[q2]
                        if len({a, b, c2, d}) < 4:
                            trivial2 += 1
                            continue
                        rel += 1
                        ok = all(F[(a + j) % K] + F[(b + j) % K] == F[(c2 + j) % K] + F[(d + j) % K] for j in range(H))
                        # parity window: latest index expressed through the other three
                        four = sorted([(a, 1), (b, 1), (c2, -1), (d, -1)])
                        z, sz = four[-1]
                        others = four[:-1]
                        L = A(z + H) - 1 - A(z)
                        for k in range(L):
                            tgt = W(A(z) + k)
                            val = sum(-sz * so * W(A(o) + k) for o, so in others)
                            if val != tgt:
                                ok = False
                        fail += not ok
    return rel, fail, trivial2


def report(label: str, cy: Cyc, do_signed: bool = True) -> dict:
    w = cy.word()
    lp = lpf(w)
    row = dict(label=label, K=cy.K, S=cy.S, m=cy.m, maxst=cy.maxstate, two=bool(cy.two_level))
    row["maxcopy"] = max(lp)
    row["copy_ok_6m"] = 2 ** max(lp) <= 6 * cy.m + 1
    row["copy_ok_span"] = 2 ** max(lp) <= max(cy.states) - min(cy.states)
    row["z0"] = greedy(lp)
    row["ro"] = cy.rank_order()
    if do_signed and cy.S <= 140:
        Ls = signed_len(w)
        row["zpm"] = greedy(Ls)
        row["maxsigned"] = max(Ls)
        r = 0.3197044779
        row["zpm_ratio"] = row["zpm"] / (cy.m**r * math.log2(2 * cy.m) ** (1 - r))
        row["z0_ratio"] = row["z0"] / (cy.K / math.log2(2 * cy.m))
    return row


def main() -> None:
    constants()
    print()
    check_73()
    print()
    rows = []
    worlds = [(3, -1), (3, 5), (3, -5), (3, 7), (3, 11), (3, 13), (3, -13), (3, 23), (3, 29), (3, 31), (3, 37),
              (3, 41), (3, 47), (3, 53), (3, 59), (3, 61), (3, 65), (3, 67), (3, 71), (3, 73), (3, 79), (3, 83),
              (3, 85), (3, 91), (3, 97), (3, 101), (3, 233), (3, 269), (3, -139), (5, 1), (5, 3), (5, -1)]
    for q, c in worlds:
        for xs in find_cycles(q, c, 4000 if q == 3 else 400):
            if len(xs) < 2:
                continue
            cy = Cyc(q, c, xs)
            rows.append(report(f"{q}x{c:+d}", cy, do_signed=cy.S <= 140))
    # rational 3x+1 cycles: mechanical (h=0) and random two-level words
    rng = random.Random(394)
    for K in range(3, 41):
        for S in range(math.floor(K * A_LOG) + 1, min(2 * K, math.floor(K * A_LOG) + 4)):
            if math.gcd(K, S) != 1:
                continue
            for trial in range(3 if K <= 30 else 1):
                hs = [0] * K if trial == 0 else [rng.randint(0, 1) for _ in range(K)]
                times = [(i * S) // K - hs[i] for i in range(K)]
                if any(times[i + 1] <= times[i] for i in range(K - 1)) or times[-1] - times[0] >= S:
                    continue
                t0 = times[0]
                times = [t - t0 for t in times]
                c, g, xs = cycle_from_word(times, S)
                cy = Cyc(3, c, xs)
                rows.append(report(f"rat K{K}S{S}{'mech' if trial == 0 else 'rnd'}", cy, do_signed=S <= 80))
    print(f"{len(rows)} cycles")
    hdr = "label K S m maxcopy z0 zpm maxsigned two rank_order copy_ok_6m copy_ok_span zpm_ratio z0_ratio"
    print(hdr)
    for r in rows:
        print(r["label"], r["K"], r["S"], r["m"] if r["m"] < 10**9 else f"~2^{r['m'].bit_length()}", r["maxcopy"], r["z0"],
              r.get("zpm"), r.get("maxsigned"), int(r["two"]), r["ro"], int(r["copy_ok_6m"]), int(r["copy_ok_span"]),
              f"{r.get('zpm_ratio', float('nan')):.3g}", f"{r.get('z0_ratio', float('nan')):.3g}")
    # summaries
    two = [r for r in rows if r["two"]]
    print("\ntwo-level cycles:", len(two), " of", len(rows))
    print("span bound (2^maxcopy <= max-min state) violations, all cycles:", sum(not r["copy_ok_span"] for r in rows))
    print("6m+1 bound violations among two-level:", [r["label"] for r in two if not r["copy_ok_6m"]][:20])
    bad_ro = [r["label"] for r in two if r["ro"] and r["ro"][0] is not True and r["ro"] != ("gcd>1",)]
    print("two-level with rank order FAILING:", len(bad_ro), bad_ro[:15])
    good_ro = [r["label"] for r in two if r["ro"] and r["ro"][0] is True]
    print("two-level with rank order holding:", len(good_ro), good_ro[:30])


if __name__ == "__main__":
    main()


def lemma_main() -> None:
    """collision -> signed instruction, on every two-level cycle found (all worlds), H = 1..8."""
    rng = random.Random(3941)
    cycles: list[tuple[str, Cyc]] = []
    for q, c in [(3, -1), (3, 5), (3, 7), (3, 13), (3, 23), (3, 47), (3, 101), (3, 233), (3, 269), (3, -139), (5, 1), (5, 3)]:
        for xs in find_cycles(q, c, 4000 if q == 3 else 400):
            if len(xs) >= 2:
                cy = Cyc(q, c, xs)
                if cy.two_level:
                    cycles.append((f"{q}x{c:+d}", cy))
    for K in range(8, 61):
        for S in range(math.floor(K * A_LOG) + 1, min(2 * K, math.floor(K * A_LOG) + 4)):
            if math.gcd(K, S) != 1:
                continue
            for _ in range(4):
                hs = [rng.randint(0, 1) for _ in range(K)]
                times = [(i * S) // K - hs[i] for i in range(K)]
                if any(times[i + 1] <= times[i] for i in range(K - 1)) or times[-1] - times[0] >= S:
                    continue
                times = [t - times[0] for t in times]
                c, g, xs = cycle_from_word(times, S)
                cy = Cyc(3, c, xs)
                if cy.two_level:
                    cycles.append((f"ratK{K}S{S}", cy))
    tot_rel = tot_fail = tot_triv = 0
    for label, cy in cycles:
        res = collision_lemma(cy, list(range(1, 9)))
        if res:
            tot_rel += res[0]
            tot_fail += res[1]
            tot_triv += res[2]
    print(f"lemma: {len(cycles)} two-level cycles; 4-index relations {tot_rel}, failures {tot_fail}, "
          f"degenerate (<4 distinct) relations {tot_triv}")
    # negative control: drop the clock-class hypothesis (pool all endpoints regardless of clocks)
    viol = checked = 0
    for label, cy in cycles:
        xs, es, hs = cy.two_level
        K = cy.K
        F = [2 - h for h in hs]
        Y = [f * x for f, x in zip(F, xs)]
        H = 3
        sums: dict[int, list[tuple[int, int]]] = {}
        for a in range(K):
            for b in range(a + 1, K):
                sums.setdefault(Y[(a + H) % K] + Y[(b + H) % K], []).append((a, b))
        for prs in sums.values():
            for p in range(len(prs)):
                for q2 in range(p + 1, len(prs)):
                    (a, b), (c2, d) = prs[p], prs[q2]
                    if len({a, b, c2, d}) < 4:
                        continue
                    checked += 1
                    if not all(F[(a + j) % K] + F[(b + j) % K] == F[(c2 + j) % K] + F[(d + j) % K] for j in range(H)):
                        viol += 1
                        if viol == 1:
                            print(f"  neg-control witness ({label}): endpoints {a + H},{b + H} vs {c2 + H},{d + H} "
                                  f"equal Y-sums, F-letters differ (no common clocks)")
    print(f"negative control (clock classes dropped, H=3): {checked} relations, {viol} letterwise failures")


if __name__ == "__main__":
    lemma_main()
