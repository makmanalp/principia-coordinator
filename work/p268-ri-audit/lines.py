"""Line-by-line audit of n-2c042a003c sections 3-5 (inequalities (3)-(8)).  Pandoro268, 21 Dec 2026.

Stdlib only.  Written from the statements of n-2c042a003c, not from anton's verifier (never run).

Part 1 (combinatorial lines, exhaustive): for every reducible primitive binary necklace of length <= SMAX
(both letters present, any K) and EVERY successful choice sequence (chain):
  (P)  product of the d_i <= S^2                         (section 3, the log2 d terms)
  (W2) the letter W (F-maximal member of the pair just before the last step j with d_j >= 2; either
       letter if j is the first step) has >= 2 occurrences, so 2 s_W <= S and 2 k_W <= K
  (4)  sum_{i<j} (d_i - 1) H(B_i) <= H(W) + L(W)          (also the sharper F(W) - F_max(initial pair))
  (6b) for EVERY cyclic arc I (not only min-to-max): zeros(I) + (gamma-1) * ones(not I) >= L(W)
  Floats with gamma = log2 3; the minimum slack is printed (an exact failure would be negative by >> 1e-9).
Negative controls (broken inputs that must fail, witness printed):
  N1  (4) without the L(W) term;   N2  (6b) with W replaced by a letter that occurs once (the final singleton
  letter) or by the block B_j;   N3  (4) with W taken as the SHORTER member of the pair.

Part 2 (real cycles of other worlds, numbered lines in order): x -> x/2, (q x + c)/2.  Worlds 3x+1 (trivial
cycle), 3x+5, 3x-1 (= negative 3x+1 cycles, x -> -x), 5x+1.  For each cycle whose word reduces, each chain:
  H0   q^K < 2^S < 4^K (the note: 3^K < 2^S < 4^K);   (2) D | prod G, literal, and the world form D* | prod G
  with D* = |D| / gcd(|D|, c);   (3) per step;   (P);   (4);   (5) (d_j - 1) H(B_j) < log2 Xmax and the
  differences Z_1 - Z_0, Z_d - Z_{d-1} nonzero with |.| < Xmax on every occurrence of B_j^{d_j};
  (6a) arc correction <= lap correction S - gamma K;  (6b) loss >= L(W);  (6) log2 Xmax <= log2 m + S - K - L(W);
  (HW) H(W) <= S/2;  (7) with log2 D (literal; |D| shown);  (d) delta <= K/(3m);  (8);  (lin) K - S/2 > S/10;
  (S5) m <= floor(K 2^s / (3 D0)) with s = bitlength(3^K) and every odd start <= that bound reaches the trivial cycle.
gamma is log2 q for world q (so H, L, F use log2 q).

Run:  python3 -I lines.py [SMAX]   (default 16); writes out_lines.txt.
"""

from __future__ import annotations

import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from reduce import canon, generate  # noqa: E402

EPS = 1e-9
# lines whose literal form uses the +1 of 3x+1 (or the sign of D); the report also gives the first failure
# after skipping them (their world forms (2*), (d*) are kept)
WORLD_LITERAL = ("H0", "(2) literal D|prodG", "(d) delta<=K/(3m)")

Step = tuple[
    str, str, int, int, list[str]
]  # (A block, B block, a, b, parsed word before the step as blocks)


def returns_seq(word: list[str], A: str) -> list[int]:
    n = len(word)
    pos = [i for i, c in enumerate(word) if c == A]
    return [(pos[(j + 1) % len(pos)] - p - 1) % n for j, p in enumerate(pos)]


def chains(word: list[str]) -> list[tuple[list[Step], list[str]]]:
    """All successful chains of a circular word whose letters ARE their physical blocks (strings).
    Returns (steps, final word) pairs."""
    letters = sorted(set(word))
    if len(letters) != 2:
        return []
    if any(word.count(x) == 1 for x in letters):
        return [([], word)]
    out: list[tuple[list[Step], list[str]]] = []
    for A in letters:
        B = letters[0] if A == letters[1] else letters[1]
        r = returns_seq(word, A)
        vals = sorted(set(r))
        if len(vals) != 2:
            continue
        a, b = vals
        C, F = A + B * a, A + B * b
        new = [C if x == a else F for x in r]
        for steps, fin in chains(new):
            out.append(([(A, B, a, b, word)] + steps, fin))
    return out


def HLF(block: str, g: float) -> tuple[float, float, float]:
    s, k = len(block), block.count("1")
    return max(s, g * k), min((g - 1) * k, s - k), s + (g - 1) * k


def last_expensive(steps: list[Step]) -> int | None:
    js = [i for i, st in enumerate(steps) if st[3] - st[2] >= 2]
    return js[-1] if js else None


def W_of(steps: list[Step], j: int, which: str = "longer") -> str:
    """W: F-max (longer) member of the pair just before step j; either letter (we take '1') if j == 0."""
    A, B = steps[j][0], steps[j][1]
    if j == 0:
        return "1" if which == "longer" else "0"
    pair = sorted([A, B], key=len)
    return pair[1] if which == "longer" else pair[0]


def lhs4(steps: list[Step], j: int, g: float) -> float:
    return sum((st[3] - st[2] - 1) * HLF(st[1], g)[0] for st in steps[:j])


def min_arc_loss(w: str, g: float) -> tuple[float, tuple[int, int]]:
    """min over cyclic arcs I = [p, p+len) with 0 < len < S of zeros(I) + (g-1) * ones(outside I)."""
    S, K = len(w), w.count("1")
    best, arg = math.inf, (0, 0)
    for p in range(S):
        z = o = 0
        for ln in range(1, S):
            ch = w[(p + ln - 1) % S]
            if ch == "1":
                o += 1
            else:
                z += 1
            val = z + (g - 1) * (K - o)
            if val < best - EPS:
                best, arg = val, (p, ln)
    return best, arg


def part1(smax: int, out: list[str]) -> None:
    g = math.log2(3)
    R = generate(smax)
    n_words = n_chains = n_exp = 0
    slack4 = slack6 = math.inf
    worst4 = worst6 = ""
    n1 = n2 = n3 = None
    for S in range(2, smax + 1):
        for w in sorted(R[S]):
            n_words += 1
            arcmin, _ = min_arc_loss(w, g)
            for steps, fin in chains(list(w)):
                n_chains += 1
                prod_d = 1
                for st in steps:
                    prod_d *= st[3] - st[2]
                assert prod_d <= S * S, (w, steps)
                j = last_expensive(steps)
                if j is None:
                    continue
                n_exp += 1
                W = W_of(steps, j)
                occ = steps[j][4].count(W) if j > 0 else w.count(W)
                assert (
                    occ >= 2 and 2 * len(W) <= S and 2 * W.count("1") <= w.count("1")
                ), (w, W)
                H, L, F = HLF(W, g)
                left = lhs4(steps, j, g)
                if j > 0 and H + L - left < slack4:
                    slack4, worst4 = H + L - left, f"{w} j={j} W={W}"
                assert left <= H + L + EPS, (w, steps)
                if L > 0 and arcmin - L < slack6:
                    slack6, worst6 = arcmin - L, f"{w} W={W}"
                assert arcmin >= L - EPS, (w, W)
                # negative controls
                if n1 is None and left > H + EPS:
                    n1 = f"{w} j={j} W={W}: sum={left:.3f} > H(W)={H:.3f} (needs L(W)={L:.3f})"
                single = [x for x in set(fin) if fin.count(x) == 1][0]
                for bad in (single, steps[j][1]):
                    Lb = HLF(bad, g)[1]
                    if n2 is None and arcmin < Lb - EPS:
                        n2 = f"{w} W'={bad}: some arc loses {arcmin:.3f} < L(W')={Lb:.3f}"
                if j > 0:
                    Ws = W_of(steps, j, "shorter")
                    Hs, Ls, _ = HLF(Ws, g)
                    if n3 is None and left > Hs + Ls + EPS:
                        n3 = f"{w} j={j} W_short={Ws}: sum={left:.3f} > H+L={Hs + Ls:.3f}"
    out.append(
        f"== Part 1: exhaustive, reducible primitive necklaces S<={smax}, all K, every chain"
    )
    out.append(
        f"  words {n_words}, chains {n_chains}, chains with an expensive step {n_exp}"
    )
    out.append(
        "  (P) prod d <= S^2: all pass;  (W2) W occurs >= 2 times, 2s_W <= S, 2k_W <= K: all pass"
    )
    out.append(
        f"  (4): all pass; min slack H(W)+L(W)-LHS over chains with j > 0 = {slack4:.4f} at {worst4}"
    )
    out.append(
        f"  (6b) every arc: all pass; min slack over W with L(W) > 0 = {slack6:.4f} at {worst6}"
    )
    out.append(f"  N1 (4) without L(W) must fail: {n1}")
    out.append(f"  N2 (6b) with a once-occurring letter or B_j as W must fail: {n2}")
    out.append(f"  N3 (4) with the shorter member as W must fail: {n3}")


# ---------------------------------------------------------------- part 2: real cycles of other worlds


def step_map(x: int, q: int, c: int) -> int:
    return x // 2 if x % 2 == 0 else (q * x + c) // 2


def cycles(q: int, c: int, nmax: int, cap: int = 10**40) -> list[list[int]]:
    seen: dict[int, list[int]] = {}
    for n0 in range(1, nmax):
        x, path = n0, set()
        while x not in path and 0 < x < cap:
            path.add(x)
            x = step_map(x, q, c)
        if x >= cap or x <= 0:
            continue
        cyc = [x]
        y = step_map(x, q, c)
        while y != x:
            cyc.append(y)
            y = step_map(y, q, c)
        m = min(cyc)
        if m not in seen:
            i = cyc.index(m)
            seen[m] = cyc[i:] + cyc[:i]
    return [seen[m] for m in sorted(seen)]


def Gq(block: str, d: int, q: int) -> int:
    s, k = len(block), block.count("1")
    return sum(2 ** (j * s) * q ** ((d - 1 - j) * k) for j in range(d))


def reaches_trivial(x: int, triv: set[int], q: int, c: int, cap: int = 5000) -> bool:
    for _ in range(cap):
        if x in triv:
            return True
        x = step_map(x, q, c)
    return False


def audit_cycle(
    name: str, xs: list[int], q: int, c: int, out: list[str], triv: set[int]
) -> None:
    w = "".join("1" if x % 2 else "0" for x in xs)
    S, K = len(w), w.count("1")
    g = math.log2(q)
    D = 2**S - q**K
    m, Xmax = min(xs), max(xs)
    chs = chains(list(w)) if "0" in w and "1" in w else []
    head = f"  {name}: min {m} word {w} S={S} K={K} D={D} Xmax={Xmax}"
    if not chs:
        out.append(
            head + "  -> word does not reduce (no chain): the theorem says nothing"
        )
        return
    out.append(head + f"  -> reduces, {len(chs)} chain(s)")
    Dstar = abs(D) // math.gcd(abs(D), abs(c))
    corr_lap = sum(math.log2(1 + c / (q * x)) for x in xs if x % 2)
    for steps, _fin in chs:
        res: list[tuple[str, bool, str]] = []
        res.append(("H0", q**K < 2**S < 4**K, f"q^K={q**K} 2^S={2**S} 4^K={4**K}"))
        pG = 1
        for st in steps:
            pG *= Gq(st[1], st[3] - st[2], q)
        res.append(("(2) literal D|prodG", D != 0 and pG % abs(D) == 0, f"prodG={pG}"))
        res.append(("(2*) world D*|prodG", pG % Dstar == 0, f"D*={Dstar}"))
        ok3 = all(
            math.log2(Gq(st[1], st[3] - st[2], q))
            <= (st[3] - st[2] - 1) * HLF(st[1], g)[0] + math.log2(st[3] - st[2]) + EPS
            for st in steps
        )
        res.append(("(3)", ok3, ""))
        pd = math.prod(st[3] - st[2] for st in steps)
        res.append(("(P)", pd <= S * S, f"prod d={pd}"))
        j = last_expensive(steps)
        if j is None:
            res.append(("(4)-(6)", True, "no expensive step: D|1 branch"))
            W = None
        else:
            W = W_of(steps, j)
            H, L, _ = HLF(W, g)
            res.append(("(4)", lhs4(steps, j, g) <= H + L + EPS, f"W={W}"))
            B, d = steps[j][1], steps[j][3] - steps[j][2]
            HB = HLF(B, g)[0]
            res.append(
                (
                    "(5) bound",
                    (d - 1) * HB < math.log2(Xmax),
                    f"(d-1)H(B)={(d - 1) * HB:.3f} log2Xmax={math.log2(Xmax):.3f}",
                )
            )
            pat, okZ, nocc = B * d, True, 0
            for p in range(S):
                if (w + w)[p : p + len(pat)] == pat and len(pat) <= S:
                    nocc += 1
                    Z = [xs[(p + i * len(B)) % S] for i in range(d + 1)]
                    for diff in (Z[1] - Z[0], Z[d] - Z[d - 1]):
                        okZ = okZ and diff != 0 and abs(diff) < Xmax
            res.append(
                (
                    "(5) Z-diffs",
                    okZ and nocc > 0,
                    f"{nocc} occurrence(s) of B^d, B={B}, d={d}",
                )
            )
            # arc from min to max
            i0, i1 = xs.index(m), xs.index(Xmax)
            arc = [(i0 + t) % S for t in range((i1 - i0) % S)]
            corr_arc = sum(math.log2(1 + c / (q * xs[t])) for t in arc if xs[t] % 2)
            res.append(
                (
                    "(6a) arc corr <= lap corr",
                    corr_arc <= corr_lap + EPS,
                    f"arc {corr_arc:.4f} lap {corr_lap:.4f} (S-gK={S - g * K:.4f})",
                )
            )
            zin = sum(1 for t in arc if xs[t] % 2 == 0)
            oin = sum(1 for t in arc if xs[t] % 2)
            loss = zin + (g - 1) * (K - oin)
            res.append(
                ("(6b) loss >= L(W)", loss >= L - EPS, f"loss {loss:.3f} L(W)={L:.3f}")
            )
            res.append(
                (
                    "(6)",
                    math.log2(Xmax) <= math.log2(m) + S - K - L + EPS,
                    f"{math.log2(Xmax):.3f} vs {math.log2(m) + S - K - L:.3f}",
                )
            )
            res.append(("(HW) H(W)<=S/2", H <= S / 2 + EPS, f"H(W)={H:.3f}"))
        rhs7 = 2 * math.log2(S) + S / 2 + math.log2(m) + S - K
        if D > 0:
            res.append(
                (
                    "(7)",
                    math.log2(D) <= rhs7 + EPS,
                    f"log2 D={math.log2(D):.3f} rhs={rhs7:.3f}",
                )
            )
        else:
            res.append(
                (
                    "(7)",
                    False,
                    f"D<=0: log2 D undefined (log2|D|={math.log2(abs(D)) if D else 0:.3f} vs rhs {rhs7:.3f})",
                )
            )
        delta = D / 2**S
        res.append(
            (
                "(d) delta<=K/(3m)",
                delta <= K / (3 * m),
                f"delta={delta:.4g} K/(3m)={K / (3 * m):.4g}",
            )
        )
        res.append(
            (
                "(d*) world delta<=cK/(qm)",
                delta <= c * K / (q * m),
                f"cK/(qm)={c * K / (q * m):.4g}",
            )
        )
        if delta > 0:
            res.append(
                (
                    "(8)",
                    K - S / 2 <= 3 * math.log2(S) - 2 * math.log2(delta) + EPS,
                    f"K-S/2={K - S / 2}",
                )
            )
        else:
            res.append(("(8)", False, "delta<=0"))
        res.append(
            ("(lin) K-S/2>S/10", K - S / 2 > S / 10, f"K-S/2={K - S / 2} S/10={S / 10}")
        )
        s0 = (3**K).bit_length()
        D0 = 2**s0 - 3**K
        mb = (K << s0) // (3 * D0)
        allr = all(reaches_trivial(x, triv, q, c) for x in range(1, mb + 1, 2))
        res.append(
            (
                "(S5) finite residue",
                m <= mb and allr,
                f"m={m} bound={mb}; odd starts<=bound reach trivial: {allr}",
            )
        )
        first = next((r for r in res if not r[1]), None)
        first_star = next(
            (r for r in res if not r[1] and r[0] not in WORLD_LITERAL), None
        )
        chain_s = (
            "[" + ", ".join(f"(B={st[1]},d={st[3] - st[2]})" for st in steps) + "]"
        )
        out.append(
            f"    chain {chain_s}: first failing line {first[0] if first else 'none'}"
            + (f" ({first[2]})" if first else "")
            + f"; skipping H0 and literal (2): {first_star[0] if first_star else 'none'}"
            + (f" ({first_star[2]})" if first_star else "")
        )
        out.append(
            "      " + "; ".join(f"{r[0]}:{'ok' if r[1] else 'FAIL'}" for r in res)
        )


def part2(out: list[str]) -> None:
    out.append(
        "== Part 2: real cycles of other worlds (each chain; first failing numbered line)"
    )
    worlds = [
        ("3x+1", 3, 1, 50),
        ("3x+5", 3, 5, 400),
        ("3x-1 (= negative 3x+1 cycles)", 3, -1, 200),
        ("5x+1", 5, 1, 200),
    ]
    for wname, q, c, nmax in worlds:
        cs = cycles(q, c, nmax)
        triv = set(cs[0])  # the cycle through the least start
        out.append(
            f" world {wname}: cycles with minima {[min(x) for x in cs]}; 'trivial' = cycle of min {min(cs[0])}"
        )
        for xs in cs:
            audit_cycle(wname, xs, q, c, out, triv)


def sweep(out: list[str]) -> None:
    """Compact: worlds 3x+c with many cycles; per cycle: reduces?, expensive step?, first failing line."""
    out.append(
        "== Part 3: sweep 3x+c, c in {-5,-7,-11,-13,7,11,13,233,269,-139}: cycles whose word reduces"
    )
    for c in (-5, -7, -11, -13, 7, 11, 13, 233, 269, -139):
        cs = cycles(3, c, 3000)
        triv = set(cs[0])
        tmp: list[str] = []
        for xs in cs:
            audit_cycle(f"3x{c:+d}", xs, 3, c, tmp, triv)
        red = [ln for ln in tmp if "reduces" in ln]
        fails = [ln for ln in tmp if "first failing" in ln]
        bad_core = [
            ln
            for ln in tmp
            if any(
                f"{t}:FAIL" in ln
                for t in (
                    "(3)",
                    "(P)",
                    "(4)",
                    "(5) bound",
                    "(5) Z-diffs",
                    "(6b) loss >= L(W)",
                    "(2*) world D*|prodG",
                )
            )
        ]
        exp = sum(
            1
            for ln in fails
            if "d=" in ln and any(f"d={k}" in ln for k in range(2, 99))
        )
        firsts = sorted(
            {
                ln.split("skipping H0 and literal (2): ")[1].split(" (")[0]
                for ln in fails
            }
        )
        out.append(
            f"  3x{c:+d}: {len(cs)} cycles (minima {[min(x) for x in cs][:8]}{'...' if len(cs) > 8 else ''}), reducing {len(red)}, chains {len(fails)} "
            f"(with an expensive step ~{exp}); core lines (2*),(3),(P),(4),(5),(6b) failing on {len(bad_core)} chains; first failures after skipping literal lines: {firsts}"
        )
        for ln in bad_core[:3]:
            out.append("     " + ln.strip()[:300])
        tmp6 = [
            ln
            for ln in tmp
            if "(6a) arc corr <= lap corr:FAIL" in ln or "(6):FAIL" in ln
        ]
        if tmp6:
            out.append(
                f"     (6a)/(6) fail on {len(tmp6)} chains (expected when c < 0: corrections negative)"
            )


def main() -> None:
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    out: list[str] = []
    part1(smax, out)
    part2(out)
    sweep(out)
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out_lines.txt")
    with open(path, "w") as f:
        f.write("\n".join(out) + "\n")
    print("\n".join(out))


if __name__ == "__main__":
    _ = canon
    main()
