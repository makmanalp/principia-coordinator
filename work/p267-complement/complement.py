"""Complement of the return-incidence exclusion n-2c042a003c.  Pandoro267, 22 Dec 2026.  Stdlib, exact integers.

Written from the statements of n-2c042a003c (anton) and from our own derivation; reuses the word helpers of
work/p265-tensor-controls (Pandoro265).  Nothing from anton's repository is imported or run.

Notation (q = 3 unless said): shortcut T(x) = x/2 or (q x + 1)/2.  For a block U (binary string):
    s_U = |U|, k_U = #1,  D_U = 2^s_U - q^k_U,  T_U(x) = (q^k_U x + R_U) / 2^s_U,
so R_U is the closing numerator and x*_U = R_U / D_U its rational fixed point.
    Delta(X, Y) = R_X D_Y - R_Y D_X   (the commutator: T_X T_Y - T_Y T_X is the constant Delta / 2^(s_X+s_Y)).
g(w) = gcd(R_w, D_w) = D/c for the cyclic word w (c = reduced denominator of the rational cycle).

Parts
  lemma   Lemma A: for every circular factorisation w = X Y^n (n >= 1),  R_w D_Y == q^(K - k_X) Delta(X,Y) mod D_w,
          hence g(w) | Delta(X, Y).  Exhaustive on all primitive necklaces S <= LMAX, all K with D != 0, q in {3,5}.
          Tree link: for anton's binary chains ending at the pair (C, F), Delta(C, F) = +-2^a 3^b prod G.
          Negative control: Delta'(X,Y) = R_X D_Y + R_Y D_X must fail.
  census  all primitive necklaces with 3^K < 2^S < 4^K, S <= SMAX: binary-reducible (singleton reached) or complement;
          for the complement: g, terminal (stuck) states, continuation (i) [does g divide prod G of the partial chain],
          continuation (ii) [ternary minors], and the cheapest one-shot factorisation cost min |Delta(X,Y)|_6'.
  real    Lemma B on genuine cycles (3x+5 S=27 complement cycles, 5x+1 cycles) and on the near-cycles S20, N92.
Usage: python3 -I complement.py lemma 14 | census 24 out_census.txt | real
"""

from __future__ import annotations

import math
import os
import sys
from math import gcd

sys.path.insert(
    0,
    os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "..", "p265-tensor-controls"
    ),
)
from c7_return import G, necklaces, returns  # noqa: E402
from worlds import N92, S20, closing, find_cycles  # noqa: E402

GAMMA = math.log2(3)
KAPPA_SMAX = 16


def block_data(U: str, q: int = 3) -> tuple[int, int]:
    """(R_U, D_U) for block U: appending 1 maps R -> q R + 2^s, appending 0 keeps R (checked against closing())."""
    R = k = 0
    for s, ch in enumerate(U):
        if ch == "1":
            R = q * R + (1 << s)
            k += 1
    return R, (1 << len(U)) - q**k


def osc(w: str) -> float:
    """Own-slope oscillation: max - min over t of J_t - t K/S (circular).  Balanced (Christoffel) words: < 1;
    an unbalanced word: >= 1.  On an integer cycle log2(Xmax/m) >= gamma*osc - 2(S - gamma K) (paper)."""
    S, K = len(w), w.count("1")
    f = lo = hi = 0
    for ch in w:
        f += S * (ch == "1") - K
        lo, hi = min(lo, f), max(hi, f)
    return (hi - lo) / S


def delta(X: str, Y: str, q: int = 3) -> int:
    RX, DX = block_data(X, q)
    RY, DY = block_data(Y, q)
    return RX * DY - RY * DX


def part6(n: int) -> int:
    """Prime-to-6 part of |n|."""
    n = abs(n)
    if n == 0:
        return 0
    while n % 2 == 0:
        n //= 2
    while n % 3 == 0:
        n //= 3
    return n


def factorisations(w: str) -> list[tuple[str, str, int]]:
    """All circular factorisations w ~ X Y^n with n >= 1, X, Y nonempty (X Y^n a rotation of w)."""
    S = len(w)
    out = []
    for rot in range(S):
        v = w[rot:] + w[:rot]
        for sy in range(1, S):
            Y = v[S - sy :]
            n = 1
            while (n + 1) * sy < S and v[S - (n + 1) * sy : S - n * sy] == Y:
                n += 1
            for m in range(1, n + 1):
                X = v[: S - m * sy]
                if X:
                    out.append((X, Y, m))
    return out


# ---------- binary return process on circular words over block letters ----------
Word = tuple[str, ...]  # letters are physical blocks themselves


def recode(word: Word, A: str, a: int, b: int, B: str) -> Word:
    n = len(word)
    s = word.index(A)
    rot = word[s:] + word[:s]
    new: list[str] = []
    i = 0
    while i < n:
        j = i + 1
        while j < n and rot[j] != A:
            j += 1
        new.append(A + B * (j - i - 1))
        i = j
    return tuple(new)


def explore(
    word: Word, chain: tuple[tuple[str, int], ...], out: dict[str, list], depth: int = 0
) -> None:
    """Collect successful chains (singleton reached) and stuck states (both letters >= 3 return lengths)."""
    letters = sorted(set(word))
    if len(letters) == 1:
        return
    if any(word.count(L) == 1 for L in letters):
        out["single"].append((chain, word))
        return
    progressed = False
    for A in letters:
        B = letters[1] if A == letters[0] else letters[0]
        r = returns(list(word), A)
        vals = sorted(set(r))
        if len(vals) == 2:
            progressed = True
            a, b = vals
            explore(recode(word, A, a, b, B), chain + ((B, b - a),), out, depth + 1)
    if not progressed:
        out["stuck"].append((chain, word))


def prodG(chain: tuple[tuple[str, int], ...], q: int = 3) -> int:
    p = 1
    for B, d in chain:
        p *= G(B, d, q)
    return p


def classify(w: str) -> dict[str, list]:
    out: dict[str, list] = {"single": [], "stuck": []}
    explore(tuple(w), (), out)
    return out


# ---------- Part: lemma ----------
def part_lemma(LMAX: int) -> None:
    for q in (3, 5):
        nw = nf = bad = badneg = tree_ok = tree_bad = 0
        first_neg = None
        for S in range(2, LMAX + 1):
            for w in necklaces(S):
                _, K, R = closing(w, q)
                D = 2**S - q**K
                if D == 0:
                    continue
                nw += 1
                g = gcd(R, abs(D))
                for X, Y, n in factorisations(w):
                    R = closing(X + Y * n, q)[2]  # R of the rotation that starts with X
                    RX, DX = block_data(X, q)
                    RY, DY = block_data(Y, q)
                    dl = RX * DY - RY * DX
                    kx = X.count("1")
                    nf += 1
                    if (R * DY - q ** (K - kx) * dl) % D != 0 or (dl % g) != 0:
                        bad += 1
                    neg = RX * DY + RY * DX
                    if (R * DY - q ** (K - kx) * neg) % D != 0:
                        badneg += 1
                        if first_neg is None:
                            first_neg = (w, X, Y, n, D, neg % abs(D), (R * DY) % abs(D))
                if q == 3:
                    for chain, word in classify(w)["single"]:
                        letters = sorted(set(word))
                        C = [L for L in letters if word.count(L) == 1][0]
                        F = [L for L in letters if L != C][0]
                        if part6(delta(C, F)) == part6(prodG(chain)):
                            tree_ok += 1
                        else:
                            tree_bad += 1
        print(
            f"q={q}: words {nw}, factorisations {nf}, Lemma A failures {bad}; negative control Delta' failures {badneg}"
            f" (first: word,X,Y,n,D,Delta' mod D,R D_Y mod D = {first_neg})"
        )
        if q == 3:
            print(
                f"   tree link |Delta(C,F)|_6' == prod G_6' on singleton chains: ok {tree_ok}, bad {tree_bad}"
            )


# ---------- Part: census ----------
def part_census(SMAX: int, path: str) -> None:
    lines: list[str] = []
    tot = comp = comp_g = 0
    cont_i_fail = cont_ii_fail = 0
    best: list[
        tuple[float, str, int, int]
    ] = []  # (log2(D/g), word, D, g) smallest c in complement
    kappa_rows: list[str] = []
    per_S: dict[int, list[int]] = {}
    osc_red: dict[int, float] = {}
    osc_comp: dict[int, float] = {}
    cont_ii_prod_fail: list[str] = []
    for S in range(2, SMAX + 1):
        for w in necklaces(S):
            K = w.count("1")
            if not (3**K < 2**S < 4**K):
                continue
            tot += 1
            R, D = block_data(w)
            g = gcd(R, D)
            res = classify(w)
            o = osc(w)
            row = per_S.setdefault(S, [0, 0, 0])
            row[0] += 1
            if res["single"]:
                rmin = osc_red.setdefault(S, o)
                osc_red[S] = min(rmin, o)
                continue
            osc_comp[S] = min(osc_comp.get(S, 99.0), o)
            comp += 1
            row[1] += 1
            if g == 1:
                continue
            comp_g += 1
            row[2] += 1
            best.append((math.log2(D / g), w, D, g))
            # continuation (i): g | prod G(partial chain) at some stuck state?
            stuck = res["stuck"]
            ok_i = any(prodG(ch) % g == 0 for ch, _ in stuck)
            # continuation (ii): ternary minors at stuck states: g | prodG * G(B, n_j - n_i) for some pair?
            ok_ii = ok_ii_prod = False
            for ch, word in stuck:
                pg = prodG(ch)
                for A in sorted(set(word)):
                    B = [L for L in set(word) if L != A][0]
                    vals = sorted(set(returns(list(word), A)))
                    allmin = pg
                    for i in range(len(vals)):
                        for j in range(i + 1, len(vals)):
                            allmin *= G(B, vals[j] - vals[i])
                    if allmin % g == 0:
                        ok_ii_prod = True
                    for i in range(len(vals)):
                        for j in range(i + 1, len(vals)):
                            if (pg * G(B, vals[j] - vals[i])) % g == 0:
                                ok_ii = True
            cont_i_fail += not ok_i
            cont_ii_fail += not ok_ii
            if not ok_ii_prod:
                cont_ii_prod_fail.append(f"{w} D={D} g={g}")
            if S <= KAPPA_SMAX:
                kap = min(part6(delta(X, Y)) for X, Y, _ in factorisations(w))
                kappa_rows.append(
                    f"{w} S={S} K={K} D={D} g={g} c={D // g} log2D={math.log2(D):.2f}"
                    f" log2kappa1={math.log2(kap):.2f} cont(i)={'div' if ok_i else 'FAIL'}"
                    f" cont(ii)={'div' if ok_ii else 'FAIL'} stuck={len(stuck)}"
                )
    best.sort()
    lines.append(
        f"== census S<=%d, 3^K<2^S<4^K: necklaces {tot}, complement (no binary chain to a singleton) {comp},"
        f" complement with g=gcd(R,D)>1 {comp_g}" % SMAX
    )
    lines.append("   per S: S necklaces complement complement_g>1")
    for S, (a, b, c) in sorted(per_S.items()):
        lines.append(f"   {S:3d} {a:8d} {b:8d} {c:6d}")
    lines.append(
        f"== continuation (i) [g | prod G of partial chain at some stuck state] fails on {cont_i_fail} of {comp_g}"
    )
    lines.append(
        f"== continuation (ii) [g | prod G * ternary minor G(B, n_j-n_i), some stuck state, some pair] fails on"
        f" {cont_ii_fail} of {comp_g}"
    )
    lines.append(
        f"== continuation (ii'), weakest form [g | prod G * product of ALL ternary minors, some stuck state, some letter]"
        f" fails on {len(cont_ii_prod_fail)} of {comp_g}; first 12: {cont_ii_prod_fail[:12]}"
    )
    lines.append(
        "== own-slope oscillation osc = max-min of J_t - tK/S (balanced iff < 1):"
    )
    lines.append("   S  min osc reducible  min osc complement")
    for S in sorted(per_S):
        lines.append(
            f"   {S:3d} {osc_red.get(S, float('nan')):8.3f} {osc_comp.get(S, float('nan')):8.3f}"
        )
    lines.append(
        "== complement words with the largest g (smallest c = D/g), top 25: log2(D/g) word D g"
    )
    for lc, w, D, g in best[:25]:
        lines.append(f"   c={D // g:6d} {w} D={D} g={g}")
    lines.append(
        f"== complement words with g>1 and S<={KAPPA_SMAX} ({len(kappa_rows)}): one-shot cost kappa1 = min_(X,Y^n) |Delta|_6'"
    )
    lines.extend("   " + r for r in kappa_rows)
    with open(path, "w") as fh:
        fh.write("\n".join(lines) + "\n")
    print("\n".join(lines[: 2 * len(per_S) + 40]))


# ---------- Part: real ----------
def states(w: str, start: int, q: int = 3, d: int = 1) -> list[int]:
    xs = [start]
    for ch in w:
        x = xs[-1]
        xs.append((q * x + d) // 2 if ch == "1" else x // 2)
    return xs


def lemma_b(w: str, xs: list[int], q: int, d: int) -> tuple[int, int, int, str]:
    """Over all circular factorisations: count where d*Delta == q^kX D_Y (Z'-Z) - 2^sY D_X (W'-Z') (exact),
    where |Delta| < Xmax (q^kX |D_Y| + 2^sY |D_X|) holds; and the best (smallest) log2(bound / D)."""
    S = len(w)
    D = 2**S - q ** w.count("1")
    Xmax = max(xs[:S])
    ok = tot = 0
    best = math.inf
    bestf = ""
    for rot in range(S):
        v = w[rot:] + w[:rot]
        for X, Y, n in factorisations(v):
            if not v.startswith(X) or v != X + Y * n:
                continue
            tot += 1
            Z, Zp, Wp = xs[rot], xs[(rot + len(X)) % S], xs[(rot + len(X) + len(Y)) % S]
            RX, DX = block_data(X, q)
            RY, DY = block_data(Y, q)
            dl = RX * DY - RY * DX
            rhs = q ** X.count("1") * DY * (Zp - Z) - 2 ** len(Y) * DX * (Wp - Zp)
            bound = Xmax * (q ** X.count("1") * abs(DY) + 2 ** len(Y) * abs(DX))
            if d * dl == rhs and abs(d * dl) < bound:
                ok += 1
            val = math.log2(bound) - math.log2(abs(D))
            if val < best:
                best, bestf = val, f"X={X} Y={Y} n={n}"
    return ok, tot, round(best, 3), bestf


def part_real() -> None:
    print(
        "== Lemma B (d*Delta = q^kX D_Y (Z'-Z) - 2^sY D_X (W'-Z'), |.| < Xmax(...)) on genuine cycles and near-cycles"
    )
    cases: list[tuple[str, str, int, int, int]] = []
    for m, w in find_cycles(3, 5, 2000):
        cases.append((f"3x+5 cycle min {m}", w, m, 3, 5))
    for m, w in find_cycles(5, 1, 200, cap=10**12):
        cases.append((f"5x+1 cycle min {m}", w, m, 5, 1))
    for m, w in find_cycles(3, -1, 2000):
        cases.append((f"3x-1 cycle min {m}", w, m, 3, -1))
    for name, w, m, q, d in cases:
        xs = states(w, m, q, d)
        assert xs[-1] == xs[0]
        S, K = len(w), w.count("1")
        D = 2**S - q**K
        _, _, R = closing(w, q)
        g = gcd(R, abs(D))
        comp = not classify(w)["single"]
        ok, tot, best, bf = lemma_b(w, xs, q, d)
        print(
            f"  {name:22s} S={S:3d} K={K:3d} D={D} g={g} complement={comp} LemmaB holds {ok}/{tot};"
            f" min log2(bound/D) = {best} at {bf} (>= 0 forced, since D | d*Delta != 0)"
        )
    for name, (w, xs) in (("S20 near-cycle", S20), ("N92 near-cycle", N92)):
        S, K, R = closing(w)
        D = 2**S - 3**K
        comp = not classify(w)["single"]
        # near-cycle states: xs[0]=v ... xs[S-1]=u, planted step u -> v
        ys = xs + [xs[0]]
        okA = sum(1 for X, Y, n in factorisations(w) if delta(X, Y) % D == 0)
        print(
            f"  {name:22s} S={S:3d} K={K:3d} D={D} R mod D={R % D} complement={comp};"
            f" factorisations with D | Delta: {okA} of {len(factorisations(w))} (integrality step fails: D does not divide R)"
        )
        # Lemma B uses only the states; the planted step breaks the affine relation at u: count exact identities
        ok, tot, best, bf = lemma_b(w, ys, 3, 1)
        print(
            f"     Lemma B identity holds on {ok}/{tot} factorisations (fails where X or the first Y crosses the plant)"
        )


def main() -> None:
    cmd = sys.argv[1] if len(sys.argv) > 1 else "lemma"
    if cmd == "lemma":
        part_lemma(int(sys.argv[2]) if len(sys.argv) > 2 else 12)
    elif cmd == "census":
        part_census(
            int(sys.argv[2]) if len(sys.argv) > 2 else 16,
            sys.argv[3] if len(sys.argv) > 3 else "out_census.txt",
        )
    elif cmd == "real":
        part_real()


if __name__ == "__main__":
    main()
