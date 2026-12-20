"""Round-2 checks beyond the arrow graph (Dingus160).  Stdlib, exact integers / Fractions.
 1. Christoffel words are units of A (both rows): q = 1, hence gcd(N(w_Chr), 2^P - 3^K) = 1.
 2. anton's block replacement C(x) = (11x-5)/6 on cyclic words in {110,10}* is the LINEAR rule
        2^{t'_i} = 2^{t_{i-1}+2} + 2^{t_i+1} - 2^{t_{i+1}-1}      (multiplier 4/S + 2 - S/2),
    and it deforms to every multiplier alpha: C_alpha(x) = ((8+4a-a^2) x - (a+2)) / (2a).
 3. The returns of HLScopePrice (n-f7f666212a) to S(x) = (11x-13)/9: which deform in alpha?
 4. Controls: 5x+1 class (7,3) (cycles 13 and 17), 3x-1 (17), 3x+5 (187, 347), mutants.
usage: keys.py"""
from __future__ import annotations

import os
import sys
from fractions import Fraction as F
from itertools import product
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ringlib import bareiss_solve, strip6, useq, words
from descent import canon, values


def christoffel(P: int, K: int) -> str:
    """Parity word with odd dates t_i = floor(i P / K)."""
    w = ["0"] * P
    for i in range(K):
        w[i * P // K] = "1"
    return "".join(w)


def qnorm(w: str, row: str) -> int:
    P = len(w)
    n = w.count("1") if row == "odd" else P - w.count("1")
    u = useq(w, row, 2 * n)
    d, _ = bareiss_solve([[u[i + j] for j in range(n)] for i in range(n)])
    return strip6(d)


def numer(w: str, a: int = 3) -> int:
    """N_a(w) = sum_j a^(K-1-j) 2^(t_j) for the word read from its first letter (must be '1')."""
    ones = [i for i, c in enumerate(w) if c == "1"]
    K = len(ones)
    return sum(a ** (K - 1 - j) * 2 ** (t - ones[0]) for j, t in enumerate(ones))


def aff(word: str, a) -> tuple[F, F]:
    """F_word(x) = s x + c for the map 1: (a x + 1)/2, 0: x/2, letters applied left to right."""
    s, c = F(1), F(0)
    for ch in word:
        if ch == "1":
            s, c = a * s / 2, (a * c + 1) / 2
        else:
            s, c = s / 2, c / 2
    return s, c


print("== 1. Christoffel words are units ==")
bad = []
cnt = 0
for P in range(3, 61):
    for K in range(2, P):
        if gcd(P, K) != 1 or K > 26 or P - K > 26:
            continue
        w = christoffel(P, K)
        qo, qe = qnorm(w, "odd"), qnorm(w, "even")
        cnt += 1
        if qo != 1 or qe != 1:
            bad.append((P, K, qo, qe))
print(f"coprime (P,K), P <= 60, K, P-K <= 26: {cnt} pairs (both signs of D); 6-free norm != 1 in some row: {len(bad)} {bad[:5]}")
g_bad = []
cnt = 0
for P in range(3, 400):
    for K in range(2, P):
        if gcd(P, K) == 1 and abs(P - K * 1.585) < 3:
            D = 2**P - 3**K
            cnt += 1
            if gcd(numer(christoffel(P, K)), D) != 1:
                g_bad.append((P, K))
print(f"gcd(N(Chr), 2^P - 3^K) = 1 on {cnt} coprime pairs with |P - 1.585K| < 3, P < 400: failures {g_bad[:5]}")
D = 2**485 - 3**306
print("(485,306): gcd(N(Chr), D) =", gcd(numer(christoffel(485, 306)), D))
# mutant: a word one swap away from Christoffel is not a unit in general
mut = []
for P, K in ((13, 8), (21, 13), (27, 17), (46, 29)):
    w = christoffel(P, K)
    i = w.index("10", 1)
    w2 = w[:i] + "01" + w[i + 2:]
    mut.append((P, K, qnorm(w2, "odd"), gcd(numer(canon(w2)[canon(w2).index("1"):] + canon(w2)[:canon(w2).index("1")]), 2**P - 3**K)))
print("mutant (one swap from Christoffel): (P, K, 6-free norm, gcd(N, D)) =", mut)

print("== 2. block replacement on {110,10}* is linear ==")
for a in (3, 5, 7, F(7, 3)):
    lam, mu = F(8 + 4 * a - a * a) / (2 * a), -F(a + 2) / (2 * a)
    ok = True
    for u, v in (("110", "011"), ("10", "10")):
        su, cu = aff(u, a)
        sv, cv = aff(v, a)
        ok &= (lam * cu + mu == sv * mu + cv) and su == sv
    print(f"  alpha = {a}: C(x) = ({lam}) x + ({mu}); C F_110 = F_011 C and C F_10 = F_10 C: {ok}")
tot = lin = lower = higher = same = 0
ratios = []
for nb in range(2, 12):
    for blocks in product("HL", repeat=nb):
        w = "".join("110" if b == "H" else "10" for b in blocks)
        w2 = "".join("011" if b == "H" else "10" for b in blocks)
        P, K = len(w), w.count("1")
        if 2**P == 3**K or canon(w) != w[:P] and False:
            continue
        # primitive only, one representative per rotation class of the block word
        if any(blocks == blocks[k:] + blocks[:k] for k in range(1, nb)) or blocks != min(blocks[k:] + blocks[:k] for k in range(nb)):
            continue
        if "H" not in blocks or "L" not in blocks:
            continue
        tot += 1
        v, v2 = values(w), values(w2)
        # value law at block starts
        pos = 0
        good = True
        for b in blocks:
            good &= v2[pos] == (11 * v[pos] - 5) / 6
            pos += 3 if b == "H" else 2
        # linear rule on odd dates (two periods)
        t = [i for i, c in enumerate(w + w + w) if c == "1"]
        t2 = sorted(i for i, c in enumerate(w2 + w2 + w2) if c == "1")
        new = sorted({(2 ** (t[i - 1] + 2) + 2 ** (t[i] + 1) - 2 ** (t[i + 1] - 1)).bit_length() - 1 for i in range(K, 2 * K)})
        pw = all((2 ** (t[i - 1] + 2) + 2 ** (t[i] + 1) - 2 ** (t[i + 1] - 1)).bit_count() == 1 for i in range(K, 2 * K))
        shift = {(x - y) % P for x, y in zip(new, t2[K:2 * K])}
        gaps_new = sorted((new[(i + 1) % K] - new[i]) % P for i in range(K))
        gaps_w2 = sorted((t2[i + 1] - t2[i]) for i in range(K))
        same_word = canon("".join("1" if (i in {x % P for x in new}) else "0" for i in range(P))) == canon(w2)
        lin += good and pw and same_word
        r = min(v2) / min(v)
        if 2**P > 3**K:
            ratios.append(float(r))
            lower += r < 1
            higher += r > 1
print(f"  primitive block words with both letters, <= 11 blocks: {tot}; value law + power identity + same word: {lin}")
print(f"  D > 0 instances: {len(ratios)}; new minimum lower: {lower}, higher: {higher}; ratio range {min(ratios):.4f} .. {max(ratios):.4f}")

print("== 3. HLScopePrice returns to S(x) = (11x-13)/9: do they deform in the multiplier? ==")


def enc(gs: str) -> str:
    return "".join("0" * (int(e) - 1) + "1" for e in gs)


def out_word(u: str, lam: F, mu: F, a) -> str | None:
    """v with the counts of u and C F_u = F_v C, C = lam x + mu; None if no such word."""
    su, cu = aff(u, a)
    target = lam * cu + mu - su * mu  # = c_v
    for bits in product("01", repeat=len(u)):
        v = "".join(bits)
        if v.count("1") == u.count("1") and aff(v, a)[1] == target:
            return v
    return None


pieces = ["2", "12", "13212", "13222", "311132", "311232", "321332", "11253132", "112513132", "11251133132",
          "1121121122222" + "12", "1121121122222" + "22", "112112" + "12" + "1122222" + "12"]
lam3, mu3 = F(11, 9), F(-13, 9)
outs = {}
for p in pieces:
    u = enc(p)
    outs[p] = out_word(u, lam3, mu3, 3) if len(u) <= 22 else "skipped"
    print(f"  piece {p:>22} u = {u}: output word at alpha = 3: {outs[p]}")
# deformation: solve the chart from pieces '2' and '12' at alpha, with the alpha = 3 outputs, test the rest
for a in (5, 7, F(7, 2)):
    eqs = []
    for p in ("2", "12"):
        u, v = enc(p), outs[p]
        su, cu = aff(u, a)
        sv, cv = aff(v, a)
        eqs.append((cu, 1 - su, cv))  # lam*cu + mu*(1 - su) = cv
    (a1, b1, c1), (a2, b2, c2) = eqs
    det = a1 * b2 - a2 * b1
    lam, mu = (c1 * b2 - c2 * b1) / det, (a1 * c2 - a2 * c1) / det
    res = []
    for p in pieces:
        if outs[p] in (None, "skipped"):
            continue
        u, v = enc(p), outs[p]
        su, cu = aff(u, a)
        sv, cv = aff(v, a)
        res.append((p, lam * cu + mu * (1 - su) == cv))
    print(f"  alpha = {a}: chart from pieces 2, 12: ({lam}) x + ({mu}); same-output identity holds: "
          + ", ".join(f"{p}:{'yes' if ok else 'NO'}" for p, ok in res))

print("== 4. controls ==")
# 5x+1, class (7,3): cycles 13 and 17
ws = words(7, 3)
D5 = 2**7 - 5**3
print(f"  5x+1 (7,3): D = {D5}; words and values:")
for w in ws:
    r = w[w.index("1"):] + w[:w.index("1")]
    vals = [F(numer(r[k:] + r[:k], 5), D5) for k in range(7) if r[k] == "1"]
    integer = all(x.denominator == 1 for x in vals)
    print(f"    {w}: odd values {[str(x) for x in vals]} integer cycle: {integer}; 6-free norm (odd row) {qnorm(w, 'odd')}, "
          f"30-free part {strip6(qnorm(w, 'odd')) // (5 ** 0)}")
# D | q(w) on real cycles
def cycle_word(x0: int, d: int) -> str:
    x, w = x0, ""
    while True:
        if x % 2:
            w += "1"
            x = (3 * x + d) // 2
        else:
            w += "0"
            x //= 2
        if x == x0:
            return w
for x0, d in ((17, -1), (5, -1), (187, 5), (347, 5), (19, 5), (23, 5)):
    w = cycle_word(x0, d)
    P, K = len(w), w.count("1")
    D = 2**P - 3**K
    Dd = abs(D) // gcd(abs(D), abs(d))
    q = qnorm(w, "odd")
    qe = qnorm(w, "even")
    print(f"  3x{d:+d} cycle of {x0}: (P,K) = ({P},{K}), D = {D}, D/gcd(D,d) = {Dd}; divides 6-free norm: odd row {q % Dd == 0}, even row {qe % Dd == 0}")
# mutant: norm in the wrong ring (S^n = 2^(P+1)) must lose the divisibility
w = cycle_word(187, 5)
K = w.count("1")
t = [i for i, c in enumerate(w + w) if c == "1"]
u = [2 ** (x + (1 if j >= K else 0)) for j, x in enumerate(t)]
d, _ = bareiss_solve([[u[i + j] for j in range(K)] for i in range(K)])
print(f"  mutant ring S^n = 2^(P+1) on the 187 word: 1015513 divides the norm: {strip6(d) % 1015513 == 0}")
