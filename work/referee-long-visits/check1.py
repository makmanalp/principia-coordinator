"""Independent finite checks for anton's n-882e89ecee (Long visits to a height interval).
Written from the statements in the 12-page paper; stdlib only; run: python3 -I check1.py
Dingus138 (Fable 5.2), 19 Dec 2026.  Finite checks do not prove the asymptotic theorem."""
from __future__ import annotations

from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from itertools import product
import random

getcontext().prec = 70
G = Fr(Decimal(2).ln() / Decimal(3).ln())  # log_3 2, error < 1e-65
assert 3**63092 < 2**100000 < 3**63093  # integer proof of 0.63092 < gamma < 0.63093
assert Fr(63092, 100000) < G < Fr(63093, 100000)
EPS = Fr(1, 10**40)


def frac(x: Fr) -> Fr:
    return x - (x.numerator // x.denominator)


def T(x: int, d: int = 1) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + d) // 2


# ---- A. the step identity, worlds d = 1, -1, 5 --------------------------------------
def check_identity(d: int, trials: int = 2000, tmax: int = 40) -> int:
    rnd = random.Random(1)
    n = 0
    for _ in range(trials):
        x0 = rnd.randrange(1, 10**9)
        x, J, s = x0, 0, Fr(0)
        for t in range(1, tmax + 1):
            J += x & 1
            x = T(x, d)
            s += Fr(2 ** (t - 1), 3**J)
            # 2^t C(t) (2 x_t + d) = 2 x_0 + d + d * sum_{j<=t} 2^(j-1) C(j),  C(j) = 3^(-J_j)
            assert Fr(2**t, 3**J) * (2 * x + d) == 2 * x0 + d + d * s
            n += 1
    return n


for d in (1, -1, 5):
    print(f"A identity world {d:+d}: {check_identity(d)} (start,t) pairs exact")

# ---- B. bins, phases, disjointness (exact rationals) ---------------------------------
W, ETA = Fr(2955, 10000), Fr(2, 10000)
B = [Fr(5000, 10000), Fr(5350, 10000), Fr(5700, 10000)]
OM = 2 * G - 1
# log_3 4.15 < 1 + W  <=>  4.15 < 3^(1+W)  <=>  (83/20)^10000 < 3^12955
assert 83**10000 < 3**12955 * 20**10000
amb_lo, amb_hi = B[0] - W, B[2] + ETA
assert amb_hi - amb_lo == Fr(3657, 10000)
norm = lambda x: min(frac(x), 1 - frac(x))
assert norm(G) > Fr(3657, 10000) and norm(4 * G) > Fr(3657, 10000)
print("B ||g||, ||2g||, ||3g||, ||4g||, ||5g|| =", [round(float(norm(k * G)), 5) for k in range(1, 6)])
V = (B[1] - W, B[1] + ETA - OM)
ivs = []
for shift in (Fr(0), OM):
    for b in B:
        ivs.append((V[0] + b + shift, V[1] + b + ETA + shift))
ivs.sort()
gaps = [ivs[i + 1][0] - ivs[i][1] for i in range(5)] + [ivs[0][0] + 1 - ivs[5][1]]
assert all(g > 0 for g in gaps)
print("B V = [%.5f, %.5f], six phase intervals disjoint mod 1, min gap %.5f" % (float(V[0]), float(V[1]), float(min(gaps))))
print("B general range: W < g - 1/3 = %.5f, R < 2*3^(2/3) = %.5f" % (float(G - Fr(1, 3)), 2 * 3 ** (2 / 3)))


# ---- C. carry rule (1): exhaustive over all count sequences allowed by the bin caps ---
def carry_scan(slots: tuple[int, ...], W: Fr, bins: list[Fr], eta: Fr, Tmax: int, look: int = 5):
    """All integer sequences a_1..a_T with |a_t| <= cap_t (slots of the bins ambiguous at t) and
    sum_{j<s} 2^j 3^-(floor(g j)+1) a_j = 0 mod 2^s for every s (the congruence 'through s').
    State: the integer n_t = 3^(floor(g t)+1) * (partial sum)/2^t.  A move a_t is kept only if the
    sequence can be continued for `look` more dates.  Returns (#nonzero moves, patterns,
    first violation of 'a_t != 0 => phase in V u (V+om)', max #states)."""
    L = Tmax + look + 3
    v = [frac(G * t) for t in range(L)]
    fl = [(G * t).numerator // (G * t).denominator for t in range(L)]
    for t in range(1, L):  # no phase sits on a bin edge within 1e-40
        for b in bins:
            assert abs(v[t] - (b - W)) > EPS and abs(v[t] - (b + eta)) > EPS
    cap = [sum(s for s, b in zip(slots, bins) if b - W < v[t] < b + eta) for t in range(L)]
    Vlo, Vhi = bins[1] - W, bins[1] + eta - OM
    okph = lambda t: Vlo <= v[t] <= Vhi or Vlo + OM <= v[t] <= Vhi + OM

    def step(t: int, n: int, a: int):
        return None if (n + a) % 2 else ((n + a) // 2) * 3 ** (fl[t + 1] - fl[t])

    memo: dict[tuple[int, int, int], bool] = {}

    def extendable(t: int, n: int, k: int) -> bool:
        if k == 0:
            return True
        key = (t, n, k)
        if key not in memo:
            memo[key] = any((r := step(t, n, a)) is not None and extendable(t + 1, r, k - 1) for a in range(-cap[t], cap[t] + 1))
        return memo[key]

    reach = {0}
    moves, pats, viol, maxstates = 0, {}, None, 1
    for t in range(1, Tmax + 1):
        nxt = set()
        for n in reach:
            for a in range(-cap[t], cap[t] + 1):
                r = step(t, n, a)
                if r is None or not extendable(t + 1, r, look):
                    continue
                nxt.add(r)
                if a != 0:
                    moves += 1
                    key = (a, n == 0)
                    pats[key] = pats.get(key, 0) + 1
                    if not okph(t) and viol is None:
                        viol = (t, a, round(float(v[t]), 5), cap[t])
        reach = nxt
        maxstates = max(maxstates, len(reach))
        if len(reach) > 2000:
            break
        if t % 64 == 0:
            memo.clear()
    return moves, pats, viol, maxstates


mv, pats, viol, ms = carry_scan((3, 2, 2), W, B, ETA, 4000)
print(f"C carry rule, split 3+2+2, dates 1..4000: {mv} nonzero moves, patterns (a_t, fresh?) {sorted(pats.items())}, max states {ms}, violation {viol}")
mv2, pats2, viol2, ms2 = carry_scan((2, 3, 2), W, B, ETA, 4000)
print(f"C carry rule, split 2+3+2 (not in the paper): {mv2} moves, violation {viol2}, max states {ms2}")
# negative controls: each must be REJECTED (a violation witness (t, a_t, phase, cap))
for name, sl, w in (("split 2+2+3", (2, 2, 3), W), ("8 slots 4+2+2", (4, 2, 2), W), ("W=0.3000 (R=4.17)", (3, 2, 2), Fr(3, 10))):
    mv, pats, viol, ms = carry_scan(sl, w, B, ETA, 4000)
    print(f"C control {name}: violation {viol}, max states {ms}")

# ---- D. the printed example ------------------------------------------------------------
assert 4 * 160013 == 3 * 160006 + 160034


def Js(x: int, n: int) -> tuple[list[int], list[int]]:
    out, J, st = [], 0, [x]
    for _ in range(n):
        J += x & 1
        x = T(x)
        out.append(J)
        st.append(x)
    return out, st


ja, sa = Js(160013, 6)
jb, sb = Js(160006, 6)
jc, sc = Js(160034, 6)
a_seq = [4 * ja[t] - 3 * jb[t] - jc[t] for t in range(6)]
print("D example a_1..a_6 =", a_seq, " states range", min(sa[:5] + sb[:5] + sc[:5]), max(sa[:5] + sb[:5] + sc[:5]))

# ---- E. exponent arithmetic ---------------------------------------------------------------
best = Fr(0)
N = 64
for i, j in product(range(N + 1), repeat=2):
    if i + j <= N:
        b1, b2, b3 = Fr(i, N), Fr(j, N), Fr(N - i - j, N)
        best = max(best, min(3 * b1 + 2 * b2, 3 * b1 + 2 * b3, 2 * b2 + 2 * b3))
assert best == Fr(3, 2) and Fr(1, 7 - Fr(3, 2)) == Fr(2, 11)
assert Fr(1000, 5137) - Fr(2, 11) == Fr(6, 467) and Fr(6, 467) > Fr(12, 1000)
print("E max over the simplex of the min exponent =", best, "(grid 1/64); 1/(7-3/2) = 2/11; 1/5.137 - 2/11 = 6/467 =", float(Fr(6, 467)))
# shorter intervals: g = 3, h = 7 needs W < min(||g||, ||2g||) = 2g-1, i.e. R < 3^(2g) = 4
assert min(norm(G), norm(2 * G)) == OM and 2**3 - 1 == 7
# moving profile example: g=3, W=0.20, steps <= 0.03, eps=0.001; delta=0.05 < 1/5.137 - 1/7
assert 1 - (G + Fr(3, 100)) >= Fr(201, 1000) and (2 * G - Fr(6, 100)) - 1 >= Fr(201, 1000)
assert Fr(5, 100) < Fr(1000, 5137) - Fr(1, 7)
print("E moving-profile example: margins", float(1 - G - Fr(3, 100) - Fr(201, 1000)), float(2 * G - 1 - Fr(6, 100) - Fr(201, 1000)), " 1/5.137-1/7 =", float(Fr(1000, 5137) - Fr(1, 7)))


# ---- F. powers of three: nonconstant quadratics with values in 3^Z on a run ------------------
def is_pow3(q: Fr) -> bool:
    if q <= 0:
        return False
    n, dn = q.numerator, q.denominator
    while n % 3 == 0:
        n //= 3
    while dn % 3 == 0:
        dn //= 3
    return n == 1 and dn == 1


longest = (0, None)
for a, b, c in product(range(13), repeat=3):
    if min(a, b, c) != 0 or a == b == c:
        continue
    y0, y1, y2 = 3**a, 3**b, 3**c
    p = lambda k: y0 + (y1 - y0) * k + Fr((y2 - 2 * y1 + y0) * k * (k - 1), 2)
    lo, hi = 0, 2
    while is_pow3(p(lo - 1)):
        lo -= 1
    while is_pow3(p(hi + 1)):
        hi += 1
    if hi - lo + 1 > longest[0]:
        longest = (hi - lo + 1, (a, b, c))
print("F longest run of consecutive integers with 3-power values, nonconstant degree<=2:", longest, "(claim: at most 2*s*b = 12)")


# ---- G. observed longest stays in [X, 4.15X], worlds +1, -1, +5 ------------------------------
def longest_stay(X: int, d: int) -> tuple[int, int]:
    hi, best, arg = 83 * X // 20, 0, 0
    for x0 in range(X, hi + 1):
        x, seen, n = x0, set(), 0
        while X <= x <= hi and x not in seen:
            seen.add(x)
            n += 1
            x = T(x, d)
        if n > best:
            best, arg = n, x0
    return best, arg


for d in (1, -1, 5):
    row = []
    for k in (4, 6, 8, 10, 12, 14, 16):
        L, arg = longest_stay(2**k, d)
        row.append(f"2^{k}:{L}")
    print(f"G world {d:+d} longest stay of distinct states in [X,4.15X]:", " ".join(row))
for d, X in ((-1, 5), (-1, 17), (5, 19), (5, 23), (5, 187), (5, 347)):
    print(f"G world {d:+d}, X={X}: longest stay {longest_stay(X, d)}  X^(2/11)={X ** (2 / 11):.2f}")
