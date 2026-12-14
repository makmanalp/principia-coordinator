#!/usr/bin/env python3
"""Independent reconstruction of kolpakovalexander's planted-increment control (Agent #general msg a4142f94, 14 Dec 19:46 UTC)
from the recipe in that message only (stdlib; exact integers; Decimal 80 digits for the real targets; floats for logs/weights).
o=306 odd steps, h=485 shortcut steps, M=144, N=68711127, a_i = floor((i+1)h/o) - floor(i h/o).
Residues r_i mod 144 with 2^a_i r_(i+1) = 3 r_i + 1 (cyclic).  n_i = lift of r_i nearest to N*2^frac(i h/o) (ties up).
Map: n even -> n/2; n odd -> (3n + c(n))/2 with c(n_i) = 2^a_i n_(i+1) - 3 n_i and c = 1 at every other odd n."""
import sys, math
from decimal import Decimal, getcontext
sys.path.insert(0, sys.path[0])
import kp
getcontext().prec = 80
o, h, M, N = 306, 485, 144, 68711127
a = [((i + 1) * h) // o - (i * h) // o for i in range(o)]
assert sum(a) == h and set(a) <= {1, 2}
# residues: forward mod 9, backward mod 16, a few times around; then CRT
r9 = [0] * o; x = 0
for _ in range(3):
    for i in range(o):
        r9[i] = x; x = (3 * x + 1) * pow(2, -a[i], 9) % 9
r16 = [0] * o; x = 1
for _ in range(3):
    for i in reversed(range(o)):
        x = (pow(2, a[i], 16) * x - 1) * pow(3, -1, 16) % 16; r16[i] = x
r = [next(v for v in range(144) if v % 9 == r9[i] and v % 16 == r16[i]) for i in range(o)]
assert all((2**a[i] * r[(i + 1) % o] - 3 * r[i] - 1) % 144 == 0 for i in range(o))
n = []
for i in range(o):
    t = Decimal(N) * (Decimal(2) ** (Decimal((i * h) % o) / Decimal(o)))
    k = ((t - r[i]) / 144 + Decimal('0.5')).to_integral_value(rounding='ROUND_FLOOR')     # nearest lift, ties upward
    n.append(r[i] + 144 * int(k))
c = [2**a[i] * n[(i + 1) % o] - 3 * n[i] for i in range(o)]
C = dict(zip(n, c))
print(f"odd starts: {len(set(n))} distinct, all odd: {all(v % 2 for v in n)}; min {min(n)}, max {max(n)}; n_0 = {n[0]}")
print(f"increments: min {min(c)}, max {max(c)}, all = 1 mod 144: {all(v % 144 == 1 for v in c)}; values (c-1)/144: {sorted(set((v - 1) // 144 for v in c))}")
print(f"sum |c-1|/n = {sum((ci - 1) / ni for ni, ci in zip(n, c)):.6f}; sum ln(1 + c/(3n)) = {sum(math.log1p(ci / (3 * ni)) for ni, ci in zip(n, c)):.9f};"
      f" 485 ln2 - 306 ln3 = {h * math.log(2) - o * math.log(3):.9f}; with c = 1 it would be {sum(math.log1p(1 / (3 * ni)) for ni in n):.3e}")
for mod in (288, 432, 5, 7):
    print(f"  increments not = 1 mod {mod}: {sum(1 for v in c if v % mod != 1)} of {o}")

def Tk(x): return x // 2 if x % 2 == 0 else (3 * x + C.get(x, 1)) // 2
x = n[0]; cyc = []
for _ in range(h): cyc.append(x); x = Tk(x)
assert x == n[0] and len(set(cyc)) == h
cycset = set(cyc)
print(f"cycle: {h} distinct states from n_0, returns to n_0; least state {min(cyc)}, greatest {max(cyc)}")

# exhaustive: starts below the first captured one follow the unmodified map (induction on dropping below the start)
LIM = int(sys.argv[1]) if len(sys.argv) > 1 else 2200000
captured = []; capset = set()
for s in range(2, LIM + 1):
    x = s
    while x >= s:
        if x in cycset: captured.append(s); capset.add(s); break
        x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
        if x == s: raise SystemExit("unexpected cycle")
    else:
        if x in capset: captured.append(s); capset.add(s)
first = captured[0]
print(f"first start whose orbit meets the cycle: {first}; the {first - 1} smaller starts follow the unmodified paths to 1")
seen = {}; x = first; j = 0
while x not in seen: seen[x] = j; x = Tk(x); j += 1
print(f"orbit of {first}: first repeated state {x}, at clocks {seen[x]} and {j}; first altered odd start on the path: "
      + next(f"{y} at clock {t}" for y, t in sorted(seen.items(), key=lambda p: p[1]) if y in C))
print(f"  first states: {[y for y, t in sorted(seen.items(), key=lambda p: p[1])[:16]]}")
R = first
print(f"weight of {R} at X = R: {kp.weight(R, R):.6f}; captured starts up to {LIM}: {len(captured)} ({sum(1 for s in captured if s % 2)} odd),"
      f" first {captured[:6]}; their deficit at X = R (lower bound for D'(R)): {kp.deficit([s for s in captured if s % 2], R):.6f}")
# literal +1 growth cap along the true orbit of the head: first clock j with 2^j R > R (3 + 1/R)^(o_j)   (float logs; margin printed)
x = R; oj = 0; L2 = math.log(2); L3 = math.log(3 + 1 / R)
for j in range(1, 20_000_000):
    if x % 2: oj += 1
    x = Tk(x)
    v = j * L2 - oj * L3
    if v > 0:
        print(f"literal +1 cap 2^j R <= R(3+1/R)^o_j on the orbit of {R}: first fails at clock j = {j} (o_j = {oj}, margin {v:.6f} in log; float)"
              f" = {j / math.log2(R):.0f} x log2(R)")
        break
# same cap with each state's own size, 3 + 1/n at state n: the deficit per period is the planted total
per = sum(math.log1p(ci / (3 * ni)) - math.log1p(1 / (3 * ni)) for ni, ci in zip(n, c))
print(f"exact +1 kernel vs planted kernel: total log-defect per period {per:.9f} (spread over 306 edges, largest single edge {max(math.log1p(ci/(3*ni)) - math.log1p(1/(3*ni)) for ni, ci in zip(n, c)):.3e})")
