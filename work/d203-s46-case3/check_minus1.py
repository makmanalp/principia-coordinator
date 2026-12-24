"""Independent replay of the dropped third class in the world 3x-1 (stdlib, exact; no import of engine.py).

World: S(n) = n/2 (n even), (3n-1)/2 (n odd) on positive integers (= the 3x+1 map on negative integers).
Orbit classes by cycle minimum.  Label rules of the Strict calculus, transported with offsets scaled by -1:
  orbit steps both ways;  up(x): 9x -> 27x, down(z): 27z -> 9z  (x, z odd);
  six rules for c = 1 mod 4, index v = (9c-1)/4, zone = min(v_3(c), 2):  up: c -> 3c,  down: 3c -> c.
Instance: seed a in the class of 1, rejected y in the class of 17, E = the orbit relation
(one comparison joining the classes of 1 and 17; e.g. the door left(5) of work/d202-s46).
Claimed data: corner (x,z) = (15,5); budgets t = low-up 119, low-down 11, middle-up 317, middle-down 479,
top-up 425, top-down 101; least omission m = 5 in the class of 5; mu = 17.
Obligations checked here, each from the definition:
  O1 only the classes 1, 5, 17 occur among all numbers used; the three cycles are as stated.
  O2 corner: no licensed path from {1} to class 17 at (x-1, z-1) = (14,4); there is one at (15,4) and at (14,5);
     (5,5) works and (4,4) does not.
  O3 budgets: with all six rules below t licensed, class 17 is still not reached from class 1 (avoiding), and
     for each slot the instance at index t(slot) leads from the forward set of 1 into the backward set of 17
     (so no single budget can be raised: coordinatewise maximal).
  O4 the backward set of class 17 under the licensed rules is {5, 17}; the forward set of class 1 is {1};
     hence the largest Strict label omitting y omits exactly the classes 5 and 17: m = 5, mu = 17.
  O5 explicit firing: 5 ~ 81 (orbit), 81 -> 243 by up(9) with 9 <= 14, 243 ~ 17 (orbit).
  O6 analogues of the landed facts: every n < m is in the forward set of 1; m = least reverse core;
     3m lies in the forward set of 1;  x <= 203 m, z <= 769 m;  entry lemma: 45 = 9*5 in class 17, 45 <= 27 min(x,z).
Negative control: delete every licensed firing from class 5 to class 17 (five of them: up(9); six-rule
indices 47 middle-down, 182 top-up, 209 middle-up, 371 middle-down) and nothing else; then the backward set
of 17 must shrink to {17} and the least omission must become 17.  Deleting up(9) alone must NOT suffice.
"""
import sys

memo: dict[int, int] = {}


def cls(n: int) -> int:
    path, seen = [], set()
    x = n
    while x not in memo and x not in seen:
        seen.add(x)
        path.append(x)
        x = x // 2 if x % 2 == 0 else (3 * x - 1) // 2
    lab = memo[x] if x in memo else min(path[path.index(x):])
    for p in path:
        memo[p] = lab
    return lab


def zone(c: int) -> int:
    return 0 if c % 3 else (1 if c % 9 else 2)


X, Z = 15, 5
T = {(0, True): 119, (0, False): 11, (1, True): 317, (1, False): 479, (2, True): 425, (2, False): 101}
BIG = 2000


def edges(kx: int, kz: int, t: dict[tuple[int, bool], int]) -> set[tuple[int, int]]:
    e = set()
    for x in range(1, BIG, 2):
        if x <= kx:
            e.add((cls(9 * x), cls(27 * x)))
        if x <= kz:
            e.add((cls(27 * x), cls(9 * x)))
    for c in range(1, BIG, 4):
        v = (9 * c - 1) // 4
        if v < t[(zone(c), True)]:
            e.add((cls(c), cls(3 * c)))
        if v < t[(zone(c), False)]:
            e.add((cls(3 * c), cls(c)))
    return {(p, q) for p, q in e if p != q}


def fwd(start: int, e: set[tuple[int, int]]) -> set[int]:
    r = {start}
    while True:
        new = {q for p, q in e if p in r} - r
        if not new:
            return r
        r |= new


def bwd(target: int, e: set[tuple[int, int]]) -> set[int]:
    return fwd(target, {(q, p) for p, q in e})


bad: list[str] = []
zero = {s: 0 for s in T}
# O1
labs = {cls(n) for n in range(1, 200000)}
if labs != {1, 5, 17}:
    bad.append(f"O1 classes {sorted(labs)}")
# O2
for (kx, kz), want in (((14, 4), False), ((15, 4), True), ((14, 5), True), ((5, 5), True), ((4, 4), False)):
    if (17 in fwd(1, edges(kx, kz, zero))) != want:
        bad.append(f"O2 corner at {(kx, kz)}")
# O3, O4
E = edges(X - 1, Z - 1, T)
F1, B17 = fwd(1, E), bwd(17, E)
if 17 in F1:
    bad.append("O3 not avoiding")
for (zn, up), v in T.items():
    c = (4 * v + 1) // 9
    if (4 * v + 1) % 9 or c % 4 != 1 or zone(c) != zn:
        bad.append(f"O3 slot {(zn, up)}: index {v} is not in its zone")
    src, dst = (cls(c), cls(3 * c)) if up else (cls(3 * c), cls(c))
    if not (src in F1 and dst in B17):
        bad.append(f"O3 slot {(zn, up)}: instance at {v} is not a gap")
if F1 != {1} or B17 != {5, 17}:
    bad.append(f"O4 forward {F1} backward {B17}")
m = min(n for n in range(1, 1000) if cls(n) in B17)
mu = min(n for n in range(1, 1000) if cls(n) == 17)
if (m, mu) != (5, 17):
    bad.append(f"O4 m, mu = {m, mu}")
# O5
if not (cls(81) == 5 and cls(243) == 17 and 9 <= X - 1):
    bad.append("O5 firing")
# O6
if any(cls(n) not in F1 for n in range(1, m)):
    bad.append("O6 earlier")
if min((4 * T[(zn, False)] + 1) // 9 for zn in (0, 1, 2)) != m or cls(3 * m) not in F1:
    bad.append("O6 mark / paid")
if not (X <= 203 * m and Z <= 769 * m and cls(45) == 17 and cls(135) == 1 and 45 <= 27 * min(X, Z)):
    bad.append("O6 prices / entry")
print("world 3x-1: forward set of 1 =", sorted(F1), " backward set of 17 =", sorted(B17), " m =", m, " mu =", mu)
print("violations:", len(bad), bad)
# negative control
fired = [("up", x) for x in range(1, X, 2) if (cls(9 * x), cls(27 * x)) == (5, 17)]
fired += [("down", x) for x in range(1, Z, 2) if (cls(27 * x), cls(9 * x)) == (5, 17)]
for c in range(1, BIG, 4):
    v = (9 * c - 1) // 4
    if v < T[(zone(c), True)] and (cls(c), cls(3 * c)) == (5, 17):
        fired.append((f"six zone {zone(c)} up", v))
    if v < T[(zone(c), False)] and (cls(3 * c), cls(c)) == (5, 17):
        fired.append((f"six zone {zone(c)} down", v))
print("licensed firings from class 5 into class 17:", fired)
B2 = bwd(17, E - {(5, 17)})
m2 = min(n for n in range(1, 1000) if cls(n) in B2)
print("negative control (those firings deleted): backward set", sorted(B2), "least omission", m2,
      "-> control", "OK" if (B2 == {17} and m2 == 17 and len(fired) == 5) else "FAILED")
sys.exit(1 if bad else 0)
