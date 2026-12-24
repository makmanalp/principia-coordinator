"""Independent replay of one row of the scan (stdlib, exact integers; imports neither engine.py nor worlds.py).

usage: python3 -I replay.py D U ARM X Z LU LD MU MD TU TD [UMAX]
  D     world 3x+D (D prime to 6; negative allowed)
  U     the door left(U); ARM = B or A: which arm is the rejected point y (B: y = 2^63 U - 5D, A: y = 2^40 U - D)
  X Z   claimed corner; LU .. TD claimed budgets (low-up, low-down, middle-up, middle-down, top-up, top-down)
The door model is the one of work/d202-s46 (Dingus202): doors left/turn/right for u <= UMAX with offsets scaled by D,
primary keys 8*left, 8*turn, 36864*factor*right, secondary proxy keys 8*left, 8*turn, 9*right.
E = orbit relation + every door before left(U) in the primary order + doors in secondary order up to (not including)
the first one that joins the two arms.  Rules on E-classes, universe = integers prime to D:
  up(x): 9x -> 27x licensed for odd x <= X-1;  down(z): 27z -> 9z for odd z <= Z-1;
  six rules for c = 3D mod 4, index v = (9c+D)/4, zone = min(v_3(c), 2): up c -> 3c, down 3c -> c, licensed for v < budget.
Checks: corner; budgets avoiding and coordinatewise maximal; forward set of {1, a}; backward set of y; m, mu;
m = least integer outside the forward set; m = least reverse core; entry lemma witness; and a negative control:
delete every licensed rule instance entering the class of y from outside it; then m must equal mu.
"""
import math
import sys

D, U = int(sys.argv[1]), int(sys.argv[2])
ARM = sys.argv[3]
X, Z = int(sys.argv[4]), int(sys.argv[5])
T = dict(zip([(0, True), (0, False), (1, True), (1, False), (2, True), (2, False)], map(int, sys.argv[6:12])))
UMAX = int(sys.argv[12]) if len(sys.argv) > 12 else 1200
RANGE = 2 * max(max(T.values()), 27 * max(X, Z), 4000)
memo: dict[int, int] = {}


def orbit_class(n: int) -> int:
    path, seen, x = [], set(), n
    while x not in memo and x not in seen:
        seen.add(x)
        path.append(x)
        x = x // 2 if x % 2 == 0 else (3 * x + D) // 2
    lab = memo[x] if x in memo else min(path[path.index(x):])
    for p in path:
        if p < 10**7:
            memo[p] = lab
    return lab


class Part:
    def __init__(self) -> None:
        self.p: dict[int, int] = {}

    def find(self, a: int) -> int:
        while self.p.get(a, a) != a:
            a = self.p[a]
        return a

    def join(self, a: int, b: int) -> None:
        a, b = self.find(a), self.find(b)
        if a != b:
            self.p[max(a, b)] = min(a, b)

    def copy(self) -> "Part":
        q = Part()
        q.p = dict(self.p)
        return q


def left(u: int) -> int:
    return 7570 + 294912 * (2**65 * u - 7)


def right(u: int) -> int:
    return 7570 + 294912 * (2**65 * u - 3)


def turn(u: int) -> int:
    return 7570 + 294912 * (2**63 * 9 * u - 7)


def factor(u: int) -> int:
    if u % 3 == 0:
        return 257
    for k in range(11, 3, -1):
        if u % 2**k == 0:
            return 2 ** (19 - k) + 1
    return 65537


def A(u: int) -> int:
    return 2**40 * u - D


def B(u: int) -> int:
    return 2**63 * u - 5 * D


def C(u: int) -> int:
    return 2**67 * u - 17 * D


doors = []
for u in range(1, UMAX + 1):
    doors.append((8 * left(u), 8 * left(u), orbit_class(B(u)), orbit_class(A(u))))
    if 9 * u < 4 * UMAX:
        doors.append((8 * turn(u), 8 * turn(u), orbit_class(B(2 * u)), orbit_class(A(u))))
    if 4608 * factor(u) * u <= UMAX * 40000:
        doors.append((36864 * factor(u) * right(u), 9 * right(u), orbit_class(C(u)), orbit_class(B(u))))
key = 8 * left(U)
cb, ca = orbit_class(B(U)), orbit_class(A(U))
P = Part()
for t, _, p, q in doors:
    if t < key:
        P.join(p, q)
assert P.find(cb) != P.find(ca), "the door is not active in the primary order"
for _, _, p, q in sorted(doors, key=lambda e: (e[1], e[0])):
    Q = P.copy()
    Q.join(p, q)
    if Q.find(cb) == Q.find(ca):
        break
    P = Q


def E(n: int) -> int:
    return P.find(orbit_class(n))


def ok(n: int) -> bool:
    return math.gcd(n, D) == 1


def zone(c: int) -> int:
    return 0 if c % 3 else (1 if c % 9 else 2)


def edges(kx: int, kz: int, t: dict[tuple[int, bool], int]) -> set[tuple[int, int]]:
    e = set()
    for x in range(1, max(kx, kz) + 1, 2):
        if ok(x) and x <= kx:
            e.add((E(9 * x), E(27 * x)))
        if ok(x) and x <= kz:
            e.add((E(27 * x), E(9 * x)))
    top = max(t.values())
    c = 1
    while (9 * c + D) // 4 < top:
        if c % 4 == (3 * D) % 4 and ok(c):
            v = (9 * c + D) // 4
            if v < t[(zone(c), True)]:
                e.add((E(c), E(3 * c)))
            if v < t[(zone(c), False)]:
                e.add((E(3 * c), E(c)))
        c += 1
    return {(p, q) for p, q in e if p != q}


def fwd(start: set[int], e: set[tuple[int, int]]) -> set[int]:
    r = set(start)
    while True:
        new = {q for p, q in e if p in r} - r
        if not new:
            return r
        r |= new


def bwd(target: int, e: set[tuple[int, int]]) -> set[int]:
    return fwd({target}, {(q, p) for p, q in e})


y, a = (E(B(U)), E(A(U))) if ARM == "B" else (E(A(U)), E(B(U)))
seed = {E(1), a}
least: dict[int, int] = {}
for n in range(1, 200000):
    if ok(n):
        least.setdefault(E(n), n)
bad: list[str] = []
zero = {s: 0 for s in T}
# corner
for (kx, kz), want in (((X - 1, Z - 1), False), ((X, Z - 1), True), ((X - 1, Z), True)):
    if (y in fwd(seed, edges(kx, kz, zero))) != want:
        bad.append(f"corner at {(kx, kz)}")
i = min(X, Z)
if not (y in fwd(seed, edges(i, i, zero)) and y not in fwd(seed, edges(i - 1, i - 1, zero))):
    bad.append("diagonal")
# budgets
G = edges(X - 1, Z - 1, T)
F, R = fwd(seed, G), bwd(y, G)
if y in F:
    bad.append("budgets do not avoid y")
for (zn, up), v in T.items():
    if (4 * v - D) % 9:
        bad.append(f"slot {(zn, up)}: {v} is not an index")
        continue
    c = (4 * v - D) // 9
    if c % 4 != (3 * D) % 4 or zone(c) != zn or not ok(c):
        bad.append(f"slot {(zn, up)}: index {v} is not in its zone")
    s, t_ = (E(c), E(3 * c)) if up else (E(3 * c), E(c))
    if not (s in F and t_ in R):
        bad.append(f"slot {(zn, up)}: the instance at {v} is not a gap, budget not maximal")
m = min(least[c] for c in R)
mu = least[y]
first_out = min(n for n in range(1, 200000) if ok(n) and E(n) not in F)
core = min((4 * T[(zn, False)] - D) // 9 for zn in (0, 1, 2))
if first_out != m:
    bad.append(f"least integer outside the forward set is {first_out}, not m")
if core != m:
    bad.append(f"least reverse core is {core}, not m")
if E(3 * m) not in F:
    bad.append("3m is not in the forward set")
if not (X <= 203 * m and Z <= 769 * m):
    bad.append("price bounds x <= 203 m, z <= 769 m")
wit = [27 * k for k in range(1, i + 1, 2) if ok(k) and E(27 * k) == y and E(9 * k) != y]
wit += [9 * k for k in range(1, i + 1, 2) if ok(k) and E(9 * k) == y and E(27 * k) != y]
if not (wit and mu <= min(wit) <= 27 * i):
    bad.append("entry lemma")
print(f"world 3x{D:+d} left({U}) y = {ARM}-arm: E-classes {len(least)}  corner ({X},{Z})")
print(f"  forward set of the seed (class minima): {sorted(least[c] for c in F)}")
print(f"  backward set of y (class minima): {sorted(least[c] for c in R)}   m = {m}  mu = {mu}  entry witness {min(wit) if wit else None}"
      f" <= 27 min(x,z) = {27 * i}")
# licensed instances entering the class of y from the class of m
cm = E(m)
fired = [("up", x) for x in range(1, X, 2) if ok(x) and (E(9 * x), E(27 * x)) == (cm, y)]
fired += [("down", x) for x in range(1, Z, 2) if ok(x) and (E(27 * x), E(9 * x)) == (cm, y)]
c = 1
while (9 * c + D) // 4 < max(T.values()):
    if c % 4 == (3 * D) % 4 and ok(c):
        v = (9 * c + D) // 4
        if v < T[(zone(c), True)] and (E(c), E(3 * c)) == (cm, y):
            fired.append((f"six zone {zone(c)} up c={c}", v))
        if v < T[(zone(c), False)] and (E(3 * c), E(c)) == (cm, y):
            fired.append((f"six zone {zone(c)} down c={c}", v))
    c += 1
print(f"  licensed instances from the class of m directly into the class of y: {fired[:8]}{' ...' if len(fired) > 8 else ''} ({len(fired)})")
R2 = bwd(y, {(p, q) for p, q in G if q != y})
m2 = min(least[c] for c in R2)
ctl = R2 == {y} and m2 == mu
print(f"  negative control (all licensed entries into the class of y deleted): least omission {m2} -> {'OK' if ctl else 'FAILED'}")
print(f"  violations: {len(bad)} {bad}")
sys.exit(1 if bad or not ctl else 0)
