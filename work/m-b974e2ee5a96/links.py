# m-coordinates: g(m) = 3m/2 (m even), (m+1)/2 (m odd); g conjugates T by m = n+1.  Forward(u): R(4u) => R(64u) for g.
# Link u -> v: some L = g^i(4u) lies on the lower orbit segment {4v,6v,9v} of v and some U = g^j(64u) on the upper
# segment {64v (3/2)^s, s<=6}; then Forward(v) <=> Forward(u) (both arms share orbits).
from fractions import Fraction
import sys
N = int(sys.argv[1])
def g(m): return 3 * m // 2 if m % 2 == 0 else (m + 1) // 2
def orbit(m, cap=2000):
    o = [m]
    while m not in (2, 3) and len(o) < cap:
        m = g(m); o.append(m)
    return o
def core(u):  # canonical rep of the trivial family 2^a 3^b q with a+b fixed
    a = 0
    while u % 3 == 0: u //= 3; a += 1
    return u << a          # the 3-free member
stats = {"none": 0, "down": 0, "uponly": 0}; ex = []
for u in range(1, N + 1):
    if u % 3 == 0: continue
    Lo = orbit(4 * u); Up = orbit(64 * u); Upset = {m: j for j, m in enumerate(Up)}
    best = None
    for i, L in enumerate(Lo):
        if L <= 3: break
        for sp in range(3):          # L = 4v (3/2)^sp
            num = L * 2**sp; den = 4 * 3**sp
            if num % den: continue
            v = num // den
            if sp < 2 and (4 * v * 3**sp) % (2**sp) : continue
            if v == 0 or core(v) == u: continue
            # lower segment valid: 4v,6v,9v always on v's lower orbit (4v even, 6v even)
            for s in range(7):       # upper 64 v (3/2)^s always on v's upper orbit
                Uv = 64 * v * 3**s // 2**s
                if Uv in Upset:
                    c = core(v)
                    if best is None or c < best[0]: best = (c, i, Upset[Uv], sp, s)
    if best is None: stats["none"] += 1
    elif best[0] < u:
        stats["down"] += 1
        if len(ex) < 12: ex.append((u,) + best)
    else: stats["uponly"] += 1
print(N, stats); print("examples (u, v_core, i, j, sp, s):", ex)
