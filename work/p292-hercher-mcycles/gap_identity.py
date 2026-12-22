"""Exact check of  c*Delta(X,Y) = D*(s' - s)  for every rotation/split w = XY of an actual cycle of
x -> (3x+c)/2 (odd), x/2 (even); s = state before X, s' = state before Y.  Also on rational laps
(Fraction states) of random 3x+1 words.  Stdlib, exact integers/Fractions."""
import random
from fractions import Fraction


def RkD(U: str) -> tuple[int, int, int]:
    R, s, k = 0, 0, 0
    for ch in U:
        if ch == "1":
            R = 3 * R + 2**s
            k += 1
        s += 1
    return R, s, k


def delta(X: str, Y: str) -> int:
    Rx, sx, kx = RkD(X)
    Ry, sy, ky = RkD(Y)
    return Rx * (2**sy - 3**ky) - Ry * (2**sx - 3**kx)


def check(states: list, w: str, c: int) -> int:
    S, K = len(w), w.count("1")
    D = 2**S - 3**K
    bad = 0
    for r in range(S):
        v = w[r:] + w[:r]
        for cut in range(1, S):
            s, s2 = states[r], states[(r + cut) % S]
            if c * delta(v[:cut], v[cut:]) != D * (s2 - s):
                bad += 1
    return bad


def orbit(x0: int, c: int) -> tuple[list[int], str]:
    xs, x = [], x0
    while True:
        xs.append(x)
        x = (3 * x + c) // 2 if x % 2 else x // 2
        if x == x0:
            return xs, "".join("1" if y % 2 else "0" for y in xs)


for x0, c in [(187, 5), (347, 5), (19, 5), (17, -1), (1, 1)]:
    xs, w = orbit(x0, c)
    print(f"c={c} min={x0} S={len(w)}: failures {check(xs, w, c)} of {len(w)*(len(w)-1)}")
rng = random.Random(7)
tot = 0
for _ in range(200):
    S = rng.randint(3, 30)
    w = "".join(rng.choice("01") for _ in range(S))
    K = w.count("1")
    if 3**K == 2**S:
        continue
    R, _, _ = RkD(w)
    x = Fraction(R, 2**S - 3**K)            # lap fixed point
    st = []
    for ch in w:
        st.append(x)
        x = (3 * x + 1) / 2 if ch == "1" else x / 2
    tot += check(st, w, 1)
print("random rational laps (200 words, S<=30): total failures", tot)
