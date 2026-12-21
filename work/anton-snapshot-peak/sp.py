"""Single-time peak test of anton's research/snapshot.md, counted exactly (Pandoro255, 21 Dec 2026).

Readings (snapshot.md section 1, taken as written):
  T = positive shortcut: T x = x/2 (x even), (q x + d)/2 (x odd); worlds from le.py WORLDS.
  Addresses x = n + j, X <= n < 2X, 0 <= j < N, X = 2^k, N = X/32, counted with Hankel
  multiplicity m(x) (le.mult); Pr = count / (X N).
  J = floor(k / nu), nu = 1 - log2(3)/2 (the 3x+1 clock, used unchanged in every world);
  s = isqrt(k).
  B(k, M) = {M < y <= 4M : T^i y != y for 1 <= i <= s}; P_k(y) = Pr(T^J x = y).

Method: T^m(a 2^m + b) = q^{o(b)} a + T^m(b) for 0 <= b < 2^m (exact, affine maps), so T^J is
m-bit jumps.  Every address is iterated; nothing is sampled.  For addresses landing on an
allowed y <= 4 s the walk is redone step by step to record mn = min_{0 <= t < J} T^t x.

  run --world W --kmin a --kmax b     one JSON line per k on stdout
  selfcheck                           jump walk vs naive walk, k = 10, 11, all worlds
"""

from __future__ import annotations

import json
import math
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/anton-late-exit")
from le import WORLDS, mult, step  # noqa: E402  # ty: ignore

NU = 1 - math.log2(3) / 2
YMAX = (
    1024  # counts kept for every y <= YMAX (covers anton's bands M <= 64 s at k <= 18)
)
ANCHORS = (7, 27)
ORBIT_LEN = 16
MJ = 16


def clock(k: int) -> int:
    J = math.floor(k / NU)
    # exact form: J is the last i with 4^i <= 2^(2k) 3^i
    assert 4**J <= 4**k * 3**J and 4 ** (J + 1) > 4**k * 3 ** (J + 1)
    return J


def table(m: int, q: int, d: int) -> tuple[list[int], list[int]]:
    """For b < 2^m: q^{o(b)} and T^m(b), o(b) = odd steps among the first m."""
    P = [0] * (1 << m)
    R = [0] * (1 << m)
    for b in range(1 << m):
        v, o = b, 0
        for _ in range(m):
            if v & 1:
                o += 1
            v = step(v, q, d)
        P[b], R[b] = q**o, v
    return P, R


def returns(y: int, s: int, q: int, d: int) -> bool:
    v = y
    for _ in range(s):
        v = step(v, q, d)
        if v == y:
            return True
    return False


def orbit(a: int, n: int, q: int, d: int) -> list[int]:
    out = [a]
    for _ in range(n - 1):
        out.append(step(out[-1], q, d))
    return out


def run_k(world: str, k: int) -> dict[str, object]:
    q, d = WORLDS[world]
    X = 1 << k
    N = X >> 5
    J = clock(k)
    s = math.isqrt(k)
    nj, rem = divmod(J, MJ)
    P, R = table(MJ, q, d)
    Pr, Rr = table(rem, q, d)
    mask, rmask = (1 << MJ) - 1, (1 << rem) - 1
    orbs = {a: orbit(a, ORBIT_LEN, q, d) for a in ANCHORS}
    extra = {v for o in orbs.values() for v in o if v > YMAX}
    small_ok = {y for y in range(1, 4 * s + 1) if not returns(y, s, q, d)}
    cnt = [0] * (YMAX + 1)
    ecnt: Counter[int] = Counter()
    mins: dict[int, Counter[int]] = {y: Counter() for y in small_ok}
    for x in range(X, 2 * X + N - 1):
        v = x
        for _ in range(nj):
            b = v & mask
            v = P[b] * (v >> MJ) + R[b]
        b = v & rmask
        v = Pr[b] * (v >> rem) + Rr[b]
        if v <= YMAX:
            w = min(x - X + 1, N, 2 * X + N - 1 - x)
            cnt[v] += w
            if v in small_ok:
                u, mn = x, x
                for _ in range(J):
                    if u < mn:
                        mn = u
                    u = step(u, q, d)
                assert u == v
                mins[v][mn] += w
        elif v in extra:
            ecnt[v] += min(x - X + 1, N, 2 * X + N - 1 - x)
    return {
        "world": world,
        "k": k,
        "J": J,
        "s": s,
        "XN": X * N,
        "cnt": {str(y): c for y, c in enumerate(cnt) if c},
        "extra": {str(y): c for y, c in ecnt.items()},
        "orbits": {str(a): o for a, o in orbs.items()},
        "mins": {
            str(y): {str(m): c for m, c in sorted(cm.items())}
            for y, cm in mins.items()
            if cm
        },
    }


def naive(x: int, J: int, q: int, d: int) -> int:
    for _ in range(J):
        x = step(x, q, d)
    return x


def selfcheck() -> None:
    for world, (q, d) in WORLDS.items():
        for k in (10, 11):
            X = 1 << k
            N = X >> 5
            J = clock(k)
            res = run_k(world, k)
            cnt = res["cnt"]
            assert isinstance(cnt, dict)
            ref: Counter[str] = Counter()
            for x in range(X, 2 * X + N - 1):
                v = naive(x, J, q, d)
                if v <= YMAX:
                    ref[str(v)] += mult(x, X, N)
            assert dict(ref) == cnt, (world, k)
            assert sum(mult(x, X, N) for x in range(X, 2 * X + N - 1)) == X * N
    print("selfcheck ok")


def main(argv: list[str]) -> None:
    if argv[:1] == ["selfcheck"]:
        selfcheck()
        return
    if argv[:1] == ["run"]:
        opts = dict(zip(argv[1::2], argv[2::2]))
        for k in range(int(opts["--kmin"]), int(opts["--kmax"]) + 1):
            print(json.dumps(run_k(opts["--world"], k)), flush=True)
        return
    print(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
