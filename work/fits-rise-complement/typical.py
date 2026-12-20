"""Earliest h (beyond L too; then only a sufficient payment) of the shortened-start word test, for
random F_s members, to see typical delays.  Incremental orbits to keep it cheap."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from family import member
from factor_check import T

def earliest(N: int, w: int, hmax: int) -> int | None:
    H = 4 * N + 102
    e = (w & -w).bit_length() - 1; F = H + e; u = w >> e
    dmax = hmax
    ys = {d: 3 ** (F - d) * u - 1 for d in range(21, dmax)}
    x = 3 ** F * u - 1; A = 0
    for h in range(1, hmax + 1):
        A += x % 2; x = T(x)
        for d in ys: ys[d] = T(ys[d])
        for d in range(21, h - A):
            if ys[d] == x: return h + e
    return None

if __name__ == "__main__":
    N = int(sys.argv[1]); rng = random.Random(7)
    for s in (0, 10, 20, 30, 40):
        hs = [earliest(N, member(N, s, rng)[1], 4 * N) for _ in range(6)]
        print(f"N={N} L={(4*N+102)//4} s={s} earliest h: {hs}  bound s*log2(3)+31={s*1.585+31:.1f}", flush=True)
