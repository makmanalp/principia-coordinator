"""Lower-tail law for classes of random narrow cycles (Dingus140).  stdlib, exact integers.
A random parity word w (level walk: one = +log2(3/2), zero = -1, reflected to stay in [0,W])
with q ones and length l is the parity word of a cycle of T_d, d = 2^l - 3^q, starting at
n0 = sum_j 3^(q-1-j) 2^(s_j).  Enumerates class members below CAP*m_C by backward search.
usage: e2_random.py L W CAPLOG seeds   (L = word length)
"""
import sys, math, random
from typing import List
from e1_tail import explore

LG = math.log2(1.5)

def random_cycle(L: int, W: float, seed: int):
    rnd = random.Random(seed)
    lev = W / 2; ones: List[int] = []
    for i in range(L):
        up = lev + LG <= W; dn = lev - 1 >= 0
        one = up and (not dn or rnd.random() < 0.5)
        if one: ones.append(i); lev += LG
        else: lev -= 1
    q = len(ones); d = 2**L - 3**q
    n0 = sum(3**(q - 1 - j) * 2**s for j, s in enumerate(ones))
    cyc = []; x = n0; par = set(ones)
    for i in range(L):
        cyc.append(x)
        assert (x & 1) == (1 if i in par else 0), "parity mismatch"
        x = (3 * x + d) >> 1 if x & 1 else x >> 1
    assert x == n0
    return d, cyc, q

def main() -> None:
    L = int(sys.argv[1]); W = float(sys.argv[2]); cap_log = int(sys.argv[3])
    for seed in eval(sys.argv[4]):
        d, cyc, q = random_cycle(L, W, seed)
        mC, E1, E2, logs, low, nodes = explore(d, cyc, cap_log)
        MK = min(low) if low else mC
        lm = math.log2(mC / MK) if MK < mC else 0.0
        below = [sum(1 for v in logs if v < -j) for j in range(0, 10)]
        R = [sum(1 for v in logs if -lm - 1e-12 <= v < -lm + w) for w in range(1, 7)]
        print("L=%d q=%d W=%.1f seed=%d d/mC=%.3g E1=%.1f E2=%.1f log2(mC/MK)=%.2f rank-law (mC/MK)^2/E2=%.3f below[Y=1,2,4..]=%s R(w=1..6)=%s nodes=%d"
              % (L, q, W, seed, d / mC, E1, E2, lm, (mC / MK) ** 2 / E2 if MK < mC else 0.0, below, R, nodes), flush=True)

if __name__ == "__main__":
    main()
