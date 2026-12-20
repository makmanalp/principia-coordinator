"""Lower-tail law, convergent worlds (Dingus140).  stdlib, exact integers.
Random band-limited parity words with exactly q ones in length L, (L,q) a convergent pair of
log2 3, so that d = 2^L - 3^q is tiny against the cycle (|d|/m_C printed) and the world looks
like 3x+1 down to level log2(|d|/m_C).  Members below 2^8*|d| are not trusted (none occur if
min level printed stays well above log2(|d|/m_C)).
usage: e4_conv.py L q W CAPLOG nsamples [seed0]
"""
import sys, math, random
from typing import List
from e1_tail import explore
LG = math.log2(1.5)

def word(L: int, q: int, W: float, rnd: random.Random) -> List[int]:
    while True:
        lev = rnd.random() * W; ones: List[int] = []
        for i in range(L):
            up = lev + LG <= W; dn = lev - 1 >= 0
            if up and (not dn or rnd.random() < 0.5): ones.append(i); lev += LG
            else: lev -= 1
        if len(ones) == q: return ones

def cycle_of(L: int, q: int, ones: List[int]):
    d = 2**L - 3**q
    n0 = sum(3**(q - 1 - j) * 2**s for j, s in enumerate(ones))
    cyc = []; x = n0; par = set(ones)
    for i in range(L):
        cyc.append(x)
        assert x > 0 and (x & 1) == (1 if i in par else 0), "parity mismatch"
        x = (3 * x + d) >> 1 if x & 1 else x >> 1
    assert x == n0
    return d, cyc

def main() -> None:
    L, q = int(sys.argv[1]), int(sys.argv[2]); W = float(sys.argv[3]); cap_log = int(sys.argv[4])
    ns = int(sys.argv[5]); seed0 = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    tot = [0] * 10; totE2 = 0.0; totE1 = 0.0; ranks = []
    for s in range(seed0, seed0 + ns):
        rnd = random.Random(s)
        d, cyc = cycle_of(L, q, word(L, q, W, rnd))
        mC, E1, E2, logs, low, nodes = explore(d, cyc, cap_log)
        MK = min(low) if low else mC
        lm = math.log2(mC / MK) if MK < mC else 0.0
        below = [sum(1 for v in logs if v < -j) for j in range(0, 10)]
        R = [sum(1 for v in logs if -lm - 1e-12 <= v < -lm + w) for w in range(1, 7)]
        for j in range(10): tot[j] += below[j]
        totE2 += E2; totE1 += E1; ranks.append((mC / MK) ** 2 / E2)
        print("seed=%d log2|d/mC|=%.1f E1=%.1f E2=%.1f log2(mC/MK)=%.2f (mC/MK)^2/E2=%.3f below[Y=1,2,4..]=%s R(w=1..6)=%s nodes=%d"
              % (s, math.log2(abs(d) / mC), E1, E2, lm, ranks[-1], below[:8], R, nodes), flush=True)
    print("TOTAL below[Y=2^j]/sumE2 * 4^j :", ["%.3f" % (tot[j] / totE2 * 4**j) for j in range(10)])
    print("TOTAL below[Y=2^j]/sumE1 * 2^j :", ["%.3f" % (tot[j] / totE1 * 2**j) for j in range(10)])
    ranks.sort(); print("median (mC/MK)^2/E2 = %.3f  quartiles %.3f %.3f" % (ranks[len(ranks)//2], ranks[len(ranks)//4], ranks[3*len(ranks)//4]))

if __name__ == "__main__":
    main()
