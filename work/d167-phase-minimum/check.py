"""Integer realization and an independent brute-force check (stdlib).  python3 -I check.py H D [q c]

1. Picks the least odd positive W = f/2^H mod q^(D+2), rebuilds the trunk integer Z_0 at depth D and the
   least unit n at every depth as integers, replays them forward with plain Syracuse.
2. Brute force, written from the statement only: for every depth n, every odd unit x below 2^(n+H) W / q^n is
   iterated n odd steps; the least total exponent among those that land on W must equal tau[n].
"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tree3 import build, word_of


def syr(x, q, c):
    t = q * x + c
    e = (t & -t).bit_length() - 1
    return t >> e, e


def main(H, D, q=3, c=1, brute=True):
    levels, tau, ties = build(H, D, q, c)
    M = q ** (D + 2)
    W = levels[0][0][1]
    while W % 2 == 0 or W <= 0:
        W += M
    def integer(n, idx):
        w = word_of(levels, n, idx)       # forward exponents
        x = W
        for e in reversed(w):
            t = 2 ** e * x - c
            assert t % q == 0
            x = t // q
        return x, w
    best = min(range(len(levels[D])), key=lambda i: levels[D][i][0])
    Z, w = integer(D, best)
    print(f"q={q} c={c} H={H} D={D} W={W}\nZ_0={Z} ({Z.bit_length()} bits)\ntrunk exponents: {''.join(str(e) if e < 10 else '(%d)' % e for e in w)}")
    # forward replay of the trunk
    z = Z; orbit = [Z]
    for e in w:
        z, e2 = syr(z, q, c); assert e2 == e; orbit.append(z)
    assert z == W
    print(" phase k: depth, trunk height h, log2(Z_k / n_k), d, least-unit residue mod q, ties")
    for n in range(D, 0, -1):
        k = D - n
        i = min(range(len(levels[n])), key=lambda j: levels[n][j][0])
        x, wx = integer(n, i)
        y = x
        for e in wx:
            y, e2 = syr(y, q, c); assert e2 == e
        assert y == W and x % q and x % 2
        hgt = sum(w[k:]) - tau[n]
        if hgt or n < 4 or k < 2:
            print(f"  k={k:3d} n={n:3d} h={hgt:2d} log2(Z/n)={math.log2(orbit[k] / x):6.2f} d={tau[n]-tau[n-1]} ties={sorted(ties[n])}")
    if brute:
        for n in range(1, D + 1):
            xmax = (2 ** (n + H) * W) // q ** n + 1
            best_cost = None; cnt = 0
            for x in range(1, xmax + 1, 2):
                if x % q == 0:
                    continue
                y = x; cost = 0
                for _ in range(n):
                    y, e = syr(y, q, c); cost += e
                    if cost > n + H:
                        break
                else:
                    if y == W:
                        cnt += 1
                        if best_cost is None or cost < best_cost:
                            best_cost = cost
            assert best_cost == tau[n], (n, best_cost, tau[n])
            assert cnt == len(levels[n]), (n, cnt, len(levels[n]))
        print(f"brute force: tau[n] and the number of units with cost <= n+H agree at every depth 1..{D} ({sum(len(L) for L in levels[1:])} units)")


if __name__ == "__main__":
    a = [int(v) for v in sys.argv[1:]]
    main(*a[:4], brute=(len(a) < 5 or a[4] == 1))
