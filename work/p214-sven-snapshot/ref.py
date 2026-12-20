"""Pandoro214: stdlib reference for snap.c (strict rows, E_k, G_k, planted gate), small k only.

Usage: python3 -I ref.py k b gate
"""

import sys


def main() -> None:
    k, b, gate = (int(s) for s in sys.argv[1:4])
    tgt = [1]
    n = 1
    while True:
        n = n // 2 if n % 2 == 0 else (3 * n + b) // 2
        if n == 1:
            break
        tgt.append(n)
    tset = set(tgt)
    m = 0
    while 4 ** (m + 1) <= 2**k * 3 ** (m + 1):
        m += 1
    J = 2 * m
    H = 1
    while (H + 1) ** 40 <= k**21:
        H += 1
    heff = max(H, 4) if b == 5 else H
    PL = -1  # planted marker

    def step(v: int) -> int:
        if v == PL:
            return PL
        if gate and v == gate:
            return PL
        return v // 2 if v % 2 == 0 else (3 * v + b) // 2

    c = 2 if b == 1 else 1
    strict = E = G = GE = Gpl = 0
    for t in range(2**k, 2 ** (k + 1)):
        xs = [3 * t + c]
        ys = [3 * xs[0] + 2 * b]
        for _ in range(J + 1):
            xs.append(step(xs[-1]))
            ys.append(step(ys[-1]))

        def par(v: int) -> int:
            return 1 if v == PL else v % 2

        gap, ok = 1, True
        for i in range(k):
            gap += par(ys[i]) - par(xs[i])
            if gap <= 0:
                ok = False
                break
        if not ok:
            continue
        strict += 1
        a = next((i for i in range(J + 1) if ys[i] == 1), None)
        in_e = False
        if a is not None:
            xa = xs[a]
            if xa == PL or xa not in tset:
                rep = xa != PL and xa in xs[:a]
                in_e = not rep
        yj, xj = ys[J], xs[J]
        ylow = yj != PL and (yj in tset or (b != 5 and yj <= 2))
        xhigh = xj == PL or xj > heff
        in_g = ylow and xhigh
        E += in_e
        G += in_g
        GE += in_e and in_g
        Gpl += in_g and xj == PL
    print(f"k={k} b={b:+d} gate={gate} J={J} H={H} strict={strict} E={E} G={G} GandE={GE} Gpl={Gpl}")


if __name__ == "__main__":
    main()
