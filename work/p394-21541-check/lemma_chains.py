"""Synthetic test of the pullback step of n-21541708c5: backward-integral 3x+1 chains with a common clock word.
Chains: 2^{b_j} Y_{j+1} = 3 Y_j + F_j, F_j in {1,2}, Y_j = F_j * odd, b_j=1 forbids (F_j,F_{j+1})=(2,1).
Claim: equal endpoint pair sums (4 distinct chains, same clocks) => F_a+F_b = F_c+F_d letterwise and equal start sums.
Also parity: departure j contributes F_j-1 at time A_j and 2-F_j at A_j-1; check the signed window identity."""

from __future__ import annotations

import itertools
import math


def chains(b: tuple[int, ...], ymax: int) -> list[tuple[int, tuple[int, ...], tuple[int, ...]]]:
    H = len(b)
    out = []
    for F in itertools.product((1, 2), repeat=H + 1):  # letters at dates 0..H (date H = endpoint letter)
        if any(b[j] == 1 and F[j] == 2 and F[j + 1] == 1 for j in range(H)):
            continue
        for x_end in range(1, ymax, 2):
            Y = F[H] * x_end
            ys = [Y]
            ok = True
            for j in range(H - 1, -1, -1):
                num = 2 ** b[j] * Y - F[j]
                if num <= 0 or num % 3:
                    ok = False
                    break
                Y = num // 3
                if Y % F[j] or (Y // F[j]) % 2 == 0:
                    ok = False
                    break
                ys.append(Y)
            if ok:
                out.append((ys[0], F, tuple(reversed(ys))))
    return out


def run(b: tuple[int, ...], ymax: int, mix: tuple[int, ...] | None = None) -> tuple[int, int, int]:
    cs = [(b, c) for c in chains(b, ymax)]
    if mix:
        cs += [(mix, c) for c in chains(mix, ymax)]
    H = len(b)
    A = [0]
    for x in b:
        A.append(A[-1] + x)
    sums: dict[int, list[tuple[int, int]]] = {}
    for p in range(len(cs)):
        for q in range(p + 1, len(cs)):
            sums.setdefault(cs[p][1][0] + cs[q][1][0], []).append((p, q))
    rel = fail = winfail = 0
    for prs in sums.values():
        for i in range(len(prs)):
            for j in range(i + 1, len(prs)):
                (p, q), (r, s) = prs[i], prs[j]
                if len({p, q, r, s}) < 4:
                    continue
                rel += 1
                Fp, Fq, Fr, Fs = (cs[k][1][1] for k in (p, q, r, s))
                if not all(Fp[t] + Fq[t] == Fr[t] + Fs[t] for t in range(H)):
                    fail += 1
                    continue
                # parity window [A_0, A_H - 1): bits from departures 0..H-1
                def bits(F: tuple[int, ...]) -> list[int]:
                    w = [0] * (A[H] + 1)
                    for t in range(H):
                        w[A[t]] += F[t] - 1
                        if A[t] >= 1:
                            w[A[t] - 1] += 2 - F[t]
                    return w[: A[H] - 1]
                if [u + v - x for u, v, x in zip(bits(Fp), bits(Fq), bits(Fr))] != bits(Fs):
                    winfail += 1
    return rel, fail, winfail


if __name__ == "__main__":
    for b in [(2, 1, 2, 2, 1, 2), (2, 2, 1, 2, 1, 2, 2), (1, 2, 2, 1, 2, 2, 1, 2)]:
        print("clocks", b, "relations/letter-failures/window-failures:", run(b, 4000))
    print("NEG control (two clock words pooled):", run((2, 1, 2, 2, 1, 2), 4000, mix=(2, 2, 1, 2, 1, 2)))
