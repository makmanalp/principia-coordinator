"""Pandoro351: 3x+d controls for part 28. Real primitive cycles (must pass in their own world), their d=1
readings (must fail), negative controls (mutations that must break), row 40 words (Knight/balanced word
(485,306), (65,41)), one-circuit words; the travel-order recurrence and the future 2-adic determination."""
from __future__ import annotations

from fractions import Fraction as Fr
from math import gcd

import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from small import Pop, Q, analyse, cent, residue, shift, words


def cycle_data(e: list[int], S: int, c: int):
    K = len(e)
    t = [0]
    for g in e:
        t.append(t[-1] + g)
    h0 = [(i * S) // K - t[i] for i in range(K)]
    h = [x - min(h0) for x in h0]
    H = max(h)
    rank = [(i * S) % K for i in range(K)]
    F = [0] * K
    for i in range(K):
        F[rank[i]] = 2 ** (H - h[i])
    return t, h, H, rank, F


def primitive_c(e: list[int], S: int) -> int:
    K = len(e)
    t = [0]
    for g in e:
        t.append(t[-1] + g)
    N = sum(3 ** (K - 1 - k) * 2 ** t[k] for k in range(K))
    D = 2**S - 3**K
    return D // gcd(D, N)


def two_adic_check(e: list[int], S: int, c: int, L: int) -> tuple[int, int]:
    """On a real cycle: delta_i = d at rank(i). Check 2^{b_i} delta_{i+1} = 3 delta_i + c f_i (travel recurrence,
    b_i Christoffel exponents) and delta_i = cent(3^{-r} * (-c sum 3^{r-1-k} 2^{B_k} f_{i+k}), 2^{B_r}) once 2^{B_r} > 2L."""
    K = len(e)
    t, h, H, rank, F = cycle_data(e, S, c)
    D = 2**S - 3**K
    N = [sum(3 ** (K - 1 - k) * 2 ** (t[(i + k) % K] + S * ((i + k) // K) - t[i]) for k in range(K)) for i in range(K)]
    x = [c * n // D for n in N]
    Y = [0] * K
    for i in range(K):
        Y[rank[i]] = F[rank[i]] * x[i]
    PY, PF = Pop(Y), Pop(F)
    delta = [PY[rank[i]] for i in range(K)]
    f = [PF[rank[i]] for i in range(K)]
    b = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
    for i in range(K):
        assert (2 ** b[i]) * delta[(i + 1) % K] == 3 * delta[i] + c * f[i], "travel recurrence fails"
    ok = 0
    for i in range(K):
        B, acc, r = 0, 0, 0
        while 2**B <= 2 * L:
            acc = 3 * acc + c * f[(i + r) % K] * 2**B  # acc = sum_{k<r} 3^{r-1-k} 2^{B_k} f_{i+k}
            B += b[(i + r) % K]
            r += 1
        m = 2**B
        val = cent((-acc) * pow(3, -r, m), m)
        assert val == delta[i], ("2-adic determination fails", i, val, delta[i])
        ok += 1
    return ok, K


if __name__ == "__main__":
    # 1. all primitive real cycles with K<=8 coprime, d<400 (one representative per rotation class kept: all rotations run)
    real, fail_real, d1_reject, d1_failfrac = 0, 0, 0, []
    examples = []
    seen = set()
    for K in range(2, 9):
        for S in range(K, 2 * K + 1):
            if not (3**K < 2**S < 4**K) or gcd(S, K) != 1:
                continue
            for e in words(K, S):
                c = primitive_c(e, S)
                if c >= 400:
                    continue
                r = analyse(e, S, c)
                real += 1
                fail_real += not (r["mag"] and r["rec"] and r["truth"])
                two_adic_check(e, S, c, r["L"])
                if c > 1:
                    r1 = analyse(e, S, 1)
                    d1_reject += not r1["mag"]
                    d1_failfrac.append(r1["fail_ranks"] / K)
                    key = (K, S, c)
                    if key not in seen and len(examples) < 4:
                        seen.add(key)
                        examples.append((e, S, c, r["L"], r["n_mag"], r1["L"], r1["n_mag"], r1["fail_ranks"]))
    print(f"real primitive cycles (K<=8, d<400, all rotations): {real}; rejected in own world: {fail_real}")
    print(f"their d=1 readings: rejected {d1_reject} of {len(d1_failfrac)}; fraction of failing ranks min/mean/max ="
          f" {min(d1_failfrac):.3f}/{sum(d1_failfrac)/len(d1_failfrac):.3f}/{max(d1_failfrac):.3f}")
    for ex in examples:
        print("  example word", ex[0], "S", ex[1], "d", ex[2], f"own world L={ex[3]} n={ex[4]} pass; d=1 reading L={ex[5]} n={ex[6]} fails at {ex[7]} ranks")
    print("travel recurrence 2^b delta' = 3 delta + c f and future 2-adic determination: hold on all real cycles above")

    # 2. negative controls on real cycles: (a) no doubling at the wrap, (b) weights dropped is covered by (a)-style check
    broke = None
    cnt = 0
    for K in range(3, 8):
        for S in range(K, 2 * K + 1):
            if not (3**K < 2**S < 4**K) or gcd(S, K) != 1:
                continue
            for e in words(K, S):
                c = primitive_c(e, S)
                if c >= 400:
                    continue
                r = analyse(e, S, c, nowrap=True)
                if not (r["mag"] and r["rec"]):
                    cnt += 1
                    if broke is None:
                        broke = (e, S, c, r)
    print(f"mutation 'no doubling at the wrap': rejects {cnt} real cycles; first witness: word {broke[0]}, S={broke[1]}, d={broke[2]},"
          f" mag={broke[3]['mag']} rec={broke[3]['rec']}")

    # 3. row 40 and one-circuit words at larger shapes
    def christoffel(K: int, S: int) -> list[int]:
        return [((i + 1) * S) // K - (i * S) // K for i in range(K)]

    for K, S, name in [(306, 485, "Knight/balanced word (485,306), W+"), (41, 65, "balanced word (65,41)"), (17, 27, "balanced (27,17)")]:
        e = christoffel(K, S)
        c = primitive_c(e, S)
        D = 2**S - 3**K
        r = analyse(e, S, c)
        rD = analyse(e, S, D)
        r1 = analyse(e, S, 1)
        print(f"{name}: primitive d = {c if c < 10**12 else f'~2^{c.bit_length()}'} (d == Delta: {c == D}); own world pass mag={r['mag']} rec={r['rec']} (n={r['n_mag']});"
              f" world Delta pass={rD['mag']}; d=1 reading: mag={r1['mag']} rec={r1['rec']}, L={r1['L']}, n={r1['n_mag']}, failing ranks {r1['fail_ranks']}/{K}")
    for K, S in [(5, 8), (41, 65)]:
        e = [1] * (K - 1) + [S - K + 1]
        c = primitive_c(e, S)
        r = analyse(e, S, c)
        r1 = analyse(e, S, 1)
        print(f"one-circuit word (S,K)=({S},{K}): d ~2^{c.bit_length()}, own world pass={r['mag'] and r['rec']} (H={r['H']}, n={r['n_mag']}); d=1 reading fails at {r1['fail_ranks']}/{K} ranks (n={r1['n_mag']})")
