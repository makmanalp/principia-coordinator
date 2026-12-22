"""Pandoro314: 3x+d controls for n-780796ab02 (repeated-gap divisibility), n-bbd6b37320 and anton's Prompt 11.

Stdlib, written from the statements. For each world-d cycle (integer states, T_d(n) = n/2 or (3n+d)/2):
 (a) 3^j | x_{i+q} - x_i after j matching odd-to-odd gaps (integer units), all worlds;
 (b) Alfred's inequality (1) at every interior alignment (q, p), in two forms:
     world form : 3*y*Lam < B*(1 + L + 3*d*y*eta/(4*3^L))  (must hold: the proof runs in T_d)
     ratio form : 3*y*Lam < B*(1 + L + 3*y*eta/(4*3^L))    (the d = 1 statement read in units x/d)
     y = x_min/d.  A ratio-form failure shows where integrality (d = 1) is used;
 (c) Prop B: G = 2^a x_{i+q} - 2^b x_i in units x/d is in Z[1/2] iff c | 3^q - 2^P, P = b + s - a;
 (d) gap floor: min |x_{i+q} - 2^b x_i| / d over all i, q, b versus y*(1 - e^-mu_K).
"""

import math
from fractions import Fraction

CASES = [(5, 19), (5, 23), (5, 187), (5, 347), (29, 11), (29, 3811), (29, 7055), (1091, 77213)]


def cycle(d: int, x0: int) -> tuple[list[int], list[int], int]:
    x, t, odd, pos = x0, 0, [], []
    while True:
        if x % 2:
            odd.append(x)
            pos.append(t)
            x = (3 * x + d) // 2
        else:
            x //= 2
        t += 1
        if x == x0:
            return odd, pos, t


def mu(K: int) -> float:
    b = math.log2(3)
    return min(abs(round(q * b) - q * b) for q in range(1, K)) * math.log(2)


def run(d: int, x0: int) -> None:
    odd, pos, S = cycle(d, x0)
    K = len(odd)
    i0 = odd.index(min(odd))
    odd = odd[i0:] + odd[:i0]
    pos = [p - pos[i0] for p in pos[i0:]] + [p - pos[i0] + S for p in pos[:i0]]
    lam = S * math.log(2) - K * math.log(3)
    y = min(odd) / d

    def tt(i: int) -> int:
        return pos[i % K] + S * (i // K)

    e = [tt(i + 1) - tt(i) for i in range(K)]
    bad_a = 0
    for q in range(1, K):
        for i in range(K):
            j = 0
            while j < K and e[(i - 1 - j) % K] == e[(i - 1 - j + q) % K]:
                j += 1
            if (odd[(i + q) % K] - odd[i]) % (3**j):
                bad_a += 1
    viol_ratio: list[tuple[int, int, int, int]] = []
    viol_world, n_al = 0, 0
    for q in range(1, K):
        for p in range(1, S):
            Q, P = (q, p) if q * S - p * K <= 0 else (K - q, S - p)
            B = sum(1 for i in range(K) if tt(i + Q) - tt(i) - P)
            if B == 0:
                continue
            n_al += 1
            eta = math.exp(lam) - 1 if Q * S - P * K == 0 else max(1.0, math.exp(lam) - 1)
            for L in range(0, 40):
                if not 3 * y * lam < B * (1 + L + 3 * d * y * eta / (4 * 3**L)):
                    viol_world += 1
                if not 3 * y * lam < B * (1 + L + 3 * y * eta / (4 * 3**L)):
                    viol_ratio.append((Q, P, B, L))
                    break
    D = 2**S - 3**K
    c = D // math.gcd(D, sum(3 ** (K - 1 - j) * 2 ** pos[j] for j in range(K)))
    bad_c, gmin = 0, None
    for q in range(1, K):
        for i in range(K):
            s = tt(i + q) - tt(i)
            for b in range(0, s + 3):
                G = Fraction(odd[(i + q) % K] - 2**b * odd[i], d)
                if gmin is None or abs(G) < gmin[0]:
                    gmin = (abs(G), i, q, b, s)
                den = G.denominator
                while den % 2 == 0:
                    den //= 2
                if (den == 1) != ((3**q - 2 ** (b + s)) % c == 0):
                    bad_c += 1
    assert gmin is not None
    print(
        f"d={d} x_min={min(odd)} (S,K)=({S},{K}) gcd={math.gcd(S, K)} y={y:.2f} Lam={lam:.5f} yLam={y * lam:.3f} c={c}\n"
        f"   (a) 3^j-divisibility failures {bad_a} | (b) alignments {n_al}: world-form failures {viol_world}, "
        f"ratio-form failures {len(viol_ratio)} first {viol_ratio[:2]}\n"
        f"   (c) PropB mismatches {bad_c} | (d) min gap/d = {float(gmin[0]):.3f} (i,q,b,s)={gmin[1:]}, floor y(1-e^-mu)={y * (1 - math.exp(-mu(K))):.3f}"
    )


def main() -> None:
    for d, x0 in CASES:
        run(d, x0)
    odd, pos, S = cycle(1091, 77213)
    K = len(odd)
    iu, iv = odd.index(44833481), odd.index(175093)
    q, s = (iu - iv) % K, (pos[iu] - pos[iv]) % S
    print(
        f"77213: gap 44833481-256*175093 = {44833481 - 256 * 175093}, /1091 = {Fraction(9673, 1091)}; "
        f"q={q} s={s} P=s+8={s + 8}; (3^q - 2^P) mod 1091 = {(3**q - 2 ** (s + 8)) % 1091}"
    )


if __name__ == "__main__":
    main()
