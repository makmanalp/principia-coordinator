"""Repetition bound (Lemma R) and its consequences for bounded moves; exact checks. Duet, Fable 5.2, 23 Dec 2026.
Lemma R: in an integer cycle of the shortcut map of least period S, if the same T parities follow two different
positions of the lap, the two values are congruent mod 2^T and distinct, so 2^T <= max - min of the lap."""
import math, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "duet-energy-circuits"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from energy import cycles_of, gaps_from  # noqa: E402
from moves import moves_of  # noqa: E402

def longest_repeat(bits):
    """Largest T such that some length-T cyclic factor starts at two different positions (T <= S-1)."""
    S = len(bits); w = bits + bits; lo, hi = 0, S - 1
    while lo < hi:
        T = (lo + hi + 1) // 2
        if len({tuple(w[p:p + T]) for p in range(S)}) < S: lo = T
        else: hi = T - 1
    return lo

def template_bits(S, K):
    b = [0] * S
    for j in range(K): b[j * S // K] = 1
    return b

def check_template_complexity(kmax):
    bad = 0; n = 0
    for K in range(2, kmax + 1):
        for S in range(math.floor(K * math.log2(3)) + 1, 2 * K):
            if math.gcd(S, K) != 1: continue
            b = template_bits(S, K); w = b + b; n += 1
            for T in (1, 2, S // 3, S - 2):
                if T >= 1 and len({tuple(w[p:p + T]) for p in range(S)}) != T + 1: bad += 1
            if longest_repeat(b) != S - 2: bad += 1
    print(f"template words, {n} coprime pairs with K <= {kmax}: T+1 distinct cyclic factors at T = 1, 2, S//3, S-2 and "
          f"longest repeat S-2: {'all hold' if bad == 0 else f'{bad} FAIL'}")

def controls():
    tot = r_fail = m_fail = 0; tight = None
    for d in range(1, 400, 2):
        if d % 3 == 0: continue
        for cyc in cycles_of(d, 400000):
            m, K = min(cyc), len(cyc); g0 = gaps_from(m, d, K); S = sum(g0)
            if 2 ** S <= 3 ** K: continue
            j0, g, mu = moves_of(g0)
            vals, bits, x = [], [], m                       # the shortcut lap from the minimum
            for e in g0:
                vals.append(x); bits.append(1); y = (3 * x + d) // 2
                for _ in range(e - 1):
                    vals.append(y); bits.append(0); y //= 2
                x = y
            assert x == m and len(vals) == S and len(set(vals)) == S
            spread = max(vals) - min(vals); Trep = longest_repeat(bits); tot += 1
            r_fail += 2 ** Trep > spread
            if tight is None or spread / 2 ** Trep < tight[0]: tight = (round(spread / 2 ** Trep, 3), d, m, K, S, Trep)
            T = spread.bit_length()                         # 2^T > spread: no factor of length T repeats
            c = max(mu); moved = sum(u > 0 for u in mu)
            if T + 1 < S:
                m_fail += moved * (T + c) < S - (T + 1)
    print(f"{tot} control cycles: Lemma R (2^Trep <= max - min) violated on {r_fail}; least (max-min)/2^Trep = {tight}; "
          f"moved-marks bound violated on {m_fail}")

if __name__ == "__main__":
    check_template_complexity(40)
    controls()
