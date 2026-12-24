"""Exact window grammars for two-level laps (think-0a86270e50c1). Stdlib only.

Template b_i = floor((i+1)s) - floor(i s), s = S/K in (3/2, 2); gap-1 dates are isolated.
h-word: h in {0,1}^n, forbidden (h_i, h_{i+1}) = (0,1) when b_i = 1   (e_i = b_i + h_i - h_{i+1} >= 1).
c-word: c = F' - F digitwise, F = 2^(1-h), for two admissible words on the SAME template.
Checks: (1) the set of c-words equals the '7 of 9' language (no (1,-1), (-1,1) at a gap-1 date);
        (2) counts and growth rates against 3^(2-s) 2^(2s-3) and 7^(2-s) 3^(2s-3);
        (3) the closing threshold a*(lam) = (1 - log_3 lam) / log_3 lam.
"""
from fractions import Fraction
from itertools import product
from math import exp, log

def template(S: int, K: int, start: int, n: int) -> list[int]:
    return [((start + i + 1) * S) // K - ((start + i) * S) // K for i in range(n)]

def h_words(b: list[int]) -> list[tuple[int, ...]]:
    n = len(b) + 1
    return [h for h in product((0, 1), repeat=n)
            if all(not (b[i] == 1 and h[i] == 0 and h[i + 1] == 1) for i in range(n - 1))]

def c_brute(b: list[int]) -> set[tuple[int, ...]]:
    ws = h_words(b)
    F = [tuple(2 >> x for x in h) for h in ws]          # h=0 -> 2, h=1 -> 1
    return {tuple(y - x for x, y in zip(f, g)) for f in F for g in F}

def c_rule(b: list[int]) -> set[tuple[int, ...]]:
    n = len(b) + 1
    return {c for c in product((-1, 0, 1), repeat=n)
            if all(not (b[i] == 1 and c[i] * c[i + 1] == -1) for i in range(n - 1))}

def count_rule(b: list[int], sym: int, bad) -> int:
    """transfer count of words of length len(b)+1 over sym letters avoiding bad(i, x, y) at gap-1 dates"""
    vec = [1] * sym
    for i in range(len(b)):
        vec = [sum(vec[x] for x in range(sym) if not (b[i] == 1 and bad(x, y))) for y in range(sym)]
    return sum(vec)

if __name__ == "__main__":
    S, K = 24727, 15601
    s = Fraction(S, K)
    for start in (0, 7, 5000):
        for n in (4, 7, 9):
            b = template(S, K, start, n)
            assert all(not (b[i] == 1 and b[i + 1] == 1) for i in range(n - 1))
            assert c_brute(b) == c_rule(b), (start, n)
    print("c-language == 7-of-9 language: OK (starts 0,7,5000; windows 5,8,10 letters)")
    lam_h = 3 ** (2 - float(s)) * 2 ** (2 * float(s) - 3)
    lam_c = 7 ** (2 - float(s)) * 3 ** (2 * float(s) - 3)
    for n in (200, 2000):
        b = template(S, K, 0, n)
        nh = count_rule(b, 2, lambda x, y: x == 0 and y == 1)
        nc = count_rule(b, 3, lambda x, y: {x, y} == {0, 2})   # letters 0,1,2 = c -1,0,1
        print(n, "h growth %.5f (formula %.5f)" % (exp(log(nh) / n), lam_h),
              "c growth %.5f (formula %.5f)" % (exp(log(nc) / n), lam_c))
    for name, lam in (("h", lam_h), ("c", lam_c), ("needed for A=2", 3 ** 0.5)):
        t = log(lam) / log(3)
        print("%s: lam=%.4f log3=%.4f  closes K*Lam >= K^-a for a < %.4f" % (name, lam, t, (1 - t) / t))
    # negative control: drop the gap-1 rule -> full ternary language, threshold 0
    b = [2] * 9
    assert len(c_rule(b)) == 3 ** 10 and c_brute(b) == c_rule(b)
    # mutated rule (forbid also (1,1)) must be rejected by the brute-force language
    b = template(S, K, 0, 6)
    mut = {c for c in c_rule(b) if all(not (b[i] == 1 and c[i] == 1 and c[i + 1] == 1) for i in range(6))}
    assert mut != c_brute(b); print("mutated rule rejected, witness:", sorted(c_brute(b) - mut)[0])
