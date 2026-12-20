"""Hart's TransferDecay sum, transcribed from AffineCriterionBase.lean and generalized to
the worlds x -> (a*x + d)/2 (a odd, d odd).  Stdlib only.

Lean (a=3, d=1):
  wordNum w   = sum_{i<n} 3^i * 2^(s - S_{i+1}(w)),   s = gapSum w, gaps w_i >= 1
  wordCompat  : 2^s * y = wordNum w  (mod 3^n)
  invWordMod  : I_w(y) = (2^s * y - wordNum w) / 3^n   (mod q)
  transferOp  : L f (y) = 3^n / 2^s * sum_{w : S=s, compat} f(I_w(y))
  TransferDecay sum: E(n) = sum_{s=n}^{4n} (1/(3^n q)) * sum_{y < 3^n q} |L f (y)|
Generalization: 3 -> a, wordNum -> d * wordNum_a (the inverse branch of (a x + d)/2^g).

Speed: for a word w, compat fixes y0 = y mod a^n, and for y = y0 + a^n t,
I_w(y) = c_w + 2^s t (mod q) with c_w = (2^s y0 - N)/a^n.  So per s we keep, for each y0,
a histogram of c_w mod q, built by a DP over (suffix gap sum, N mod a^n q) from the last gap.
"""

from __future__ import annotations

import sys
from collections import defaultdict
from fractions import Fraction
from itertools import product


def word_states(a: int, d: int, n: int, smax: int, m: int) -> dict[tuple[int, int], int]:
    """Count words of length n (gaps >= 1, total <= smax) by (s, d*N(w) mod m).

    N(w) = sum_i a^i 2^(w_{i+1}+...+w_{n-1}); built from i = n-1 down to 0."""
    states: dict[tuple[int, int], int] = {(0, 0): 1}
    for i in range(n - 1, -1, -1):
        new: dict[tuple[int, int], int] = defaultdict(int)
        ai = pow(a, i, m)
        for (sig, nm), c in states.items():
            nm2 = (nm + d * ai * pow(2, sig, m)) % m
            for g in range(1, smax - sig - i + 1):  # leave >= 1 per remaining gap
                new[(sig + g, nm2)] += c
        states = new
    return states


def decay_sum(a: int, d: int, n: int, q: int, f: list[Fraction]) -> float:
    an = a**n
    m = an * q
    states = word_states(a, d, n, 4 * n, m)
    total = 0.0
    for s in range(n, 4 * n + 1):
        hist: dict[int, list[int]] = defaultdict(lambda: [0] * q)
        inv2s = pow(2, -s, an) if an > 1 else 0
        for (sig, nm), c in states.items():
            if sig != s:
                continue
            y0 = (inv2s * nm) % an
            cw = ((pow(2, s, m) * y0 - nm) % m) // an  # exact: divisible by a^n
            hist[y0][cw % q] += c
        acc = 0.0
        p2 = pow(2, s, q)
        for h in hist.values():
            for t in range(q):
                v = sum(h[r] * float(f[(r + p2 * t) % q]) for r in range(q) if h[r])
                acc += abs(v)
        total += acc * an / 2**s / m
    return total


def literal_check(n: int, q: int, f: list[Fraction]) -> None:
    """Brute force of the Lean definitions (a=3, d=1) against decay_sum, small n."""
    tot = Fraction(0)
    for s in range(n, 4 * n + 1):
        words = [w for w in product(range(1, s + 1), repeat=n) if sum(w) == s]
        nums = []
        for w in words:
            pref = [sum(w[: i + 1]) for i in range(n)]
            nums.append(sum(3**i * 2 ** (s - pref[i]) for i in range(n)))
        acc = Fraction(0)
        for y in range(3**n * q):
            v = Fraction(0)
            for N in nums:
                if (2**s * y) % 3**n == N % 3**n:
                    v += f[((2**s * y - N) // 3**n) % q]
            acc += abs(Fraction(3**n, 2**s) * v)
        tot += acc / (3**n * q)
    fast = decay_sum(3, 1, n, q, f)
    assert abs(float(tot) - fast) < 1e-9, (n, q, float(tot), fast)


def f_point(q: int, r0: int) -> list[Fraction]:
    """f = 1_{r0} - 1/q: mean zero, |f| <= 1."""
    return [Fraction(int(r == r0)) - Fraction(1, q) for r in range(q)]


def main() -> None:
    if len(sys.argv) > 2:  # one row: a d q r0 n1 n2 ...
        a, d, q, r0 = (int(x) for x in sys.argv[1:5])
        for n in (int(x) for x in sys.argv[5:]):
            print(f"a={a} d={d} q={q} f=1_{r0}-1/q n={n} E={decay_sum(a, d, n, q, f_point(q, r0)):.5f}", flush=True)
        return
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for n in (1, 2, 3):
        for q in (5, 7, 9):
            literal_check(n, q, f_point(q, 0))
    print("literal Lean transcription == fast version (a=3,d=1; n<=3; q=5,7,9; f=1_0-1/q)")
    rows = [
        ("3x+1", 3, 1, 5, 0), ("3x+1", 3, 1, 7, 0), ("3x+1", 3, 1, 9, 1),
        ("3x-1", 3, -1, 5, 0), ("3x-1", 3, -1, 7, 0),
        ("3x+5", 3, 5, 5, 0), ("3x+5", 3, 5, 5, 1), ("3x+5", 3, 5, 7, 0), ("3x+5", 3, 5, 9, 1),
        ("5x+1", 5, 1, 3, 0), ("5x+1", 5, 1, 7, 0), ("5x+1", 5, 1, 5, 1),
    ]
    print("world  q  f        " + "  ".join(f"n={n:<5d}" for n in range(1, nmax + 1)))
    for name, a, d, q, r0 in rows:
        vals = []
        for n in range(1, nmax + 1):
            if a == 5 and n > nmax - 1:
                vals.append("   -   ")
                continue
            vals.append(f"{decay_sum(a, d, n, q, f_point(q, r0)):.4f} ")
        print(f"{name:5s} {q:2d}  1_{r0}-1/q  " + "  ".join(vals), flush=True)


if __name__ == "__main__":
    main()
