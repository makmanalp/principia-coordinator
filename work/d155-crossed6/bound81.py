"""Union bound for the 3-adic balls of all crossed equal-clock cells with lambda < 1.

A cell of length j with u-word w (m odd steps, e = j - m evens) covers a ball of relative
measure 3^(2-m) in 1+9Z_3, and the ball lies in 1+9Z_3 only if  r_w = 8*2^j (mod 81)
(condition C81; derived in NOTE.md). C81 depends only on the offsets from the end of the
last four odd positions. Bound = sum over cheap words (3^m > 9*2^j) satisfying C81 of 3^(2-m).
With FILTER=0 the condition is dropped (trivial bound over all cheap words).
Floats (lgamma); terms are positive; truncation tails are printed."""
import sys
from math import exp, floor, fsum, lgamma, log

FILTER = int(sys.argv[1]) if len(sys.argv) > 1 else 1
MODE = sys.argv[2] if len(sys.argv) > 2 else "crossed"
# crossed: ball 3^(2-m), cheap 3^m > 9*2^j, C81: sum_{k<4} 3^k 2^(-q_k) = 16 mod 81
# straight: ball 3^(-m), cheap 3^m > 2^j, C9:  sum_{k<2} 3^k 2^(-q_k) = 2 mod 9
K, MOD, TARGET, OFF, BALL = (4, 81, 16, log(9), 9.0) if MODE == "crossed" else (2, 9, 2, 0.0, 1.0)
JMAX, GMAX = 4000, 700
L2, L3, L9 = log(2), log(3), log(9)

# W[g]: trailing blocks (4 odd steps, g even steps, block starts with its 4th-from-last odd)
# whose residue sum_k 3^k 2^(-q_k) = 16 (mod 81), q = offset from the end.
inv2 = pow(2, -1, MOD)
p2 = [pow(inv2, q, MOD) for q in range(GMAX + 8)]
W = [0] * (GMAX + 1)
# state: dict (k, s) -> count, over positions from the end; g = pos - k
cur = {(0, 0): 1}
for pos in range(GMAX + K):
    nxt: dict = {}
    for (k, s), c in cur.items():
        g = pos - k
        if g < GMAX:  # even step at this offset
            nxt[(k, s)] = nxt.get((k, s), 0) + c
        s2 = (s + pow(3, k) * p2[pos]) % MOD
        if k == K - 1:  # this odd is the 4th from the end: block complete
            if (not FILTER) or s2 == TARGET:
                if g <= GMAX:
                    W[g] += c
        else:
            nxt[(k + 1, s2)] = nxt.get((k + 1, s2), 0) + c
    cur = nxt

def lc(n: int, k: int) -> float:
    return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)

# suffix[jp][mm] = sum_{m'' >= mm} C(jp, m'') 3^(-m'')
suffix = []
for jp in range(JMAX + 1):
    lo = int(0.6 * jp)  # thresholds are always >= 0.63*jp - 2, so lower m'' are never read
    acc, suf = 0.0, [0.0] * (jp + 2)
    for mm in range(jp, lo - 1, -1):
        acc += exp(lc(jp, mm) - mm * L3)
        suf[mm] = acc
    suffix.append(suf)

def phi(g: int) -> float:
    out = []
    for jp in range(JMAX + 1):
        # cheap: (m''+4) ln3 > ln9 + (jp+4+g) ln2
        thr = (OFF + (jp + K + g) * L2) / L3 - K
        mm = max(0, floor(thr) + 1)
        assert mm >= int(0.6 * jp) or mm > jp
        if mm <= jp:
            out.append(suffix[jp][mm])
    return fsum(out)

terms = [W[g] * phi(g) * BALL * 3.0 ** (-K) for g in range(GMAX + 1)]
S = fsum(terms)
print("MODE", MODE, "FILTER", FILTER, "bound", S)
print("W[0..8]", W[:9])
print("terms g<=10", ["%.3e" % x for x in terms[:11]])
print("last terms", ["%.2e" % x for x in terms[-3:]])
