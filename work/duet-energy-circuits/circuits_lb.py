"""Circuit lower bound from the 2-adic class of every run's first element (Duet, 23 Dec 2026). Stdlib, exact.
World d: a circuit whose local minimum t is followed by l gap-1 steps has 2^(l+1) || t + d, so l + 1 <= log2(t + d),
and t + d <= (3/2)^j (m + d) at odd index j.  Hence K <= L((1+k)^n - 1)/k with L = log2(m + d), k = log2(3/2):
n >= log_{1+k}(1 + k K / L).  Checked on every cycle found, and shown false on the rational one-circuit controls."""
import math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from energy import cycles_of, gaps_from  # noqa: E402

KAPPA = math.log2(1.5)

def bound(K, L):
    return math.log(1 + KAPPA * K / L, 1 + KAPPA)

if __name__ == "__main__":
    tot = viol = 0; closest = None
    for d in range(1, 400, 2):
        if d % 3 == 0: continue
        for cyc in cycles_of(d, 400000):
            m, K = min(cyc), len(cyc); g = gaps_from(m, d, K)
            if 2 ** sum(g) <= 3 ** K: continue
            n = sum(e >= 2 for e in g); b = bound(K, math.log2(m + d)); tot += 1
            viol += n < b - 1e-9
            if closest is None or n - b < closest[0]:
                closest = (n - b, d, m, K, n, round(b, 3))
            x = m                                        # the run statement itself, exactly, at every local minimum
            for j, e in enumerate(g):
                if j == 0 or g[j - 1] >= 2:
                    run = 0
                    while g[(j + run) % K] == 1: run += 1
                    assert (x + d) % 2 ** (run + 1) == 0 and (x + d) % 2 ** (run + 2) != 0
                y = 3 * x + d
                while y % 2 == 0: y //= 2
                x = y
    print(f"{tot} cycles: circuit bound violated on {viol}; closest case (n - bound, d, m, K, n, bound) = {closest}")
    for S, K in ((8, 5), (65, 41), (485, 306), (24727, 15601)):
        D = 2 ** S - 3 ** K; N = 3 ** K - 2 ** K
        L = math.log2(N // D + 2)                        # y + 1 for the rational one-circuit cycle, rounded up
        print(f"one-circuit control ({S},{K}) read as a d = 1 cycle y = N/Delta: 1 circuit against a bound of {bound(K, L):.2f}"
              f" -> {'false on the control' if 1 < bound(K, L) else 'not separated'}")
    for K, L in ((137528045312, 71 + 13.3 * 38), (137528045312, 80), (205632218873398596256, 73.25)):
        print(f"K = {K}, log2(m+1) <= {L}: at least {bound(K, L):.1f} circuits")
