"""3x+d control (CONTROLS rows 1-3). Real cycles of T_d(n)=n/2, (3n+d)/2, d odd, 3∤d, 5<=d<=DMAX, starts<=NMAX.
Their parity words give 3x+1 rational laps x=n/d. Report, per cycle: pair test (1) verdict on the 3x+1 lap,
threshold-1 second-difference test, four-state gap test (part 13 (3) with Y=odd phases, all shifts q),
and the d-scaled versions on the integer states (must all pass)."""
import sys
from math import gcd
sys.path.insert(0, '.')
from laps import *

DMAX, NMAX = int(sys.argv[1]), int(sys.argv[2])
rows = []
for d in range(5, DMAX + 1, 2):
    if d % 3 == 0: continue
    seen, cycles = set(), []
    for n0 in range(1, NMAX + 1):
        n, path = n0, {}
        while n not in path and n not in seen and n < 10**12:
            path[n] = 1; n = n // 2 if n % 2 == 0 else (3 * n + d) // 2
        if n in path and n not in seen:
            cyc, m = [], n
            while True:
                cyc.append(m); m = m // 2 if m % 2 == 0 else (3 * m + d) // 2
                if m == n: break
            cycles.append(cyc); seen.update(cyc)
        seen.update(path)
    for cyc in cycles:
        if gcd(min(cyc), d) != 1: continue
        w = [c & 1 for c in cyc]
        S, K = len(w), sum(w)
        if 2**S <= 3**K: continue
        D, N = lap_from_word(w)
        g = D // d if D % d == 0 else None
        assert g is not None and all(N[j] == g * cyc[j] for j in range(S)), (d, cyc[:3])
        pr = pair_test(D, N) is not None
        sd = four_term_unit(D, N) is not None
        X = odd_phases(w, N)
        gp = any(gap_test(D, X, q) is not None for q in range(1, K)) if K <= 60 else None
        # d-scaled (integer states): every nonzero integer is >= its {2,3}-part, so these pass by construction;
        # check it literally on the pair test with states cyc (D'=1).
        ok = pair_test(1, cyc) is None and four_term_unit(1, cyc) is None
        rows.append((d, min(cyc), S, K, pr, sd, gp, ok))
n = len(rows)
print(f"cycles: {n}  (d<= {DMAX}, starts <= {NMAX}, gcd(min,d)=1, 2^S>3^K)")
print("3x+1 lap n/d rejected by pair test:", sum(r[4] for r in rows))
print("rejected by threshold-1 second-difference test:", sum(r[5] for r in rows))
gl = [r for r in rows if r[6] is not None]
print(f"rejected by four-state gap test (3), all q (K<=60: {len(gl)} cycles):", sum(r[6] for r in gl))
print("d-scaled pair + 2nd-difference tests pass on integer states:", sum(r[7] for r in rows), "of", n)
miss = [r for r in rows if not r[4]]
print("pair-test misses (d, min, S, K, 2nd-diff rejects, gap rejects):", [(r[0], r[1], r[2], r[3], r[5], r[6]) for r in miss][:12])
for r in rows:
    if r[0] == 47 and r[1] == 25 or r[0] == 5 and r[1] in (187, 347):
        print("control row:", r)
