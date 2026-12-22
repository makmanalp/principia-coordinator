"""Task 2: Alfred's whole-lap family at small upper shapes: share passing the full pair test (1);
among pair-survivors, share rejected by part 13's gap test (3) (at the r=1 shifts q) and by the
threshold-1 second-difference test. Usage: python3 -I family.py S K nsamples(0=exhaustive) seed"""
import sys, random, itertools, time
sys.path.insert(0, '.')
from laps import *

S, K, n, seed = map(int, sys.argv[1:5])
runs = family_runs(S, K)
qs = sorted({q for q in range(1, K) if (q * S) % K in (1, K - 1)})
rng = random.Random(seed)
if n == 0:
    it = (family_choice(S, K, runs, list(ms)) for ms in itertools.product(*[range(len(r) + 1) for r in runs]))
else:
    it = (random_choice(S, K, runs, rng) for _ in range(n))
tot = passed = gap_rej = four_rej = integ = both = 0
t0 = time.time()
ex = None
for w, eps, t in it:
    tot += 1
    D, N = lap_from_word(w)
    if all(x % D == 0 for x in N):
        integ += 1
    if pair_test(D, N) is not None:
        continue
    passed += 1
    Y = [(2 - eps[i]) * N[t[i] % S] for i in range(K)]
    g = any(gap_test(D, Y, q) is not None for q in qs)
    f = four_term_unit(D, N) is not None
    gap_rej += g; four_rej += f; both += g and f
    if ex is None:
        ex = (''.join(map(str, w)), g, f)
print(f"(S,K)=({S},{K}) qs={qs} laps={tot} integral={integ} pass_pair={passed} "
      f"of_those: gap13_rejects={gap_rej} second_diff_rejects={four_rej} both={both}  [{time.time()-t0:.0f}s]")
if ex:
    print("first pair-survivor word:", ex[0], "gap13 rejects:", ex[1], "2nd-diff rejects:", ex[2])
