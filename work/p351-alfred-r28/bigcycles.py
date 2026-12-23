"""Pandoro351: part 28 tests and the zero/cluster rule on all primitive 3x+d cycles, 5<=d<400, gcd(S,K)=1
(enumerator: our own work/p349-alfred-r22-23/controls.py, loaded by path). Zero rule also run with the
true max|delta| in place of L, so that it fires (non-vacuous check)."""
import importlib.util
import os
import sys
from math import gcd

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
spec = importlib.util.spec_from_file_location("p349c", os.path.join(here, "..", "p349-alfred-r22-23", "controls.py"))
p349c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p349c)
from small import Pop, analyse  # noqa: E402
from cluster import cluster_violation, deltas, zeros_forced  # noqa: E402
from controls import cycle_data  # noqa: E402

tot = pass_own = d1_fail = fired = fired_true = viol = 0
maxK = 0
for d in range(5, 400, 2):
    if d % 3 == 0:
        continue
    for cyc in p349c.cycles(d, 20000, 4000):
        odd_idx = [i for i, v in enumerate(cyc) if v % 2]
        K = len(odd_idx)
        S = len(cyc) - K  # halvings in the accelerated-free count: each odd step (3x+d)/2 includes one halving
        # gaps e_i = halvings between odd elements: (3x+d)/2 counts 1, then each /2 counts 1
        gaps = [((odd_idx[(a + 1) % K] - odd_idx[a]) % len(cyc)) or len(cyc) for a in range(K)]
        S = sum(gaps)
        if K < 2 or gcd(S, K) != 1:
            continue
        if not 2**S < 4**K:  # outside log2(3) < sigma < 2: report d=1 magnitude reading only (dropped-hypothesis control)
            r1 = analyse(gaps, S, 1)
            if r1['mag'] and not r1['truth']:
                print(f'sigma>2 witness (hypothesis dropped): d={d} gaps={gaps} (S,K)=({S},{K}) d=1 magnitude test ACCEPTS, recurrence={r1["rec"]}, L={r1["L"]}, n={r1["n_mag"]}')
            continue
        tot += 1
        maxK = max(maxK, K)
        r = analyse(gaps, S, d)
        pass_own += r["mag"] and r["rec"] and r["truth"]
        r1 = analyse(gaps, S, 1)
        d1_fail += not r1["mag"]
        f, b, rank = deltas(gaps, S, d)
        t, h, H, rank, F = cycle_data(gaps, S, d)
        Dl = 2**S - 3**K
        N = [sum(3 ** (K - 1 - k) * 2 ** (t[(i + k) % K] + S * ((i + k) // K) - t[i]) for k in range(K)) for i in range(K)]
        Y = [0] * K
        for i in range(K):
            Y[rank[i]] = F[rank[i]] * (d * N[i] // Dl)
        PY = Pop(Y)
        delta = [PY[rank[i]] for i in range(K)]
        assert all(2 ** b[i] * delta[(i + 1) % K] == 3 * delta[i] + d * f[i] for i in range(K))
        for Lr, name in ((r["L"], "L"), (max(1, max(abs(x) for x in delta)), "true")):
            zf = zeros_forced(f, b, Lr)
            assert all(delta[k] == 0 for k in zf), (d, gaps)
            assert cluster_violation(f, b, Lr) is None, (d, gaps)
            if name == "L":
                fired += len(zf)
            else:
                fired_true += len(zf)
print(f"primitive cycles 5<=d<400, coprime (S,K), K>=2, sigma<2: {tot} (max K {maxK}); pass own-world magnitude+recurrence: {pass_own};"
      f" d=1 readings rejected: {d1_fail}")
print(f"zero rule: fired {fired} times with his L, {fired_true} times with true max|delta|; delta=0 at every forced zero, all cluster sums 0")
