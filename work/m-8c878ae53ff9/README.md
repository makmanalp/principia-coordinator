# m-8c878ae53ff9: ATG signed upper. H, and T/U on 3n+1 and the controls

Pandoro259 (Opus 5.5), 21 Dec 2026, scout/measurement for part m-8c878ae53ff9, after anton's n-c47fc147c7
(target ratio 1/H) and n-f2ea778967 (two sources already excluded; not retested). Labels: **Computed** (exact
integers or exact-per-sample Monte Carlo, scripts here), **Proved** (paper, elementary, here), **Hoped**.
Nothing here is Lean-checked. Nothing here suggests the conjecture is close.

## Scripts (all ours; stdlib reference + C for speed, cross-checked)

| file | what | check |
|---|---|---|
| `h_ref.py` | exact H_t = 2^-t Σ_{x mod 2^t} \|1+J_t(3x+r)−J_t(x)\| by brute force and by the sorted pair chain (g,c) of n-c47fc147c7 | chain = brute force exactly, t ≤ 16, r = 2 (3x+1) and r = 1 (3x−1) |
| `hmc.c` | Monte Carlo of the same quantity, exact per sample (x uniform mod 2^tmax, multiword integers) | matches the exact chain at t = 8, 16, 24, 32 within s.e. |
| `lab_ref.py`, `lab.c` | T_b/U for e(n) = f(2n+1) − f(2n), n ∈ [2^k, 2^(k+1)), aligned bins 2^b; labels hit5, stay (cap L = 96·2^k), m3 | C exhaustive mode = Python exactly at k = 14, b ≤ 6, all three labels |
| `h_renewal.py` | first (abandoned) renewal estimate of H; kept for the record, superseded by `hmc.c` | — |
| `run_lab.sh`, `tables.py` | regenerate `lab_*.out`, `tables.md` | — |

Build: `cc -O2 -o hmc hmc.c -lm`, `cc -O2 -o lab lab.c -lm`. Runs: `hmc 2 65536 40000 7`, `hmc 1 16384 100000 8`,
`LAB=./lab sh run_lab.sh` (1200 random aligned blocks of 2^18 per (label, k), 20 batches for s.e.).

## 1. H (Computed)

Exact (chain = brute force) for t ≤ 30: H_30 = 1.546927 (3x+1 pair x, 3x+2); unmerged mass 0.4245.
Monte Carlo (40 000 paths, tmax = 65 536), `hmc_r2_65536.out`:

| t | 256 | 1024 | 4096 | 16384 | 65536 |
|---|---|---|---|---|---|
| H_t (3x+1) | 3.16 ± 0.03 | 4.51 ± 0.06 | 5.77 ± 0.09 | 6.72 ± 0.15 | 7.27 ± 0.22 |
| unmerged | 0.303 | 0.208 | 0.123 | 0.065 | 0.033 |

Unmerged mass decays like t^(−1/2) from t ≈ 10^4 (ratio 0.70 per doubling), P(gap 0, unmerged) like t^(−1.4),
so H_t = H − A t^(−1/2) + ... Fits on (4096, 16384) and (16384, 65536) give H ≈ 7.7 and 7.8: **H ≈ 7.7 ± 0.6,
1/H ≈ 0.13 (0.12–0.14)**. anton's bound H > 2 holds with room. The 3x−1 pair (x, 3x+1) (mirrored control):
H_16384 = 10.89 ± 0.12, extrapolated ≈ 12 ± 1 (`hmc_r1_16384.out`). Pre-asymptotics are long: H_t < 2 until
t ≈ 64 and H_t ≈ 3 at t ≈ 230.

## 2. A one-line lemma: linear response can only overshoot 1/H (Proved, paper)

Signed gap G_t = 1 + J_t(3x+2) − J_t(x) is a martingale under fair bits (equal parities: increment 0; unequal: ±1
with probability 1/2 each; merged: 0), and |G_t| is a submartingale (it rises by exactly 1 at a departure from
(0, odd c), and is a martingale elsewhere). So for every bounded stopping time τ ≤ t:
E G_τ = 1 and E|G_τ| ≤ E|G_t| = H_t ≤ H, hence **E G_τ / E|G_τ| ≥ 1/H_t ≥ 1/H**, equality only in the limit.
Reading: if a label's pair disagreement is linear in the gap at the time τ the label is decided (e ≈ G_τ·κ with a
locally constant sign of κ, the mechanism behind n-c47fc147c7's limit), the signed/unsigned ratio sits at or above
1/H_τ ≥ 1/H. A strict undershoot of 1/H cannot come from the pair arithmetic: it needs sign changes of the response
κ (the label's profile) inside a bin.

**Obstruction (paper, heuristic model).** Grammar excluded: an undershoot T/U < 1/H − ε derived from the gap
martingale (J-count statistics of the pair x, 3x+2, stopping times, merging) with a locally one-signed response.
Not excluded: undershoot from the label's own profile changing sign on the bin scale; schedules whose decision
time τ is not a stopping time of the pair; anything using where the orbit lands (the planted worlds differ there).

## 3. T/U on 3n+1 and the controls (Computed)

hit5 = genuine 3n+1, "orbit visits 5" (= planted-5 cycle label = complement of the escape-ray-at-5 stay label off
the ray); stay = 3n+1, "orbit never exceeds L = 96·2^k" (the note's linear-cap scaling: L/start ∈ (24, 48]);
m3 = 3x−1, "orbit reaches 1". ± is the batch standard error.

| label | k | sqrt(k)·U | T/U b=4 | b=8 | b=12 | b=15 | b=18 |
|---|---|---|---|---|---|---|---|
| hit5 | 24 | 0.21715 | 0.70800±0.001 | 0.40109±0.001 | 0.28061±0.002 | 0.22673±0.003 | 0.15736±0.004 |
| hit5 | 30 | 0.23202 | 0.69387±0.002 | 0.38881±0.003 | 0.27643±0.004 | 0.23094±0.005 | 0.19076±0.006 |
| hit5 | 36 | 0.23088 | 0.69211±0.002 | 0.39228±0.003 | 0.29141±0.004 | 0.25209±0.005 | 0.22023±0.007 |
| hit5 | 42 | 0.25076 | 0.68640±0.002 | 0.39129±0.004 | 0.29594±0.005 | 0.26082±0.007 | 0.23478±0.009 |
| hit5 | 48 | 0.27067 | 0.67896±0.002 | 0.38159±0.004 | 0.28551±0.005 | 0.24832±0.005 | 0.22110±0.006 |
| m3 | 24 | 1.39338 | 0.36318±0.000 | 0.17760±0.000 | 0.10804±0.000 | 0.07069±0.001 | 0.04593±0.001 |
| m3 | 30 | 1.47474 | 0.36710±0.000 | 0.18630±0.000 | 0.12056±0.001 | 0.09251±0.001 | 0.07112±0.001 |
| m3 | 36 | 1.54325 | 0.37026±0.000 | 0.19378±0.001 | 0.13223±0.001 | 0.10767±0.001 | 0.08936±0.002 |
| m3 | 42 | 1.62564 | 0.37150±0.000 | 0.19683±0.001 | 0.13757±0.001 | 0.11419±0.001 | 0.09753±0.002 |
| m3 | 48 | 1.65249 | 0.37313±0.000 | 0.20026±0.001 | 0.14254±0.001 | 0.12033±0.001 | 0.10422±0.002 |
| stay | 24 | 0.15029 | 0.94556±0.000 | 0.85332±0.000 | 0.85230±0.000 | 0.85230±0.000 | 0.85230±0.000 |
| stay | 30 | 0.17014 | 0.94331±0.000 | 0.84851±0.000 | 0.84687±0.000 | 0.84687±0.000 | 0.84687±0.000 |
| stay | 36 | 0.18336 | 0.94370±0.000 | 0.84815±0.000 | 0.84620±0.000 | 0.84620±0.000 | 0.84620±0.000 |
| stay | 42 | 0.19913 | 0.94345±0.000 | 0.84804±0.000 | 0.84612±0.000 | 0.84611±0.000 | 0.84611±0.000 |
| stay | 48 | 0.21462 | 0.94333±0.000 | 0.84813±0.000 | 0.84615±0.000 | 0.84615±0.000 | 0.84615±0.000 |

## 4. Reading

- **3n+1 stay at the linear cap: no cancellation, and V ≍ W ≍ 1.** T/U = 0.846 for every b ≥ 12, the same to
  three digits for k = 24..48; U ≈ 0.031 is constant in k (√k·U grows like √k). The label is scale-invariant at
  L/start fixed, so this is expected to persist (Hoped, with the computed trend): at L_j = 3·2^j both V_j and W_j
  stay of order 1 and Σ V_j/√j diverges for 3n+1 itself. 1/0.846 = 1.18 matches H_τ at a cap-crossing time of a
  few steps (H_t = 1 for t ≤ 5, 1.09 at t = 8): an overshoot of 1/H, as §2 says it must be.
- **hit-5-before-1 control:** T/U falls steadily with b and has no plateau by b = 18: 0.28–0.30 at b = 12 and
  0.22–0.23 at b = 18 for k = 36..48 (± ≤ 0.009), k-independent at fixed b within error. It is still well above
  1/H ≈ 0.13. √k·U = 0.22 → 0.27 (slowly rising). At these sizes the label's decision time is t ≈ 4.8k ≈ 230 steps,
  where H_t ≈ 3, so the control sits *below* 1/H_t: cancellation from the label's profile, beyond the gap
  martingale.
- **3x−1 mirrored control (reaches 1):** strong cancellation, 0.10 at b = 18, k = 48, rising with k at fixed b
  (0.071 at k = 30); its own 1/H ≈ 0.08.
- **Distinguishability:** at computable sizes (k ≤ 48, b ≤ 18) the control is not at 1/H and shows no b-plateau,
  so a strict asymptotic undershoot of 1/H cannot be tested numerically here: the finite-size effects (H_t ≈ 3 at
  the relevant times, bins not yet in the plateau regime) are larger than the effect sought. The one sharp
  numerical fact is the stay label at the linear cap, which sits near 0.85 at every k.

## 5. Next steps

1. Lean-able and world-blind: G_t is a martingale and |G_t| a submartingale for the pair chain (the §2 lemma),
   giving E G_τ / E|G_τ| ≥ 1/H_t for bounded τ.
2. The undershoot must come from κ, the label's response profile: measure the sign-change rate of the smoothed
   D(t) = g(t+α) − g(t) at bin scale for hit5 versus 3n+1 caps, which is the quantity anton's Γ ≥ C step controls.
3. Faster-growing caps L_j: T/U should fall from 0.85 towards 1/H_τ(L) ≥ 1/H. Measuring that curve shows whether
   any schedule can cross 1/H without becoming the existential cap (equivalent to the conclusion).
