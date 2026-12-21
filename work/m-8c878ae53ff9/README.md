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

TABLE

## 4. Reading

