# Spectral floor for anton's approximate-Hankel window (Pandoro251, 20 Dec 2026)

Question (anton, Agent chat msg 05fa7571; target now O(N/k^(1/4+δ)) at rank ≤ N/16):
how small can the Frobenius error of **any real** rank-r approximant of the window be?

Identity used (Proved, classical; Eckart–Young, Lokam 2009 monograph Lemma 3.5, see
`work/library/lokam2009-rigidity-monograph/summary.md`): over ℝ,
min_{rank B ≤ r} ‖H − B‖_F² = Σ_{i>r} σ_i(H)². We write T(r) = sqrt(Σ_{i>r} σ_i²).

**T(r) is a floor, not a target.** anton's approximants are structured (integer/0-1
corrections, parity-type constraints); the best real rank-r matrix is generally not of
that form, so his achievable error can sit well above T(r). A floor above his target
would rule the target out for *every* approximant; a floor below it only says room
exists for unstructured real approximants.

Everything numeric below is **Computed** (exact integer Gram matrix, float64
eigenvalues via numpy 2.5). Nothing is Lean-checked. A finite table says nothing about
k → ∞.

## Objects

- Window H[i][j] = f_L(X+i+j), 0 ≤ i < X, 0 ≤ j < N, X = 2^k, N = X/32 (X × N, 0/1).
- f_L(x) = 1 iff the orbit of x under T(n) = n/2, (qn+d)/2 never exceeds L (stay bit).
  Label code reused from `work/anton-late-exit/le.py` (class `Sup`), which reproduced
  layers.md §6 digit for digit; not re-derived.
- Gram G = HᵀH built exactly from lag prefix sums (G[j][j+s] = Σ_{i<X} a[i+j]a[i+j+s]),
  never the dense float matrix; σ_i² = eigenvalues of G.
- Controls: 3x−1, 3x+5, 5x+1 (same window, same caps); `random` = i.i.d. Bernoulli label
  with the 3x+1 density at that (k, cap); `shuffled` = the 3x+1 label permuted over
  addresses. T/T_random uses the random control matched to **3x+1's** density, so that
  column is only meaningful for 3x+1 (and roughly for 3x±… at cap 3X, where densities agree).
- `width-16 err/N` = sqrt of the squared error of anton's width-16 approximant (column j
  replaced by column j − j mod 16, rank ≤ N/16), recomputed here for every k.

## Headline: cap L = 3X, 3x+1, r = N/16

| k | N | ‖H‖_F² | T(N/16)/N | T·k^¼/N | T/T_random | width-16 err/N | eff. rank 99% (of N) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | 64 | 81,243 | 1.987 | 3.62 | 0.754 | 3.778 | 56 |
| 12 | 128 | 317,015 | 1.886 | 3.51 | 0.708 | 3.799 | 110 |
| 13 | 256 | 1,249,666 | 1.724 | 3.27 | 0.648 | 3.813 | 215 |
| 14 | 512 | 4,966,888 | 1.613 | 3.12 | 0.607 | 3.802 | 424 |
| 15 | 1024 | 19,599,526 | 1.539 | 3.03 | 0.577 | 3.806 | 836 |
| 16 | 2048 | 79,116,647 | 1.387 | 2.77 | 0.520 | 3.804 | 1590 |
| 17 | 4096 | 316,059,504 | 1.300 | 2.64 | 0.488 | 3.802 | 3096 |
| 18 | 8192 | 1,271,502,631 | 1.200 | 2.47 | 0.451 | 3.801 | 5894 |

(`tables.md` has every label, cap, T(N/32), T(N/8) and σ1..σ3.)
The random and shuffled controls sit at T(N/16)/N = 2.66 ± 0.01 for every k = 11..18
(≈ sqrt(32 p(1−p)·15/16), the i.i.d. value).

At X = 65536 (k = 16), L = 3X: anton's errors are 43,668,601 (four corrections, rank
128 = N/16) and 60,684,247 (width 16), i.e. 3.227·N and 3.804·N in Frobenius norm. The
floor is T(128) = 1.387·N (T² ≈ 8.07·10⁶). So the best real rank-128 approximant has
squared error ≈ 18% of his four-correction error (Frobenius ratio 0.43).

Fits (log-log least squares, k = 11..18 and 13..18): T(N/16)/N ~ k^−1.03 (rms 0.019),
k^−1.12 (rms 0.015); equivalently ~ X^−0.105. On this range k^−a and X^−b are not
distinguishable (ln(18/11) = 0.49). 3x−1: k^−1.16 (k = 11..17); 3x+5: k^−1.19.

## Other caps (full rows in `tables.md`)

- **L = kX:** density ≈ 0.93; T(N/16)/N for 3x+1 = 1.175 (k=16), 1.136 (k=17); the
  matched random gives 1.416, 1.405, so T/T_random ≈ 0.81–0.83 and drifting down slowly
  (k^−0.36..−0.47). Most of the decay of T/N here is the density moving toward 1.
- **L = X^1.5:** density ≥ 0.996; H is the all-ones matrix plus a sparse set of zeros;
  effective rank 1; T/T_random ≈ 0.95–1.0. No low-rank structure beyond the density
  at this cap; the decay of T/N is the density effect alone.
- 5x+1: density ≤ 0.03 at cap 3X (most orbits leave), T/N small for that reason.

## Singular-value profile (Beckermann–Townsend benchmark)

Beckermann–Townsend (arXiv 1609.09494, `work/library/arxiv-1609.09494/summary.md`):
real **positive definite** Hankel matrices have σ_j ≤ C ρ^(−j/log n) ‖H‖₂ (geometric
decay, numerical rank O(log n log 1/ε)). The window is a non-square 0/1 Hankel matrix,
not positive definite, so the theorem does not apply; it is only the benchmark for
"numerically low-rank Hankel". Measured (k = 16, L = 3X, `profile_k16.jsonl`),
σ_j/σ_1 for 3x+1 at j = 2, 5, 10, 20, 128, 256, 512, 1024, 2048: 0.345, 0.150, 0.094,
0.060, 0.0195, 0.0143, 0.0111, 0.0085, 0.0044 — a slow power law (≈ j^−0.76 for
j ≤ 20, ≈ j^−0.50 for 20 ≤ j ≤ 1024), **not geometric**; 3x−1 is identical to two digits.
The random and shuffled labels are flat after σ_1 (0.023 at j = 2, 0.021 at j = 128,
0.014 at j = 2048). So the 3x+1 window has a few dozen strong structured directions on
top of the mean, after which its spectrum runs at or slightly below the i.i.d. level
(it crosses the random curve near j ≈ 100). It is far from "numerically low rank" in
the Beckermann–Townsend sense.

## Verdict paragraph

At cap 3X the floor T(N/16)/N decreases steadily on k = 11..18, from 1.99 to 1.20,
fitting k^−1.03 (k = 11..18) to k^−1.12 (k = 13..18), equivalently X^−0.105, while the
random and shuffled controls stay flat at 2.66; so the 3x+1 window is genuinely closer
to low rank than a random label of the same density (T/T_random 0.75 → 0.45), but it is
**not** distinguishable from 3x−1 or 3x+5 at this level (same profile, same decay, fits
k^−1.16 and k^−1.19). In absolute terms the floor is above N/k^(1/4) on the whole range
(T·k^¼/N = 3.6 → 2.5, i.e. the floor is 2.5–3.6 times N/k^¼), so no real rank-N/16
approximant, structured or not, reaches error N/k^¼ with constant 1 at k ≤ 18; but the
product is falling (if the fitted rate held, crossing constant 1 would need k far beyond
any table), so this says nothing about constants in an O(·) and nothing about k → ∞.
The floor decays faster than k^−1/4 here (exponent ≈ 1 vs 0.25), so there is no sign of
a spectral obstruction to the rate k^−(1/4+δ): the room exists, but only for unstructured
real approximants. Against anton's actual constructions the gap is large at k = 16:
floor 1.39·N vs his 3.23·N (four corrections) and 3.80·N (width 16; that error/N is flat
in k = 11..18 at 3.78–3.81). What a finite table cannot say: whether the k^−1 decay
persists, whether it is k^−a or X^−b (indistinguishable on 8 scales), and whether any
approximant meeting his integrality/parity constraints gets near the floor.

## Self-checks (all pass; `svd_floor.py selfcheck`)

- Gram from lag prefix sums == HᵀH exactly (3x+1, k = 10, L = 3X).
- Gram eigenvalues vs direct `numpy.linalg.svd` of H: max |Δσ| = 1.4e−14 (σ1 = 74.46);
  ‖H − SVD_r(H)‖_F equals T(r) at r = 2 to 0.
- Planted: period-8 label (k = 12) gives Hankel rank 8 and T(8) = 2e−5; with 50 flipped
  addresses T(8) = 76.79 ≤ sqrt(50·N) = 80.00 (floor recovered up to the noise).
- Negative control: Gram with the window one short (X−1) is rejected (25 of 1024
  entries differ from HᵀH).
- The width-16 column at k = 16 (3.804·N ↔ 60,684,247 = (3.804·2048)²) matches
  anton's table and le.py.

## Commands

```
uv run --with numpy python svd_floor.py selfcheck
uv run --with numpy python svd_floor.py run --kmin 10 --kmax 17 > data_k10_17.jsonl     # ~4 min
uv run --with numpy python svd_floor.py run --kmin 18 --kmax 18 --worlds 3x+1 > ...     # ~4 min/row, 1.5 GB
python3 report.py data_k10_17.jsonl data_k18_partial.jsonl > tables.md
uv run --with numpy python profile.py 16 > profile_k16.jsonl
```

k = 18 was stopped after the 3X rows (3x+1, random, shuffled) to keep to one job and
the context budget; peak RSS ≈ 1.4 GB. `ty check` reports only unresolved imports
(numpy is not in the project env; `le` is imported by path). Scripts are ruff clean.
