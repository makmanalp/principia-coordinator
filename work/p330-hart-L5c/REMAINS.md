# #501 L5: what remains after L5(c) (Pandoro330, 22 Dec 2026)

Landing: `Collatz/Community/Ledger/HartLeafCharging.lean` (check 7fc2c0bf35a34ea7a4011367a1ec3ae1; first try 7338ac55 failed on an ambiguous `oddCount`),
namespace `CollatzConjecture.AffineCriterion.HartTransfer.Charge`, imports `HartSampleTail`.
Source copy here.

## What L5(c) gives

- `Changed g n := g n ≠ g (n+1)`; `exists_changed_of_ne(')`.
- `armStep_iter_natCast`, `label_armIter` (FinDefect carries labels along `armStep^[t]` for
  `x ≥ 2^t D₀`), `armIter_ge` (`x / 2^t ≤ armStep^[t] x`).
- `vfl r j = ⌊3^j r⌋₊`, `vfl_succ`, `vfl_mono`, `step_grade` (comparison (4)), `cross_grades`,
  `near_change`, `Site r E j n` (n within E+1 of v_j, or 2v_j, 3v_j, 3v_j+1), `charge_pointwise`.
- `good_arm`: `armV h c t (armBits (u 3^h z + c)) ≤ M`, `t > 0` ⇒ state `3^j (u z/2^t) + e`,
  `|e| ≤ M²`, `|j − t/2| ≤ √t log M`, `j = h + oddCount`.
- `arm_data`, `charge_leaf` (pointwise charging on a leaf at a good test).
- `card_filter_fiber_le`, `card_charge_le` (count through fibres of `z ↦ f⌊αz⌋ + o`; per-window
  bound `c` on windows of length `⌊1/α⌋+1`), `vfl_eq_floor` (`vfl (u z/2^t) j = ⌊(3^j u/2^t) z⌋`).
- `PrevFail` (`prevFail_succ_iff`: `PrevFail (i+1) ↔ SampleFail i`), `band H T₀ M i`,
  `siteTypes E` (2E+2 offsets around v_j, plus (2,0,0),(3,0,0),(3,1,0)), `site_types`.
- **`charge_card`** (main): ℕ card inequality on a window `Ico lo (lo+L)`:
  #{labels differ} ≤ #{SampleFail n} + Σ_{i≤n} Σ_{j∈band i} Σ_{τ∈siteTypes E}
  #{PrevFail i z ∧ Changed g (τ.1·vfl(u z/2^{t_i}) j + τ.2.1 − τ.2.2)}.
  Hypotheses: `0 < u`, `h₁ h₂ ≤ H`, `0 < T₀`, `M² ≤ E`, all arm values `≥ 2^{t_i}(D₀+2E+3)` for i ≤ n.

Grades decision: `u = w^J`, `h₁ = e₀`, `h₂ = e₁` (no difference needed).

## Next (L5(d) / L6): exact remaining steps

1. Per term of `charge_card`: rewrite `vfl` with `vfl_eq_floor`, apply `card_charge_le` with
   `P = PrevFail i`, `Q m = Changed g (m − s)`, `α = 3^j u / 2^{t_i}`; `hP` from
   `sample_fail_card` (via `prevFail_succ_iff`, n = i−1, N = t_{i−1}) for i ≥ 1, trivial
   `≤ ⌊1/α⌋+1` for i = 0. Gives `#Changed in Icc(site lo, site(lo+L)) · (W + 1 + 2·2^{t_{i−1}}) q_{i−1}`.
2. Needs `W = 2^{t_i}/(3^j u) ≥ 2^{t_{i−1}}` for j in band: `j ≤ t_i/2 + √t_i log M`, `u ≤ 2^B`,
   so `log₂ W ≥ t_i(1 − log₂3/2) − √t_i log M log₂3 − B ≥ t_i/32` once `T₀ ≥ C₀(1+B)²`, C₀ large
   (Hart's `d = 0.2075`).
3. Octave of the sites: `site ≈ 3^j u Z / 2^{t_i}` ⇒ `l = k − t_i + j log₂3 + log₂u + O(1)`, (16);
   `k/2 ≤ l ≤ k` from `t_i ≤ k/4` and the band.
4. Sum: `#band_i ≤ 2√t_i log M + 1`, `#siteTypes ≤ 2E + 5`, Σ_i √t_i λ^{i−1} ≪ √T₀ ≪ 1 + B,
   no-good-test term `sample_fail_card` with n = last test (`t_n ≤ k/4`).
5. Bridge x ∈ [X,2X) ↦ z (not done): per residue h mod H, `leaf_class` gives
   `x = r_h + M₀^J 2^{t_h} z`, so x ↦ `leafParam J x` is injective on the class, image a window
   `[lo_h, lo_h + L_h)` with `L_h ≈ X/(M₀^J 2^{t_h})` ± 1; the arms of `adj_leaf` are
   `eval₀/eval₁ = w^J 3^{eₖ} z + cₖ` (check that form against `ArmState.eval₀` before use:
   `charge_card` wants `u * 3^h * z + c` with u = `(w^J : ℤ)`).
6. Then L6 as in work/p321-hart-transfer/PLAN.md (fix J, sup-norm → octave power via
   `octave_transfer_rpow`).
