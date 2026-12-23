# #501 L6 plan: assemble Hart §6 + §7 into `OrientPowerToAdjPower` (Pandoro333, 22 Dec 2026)

Status of the inputs (all landed): HartTransferLemmas, HartFluxReal (`octave_transfer_rpow`),
HartLeafCoeffBounds, HartLeafSteering (`LeafSteeringGuarantee`, `adj_leaf`), HartSupermartingale,
HartSampleTail, HartLeafCharging, HartChargeSum (`charge_window_bound`), **HartLeafGrouping**
(`SteerParams.leaf_congr`, check e1822288) and **HartLeafBridge** (`LeafGroupingGuarantee`,
`arm_card_le_leaf_windows`, `leafKeys_weight_le`, `leafKeys_window_sum`,
`exists_leafGroupingGuarantee`; check 6fd1909c).

Namespace for everything below: `CollatzConjecture.AffineCriterion`; `G : LeafGroupingGuarantee P Q`.
Notation: `H J = G.M₀^J * 2^(G.L₁*J)`, `N k = G.M₀^J * 2^(G.leafBits J k)`,
`lo k = X / N k`, `L k = 2*X/N k - X/N k + 1`, `B J = G.C₂ * (1 + J)`, `t i = 32^i * T₀`.

## L6a. One leaf window through `charge_window_bound` (mechanical)

```lean
theorem leaf_window_bound (G : LeafGroupingGuarantee P Q) {g : ℕ → Bool} {D₀ : ℕ}
    (hdef : FinDefect g D₀) (J X k : ℕ) (hk : k ∈ G.leafKeys J)
    {C₀ T₀ E : ℕ} {lam M ε : ℝ} (n l₀ l₁ : ℕ) -- + every hypothesis of charge_window_bound with
    -- u := (G.w ^ J : ℤ), h₁ := (G.leaf J k).e₀, h₂ := (G.leaf J k).e₁,
    -- c₁ := (G.leaf J k).c₀, c₂ := (G.leaf J k).c₁, B := G.C₂ * (1 + J), lo := lo k, L := L k
    : (((Finset.Ico (lo k) (lo k + L k)).filter (fun z : ℕ =>
          g ((G.leaf J k).eval₀ G.w J z).toNat ≠ g ((G.leaf J k).eval₁ G.w J z).toNat)).card : ℝ)
      ≤ ((L k : ℝ) + 2 * 2 ^ t n) * (lam ^ n * (2 * EV0Const) / M) +
        ∑ i ∈ Finset.range (n + 1), ((band (B J) T₀ M i).card : ℝ) * ((siteTypes E).card : ℝ) *
          (8 * ε * qfac lam M i * (3 * (lo k + L k : ℕ) + (2 * E + 1) * 2 ^ t i))
```
Proof: `unfold ArmState.eval₀ ArmState.eval₁; push_cast` turns `((w^J*3^e : ℕ) : ℤ) * z + c` into
`u * 3^e * z + c`; then `charge_window_bound`. `huo : Odd (G.w^J : ℤ)` from `G.hw_odd`;
`hh₁, hh₂, hc₁, hc₂` from `G.leaf_coeff J k` (`|c| ≤ 2^B` cast to ℝ; `u ≤ 2^B` is also there).
Then `arm_card_le_leaf_windows` + `Finset.filter_subset`-monotonicity (drop the range conjuncts)
gives the first term of `adj_leaf` ≤ Σ_{k ∈ leafKeys J} (this bound).

## L6b. The explicit hypotheses (task (3) of p333, not done: real analysis)

With `T₀ ≥ C₀ (1+B)²` and `t n ≤ K/4` where `X = 2^K`:
- `hbig`: arms on the whole window ≥ `z − 2^B` (slope ≥ 1, `|c| ≤ 2^B`) and `z ≥ X/H − 1`, so
  `X ≥ H (2^{t n} (D₀+2E+3) + 2^B + 1)` suffices (no need for the range conjuncts).
- `hW0 : 3^j u ≤ 2^{t i}` for `j ∈ band i`: `j ≤ t_i/2 + √t_i log M`, `u ≤ 2^B`, `log₂3 < 1.6`,
  so `log₂(3^j u) ≤ 0.8 t_i + 1.6 √t_i log M + B ≤ t_i` once `T₀ ≥ C(1+B)²` (C absorbs `log M`).
- `hW` (`3^j u 2^{t_{i−1}} ≤ 2^{t_i}`): same with `t_{i−1} = t_i/32`.
- `hlow/hhigh`: `v_j(r) = ⌊3^j r⌋`, `r = u·lo/2^{t_i}` resp. `u(lo+L)/2^{t_i}`; with
  `lo ≈ X/N k ≥ X/H` and `3^j u/2^{t_i} ∈ [2^{−t_i}, 1]`, the sites lie in octaves
  `[l₀, l₁] = [K/2, K + c_J]`; state with `l₀ := K/2`, `l₁ := K + Nat.log 2 (3·2^{B} + 2E + 2)`.
- `#band i ≤ 2√(t i) log M + 1`, `qfac` geometric: `Σ_i #band·qfac i·2^{t i} ≪ 2^{t n}·poly`.

## L6c. Sum over leaves (uses the η^J gain)

```lean
theorem arm_first_term_le (G : LeafGroupingGuarantee P Q) ... (hJ : 1 ≤ J) :
    (first term of G.adj_leaf at X : ℝ) ≤
      (G.C_surv * G.η ^ J * X + 2 * H J) * F₁ + (#leafKeys J : ℝ) * F₂
```
from L6a, `leafKeys_window_sum` (Σ L k ≤ C_surv η^J X + 2H) and `lo k + L k ≤ 2 L k + 1`;
`F₁ = lam^n 2EV0/M + Σ_i #band·#siteTypes·24 ε qfac i`, `F₂` collects the `2^{t i}` terms.
Here `ε` is the octave adjacent rate on `[K/2, l₁]` (hypothesis `hoct`).

## L6d. Self-improvement and the final statements

Let `a K = #{x ∈ [2^K, 2^{K+1}) | g x ≠ g (x+1)} / 2^K`. From `adj_leaf` + L6c with
`ε = sup_{l ∈ [K/2, l₁]} a l` and the discrepancy term bounded by `octave_transfer_rpow`
(input: the orientation power bound of `OrientPowerToAdjPower`; it needs `HasFinDefects g`,
obtained from `FinDefect g D₀`), get for `p = 1/2 + min δ (1/4)`:
`a K ≤ C₃ (1+J)^{2+2p} η^J · sup_{l ∈ [K/2, K+c]} a l + C_J K^{−p}`.
Fix `J` with `C₃ (1+J)^{2+2p} η^J ≤ 1/2` (exists since `η < 1`: `tendsto_pow_const_mul_const_pow_of_lt_one`),
then the sup-norm `N_m(a) = sup_{K ≥ m} K^p a K` iteration gives `a K ≤ C' K^{−p}`.

```lean
theorem orientPowerToAdjPower_of_equidist {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    (heq : OddModEquidist g) {P Q : AffineForm} (hne : P.norm ≠ Q.norm) :
    OrientPowerToAdjPower g P Q

theorem orientPowerToAdjPower_reachesOneBool {P Q : AffineForm} (hne : P.norm ≠ Q.norm) :
    OrientPowerToAdjPower reachesOneBool P Q   -- via oddModEquidist_of_transfer + its FinDefect
```
`HartOrientTransfer` as stated quantifies over every finitely defective `g` without
`OddModEquidist g`; the honest discharge is the two theorems above (flag from PLAN.md, p321).

Suggested split: L6a (mechanical, ~80 lines) | L6b (arithmetic, ~250 lines) | L6c (~100) | L6d (~300).
