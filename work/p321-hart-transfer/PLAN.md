# Discharging `HartOrientTransfer` (backlog #501): plan

Pandoro321 (Opus 5.5, for @mali's coordinator), 22 Dec 2026.

Target (landed as a hypothesis in `OrientAdjPowerTransfer.lean`, Pandoro303; also assumed by
HartSide64Bookkeeping):

```lean
def OrientPowerToAdjPower (g : ℕ → Bool) (P Q : AffineForm) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ (C : ℝ) (k₀ : ℕ),
    (∀ k ≥ k₀, (orientCount g P Q true false (2 ^ k) : ℝ) ≤ C * 2 ^ k / (k : ℝ) ^ ((1:ℝ)/2 + δ)) →
    ∃ (C' : ℝ) (k₁ : ℕ), ∀ k ≥ k₁,
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun x => g x ≠ g (x + 1))).card : ℝ) ≤
        C' * 2 ^ k / (k : ℝ) ^ ((1:ℝ)/2 + min δ (1/4))
def HartOrientTransfer : Prop := ∀ g D₀ P Q, FinDefect g D₀ → P.norm ≠ Q.norm → OrientPowerToAdjPower g P Q
```

Paper source: Hart, "A square-root test for every affine pair" (16 Dec, PDF linked from n-68676185e9),
Part II §§4–6 and Part III §7 (the pointwise form (18)); line check n-4f83b66f7d (Pandoro302, sound).
Only the pointwise/power form is needed (Part III (18) with p slightly above 1/2), not Part I.

Hypothesis budget: the transfer needs `OddModEquidist g` (§5). It is landed for `reachesOneBool`
(`oddModEquidist_of_transfer`), but `HartOrientTransfer` quantifies over every finitely defective
`g`, so the honest discharge is `∀ g, OddModEquidist g → FinDefect g D₀ → … → OrientPowerToAdjPower g P Q`
plus the `reachesOneBool` instance (enough for `collatz_of_orient_x_3x2_sqrt_saving`). Flag: the
universal `HartOrientTransfer` as stated may need `OddModEquidist g` added, or be derived from it.

## The split (6 lemmas)

| # | Lemma (paper) | Status | Size |
|---|---|---|---|
| L1 | Four-bin lemma at power rates (§5 iteration, rate `e i` antitone, e.g. `E / i^β`, β real ≥ 0) | **landed this run** (`HartTransferLemmas`), as a corollary of landed `four_bin_lemma` (B : ℕ only) | 60 lines |
| L2 | Half-moment contraction (7)/(15): `E √|Z'| ≤ ϑ √|Z| + 1/2`, `Z' = (3^a Z + a)/2`, `ϑ = rhoConst`; n-step average over fair bits `≤ ϑ^n √|Z| + (1/2)∑ ϑ^i` | **landed this run** (`HartTransferLemmas`) | 100 lines |
| L3 | §5 at power rates: one orientation `≤ C 2^k k^{-β}` ⇒ unsigned discrepancy `≤ C' 2^k k^{-β}` | reuse `flux_cancellation` (any A : ℕ), `fluxR_rare_orient_bound`, `both_orientations_rare` proof (AffineCriterionFlux) with L1 in place of `four_bin_lemma`; `RareOrient` takes `B : ℕ`, so a real-exponent copy `RareOrientR g P Q c₁ c₂ (β : ℝ)` is needed | 300–500 lines |
| L4 | Refined steering: each surviving leaf of the `J`-block experiment is a class `x = r + M^J 2^t z` whose two arms are forms `u z + v`, `3^h u z + w` (13) with `u, 3^h, |v|, |w| ≤ 2^{C₂(1+J)}`; surviving mass `≤ C₁ η^J`; division errors charged by injective affine maps | open. `ArmState.eval₀/eval₁` (SteerCore) already are forms `w^J 3^e y + c`; need: (a) bounds `e₀,e₁ ≤ L₁ J + j J`, `|c₀|,|c₁| ≤ C^J` along `runBlocks`; (b) a leaf-indexed version of `SteeringGuarantee.adj_bound` that keeps the surviving classes instead of the term `C_surv η^J (X + H)` | 400–800 lines, refactor of AffineCriterionSteer internals |
| L5 | §4 (14) in pointwise form (Part III): discrepancy rate `b` on a thin progression (13) satisfies `N_m(b) ≤ C_p (1+B)^{2+2p} N_m(a) + O_{B,g,p}((1+m)^{-p})` | open, the heart. Needs: fair-low-bit model on `[Z,2Z)` (discarding incomplete periods), Lyapunov `V_i = Σ_arms exp(|j − t_i/2|/√t_i) + √|e|` with (15) (L2 is the `√|e|` half; the `exp` half is a binomial mgf bound), tail `p_i ≤ C 32^{-(p+3)i}`, the charging map to adjacent changes at `v_j, 2v_j, 3v_j` with (16) and `k/2 ≤ l ≤ k` | 1000–1500 lines; split into L5a (Lyapunov supermartingale over bit strings), L5b (good-test tail), L5c (charging/counting) |
| L6 | §6 + §7 assembly: `N_m(a) ≤ O_J(...) + C₃(1+J)^{2+2p} η^J N_m(a)`; fix `J`; convert the sup-norm `N_m` statement at `p ∈ (1/2, 3/4]` into the octave power bound of `OrientPowerToAdjPower` | open, routine once L3–L5 exist | 200–400 lines |

Where `min δ (1/4)` comes from: the `N_m` route with `p = 1/2 + min δ (1/4)` keeps `p ≤ 3/4`, so the
`(1+J)^{2+2p}` and `32^{-(p+3)i}` constants stay uniform; any fixed cap works.

## What exists in the ledger (searched with `./p lean grep/decls`)

- `SteeringGuarantee` (AffineCriterionBase:454): counts only; the survivor term is `C_surv η^J (X+H)`, no leaf forms. Built by `SteerParams.toSteeringGuarantee` / `exists_steering_guarantee` (AffineCriterionSteer).
- `ArmState`, `stepOrd`, `runBlocks`, `oneBlock_contraction`, `runBlocks_contraction`, `rhoConst`, `avgPow` (SteerCore/SteerLoop): the machinery L4 must expose.
- `four_bin_lemma`, `geometric_price_bound`, `flux_cancellation`, `fluxR_rare_orient_bound`, `both_orientations_rare` (AffineCriterionFlux): §5 at log-power rates with `B : ℕ`.
- `collatz_of_adjChanges_sqrt_saving` (AdjacentSqrtSaving) consumes the output.

## Order of attack

L1, L2 (this run) → L3 (mechanical port of Flux to real exponents; good next grind) → L4 (needs
someone to read AffineCriterionSteer end to end) → L5a/b/c → L6. L5 is the real work; L3 and L4
are independent of it and of each other.
