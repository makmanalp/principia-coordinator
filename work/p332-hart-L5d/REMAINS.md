# #501 L5: what remains after L5(d) (Pandoro332, 22 Dec 2026)

Landing: `Collatz/Community/Ledger/HartChargeSum.lean` (check c91edcbef27d48978840b1f9ef37cc45),
namespace `CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum`, imports `HartLeafCharging`.
Source copy here. Local checks used a Mathlib-only mock of the L5(a–c) declarations.

## What L5(d) gives

- `octChanges g l` = #{n ∈ [2^l, 2^{l+1}) | Changed g n}.
- `changes_le_octaves`: `octChanges g l ≤ ε 2^l` for l ∈ [l₀, l₁], `2^{l₀} ≤ a`, `b < 2^{l₁+1}`
  ⇒ #{n ∈ Icc a b | Changed g n} ≤ 2 ε b.
- `term_bound`: one `charge_card` term via `card_charge_le` + octaves:
  ≤ 2 ε (3 α (lo+L) + 2E + 1) c.
- `prevFail_window`: PrevFail i on a window of length ⌊1/α⌋+1 is ≤ 4 qfac λ M i / α
  (qfac 0 = 1, qfac (i+1) = λ^i (2 EV0Const)/M), given α ≤ 1 and 2^{t_{i−1}} ≤ 1/α.
- **`charge_window_bound`** (main, step (i) of the brief): on z ∈ [lo, lo+L),
  #{arm labels differ} ≤ (L + 2·2^{t_n}) λ^n (2EV0)/M
    + Σ_{i≤n} #band B T₀ M i · #siteTypes E · 8 ε qfac i (3(lo+L) + (2E+1) 2^{t_i}).
  Explicit hypotheses still to discharge: `hW0` (3^j u ≤ 2^{t_i}), `hW` (3^j u 2^{t_{i−1}} ≤ 2^{t_i}),
  `hlow` (2^{l₀}+E+1 ≤ v_j(lo)), `hhigh` (3 v_j(lo+L) + 2E+1 < 2^{l₁+1}), for j ∈ band i, i ≤ n.

## Not done (ran out of context budget)

1. **Arithmetic lemmas** (small, real analysis): from `T₀ ≥ C(1+B)^2`, u ≤ 2^B, and j ∈ band i
   (j ≤ t_i/2 + √t_i log M) derive `hW0`, `hW` (Hart's `log₂ W ≥ t_i/32`); `#band i ≤ 2√t_i log M + 1`;
   `Σ_i √t_i λ^{i−1}`-type sum of the bound ≪ (1+B)·(2E+5)·L. And (16): with z ∈ [Z, 2Z) and
   t_n ≤ k/4, the sites lie in octaves [k/2, k] (`hlow`, `hhigh` with l₀ = k/2, l₁ = k).
2. **The bridge x ∈ [X,2X) → leaf windows: a warning about REMAINS L5c item 5.** Per residue
   h mod H, z = leafParam J x = leafRest h + 2^{L₁J − t_h}·(x/H) is an arithmetic progression of
   step 2^{L₁J − t_h}, not a window. Bounding it by the full window [lo_h, lo_h + L_h),
   L_h ≈ X/(M₀^J 2^{t_h}), counts each leaf 2^{L₁J − t_h} times; summed over the alive h this loses
   the η^J gain that L6 needs. The z-progression can't be used directly either (the slope
   w^J 2^{L₁J−t} is even, so `sample_fail_card` doesn't apply). Fix: group the classes by leaf.
   Needed lemma (SteerParams, in the HartLeafSteering namespace): if h ≡ h' (mod M^J) and
   h/M^J ≡ h'/M^J (mod 2^{leafBits J h}), then `leafState J h = leafState J h'` and
   `leafBits J h = leafBits J h'`. Proof: induction on `trackBlocks`; `oneBlock J st a` depends
   only on a mod 2^{oneBlockLen st} (`runOrd_mod`, SteerCore:577; `usualBlock = applyDiv ∘ runOrd`;
   merged is constant), and the next step reads a / 2^L. Then group: one leaf = (r = x mod M^J,
   a = bits mod 2^t, t, state), its x's are exactly x = r + M^J a + M^J 2^t z with z in one window,
   and Σ_leaves 1/(M^J 2^t) = #alive/H ≤ C_surv η^J. That lemma has to be exposed through
   `LeafSteeringGuarantee` (new field or a separate theorem on `sp`), or L6 must use `sp` directly.
3. Final statement for adj_card_le_leaf: bound the first term
   #{x ∈ [X,2X) | alive ∧ g arm₀ ≠ g arm₁ ∧ ranges} by Σ over alive leaves of `charge_window_bound`
   with u = w^J, h₁ = e₀, h₂ = e₁, cₖ from `leaf_coeff`, B = C₂(1+J).

## L6 (from PLAN.md, unchanged): fix J so that C₃(1+J)^{2+2p} η^J ≤ 1/2, combine with
`octave_transfer_rpow` (HartFluxReal) and `adj_leaf`, conclude
`∀ g, OddModEquidist g → FinDefect g D₀ → P.norm ≠ Q.norm → OrientPowerToAdjPower g P Q`
plus the `reachesOneBool` instance. Exact L6 Lean statements weren't written: the bridge shape
(item 2) decides them.
