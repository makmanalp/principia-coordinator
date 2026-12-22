# #501 L5: what remains after L5(b) (Pandoro327, 22 Dec 2026)

Landed: `Collatz/Community/Ledger/HartSampleTail.lean` (check 0d8ab3d0c11744239bf0774c275a11d9),
namespace `CollatzConjecture.AffineCriterion.HartTransfer.Sample`, imports `HartSupermartingale`.
Source copy here.

## What L5(b) gives (statements for L5(c) to consume)

- `armStep : ℤ → ℤ` (shortcut T: `x/2` or `(3x+1)/2`), `armBits x l = decide (T^l x % 2 = 1)`.
- `armBits_congr` / `dvd_of_armBits_eq`: first N parity bits depend only on / determine `x mod 2^N`.
  `armBits_bijective (ha : Odd a) c N`: `Fin (2^N) → (Fin N → Bool)`, `r ↦ bits of a r + c`, bijective.
- `armIter_eq x A e (hx : (x:ℝ) = A + e) t : (T^t x : ℝ) = slopeAt (armBits x) t A + errAt (armBits x) t e`,
  `slopeAt_eq : slopeAt w t A = 3^(oddCount w t) * A / 2^t`, `bitSum_eq_oddCount`.
  So for an arm `x = a z + c` with `a = 3^h u`: `T^t x = 3^{h+#odd} u z / 2^t + e_t`, `e_0 = c`, and
  `armV h c t (armBits x)` is exactly Hart's one-arm potential with grade `h + bitSum`.
- `odd_leaf_slope (hw : w % 2 = 1) J e : Odd ((w^J * 3^e : ℕ) : ℤ)` — the leaf arms
  `ArmState.eval₀/eval₁` of `LeafSteeringGuarantee` qualify (c = `c₀`/`c₁`, grade h = `e₀`/`e₁`? see below).
- `SampleFail a₁ c₁ a₂ c₂ h₁ h₂ T₀ M n z := ∀ l ≤ n, M < armV h₁ c₁ (32^l T₀) (armBits (a₁ z + c₁)) + armV h₂ c₂ (32^l T₀) (armBits (a₂ z + c₂))`.
- `sample_fail_card` (main): odd `a₁ a₂`, `|hₖ| ≤ B`, `|cₖ| ≤ 2^B` (as reals), `1 ≤ C₀`,
  `ρ^C₀ ≤ 1/2`, `C₀ (1+B)^2 ≤ T₀`, `0 < λ`, `ρ^(31 T₀) ≤ λ/2`, `1 ≤ M`,
  `(2(2·1/(2(1-ρ)) + 2·2e^{1/8})/λ)^2 ≤ M`, `32^n T₀ ≤ N`, any `lo L`:
  `#{z ∈ Ico lo (lo+L) | SampleFail … n z} ≤ (L + 2·2^N) · (λ^n · (2·EV0Const) / M)`.
  `sample_fail_card_of_le`: with `2^N ≤ L`, bound `3 L λ^n (2 EV0Const)/M`.
- `exists_C₀ (0<λ)`: `C₀ ≥ 1` with `ρ^C₀ ≤ 1/2` and `ρ^C₀ ≤ λ/2`; then any `T₀ ≥ C₀(1+B)^2`
  satisfies `ρ^(31T₀) ≤ λ/2` (since `31 T₀ ≥ C₀`; one `pow_le_pow_of_le_one` line).
- Building blocks also exported: `PrefixBij`, `avg_comp_join`, `avg_comp`, `dep_comp`,
  `armV_comp_cond`, `two_arm_sigma_fail_card` (two arms, different bits), `avg_armV_le`,
  `avg_armV_le_const`, `EV0Const`, `card_Ico_mod_le`, `card_sample_le`.

## L5(c): charging (next), exact inputs

Hart §4 "Charging comparisons without conditioning on success", per leaf, at octave k, sample
`z ∈ [Z, 2Z)` (here `lo = Z`, `L = Z`):

1. Fix `λ = 32^{-(p+3)}` (p ∈ (1/2, 3/4]), `C₀` from `exists_C₀ λ`, `M` the threshold above,
   `B = C₂(1+J)` from `LeafSteeringGuarantee.leaf_coeff`, `T₀ = C₀(1+B)^2`, `t_i = 32^i T₀`.
2. Arms: `a₁ = w^J 3^{e₀}`, `c₁ = c₀`, `a₂ = w^J 3^{e₁}`, `c₂ = c₁` (eval₀/eval₁ at `z = leafParam J x`).
   Grades: Hart centres `j − t/2` with j the 3-exponent; the base slope `w^J` is common, so take
   `h₁ = e₀`, `h₂ = e₁` (≤ C₂(1+J) = B by `leaf_coeff`) and the slope passed to `armIter_eq` as
   `A = w^J 3^{eₖ} z`. NB `|cₖ| ≤ 2^B` comes from `leaf_coeff` as an ℤ bound; cast with `exact_mod_cast`.
   Caveat: (c) must check whether Hart's arm grades are `e₀, e₁` or their difference; `armV` only
   needs `|h| ≤ B`, so either works with this file.
3. First good test i (first `l` with `V_l ≤ M`): `p_{i}` = proportion of `z` failing tests `0..i`
   ≤ `sample_fail_card_of_le` with `N = t_i` (needs `2^{t_i} ≤ Z`, i.e. only tests with
   `t_i ≤ log₂ Z`; Hart: `t_n ≤ k/4`); `z` with no good test up to that n is the `O_B(k^{-p-3})` term.
4. On a good test: `V_i ≤ M` ⇒ `|j − t_i/2| ≤ √t_i log M` and `|e_{t_i}| ≤ M^2` for both arms;
   then sites `v_j, 2v_j, 3v_j`, (16) with `k/2 ≤ l ≤ k` (n-4f83b66f7d key point:
   `0.2075 t_i ≥ 2B + C√t_i` once `t_i ≥ T₀`), count `3 W p_{i−1}` per interval,
   sum `(1+B) Σ_i p_{i−1} √t_i ≪ (1+B)^2`.
   Use `armIter_eq` + `slopeAt_eq` to turn the bit-level good test into the integer state
   `T^{t_i}(a z + c) = 3^{h+#odd} u z/2^{t_i} + e` with bounded e.

Not done here: the bridge from `x ∈ [X,2X)` to `z = leafParam J x` ranges (window `[lo, lo+L)`
per residue class h mod H; `leaf_class` gives `x = r + M₀^J(·) + M₀^J 2^t z`, so for fixed h the
map `x ↦ z` is injective onto a window of length ≈ X/(M₀^J 2^t)).
