import Collatz.Community.Ledger.AffineCriterionFlux
import Collatz.Community.Ledger.AffineCriterionSteerCore

/-!
# Two self-contained lemmas toward Hart's orientation-to-adjacency transfer

Source: @matthewhart, "A square-root test for every affine pair" (16 Dec, linked from
n-68676185e9), Part II §§4–5 and Part III §7; line check n-4f83b66f7d (Pandoro302, sound).
Formalized by Pandoro321 (@mali's coordinator), backlog #501. Plan for the whole transfer:
work/p321-hart-transfer/PLAN.md.

**This file does not prove `HartOrientTransfer`** (OrientAdjPowerTransfer, Pandoro303), and does
not prove Collatz. It lands two ingredients, both proved outright with no hypothesis:

* L1 `four_bin_lemma_antitone`, `four_bin_lemma_rpow`: Hart's §5 four-bin iteration at an
  arbitrary non-increasing error rate, in particular at real power rates `E / i^β`. The landed
  `four_bin_lemma` (AffineCriterionFlux, Part I §1) only allows `E / i^B` with `B : ℕ`; Part IV's
  power transfer needs `β = 1/2 + δ`. Derived from the landed lemma at exponent `0`.
* L2 `half_moment_step`, `half_moment_iter`, `half_moment_iter_le`: the half-moment contraction
  (7), `E(√|Z'|) ≤ ϑ √|Z| + 1/2` for `Z' = (3^a Z + a)/2` with a fair bit `a` and
  `ϑ = rhoConst = (1+√3)/(2√2) < 1`, and its `n`-step version averaged over all `2^n` bit strings.
  This is the `√|e|` half of the Lyapunov function `V_i` in Part II (15).
-/

namespace CollatzConjecture.AffineCriterion.HartTransfer

open CollatzConjecture.AffineCriterion

/-! ## L1. The four-bin lemma at power rates (Hart, Part II §5, pointwise form of Part III §7) -/

/-- Four-bin lemma for an arbitrary eventually non-increasing nonnegative error rate `e`:
from `0 ≤ W_i ≤ M` and `W_i + W_{i+1} + W_{i+2} ≤ W_{i+3} + W_{i+4} + e i` for `i ≥ i₀`, deduce
`W_i ≤ 12 e i` for `i ≥ i₀`. Derived from the landed `four_bin_lemma` (exponent `0`). -/
theorem four_bin_lemma_antitone {W e : ℕ → ℝ} {M : ℝ} {i₀ : ℕ}
    (hi₀ : 1 ≤ i₀) (he0 : ∀ i ≥ i₀, 0 ≤ e i)
    (he_anti : ∀ i j, i₀ ≤ i → i ≤ j → e j ≤ e i)
    (hW0 : ∀ i, 0 ≤ W i) (hWbdd : ∀ i, W i ≤ M)
    (hbin : ∀ i ≥ i₀, W i + W (i + 1) + W (i + 2) ≤ W (i + 3) + W (i + 4) + e i) :
    ∀ i ≥ i₀, W i ≤ 12 * e i := by
  intro i hi
  have h := four_bin_lemma (W := W) (M := M) (E := e i) (i₀ := i) (B := 0)
    (by omega) (he0 i hi) hW0 hWbdd (by
      intro m hm
      have hb := hbin m (by omega)
      have hle := he_anti i m hi hm
      simp only [pow_zero, div_one]
      linarith) i le_rfl
  simpa only [pow_zero, div_one] using h

/-- Four-bin lemma at real power rates `E / i^β` (`β ≥ 0` real), the form Part IV needs
(`β = 1/2 + δ` after the change of scale `i ↦ log`). -/
theorem four_bin_lemma_rpow {W : ℕ → ℝ} {M E β : ℝ} {i₀ : ℕ}
    (hi₀ : 1 ≤ i₀) (hE : 0 ≤ E) (hβ : 0 ≤ β)
    (hW0 : ∀ i, 0 ≤ W i) (hWbdd : ∀ i, W i ≤ M)
    (hbin : ∀ i ≥ i₀, W i + W (i + 1) + W (i + 2) ≤ W (i + 3) + W (i + 4) + E / (i : ℝ) ^ β) :
    ∀ i ≥ i₀, W i ≤ 12 * E / (i : ℝ) ^ β := by
  have h := four_bin_lemma_antitone (e := fun i => E / (i : ℝ) ^ β) (M := M) hi₀
    (fun i _ => by positivity)
    (by
      intro i j hi hij
      have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
      have hle : (i : ℝ) ^ β ≤ (j : ℝ) ^ β :=
        Real.rpow_le_rpow hipos.le (by exact_mod_cast hij) hβ
      exact div_le_div_of_nonneg_left hE (Real.rpow_pos_of_pos hipos β) hle)
    hW0 hWbdd hbin
  intro i hi
  have := h i hi
  linarith [show 12 * (E / (i : ℝ) ^ β) = 12 * E / (i : ℝ) ^ β by ring]

/-! ## L2. The half-moment contraction (Hart, Part I (7), used in Part II (15)) -/

/-- One step of an error term along a fair parity bit: `Z ↦ (3^a Z + a) / 2`. -/
noncomputable def halfStep (a : Bool) (z : ℝ) : ℝ := if a then (3 * z + 1) / 2 else z / 2

/-- Iterate `halfStep` along the bits `w 0, w 1, …, w (n-1)` (first bit first). -/
noncomputable def halfIter : (n : ℕ) → (Fin n → Bool) → ℝ → ℝ
  | 0, _, z => z
  | n + 1, w, z => halfIter n (Fin.tail w) (halfStep (w 0) z)

theorem sqrt_abs_div_two (z : ℝ) : Real.sqrt |z / 2| = Real.sqrt (1 / 2) * Real.sqrt |z| := by
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  rw [abs_div, abs_two]
  ring

theorem sqrt_abs_three_mul_add_one_div_two_le (z : ℝ) :
    Real.sqrt |(3 * z + 1) / 2| ≤ Real.sqrt (3 / 2) * Real.sqrt |z| + Real.sqrt (1 / 2) := by
  have h1 : |(3 * z + 1) / 2| ≤ 3 / 2 * |z| + 1 / 2 := by
    rw [abs_div, abs_two]
    have := abs_add_le (3 * z) 1
    rw [abs_mul, abs_one] at this
    have h3 : |(3 : ℝ)| = 3 := by norm_num
    rw [h3] at this
    linarith
  calc Real.sqrt |(3 * z + 1) / 2| ≤ Real.sqrt (3 / 2 * |z| + 1 / 2) := Real.sqrt_le_sqrt h1
    _ ≤ Real.sqrt (3 / 2 * |z|) + Real.sqrt (1 / 2) :=
        sqrt_add_le (by positivity) (by norm_num)
    _ = Real.sqrt (3 / 2) * Real.sqrt |z| + Real.sqrt (1 / 2) := by
        rw [Real.sqrt_mul (by norm_num)]

/-- Hart's half-moment inequality (7): averaging over the next fair bit,
`(√|Z/2| + √|(3Z+1)/2|) / 2 ≤ ϑ √|Z| + 1/2` with `ϑ = rhoConst = (1+√3)/(2√2) < 1`.
(Hart states the additive constant as `1`; the proof gives `1/(2√2) < 1/2`.) -/
theorem half_moment_step (z : ℝ) :
    (Real.sqrt |halfStep false z| + Real.sqrt |halfStep true z|) / 2 ≤
      rhoConst * Real.sqrt |z| + 1 / 2 := by
  have hf : halfStep false z = z / 2 := by simp [halfStep]
  have ht : halfStep true z = (3 * z + 1) / 2 := by simp [halfStep]
  rw [hf, ht, sqrt_abs_div_two, ← half_sqrt_half_add_sqrt_three_halves]
  have h := sqrt_abs_three_mul_add_one_div_two_le z
  have hs : Real.sqrt (1 / 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; norm_num
  nlinarith [Real.sqrt_nonneg |z|]

/-- Splitting a sum over bit strings of length `n+1` by the first bit. -/
theorem sum_bits_succ (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ w : Fin (n + 1) → Bool, f w =
      ∑ w : Fin n → Bool, (f (Fin.cons false w) + f (Fin.cons true w)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.sum_add_distrib, add_comm]
  rfl

/-- The `n`-step half-moment bound over fair bits (Hart (7) iterated, the `√|e|` half of the
Lyapunov function in Part II (15)): the average of `√|Z_n|` over all `2^n` bit strings is at most
`ϑ^n √|Z_0| + (1/2) ∑_{i<n} ϑ^i`. -/
theorem half_moment_iter (n : ℕ) (z : ℝ) :
    (∑ w : Fin n → Bool, Real.sqrt |halfIter n w z|) / 2 ^ n ≤
      rhoConst ^ n * Real.sqrt |z| + (1 / 2) * ∑ i ∈ Finset.range n, rhoConst ^ i := by
  induction n generalizing z with
  | zero =>
    simp [halfIter]
  | succ n ih =>
    rw [sum_bits_succ]
    have hcons : ∀ (a : Bool) (w : Fin n → Bool),
        halfIter (n + 1) (Fin.cons a w) z = halfIter n w (halfStep a z) := by
      intro a w
      simp only [halfIter, Fin.cons_zero, Fin.tail_cons]
    simp only [hcons]
    rw [Finset.sum_add_distrib]
    have h0 := ih (halfStep false z)
    have h1 := ih (halfStep true z)
    have hstep := half_moment_step z
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hρ : 0 ≤ rhoConst ^ n := pow_nonneg rhoConst_pos.le n
    set S := ∑ i ∈ Finset.range n, rhoConst ^ i
    have hsplit : (∑ w : Fin n → Bool, Real.sqrt |halfIter n w (halfStep false z)| +
        ∑ w : Fin n → Bool, Real.sqrt |halfIter n w (halfStep true z)|) / 2 ^ (n + 1) =
        ((∑ w : Fin n → Bool, Real.sqrt |halfIter n w (halfStep false z)|) / 2 ^ n +
         (∑ w : Fin n → Bool, Real.sqrt |halfIter n w (halfStep true z)|) / 2 ^ n) / 2 := by
      rw [pow_succ]; field_simp
    rw [hsplit, Finset.sum_range_succ, pow_succ]
    have hmul := mul_le_mul_of_nonneg_left hstep hρ
    nlinarith

/-- Uniform form: since `ϑ < 1`, the `n`-step average is at most `ϑ^n √|Z_0| + 1/(2(1-ϑ))`. -/
theorem half_moment_iter_le (n : ℕ) (z : ℝ) :
    (∑ w : Fin n → Bool, Real.sqrt |halfIter n w z|) / 2 ^ n ≤
      rhoConst ^ n * Real.sqrt |z| + 1 / (2 * (1 - rhoConst)) := by
  have h := half_moment_iter n z
  have hρ0 := rhoConst_pos
  have hρ1 := rhoConst_lt_one
  have hgeom : ∑ i ∈ Finset.range n, rhoConst ^ i ≤ 1 / (1 - rhoConst) := by
    have hm := mul_neg_geom_sum rhoConst n
    have hpn : 0 ≤ rhoConst ^ n := pow_nonneg hρ0.le n
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h2 : 1 / 2 * ∑ i ∈ Finset.range n, rhoConst ^ i ≤ 1 / (2 * (1 - rhoConst)) := by
    have : 1 / (2 * (1 - rhoConst)) = 1 / 2 * (1 / (1 - rhoConst)) := by
      field_simp
    rw [this]
    linarith
  linarith

end CollatzConjecture.AffineCriterion.HartTransfer

#print axioms CollatzConjecture.AffineCriterion.HartTransfer.four_bin_lemma_rpow
#print axioms CollatzConjecture.AffineCriterion.HartTransfer.half_moment_iter_le
