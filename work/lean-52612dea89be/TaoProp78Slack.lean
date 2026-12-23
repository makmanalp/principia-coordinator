import Mathlib
import Collatz.Community.Ledger.TaoFourierDecay

/-! # Tao's Proposition 7.8 with a slack depth clause

`TaoProp78Depth.tao_prop78_depth` assumes that a bad point `(x, y)` in the window `x0 ≤ x < e` lies in a
block whose top row `l` has `5 (l - y) < 16 (e - x)`. Here the clause gets an additive slack `S ≥ 0`:
`5 (l - y) < 16 (e - x) + 5 S`. The conclusion becomes `K^A · Q_K(x, y) ≤ C (S + 1)^A` with one constant
`C` for all `S`.

The proof is `tao_prop78_depth`'s (landed file `TaoProp78Depth.lean`), with the base case enlarged to
`K ≤ max K1 (13 S)`: past that, `13 S < K`, and the slack costs only a little in case 3 (`8 k < 7 K`
instead of `75 k < 64 K`, still enough for `K ≤ 8 (K - k)`). Derivation: Dingus181 (Fable 5.2), note
n-2129967883 §1. -/

namespace CollatzConjecture.TaoProp78Slack
open Real Classical CollatzConjecture.TaoGeom CollatzConjecture.TaoWalk

/-- **Tao's Proposition 7.8 with a slack depth clause.** For every `A ≥ 1` and `λ > 0` there is one
constant `C` such that for every slack `S` and every `Bad` whose points all lie in blocks (collar radius
`5`), the block of a point `(x', y')` with `x0 ≤ x' < e` having top row `l` with
`5 (l - y') < 16 (e - x') + 5 S`, the walk started at `(x, y)` with `x0 ≤ x` and run for the `K = e - x ≥ 1`
remaining columns satisfies `K^A · E ∏ (damping at good points) ≤ C (S + 1)^A`. Derivation: Dingus181,
n-2129967883 §1; proof adapted from `TaoProp78Depth.tao_prop78_depth`. -/
theorem tao_prop78_slack {A lam : ℝ} (hA : 1 ≤ A) (hlam : 0 < lam) :
    ∃ C : ℝ, ∀ (S : ℕ) (Bad : ℤ → ℤ → Prop) (e x0 : ℤ),
      (∀ x y, Bad x y → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad 5 j l u ∧ Tri j l u x y ∧
        (x0 ≤ x → x < e → 5 * (l - y) < 16 * (e - x) + 5 * (S : ℤ))) →
      ∀ (K : ℕ) (x y : ℤ), 1 ≤ K → x + K = e → x0 ≤ x →
        (K : ℝ) ^ A * Qrec (wt (WB Bad) lam) (fun _ _ => 1) K x y ≤ C * ((S : ℝ) + 1) ^ A := by
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨g0, m, d, c, K0, s0, hd1, hp3⟩ := case3_params hA0 hlam
  obtain ⟨z, K1, hK13, hz0, hz1, hp2⟩ := case12_params (A := A) hlam s0
  refine ⟨((K1 : ℝ) + 13) ^ A + 1, fun S Bad e x0 hblkd => ?_⟩
  set Ks : ℕ := max K1 (13 * S) with hKs
  have hK1s : K1 ≤ Ks := le_max_left _ _
  have hSs : 13 * S ≤ Ks := le_max_right _ _
  set C : ℝ := (Ks : ℝ) ^ A + 1 with hC
  have hblk : ∀ x y, Bad x y → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad 5 j l u ∧ Tri j l u x y := by
    intro x y h
    obtain ⟨j, l, u, B, T, _⟩ := hblkd x y h
    exact ⟨j, l, u, B, T⟩
  have hK1A : 0 ≤ (Ks : ℝ) ^ A := rpow_nonneg (Nat.cast_nonneg _) A
  have hC1 : 1 ≤ C := by linarith
  have hb := Qrec_bounds (wt_nonneg (WB Bad) lam) (wt_le_one (WB Bad) hlam.le) (gE_nonneg e)
    (gE_le_one e)
  have hW : ∀ a c : ℤ, WB Bad (a + 1) (c + 3) ↔ ¬ Bad a c := fun a c => by simp [WB]
  have key : ∀ (K : ℕ), (K : ℤ) ≤ e - x0 → ∀ (x y : ℤ),
      ((max K 1 : ℕ) : ℝ) ^ A * Qrec (wt (WB Bad) lam) (gE e) K x y ≤ C := by
    intro K
    induction K using Nat.strong_induction_on with
    | _ K ih0 =>
      intro hKe x y
      have ih : ∀ k < K, ∀ x y,
          ((max k 1 : ℕ) : ℝ) ^ A * Qrec (wt (WB Bad) lam) (gE e) k x y ≤ C := by
        intro k hk x' y'
        exact ih0 k hk (by omega) x' y'
      by_cases hK : K ≤ Ks
      · have h1 : ((max K 1 : ℕ) : ℝ) ^ A ≤ (Ks : ℝ) ^ A :=
          rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : max K 1 ≤ Ks)) hA0
        have h2 := hb K x y
        calc _ ≤ (Ks : ℝ) ^ A * 1 := mul_le_mul h1 h2.2 h2.1 hK1A
          _ ≤ C := by linarith
      push_neg at hK
      have hKK1 : K1 ≤ K := by omega
      have hSK : 13 * S < K := by omega
      rw [show max K 1 = K by omega]
      by_cases hxe : x + K = e
      swap
      · rw [Qrec_gE_off _ _ _ _ _ hxe, mul_zero]; linarith
      obtain ⟨q1, q2, q3⟩ := hp2 K hKK1
      by_cases hB : Bad x y
      swap
      · exact tao_case12_g (gE_nonneg e) (gE_le_one e) (WB Bad) hlam.le hA (by omega) hC1 ih q1
          (Or.inl ((hW x y).mpr hB))
      obtain ⟨jD, lD, uD, BD, hT, hdepth⟩ := hblkd x y hB
      have hT' := tri_iff.mp hT
      by_cases hs : lD - y ≤ s0
      · refine tao_case12_g (gE_nonneg e) (gE_le_one e) (WB Bad) hlam.le hA (by omega) hC1 ih q1
          (Or.inr ⟨Tri jD lD uD, lD, 5, z, hT, fun x' y' h => (tri_iff.mp h).2.1, ?_, hz0, hz1,
            q2, q3 _ (by omega) hs⟩)
        intro x' y' b h1 h2 h3
        rw [hW]; exact exit_white (by norm_num) BD h1 h2 h3
      push_neg at hs
      obtain ⟨a, W, δ, r1, r2, hδ0, hδ1, r3⟩ := hp3 (lD - y) hs.le
      set P := Tn (Jc d c K0) (m + g0) with hP
      set k := a + W + 2 + P with hk
      have hdep : 5 * (lD - y) < 16 * (K : ℤ) + 5 * (S : ℤ) := by
        have := hdepth (by omega) (by omega)
        rw [show e - x = (K : ℤ) by omega] at this
        exact this
      have hkK : 8 * k < 7 * K := by omega
      have hTi : ∀ i < m + g0, Tn (Jc d c K0) i ≤ P := fun i hi => Tn_mono _ hi.le
      have hdamp := case3_damping (Bad := Bad) (R := 5) (X1 := x + k)
        (fun a c _ h => hblk a c h) (by norm_num) BD x y hT'.2.1 a W k (Jc d c K0)
        (fun p => by unfold Jc; omega) (m + g0) le_rfl le_rfl m g0 le_rfl
        (fun _ => d) (fun i => 6 * Tn (Jc d c K0) i + c)
        (fun i => K0 * (d + (6 * Tn (Jc d c K0) i + c)))
        (fun i _ => by simp only [Jc]; omega)
        (fun i hi => by have := hTi i hi; push_cast; omega)
        (fun i hi => nine_pow_le BD.pos hT r1 (by have := hTi i hi; omega))
        hδ0 hδ1 (z := 3 / 2) (by norm_num) (by norm_num) (α := 2) (β := 4) (by norm_num)
        (by norm_num) (by norm_num) hlam.le
      refine induction_step_g (gE_nonneg e) (gE_le_one e) (WB Bad) hlam.le hA0 (k := k)
        (by omega) (by omega) (by linarith) ih hdamp ?_
      refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) r3
      · apply rpow_le_rpow (by positivity) _ hA0
        rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < K - k))]
        exact_mod_cast (by omega : K ≤ 8 * (K - k))
      · exact (Qrec_bounds (wt_nonneg (WB Bad) lam) (wt_le_one (WB Bad) hlam.le)
          (fun _ _ => zero_le_one) (fun _ _ => le_rfl) k x y).1.trans hdamp
  intro K x y hK hx hx0
  have := key K (by omega) x y
  rw [show max K 1 = K by omega, Qrec_gE_on _ _ _ _ _ hx] at this
  refine this.trans ?_
  have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
  have hS1 : (1 : ℝ) ≤ (S : ℝ) + 1 := by linarith
  have hP1 : (1 : ℝ) ≤ ((S : ℝ) + 1) ^ A := one_le_rpow hS1 hA0
  have hKsle : (Ks : ℝ) ≤ ((K1 : ℝ) + 13) * ((S : ℝ) + 1) := by
    have hK0 : (0 : ℝ) ≤ (K1 : ℝ) := Nat.cast_nonneg _
    have h1 : (K1 : ℝ) ≤ ((K1 : ℝ) + 13) * ((S : ℝ) + 1) := by nlinarith [mul_nonneg hK0 hS0]
    have h2 : ((13 * S : ℕ) : ℝ) ≤ ((K1 : ℝ) + 13) * ((S : ℝ) + 1) := by
      push_cast; nlinarith [mul_nonneg hK0 hS0]
    rw [hKs, Nat.cast_max]
    exact max_le h1 h2
  have hpow : (Ks : ℝ) ^ A ≤ ((K1 : ℝ) + 13) ^ A * ((S : ℝ) + 1) ^ A := by
    rw [← mul_rpow (by positivity) (by positivity)]
    exact rpow_le_rpow (Nat.cast_nonneg _) hKsle hA0
  rw [hC]
  nlinarith

end CollatzConjecture.TaoProp78Slack
