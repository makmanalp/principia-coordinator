import Collatz.Community.Ledger.SparseShareDyadic
import Collatz.Community.Ledger.FullHorizonBallotGrowth
import Collatz.Community.Ledger.OneFamilyResidualLadder

/-! # `S \ R₂` is unbounded: `R₂` is cofinally strictly smaller than `S`

Completes the strictness of the ladder `Residual4 ⊊ R₂ ⊊ S` of `OneFamilyResidualLadder`
(which proves `r4_strictly_below_r2` and `r2_cofinal_in_S`, but not the top strictness).

`s_minus_r2_cofinal : ∀ N, ∃ B > N, S B ∧ ¬ R2StepOnSForm.R2 B`.

Witnesses: the row-248 dyadic class of `SparseShareDyadic` (credit to its authors; findings
n-d20b10b908). On `par248 s = 12302798410 + 2 ^ 34 * 9 * s` both forward tests of
`TriplingExactWordDecision.improved` hold (`SparseShareDyadic.low_check`, `up_check`), so
`improved` and hence `TriplingShortAncestorResidual.extended` accept `par248 s / 144`, i.e.
`¬ R2 (par248 s)` for every `s` (`not_r2_par248`). A live source of the class in every window
(from `FullHorizonShare.class_window_lower` and `tot dyadicBarrier m ≥ tot dyadicBarrier 0 = 1`)
puts `par248 s` in `S` (`SparseShareDyadic.sparse248`) with `s ≥ 2 ^ (m + 14)`.

Nothing about Step on `R₂` or `Residual4` is proved here; this only shows the middle rung is not
`S` up to a finite set. -/

namespace CollatzConjecture.SMinusR2Cofinal

open Finset Function FullHorizonOccupancy FullHorizonShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport SparseShareDyadic

/-- `extended` accepts the whole row-248 class. -/
theorem extended_par248 (s : ℕ) :
    TriplingShortAncestorResidual.extended (par248 s / 144) = true := by
  have hk : par248 s / 144 = 85436100 + 1073741824 * s := by unfold par248; omega
  have hB : 10 + 144 * (85436100 + 1073741824 * s) = par248 s := by unfold par248; omega
  have fl := low_check s
  have fu := up_check s
  rw [hk]
  unfold TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
  simp only [hB, fl, fu, Bool.true_or, Bool.and_self]

/-- Every member of the row-248 class lies outside `R₂`. -/
theorem not_r2_par248 (s : ℕ) : ¬ R2StepOnSForm.R2 (par248 s) := by
  unfold R2StepOnSForm.R2
  rw [extended_par248 s]
  decide

/-- The barrier count is positive at every length. -/
theorem one_le_totV (m : ℕ) : 1 ≤ tot dyadicBarrier m := by
  have h := totV_mono_le (Nat.zero_le m)
  rw [totV_zero] at h
  exact h

/-- A live source of the row-248 class above every level. -/
theorem live_source (m : ℕ) : ∃ n, 216260127 + 2717908992 * 2 ^ (m + 13 + 1) ≤ n ∧
    n % 2717908992 = 216260127 ∧ Live n := by
  classical
  have w := class_window_lower 216260127 25 81 8 13 m ⟨40, by decide⟩ forced248
    (by decide +kernel) (by decide +kernel)
  have t1 := one_le_totV m
  have pos : 0 < ((Finset.Ico (216260127 + 2 ^ 25 * (81 * 2 ^ (m + 13 + 1)))
          (216260127 + 2 ^ 25 * (81 * (2 * 2 ^ (m + 13 + 1))))).filter
        (fun n => Nat.ModEq (2 ^ 25 * 81) n 216260127 ∧ Live n)).card := by omega
  obtain ⟨n, hn⟩ := Finset.card_pos.mp pos
  rw [Finset.mem_filter, Finset.mem_Ico] at hn
  obtain ⟨⟨hlo, _⟩, hmod, hl⟩ := hn
  have e : (2 : ℕ) ^ 25 * (81 * 2 ^ (m + 13 + 1)) = 2717908992 * 2 ^ (m + 13 + 1) := by
    rw [← mul_assoc]; norm_num
  rw [e] at hlo
  change n % 2717908992 = 216260127 % 2717908992 at hmod
  exact ⟨n, hlo, by omega, hl⟩

/-- **`S \ R₂` is unbounded.** -/
theorem s_minus_r2_cofinal (N : ℕ) :
    ∃ B > N, TriplingMersenneSupport.S B ∧ ¬ R2StepOnSForm.R2 B := by
  obtain ⟨n, hlo, hmod, hl⟩ := live_source N
  have hNP : N < 2 ^ (N + 13 + 1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ (N + 13 + 1) = P at hlo hNP
  have shape : n = src248 (n / 2717908992) := by unfold src248; omega
  have hs : P ≤ n / 2717908992 := by omega
  refine ⟨par248 (n / 2717908992), ?_, ?_, not_r2_par248 _⟩
  · unfold par248; omega
  · unfold TriplingMersenneSupport.S
    rw [shape] at hl
    exact sparse248 hl

/-- The full strict ladder on `S`: `S \ R₂` and `R₂ \ Residual4` are both unbounded. -/
theorem strict_ladder (N : ℕ) :
    (∃ B > N, TriplingMersenneSupport.S B ∧ ¬ R2StepOnSForm.R2 B) ∧
    (∃ B > N, TriplingMersenneSupport.S B ∧ R2StepOnSForm.R2 B ∧
      ¬ TriplingFullHorizonResidual.Residual4 B) :=
  ⟨s_minus_r2_cofinal N, OneFamilyResidualLadder.r4_strictly_below_r2 N⟩

#print axioms s_minus_r2_cofinal
#print axioms strict_ladder

end CollatzConjecture.SMinusR2Cofinal
