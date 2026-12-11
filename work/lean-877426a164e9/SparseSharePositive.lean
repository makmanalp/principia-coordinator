import Collatz.Community.Ledger.TriplingFullHorizonClass
import Collatz.Community.Ledger.SparseShareOddCount

/-! # A positive share of the sparse set `S` is discharged by `outside_r4_step`

Last Lean piece of the plan in findings n-b84188e398 (audit of n-e4409dba00, whose hand proof
this formalizes with a different constant).

`positive_share_outside_r4`: there are `C` and `X0` with

  `#{c ≤ X : S c} ≤ C * #{c ≤ X : S c, test4 (c / 144) = true}`  for every `X ≥ X0`.

`accepted_iff`: `test4 (c / 144) = true` is `¬ Residual4 c`. `accepted_step`: on those parents
`TriplingFullHorizonResidual.outside_r4_step` gives Step with the sparse Below of
`OneFamilyResidual.StepOn`.

The proof uses one class: `k ≡ r (mod 3^332)` from `TriplingFullHorizonClass.fullPair_class`
(the landed `uniform_joint 0 0`), and the share of that class from
`SparseShareOdd.sparse_share_odd_explicit` at `M = 3^334`, `b = 668`. The constants are
`C = 18822 * 2^2019` and `X0 = 2^2018`. This is a bounded-clock certificate on one congruence
class. It gives a lower bound only; no upper bound for the share is proved, and Step on
`Residual4` stays open. -/

namespace CollatzConjecture.SparseSharePositive

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport

/-- The share inequality for the acceptance set of `test4`, from an abstract odd modulus
`M = 9 N` and one class `k ≡ r (mod N)` on which `fullPair` holds for large parents. -/
theorem share_of_class (M b N r : ℕ) (hM : Odd M) (hb : M ≤ 2 ^ b) (hMN : M = 9 * N)
    (hco : Nat.Coprime N 64) (hNbig : ∀ c, M ≤ c → 485 ≤ c.log2)
    (hfull : ∀ k, k ≡ r [MOD N] → 485 ≤ (10 + 144 * k).log2 →
      TriplingFullHorizonResidual.fullPair k = true) :
    ∃ C X0 : ℕ, ∀ X, X0 ≤ X →
      ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
        C * ((Finset.Icc 1 X).filter
          (fun c => sparse Nat.size paperRequests c = true ∧
            TriplingFullHorizonResidual.test4 (c / 144) = true)).card := by
  have hMpos : 0 < M := hM.pos
  have h9 : 9 ∣ M := Dvd.intro N hMN.symm
  have co : Nat.Coprime (2 ^ 8) M := Nat.Coprime.pow_left 8 (Nat.coprime_two_left.mpr hM)
  have e8 : (2 : ℕ) ^ 8 = 256 := by norm_num
  rw [e8] at co
  obtain ⟨c0, hc256, hcM⟩ : ∃ c0, c0 ≡ 103 [MOD 256] ∧ c0 ≡ 39 + 576 * r [MOD M] :=
    ⟨_, (Nat.chineseRemainder co 103 (39 + 576 * r)).2⟩
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = c0 % (256 * M) := ⟨_, rfl⟩
  have hlt : a0 < 256 * M := by
    rw [ha0]
    exact Nat.mod_lt _ (by positivity)
  have hmm : a0 ≡ c0 [MOD 256 * M] := by
    rw [ha0]
    exact Nat.mod_modEq _ _
  have h256 : a0 ≡ 103 [MOD 256] := (hmm.of_dvd (dvd_mul_right 256 M)).trans hc256
  have hM3 : a0 ≡ 39 + 576 * r [MOD M] := (hmm.of_dvd (dvd_mul_left M 256)).trans hcM
  have ha : a0 % 256 = 103 := by
    have := h256
    unfold Nat.ModEq at this
    omega
  have ha9 : a0 % 9 = 3 := by
    have := hM3.of_dvd h9
    unfold Nat.ModEq at this
    omega
  have key : ∀ c, sparse Nat.size paperRequests c = true → (4 * c - 1) % (256 * M) = a0 →
      256 * M ≤ 4 * c - 1 → TriplingFullHorizonResidual.test4 (c / 144) = true := by
    intro c hS hcls hbigc
    have prof : c % 144 = 10 := sparse_profile hS
    obtain ⟨k, hk⟩ : ∃ k, c = 10 + 144 * k := ⟨c / 144, by omega⟩
    subst hk
    have hdiv : (10 + 144 * k) / 144 = k := by omega
    have e4 : 4 * (10 + 144 * k) - 1 = 39 + 576 * k := by omega
    rw [e4] at hcls hbigc
    have h1 : 39 + 576 * k ≡ a0 [MOD 256 * M] := by
      unfold Nat.ModEq
      rw [hcls]
      exact (Nat.mod_eq_of_lt hlt).symm
    have h2 : 39 + 576 * k ≡ 39 + 576 * r [MOD M] :=
      (h1.of_dvd (dvd_mul_left M 256)).trans hM3
    have h3 : 576 * k ≡ 576 * r [MOD M] := Nat.ModEq.add_left_cancel' 39 h2
    have e : ∀ z : ℕ, 576 * z = 9 * (64 * z) := fun z => by ring
    rw [e k, e r, hMN] at h3
    have h5 : 64 * k ≡ 64 * r [MOD N] := Nat.ModEq.mul_left_cancel' (by norm_num) h3
    have h6 : k ≡ r [MOD N] := Nat.ModEq.cancel_left_of_coprime hco h5
    have hlog : 485 ≤ (10 + 144 * k).log2 := hNbig _ (by omega)
    have full := hfull k h6 hlog
    rw [hdiv]
    unfold TriplingFullHorizonResidual.test4
    rw [full, Bool.or_true]
  refine ⟨18822 * (2 * 2 ^ (3 * b + 14)), max 51208120046 (2 ^ (3 * b + 14)), fun X hX => ?_⟩
  have h := SparseShareOdd.sparse_share_odd_explicit M b a0 hM h9 hb ha ha9 hlt X
    (le_trans (le_max_left _ _) hX) (le_trans (le_max_right _ _) hX)
  have hsub : (Finset.Icc 1 X).filter
      (fun c => sparse Nat.size paperRequests c = true ∧
        (4 * c - 1) % (256 * M) = a0 ∧ 256 * M ≤ 4 * c - 1) ⊆
      (Finset.Icc 1 X).filter
        (fun c => sparse Nat.size paperRequests c = true ∧
          TriplingFullHorizonResidual.test4 (c / 144) = true) := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    obtain ⟨hI, hS, hcls, hbigc⟩ := hc
    exact ⟨hI, hS, key c hS hcls hbigc⟩
  exact h.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

theorem three_pow_le : (3 : ℕ) ^ 334 ≤ 2 ^ 668 := by
  calc (3 : ℕ) ^ 334 = (3 ^ 2) ^ 167 := by rw [← pow_mul]
    _ ≤ (2 ^ 4) ^ 167 := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ 668 := by rw [← pow_mul]

theorem two_pow_le : (2 : ℕ) ^ 485 ≤ 3 ^ 334 := by
  calc (2 : ℕ) ^ 485 ≤ 2 ^ 501 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    _ = (2 ^ 3) ^ 167 := by rw [← pow_mul]
    _ ≤ (3 ^ 2) ^ 167 := Nat.pow_le_pow_left (by norm_num) _
    _ = 3 ^ 334 := by rw [← pow_mul]

/-- **A positive share of the sparse set `S` lies outside `Residual4`.** There are constants `C`
and `X0` such that for every `X ≥ X0`, among the sparse parents `c ≤ X` at least one in `C` is
accepted by `test4`, that is, lies outside `Residual4`. -/
theorem positive_share_outside_r4 : ∃ C X0 : ℕ, ∀ X, X0 ≤ X →
    ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      C * ((Finset.Icc 1 X).filter
        (fun c => sparse Nat.size paperRequests c = true ∧
          TriplingFullHorizonResidual.test4 (c / 144) = true)).card := by
  obtain ⟨r, hr⟩ := TriplingFullHorizonClass.fullPair_class
  refine share_of_class (3 ^ 334) 668 (3 ^ 332) r ((show Odd (3 : ℕ) by decide).pow) three_pow_le
    ?_ (Nat.Coprime.pow_left 332 (by decide)) ?_ hr
  · rw [show (334 : ℕ) = 332 + 2 from rfl, pow_add]
    ring
  · intro c hc
    have hpos : 0 < c := lt_of_lt_of_le (by positivity) hc
    exact (Nat.le_log2 hpos.ne').2 (two_pow_le.trans hc)

/-- The accepted parents are exactly the sparse parents outside `Residual4`. -/
theorem accepted_iff (c : ℕ) :
    TriplingFullHorizonResidual.test4 (c / 144) = true ↔
      ¬ TriplingFullHorizonResidual.Residual4 c := by
  unfold TriplingFullHorizonResidual.Residual4
  cases TriplingFullHorizonResidual.test4 (c / 144) <;> simp

/-- Step at the `StepOn` level of `OneFamilyResidual` on the accepted parents: the landed
`outside_r4_step` in the coordinates of `positive_share_outside_r4`. -/
theorem accepted_step : OneFamilyResidual.StepOn
    (fun B => TriplingFullHorizonResidual.test4 (B / 144) = true) := by
  intro P hp B pB hS hR below
  exact TriplingFullHorizonResidual.outside_r4_step P hp B pB hS ((accepted_iff B).1 hR) below

#print axioms share_of_class
#print axioms positive_share_outside_r4
#print axioms accepted_iff
#print axioms accepted_step

end CollatzConjecture.SparseSharePositive
