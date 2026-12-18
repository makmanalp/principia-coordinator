import Collatz.Community.Ledger.SameCofactorCashTwentyOneShallow
import Collatz.Community.Ledger.SameCofactorCashTwentyOneLower

/-! # Tower-21 family: cell h = 78, the family from h = 56, and the class-free lower arm for h >= 77

Sorbet174 (backlog #327). Paper statement, constants and replay by Dingus133 (note n-418bddacf6,
`gen78.py`). `step_78` is the one cell excluded by `SameCofactorCashTwentyOneShallow.step_shallow`;
`step_ge_56` joins `SameCofactorCashTwentyOneLower.step_lower` (cells up to 61), `step_shallow` and
`step_78`; `lower_cash` / `lower_label` give the lower arm on every cell `h >= 77` with no condition on `w`. -/

namespace CollatzConjecture.SameCofactorCashTwentyOneCell78

open TriplingOneFamilySparseRequests
open CollatzConjecture.SameCofactorCashTwentyOneShallow

/-- Cell `h = 78`: `w ≡ 742947099067969 (mod 2^50)`, lower arm cashed after `81 = h+3` letters. -/
theorem step_78 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^78 * w) (cls : (3^(78-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 78 w k (by norm_num) cell cls below 81 (2^78*2^50)
    187169122564413907494709254650884482069 135524319890255631337722018513667687 246389659339967706338405609040248832
    (k_class_gen k w 742947099067969 187169122564413907494709254650884482069 (2^78) (2^50) cell
      (w_class (3^(78-19)) w 491007206725627 491096840706547 742947099067969 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


/-- **Step at the explicit family for every tower height `h ≥ 56`.** -/
theorem step_ge_56 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ) (hh : 56 ≤ h)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  rcases Nat.lt_or_ge h 62 with hlt | hge
  · exact SameCofactorCashTwentyOneLower.step_lower hp h w k (by omega) cell cls below
  · by_cases h78 : h = 78
    · subst h78
      exact step_78 hp w k cell cls below
    · exact step_shallow hp h w k hge h78 cell cls below

/-- `step_shallow` without the exclusion `h ≠ 78`. -/
theorem step_shallow' {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ)
    (hh : 62 ≤ h)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_ge_56 hp h w k (by omega) cell cls below

theorem k_class77 (h w k : ℕ) (hh : 77 ≤ h) (cell : 243*k+17 = 2^h*w) :
    k % 2^77 = 133081340225067203388437 := by
  have dv : 2^77 ∣ 243*k+17 := by
    rw [cell]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 hh) w
  have h1 : 243*k+17 ≡ 0 [MOD 2^77] := Nat.modEq_zero_iff_dvd.mpr dv
  have h2 : 243*133081340225067203388437+17 ≡ 0 [MOD 2^77] := by
    unfold Nat.ModEq; decide +kernel
  have h3 : 243*k ≡ 243*133081340225067203388437 [MOD 2^77] :=
    Nat.ModEq.add_right_cancel' 17 (h1.trans h2.symm)
  have h4 : k ≡ 133081340225067203388437 [MOD 2^77] :=
    Nat.ModEq.cancel_left_of_coprime (by decide +kernel) h3
  unfold Nat.ModEq at h4
  rw [h4]
  decide +kernel

theorem lower_word77 :
    SameCofactorCashTwentyOne.run 81 (10+144*133081340225067203388437) (144*2^77) =
      some (96360755860673435683, 109418989131512359209) := by
  decide +kernel

/-- The lower arm is cashed at clock 81 on every tower cell `h ≥ 77`, with no condition on `w`. -/
theorem lower_cash (h w k : ℕ) (hh : 77 ≤ h) (cell : 243*k + 17 = 2^h * w) :
    0 < shortcutStep^[81] (10 + 144*k) ∧ 196609 * shortcutStep^[81] (10 + 144*k) ≤ 10 + 144*k := by
  have kc := k_class77 h w k hh cell
  have lowB : shortcutStep^[81] (10+144*k) =
      96360755860673435683 + 109418989131512359209*(k/2^77) := by
    rw [SameCofactorCashTwentyOne.parent_split k (2^77) _ kc]
    exact SameCofactorCashTwentyOne.run_sound _ _ _ _ _ _ lower_word77
  have lowCash : 196609*(96360755860673435683 + 109418989131512359209*(k/2^77)) ≤
      10+144*k := by
    rw [SameCofactorCashTwentyOne.parent_split k (2^77) _ kc]
    exact SameCofactorCashTwentyOne.cash_affine _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  rw [lowB]
  exact ⟨Nat.lt_of_lt_of_le (by decide +kernel : 0 < 96360755860673435683)
    (Nat.le_add_right _ _), lowCash⟩

/-- Hence under Below the lower arm carries the label of 1. -/
theorem lower_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ) (hh : 77 ≤ h)
    (cell : 243*k + 17 = 2^h * w)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    P (10 + 144*k) ↔ P 1 := by
  have floor := SameCofactorCashTwentyOne.floor_rank (10+144*k)
  obtain ⟨pn, c⟩ := lower_cash h w k hh cell
  rw [OneFamilyChainEndToEnd.label_iterate hp 81 (10+144*k)]
  exact interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds hp below pn (c.trans floor)

#print axioms step_78
#print axioms step_ge_56
#print axioms lower_label

end CollatzConjecture.SameCofactorCashTwentyOneCell78
