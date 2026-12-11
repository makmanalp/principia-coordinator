import Collatz.Community.Ledger.Row314TariffBottom
import Collatz.Community.Ledger.Row314LocalizedFootprints

namespace CollatzConjecture.Row314FlexiblePrice
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (Foot low factor idx high)
open Row314StratifiedPrice (Keep)
open private prior_bound from Collatz.Community.Ledger.Row314StratifiedPrice
set_option exponentiation.threshold 2048
set_option maxRecDepth 5000

/-- Only the fee at an own-one parent changes. A caller in S stays inexpensive. -/
noncomputable def price (S A X : ℕ → Prop) (G : ℕ → ℕ) (b : ℕ) : ℕ := by
  classical
  exact if b%576=82 then (if S b then low else factor (G (idx b))) else Row314StratifiedPrice.price A X G b
noncomputable abbrev weight (S A X : ℕ → Prop) (G : ℕ → ℕ) (L : ℕ) :=
  Row314TariffBottom.weight high (price S A X G) L

theorem at_not_one {S A X b} (G : ℕ → ℕ) (off : b%576≠82) : price S A X G b=Row314StratifiedPrice.price A X G b := by
  classical
  simp [price,off]
theorem at_low {S A X b} (G : ℕ → ℕ) (one : b%576=82) (hit : S b) : price S A X G b=low := by
  classical
  simp [price,one,hit]
theorem at_grade {S A X b} (G : ℕ → ℕ) (one : b%576=82) (off : ¬S b) : price S A X G b=factor (G (idx b)) := by
  classical
  simp [price,one,off]
private theorem factor_ge_low (i : ℕ) : low≤factor i :=
  (Nat.le_mul_of_pos_right low (by decide : 0<Row314CompSixRank.scale)).trans (Row314FootRank.factor_ge i)
theorem own_cap {S A X b} (G : ℕ → ℕ) (one : b%576=82) : price S A X G b ≤ factor (G (idx b)) := by
  classical
  by_cases hit : S b
  · exact (at_low G one hit).symm ▸ factor_ge_low _
  exact (at_grade G one hit).le
theorem positive (S A X : ℕ → Prop) (G : ℕ → ℕ) (b : ℕ) : 0<price S A X G b := by
  classical
  by_cases one : b%576=82
  · by_cases h : S b
    · rw [at_low G one h]; decide
    rw [at_grade G one h]
    exact (by decide : 0<low).trans_le (factor_ge_low _)
  rw [at_not_one G one]
  exact Row314StratifiedPrice.positive A X G b

theorem old_le {S A X : ℕ → Prop} (G : ℕ → ℕ) (subset : ∀ b, b%576=82 → S b → Foot b) (b : ℕ) :
    Row314StratifiedPrice.price A X G b ≤ price S A X G b := by
  classical
  by_cases one : b%576=82
  · have nr : ¬Row314OwnThreeFourFive.Raised b := by unfold Row314OwnThreeFourFive.Raised; omega
    rw [Row314StratifiedPrice.at_noncomp5 G (by omega),Row314FootRank.price,if_neg nr,if_neg (by omega),if_pos one]
    by_cases hit : S b
    · rw [at_low G one hit,if_pos (subset b one hit)]
    rw [at_grade G one hit]
    split
    · exact factor_ge_low _
    exact le_rfl
  exact (at_not_one G one).ge

theorem protected_tariff (S A X : ℕ → Prop) (G : ℕ → ℕ) :
    Row314TariffBottom.Protected high (price S A X G) := by
  refine ⟨by decide,?_,?_⟩
  · intro b
    by_cases one : b%576=82
    · have pos : 0<Row314CompSixRank.price b := by
        unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
        split_ifs <;> decide
      exact ((own_cap G one).trans (Row314FootRank.factor_upper _)).trans (Nat.le_mul_of_pos_right _ pos)
    rw [at_not_one G one]
    exact prior_bound A X G b
  · intro b raised
    have off : b%576≠82 := by unfold Row314OwnThreeFourFive.Raised at raised; omega
    rw [at_not_one G off,Row314StratifiedPrice.at_protected G raised,Row314FootRank.price,if_pos raised]

theorem bounded (S A X : ℕ → Prop) (G : ℕ → ℕ) (b : ℕ) :
    price S A X G b ≤ Row314StratifiedPrice.ceiling := (protected_tariff S A X G).bounded b

theorem factor_base (g : ℕ) : factor g ≤ Row314StratifiedPrice.baseCharge := by
  unfold Row314StratifiedPrice.baseCharge Row314JointPrice.baseCharge factor
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.min_le_left 15 g
  omega

theorem compFive_tariff (S A X : ℕ → Prop) (G : ℕ → ℕ) :
    Row314CompFiveHigh.Tariff (price S A X G) Row314StratifiedPrice.baseCharge := by
  refine ⟨by decide,?_,?_⟩
  · intro b ordinary
    by_cases one : b%576=82
    · exact ((own_cap G one).trans (factor_base _)).trans
        (Nat.le_mul_of_pos_right _ (by decide : 0<Row314CompFiveHigh.unit))
    rw [at_not_one G one]
    exact (Row314StratifiedPrice.tariff A X G).ordinary b ordinary
  · intro b ordinary off
    by_cases one : b%576=82
    · exact (own_cap G one).trans (factor_base _)
    rw [at_not_one G one]
    exact (Row314StratifiedPrice.tariff A X G).off b ordinary off

theorem compFive_off_keep {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ} (family : h%8=7)
    (off : ¬Keep A X (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (weight S A X G L) P (82+288*h)) : Q P (82+288*h) := by
  apply Row314CompFiveHigh.compFive_paid (compFive_tariff S A X G) inv family live _ below
  rw [at_not_one G (by omega)]
  classical
  by_cases raised : Row314OwnThreeFourFive.Raised (82+288*h)
  · rw [Row314StratifiedPrice.at_protected G raised,Row314FootRank.price,if_pos raised]
    have pos : 0<Row314CompSixRank.price (82+288*h) := by
      unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
      split_ifs <;> decide
    exact (by decide : Row314StratifiedPrice.baseCharge*Row314CompFiveHigh.unit≤high).trans (Nat.le_mul_of_pos_right _ pos)
  exact (Row314StratifiedPrice.at_high G (by omega) raised off).ge

#print axioms protected_tariff
#print axioms compFive_off_keep
end CollatzConjecture.Row314FlexiblePrice
