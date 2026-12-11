import Collatz.Community.Ledger.Row224FourHeights

namespace CollatzConjecture.ThreeRow314Price

open TriplingNineStackedThree
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)

/-- Live row 314 takes the new coefficient. Live row 224 keeps the old
coefficient up to the common multiplier. -/
def coefficient (L : ℕ) (price : ℕ → ℕ) (multiplier b : ℕ) : ℕ :=
  if b % 288 = 82 then price b else multiplier * L ^ Row224FourHeights.grade b

noncomputable abbrev weight (L : ℕ) (price : ℕ → ℕ) (multiplier : ℕ) :=
  ThreeRow224Price.W (coefficient L price multiplier) (multiplier * L^4)

theorem at_open314 {L : ℕ} {price : ℕ → ℕ} {multiplier b : ℕ}
    (live : Live b) (row : b % 288 = 82) :
    weight L price multiplier b = price b * b := by
  rw [weight, ThreeRow224Price.at_live live]
  simp [coefficient, row]

theorem at_protected {L : ℕ} {price : ℕ → ℕ} {multiplier b : ℕ}
    (keep : ¬(Live b ∧ b % 288 = 82)) :
    weight L price multiplier b = multiplier * Row224FourHeights.weight L b := by
  classical
  by_cases live : Live b
  · have row : b % 288 ≠ 82 := fun eq => keep ⟨live, eq⟩
    rw [weight, Row224FourHeights.weight, ThreeRow224Price.at_live live,
      ThreeRow224Price.at_live live]
    simp only [coefficient, if_neg row, Nat.mul_assoc]
  · simp only [weight, Row224FourHeights.weight, ThreeRow224Price.W, if_neg live,
      Nat.mul_assoc]

theorem weight_le {L : ℕ} {price : ℕ → ℕ} {multiplier : ℕ}
    (bound : ∀ b, price b ≤ multiplier) (b : ℕ) :
    weight L price multiplier b ≤ multiplier * Row224FourHeights.weight L b := by
  classical
  by_cases active : Live b ∧ b % 288 = 82
  · rw [at_open314 active.1 active.2, Row224FourHeights.weight,
      ThreeRow224Price.at_live active.1]
    have grade : Row224FourHeights.grade b = 0 := by
      simp [Row224FourHeights.grade, active.2]
    simpa only [grade, pow_zero, one_mul] using Nat.mul_le_mul_right b (bound b)
  · exact (at_protected active).le

/-- Every old purchase at a protected caller remains strictly below it. -/
theorem below_preserved {P : ℕ → Prop} {L : ℕ} {price : ℕ → ℕ} {multiplier b : ℕ}
    (positive : 0 < multiplier) (bound : ∀ c, price c ≤ multiplier)
    (keep : ¬(Live b ∧ b % 288 = 82))
    (below : TriplingAgreementBelowWith (weight L price multiplier) P b) :
    TriplingAgreementBelowWith (Row224FourHeights.weight L) P b := by
  intro c pc unit lt
  apply below c pc unit
  calc
    weight L price multiplier c ≤ multiplier * Row224FourHeights.weight L c :=
      weight_le bound c
    _ < multiplier * Row224FourHeights.weight L b :=
      Nat.mul_lt_mul_of_pos_left lt positive
    _ = weight L price multiplier b := (at_protected keep).symm

def Remaining (L : ℕ) (price : ℕ → ℕ) (multiplier : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬(2^6 ∣ 46+162*h ∨ 2^7 ∣ 56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
    TriplingAgreementBelowWith (weight L price multiplier) P (82+288*h) →
    Q P (82+288*h)

/-- Supply the completed row-224 theorem at its old rank. The landed rank
criterion supplies the row-303 and base cases. -/
theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} {price : ℕ → ℕ} {multiplier : ℕ} (lpos : 0 < L)
    (positive : 0 < multiplier) (bound : ∀ c, price c ≤ multiplier)
    (settled224 : ∀ k, TriplingAgreementBelowWith (Row224FourHeights.weight L) P
      (244+288*k) → Q P (244+288*k)) :
    (∀ n, 0 < n → n % 9 = 1 → Q P n) ↔ Remaining L price multiplier P := by
  constructor
  · intro all h _ _
    exact all _ (by omega) (by omega)
  intro remaining
  have price_cap (c : ℕ) : coefficient L price multiplier c ≤ multiplier * L^4 := by
    unfold coefficient
    split
    · exact (bound c).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos lpos))
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lpos (Row224FourHeights.grade_le c))
  apply (ThreeRow224Price.criterion inv (Nat.mul_pos positive (Nat.pow_pos lpos)) price_cap).mpr
  intro b live below
  rcases live.1 with ⟨k, rfl, _⟩ | ⟨i, rfl, _⟩ | ⟨h, rfl, need⟩
  · exact settled224 k (below_preserved positive bound (by rintro ⟨_, bad⟩; omega) below)
  · rcases live.2 with row | row <;> omega
  · exact remaining h need below

#print axioms below_preserved
#print axioms criterion
end CollatzConjecture.ThreeRow314Price
