import Collatz.Community.Ledger.ThreeRow303Closed

namespace CollatzConjecture.ThreeRow224Price
open TriplingNineStackedThree
open ThreeLowPairRank (Q)
open ThreeCompanionSevenRank (Cheap7)
open private retained factor_bound factor_old old_floor from Collatz.Community.Ledger.ThreeLowPairRank
open private cap cap_bound off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank

set_option maxRecDepth 24000

/-- Only previously open row-224 and row-314 callers receive a new price. -/
def Live (b : ℕ) : Prop := ThreeLowPairRank.Open b ∧ (b%288=244 ∨ b%288=82)

noncomputable def W (price : ℕ → ℕ) (ceiling b : ℕ) : ℕ := by
  classical
  exact if Live b then price b*b else ceiling*ThreeRow303Closed.weight b

theorem live_of_cheap {b : ℕ} (h : Cheap7 b) (row : b%288=244 ∨ b%288=82) : Live b := by
  refine ⟨?_,row⟩
  rcases h with ⟨r,lo⟩ | ⟨r,_⟩ | ⟨r,lo,other,exc⟩
  · exact Or.inl ⟨b/288,by omega,lo⟩
  · rcases row with h|h <;> omega
  · refine Or.inr (Or.inr ⟨b/288,by omega,?_⟩)
    rintro (bad | bad | ⟨g,w,eq,_⟩)
    · exact lo bad
    · exact other bad
    · apply exc
      have d : (4:ℕ)^11 ∣ 4^(g+11) := Nat.pow_dvd_pow 4 (by omega)
      obtain ⟨a,ha⟩ := d
      exact ⟨a*w, by rw [ha,Nat.mul_assoc] at eq; omega⟩

theorem at_live {price : ℕ → ℕ} {ceiling b : ℕ} (h : Live b) :
    W price ceiling b = price b*b := ite_eq_left h

private theorem live_bottom {b : ℕ} (h : Live b) : Bottom b :=
  h.2.elim Or.inl (fun r => Or.inr (Or.inr r))

private theorem floor_old {b : ℕ} (h : Bottom b) : b ≤ ThreeRow303Closed.weight b := by
  have pos : 0 < ThreeLowPairRank.factor ThreeRow303Closed.budget b := by
    classical
    unfold ThreeLowPairRank.factor
    split_ifs <;> decide
  exact (old_floor b h).trans (Nat.le_mul_of_pos_left _ pos)

private theorem bound (price : ℕ → ℕ) (ceiling : ℕ) (h : ∀ n, price n ≤ ceiling) (b : ℕ) :
    W price ceiling b ≤ ceiling*ThreeRow303Closed.weight b := by
  classical
  unfold W
  split
  · rename_i yes
    exact Nat.mul_le_mul (h b) (floor_old (live_bottom yes))
  · exact le_rfl

private theorem inherits {price : ℕ → ℕ} {ceiling b : ℕ} {P : ℕ → Prop}
    (positive : 0<ceiling) (h : ∀ n, price n ≤ ceiling) (old : ¬Live b)
    (below : TriplingAgreementBelowWith (W price ceiling) P b) :
    TriplingAgreementBelowWith ThreeRow303Closed.weight P b :=
  fun c pc unit lt => below c pc unit
    ((bound price ceiling h c).trans_lt
      ((Nat.mul_lt_mul_of_pos_left lt positive).trans_eq (ite_eq_right old).symm))

/-- Repricing the two open rows by any bounded natural coefficients retains the
complete row-303 elimination, earlier bottom purchases, and off-bottom induction. -/
theorem criterion {price : ℕ → ℕ} {ceiling : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (pos : 0<ceiling) (h : ∀ n, price n ≤ ceiling) :
    (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔
    (∀ b, Live b → TriplingAgreementBelowWith (W price ceiling) P b → Q P b) := by
  constructor
  · intro all b live _
    rcases live.2 with r|r <;> exact all b (by omega) (by omega)
  intro cases n pn an
  let s := ThreeLowPairRank.step ThreeRow303Closed.budget
  have spos : 0<s := by decide +kernel
  apply agreement_of_rank_change inv (W := W price ceiling) (M := ceiling*((s*s)*cap))
    (Nat.mul_pos pos (Nat.mul_pos (Nat.mul_pos spos spos) (by decide +kernel))) ?_ ?_ ?_ pn an
  · intro c _ _
    have old : ThreeRow303Closed.weight c ≤ ((s*s)*cap)*rank c :=
      (Nat.mul_le_mul (factor_bound _ c) (cap_bound c)).trans_eq (Nat.mul_assoc ..).symm
    exact (bound price ceiling h c).trans ((Nat.mul_le_mul_left ceiling old).trans_eq (Nat.mul_assoc ..).symm)
  · intro b _ _ off
    have old : ¬Live b := fun yes => off (live_bottom yes)
    have nc : ¬Cheap7 b := by
      rintro (⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩)
      · exact off (Or.inl r)
      · exact off (Or.inr (Or.inl r))
      · exact off (Or.inr (Or.inr r))
    simp only [W, ite_eq_right old, ThreeRow303Closed.weight, ThreeLowPairRank.W,
      factor_old _ b (Or.inl nc), off_price b off, s, Nat.mul_assoc]
  · intro b _ _ _ bottom below
    by_cases live : Live b
    · exact cases b live below
    have prior := inherits pos h live below
    by_cases row : b%144=91
    · obtain ⟨i,rfl⟩ : ∃ i, b=91+144*i := ⟨b/144,by omega⟩
      exact ThreeRow303Closed.row303 inv i prior
    exact retained inv bottom (fun original => live ⟨original, bottom.elim Or.inl
      (fun rest => rest.elim (fun r => (row r).elim) Or.inr)⟩) prior

#print axioms live_of_cheap
#print axioms criterion
end CollatzConjecture.ThreeRow224Price
