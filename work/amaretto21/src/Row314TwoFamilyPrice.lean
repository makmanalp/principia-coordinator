import Collatz.Community.Ledger.Row314DeepStableFootprints

namespace CollatzConjecture.Row314TwoFamilyPrice
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (low high factor idx)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Keep baseCharge gradeCharge)
open Row314TariffBottom (parent)
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000

noncomputable def price (R S A X : ℕ → Prop) (G : ℕ → ℕ) (b : ℕ) : ℕ := by
  classical
  exact if b%4608=946 ∧ ¬R b then baseCharge else Row314FlexiblePrice.price S A X G b

noncomputable abbrev weight (R S A X : ℕ → Prop) (G : ℕ → ℕ) (L : ℕ) :=
  Row314TariffBottom.weight high (price R S A X G) L

theorem off_six {R S A X b} (G : ℕ → ℕ) (off : b%4608≠946) :
    price R S A X G b=Row314FlexiblePrice.price S A X G b := by
  classical
  simp [price,off]

theorem old_six {S A X b} (G : ℕ → ℕ) (six : b%4608=946) :
    Row314FlexiblePrice.price S A X G b=gradeCharge := by
  have nr : ¬Row314OwnThreeFourFive.Raised b := by unfold Row314OwnThreeFourFive.Raised; omega
  rw [Row314FlexiblePrice.at_not_one G (by omega),Row314StratifiedPrice.at_noncomp5 G (by omega)]
  simp [Row314FootRank.price,nr,six,gradeCharge,low,Row314CompSixRank.scale]

theorem low_six {R S A X b} (G : ℕ → ℕ) (six : b%4608=946) (on : R b) :
    price R S A X G b=gradeCharge := by
  classical
  simpa [price,on] using old_six (S:=S) (A:=A) (X:=X) G six

theorem high_six {R S A X b} (G : ℕ → ℕ) (six : b%4608=946) (off : ¬R b) :
    price R S A X G b=baseCharge := by
  classical
  simp [price,six,off]

theorem positive (R S A X : ℕ → Prop) (G : ℕ → ℕ) (b : ℕ) : 0<price R S A X G b := by
  unfold price
  split
  · decide
  exact Row314FlexiblePrice.positive S A X G b

theorem protected_tariff (R S A X : ℕ → Prop) (G : ℕ → ℕ) :
    Row314TariffBottom.Protected high (price R S A X G) := by
  refine ⟨by decide,?_,?_⟩
  · intro b
    unfold price
    split
    · have pos : 0<Row314CompSixRank.price b := by
        unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
        split_ifs <;> decide
      exact (by decide : baseCharge ≤ high).trans (Nat.le_mul_of_pos_right _ pos)
    exact (Row314FlexiblePrice.protected_tariff S A X G).dominated b
  · intro b raised
    rw [off_six G (by unfold Row314OwnThreeFourFive.Raised at raised; omega)]
    exact (Row314FlexiblePrice.protected_tariff S A X G).fixed b raised

theorem compFive_tariff (R S A X : ℕ → Prop) (G : ℕ → ℕ) :
    Row314CompFiveHigh.Tariff (price R S A X G) baseCharge := by
  refine ⟨by decide,?_,?_⟩
  · intro b nr
    unfold price
    split
    · exact Nat.le_mul_of_pos_right _ (by decide)
    exact (Row314FlexiblePrice.compFive_tariff S A X G).ordinary _ nr
  · intro b nr off
    unfold price
    split
    · exact le_rfl
    exact (Row314FlexiblePrice.compFive_tariff S A X G).off _ nr off

theorem compFive_off_keep {R S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ} (family : h%8=7)
    (off : ¬Keep A X (parent h)) (live : Live (parent h))
    (below : TriplingAgreementBelowWith (weight R S A X G L) P (parent h)) : Q P (parent h) := by
  apply Row314CompFiveHigh.compFive_paid (compFive_tariff R S A X G) inv family live _ below
  change baseCharge*Row314CompFiveHigh.unit ≤ price R S A X G (82+288*h)
  rw [off_six G (by omega),Row314FlexiblePrice.at_not_one G (by omega)]
  classical
  by_cases raised : Row314OwnThreeFourFive.Raised (82+288*h)
  · rw [Row314StratifiedPrice.at_protected G raised,Row314FootRank.price,if_pos raised]
    have pos : 0<Row314CompSixRank.price (82+288*h) := by
      unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
      split_ifs <;> decide
    exact (by decide : baseCharge*Row314CompFiveHigh.unit≤high).trans (Nat.le_mul_of_pos_right _ pos)
  exact (Row314StratifiedPrice.at_high G (by omega) raised off).ge

def gain : ℕ := 2^506

set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem grade_bound (q : ℕ) : grade q ≤ 8 := by
  have all : ∀ i : Fin 729, Row314OwnOneFullGradeTable.grades.getD i.val 0 ≤ 8 := by decide +kernel
  exact all ⟨q % 729, Nat.mod_lt _ (by decide)⟩

theorem fee_domination (R S T A X : ℕ → Prop) (b : ℕ) :
    price R S A X grade b ≤ gain*Row314FlexiblePrice.price T A X grade b := by
  classical
  by_cases six : b%4608=946
  · rw [old_six grade six]
    by_cases hit : R b
    · rw [low_six grade six hit]; decide
    rw [high_six grade six hit]; decide
  rw [off_six grade six]
  by_cases one : b%576=82
  · have cap := (Row314FlexiblePrice.own_cap (S:=S) (A:=A) (X:=X) grade one).trans
      (Row314FootRank.factor_mono (grade_bound (idx b)))
    have floor : low ≤ Row314FlexiblePrice.price T A X grade b := by
      by_cases hit : T b
      · exact (Row314FlexiblePrice.at_low grade one hit).ge
      rw [Row314FlexiblePrice.at_grade grade one hit]
      exact (by decide : low ≤ low*Row314CompSixRank.scale).trans (Row314FootRank.factor_ge _)
    exact (cap.trans (by decide : factor 8 ≤ gain*low)).trans (Nat.mul_le_mul_left gain floor)
  rw [Row314FlexiblePrice.at_not_one grade one,Row314FlexiblePrice.at_not_one grade one]
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem weight_domination (R S T A X : ℕ → Prop) (L b : ℕ) :
    weight R S A X grade L b ≤ gain*Row314FlexiblePrice.weight T A X grade L b := by
  by_cases active : Live b ∧ b%288=82
  · simp only [weight,Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 active.1 active.2,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (fee_domination R S T A X b)
  simp only [weight,Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_protected active]
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem high_six_below {R S T A X : ℕ → Prop} {P : ℕ → Prop} {L b : ℕ}
    (six : b%4608=946) (off : ¬R b) (live : Live b)
    (below : TriplingAgreementBelowWith (weight R S A X grade L) P b) :
    TriplingAgreementBelowWith (Row314FlexiblePrice.weight T A X grade L) P b := by
  have req : weight R S A X grade L b = gain*Row314FlexiblePrice.weight T A X grade L b := by
    simp only [weight,Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 live (show b%288=82 by omega),
      high_six grade six off,old_six grade six,←Nat.mul_assoc]
    rfl
  intro c pc unit lt
  apply below _ pc unit
  rw [req]
  exact (weight_domination R S T A X L c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide : 0<gain))

#print axioms protected_tariff
#print axioms compFive_off_keep
#print axioms high_six_below
end CollatzConjecture.Row314TwoFamilyPrice

