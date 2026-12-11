import Collatz.Community.Ledger.Row314JointCompFive
import Collatz.Community.Ledger.Row314JointCompSix

namespace CollatzConjecture.Row314StratifiedPrice
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option exponentiation.threshold 2048
set_option maxRecDepth 40000

abbrev parent := Row314JointPrice.parent
abbrev ceiling := Row314FootRank.ceiling
abbrev baseCharge := Row314JointPrice.baseCharge
abbrev highCharge := Row314JointPrice.highCharge
def compSixCharge : ℕ := 2^94
def middleCharge : ℕ := 2^65
def gradeCharge : ℕ := 2^94
def Extra (A X : ℕ → Prop) (b : ℕ) : Prop := A b ∨ X b
abbrev Keep (A X : ℕ → Prop) := Row314JointPrice.Keep (Extra A X)

/-- Donors of the old 4775 ray when its source is already in the indicated cheaper layer. -/
def Image (S : ℕ → Prop) (b : ℕ) : Prop := ∃ t : ℕ, b=parent (1007+1728*t) ∧ S (parent (4775+8192*t))
def Floor (A : ℕ → Prop) (b : ℕ) : Prop := A b ∨
  (∃ t : ℕ, b=parent (127+288*t) ∧ Row314FootRank.Foot (parent (226+512*t))) ∨ Image A b
def Middle (b : ℕ) : Prop := Row314FootRank.Foot b ∨ Image Row314FootRank.Foot b

noncomputable def price (A X : ℕ → Prop) (G : ℕ → ℕ) (b : ℕ) : ℕ := by
  classical
  exact if b%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised b then
    if ¬Keep A X b then highCharge else if Floor A b then 1 else if Middle b then middleCharge else gradeCharge
  else Row314FootRank.price G b
noncomputable abbrev weight (A X : ℕ → Prop) (G : ℕ → ℕ) (L : ℕ) := ThreeRow314Price.weight L (price A X G) ceiling

theorem at_noncomp5 {A X b} (G : ℕ → ℕ) (off : b%2304≠2098) : price A X G b=Row314FootRank.price G b := by
  classical
  simp [price,off]
theorem at_protected {A X b} (G : ℕ → ℕ) (hit : Row314OwnThreeFourFive.Raised b) : price A X G b=Row314FootRank.price G b := by
  classical
  simp [price,hit]
theorem at_high {A X b} (G : ℕ → ℕ) (five : b%2304=2098) (good : ¬Row314OwnThreeFourFive.Raised b) (off : ¬Keep A X b) : price A X G b=highCharge := by
  classical
  simp [price,five,good,off]
theorem at_floor {A X b} (G : ℕ → ℕ) (five : b%2304=2098) (good : ¬Row314OwnThreeFourFive.Raised b) (keep : Keep A X b) (hit : Floor A b) : price A X G b=1 := by
  classical
  simp [price,five,good,keep,hit]
theorem at_middle {A X b} (G : ℕ → ℕ) (five : b%2304=2098) (good : ¬Row314OwnThreeFourFive.Raised b) (keep : Keep A X b) (hit : Middle b) : price A X G b ≤ middleCharge := by
  classical
  rw [price,if_pos ⟨five,good⟩,if_neg (not_not_intro keep)]
  split_ifs <;> first | contradiction | decide
theorem at_kept {A X b} (G : ℕ → ℕ) (five : b%2304=2098) (good : ¬Row314OwnThreeFourFive.Raised b) (keep : Keep A X b) : price A X G b≤gradeCharge := by
  classical
  rw [price,if_pos ⟨five,good⟩,if_neg (not_not_intro keep)]
  split_ifs <;> decide
theorem of_A {A X b} (G : ℕ → ℕ) (five : b%2304=2098) (good : ¬Row314OwnThreeFourFive.Raised b) (hit : A b) : price A X G b=1 :=
  at_floor G five good (Row314JointPrice.keep_of_extra (Or.inl hit)) (Or.inl hit)
theorem of_X {A X b} (G : ℕ → ℕ) (five : b%2304=2098) (good : ¬Row314OwnThreeFourFive.Raised b) (hit : X b) : price A X G b≤gradeCharge :=
  at_kept G five good (Row314JointPrice.keep_of_extra (Or.inr hit))
theorem of_foot {A X b} (G : ℕ → ℕ) (five : b%2304=2098) (good : ¬Row314OwnThreeFourFive.Raised b) (hit : Row314FootRank.Foot b) : price A X G b ≤ middleCharge :=
  at_middle G five good (Row314JointPrice.keep_of_foot hit) (Or.inl hit)

theorem positive (A X : ℕ → Prop) (G : ℕ → ℕ) (b : ℕ) : 0<price A X G b := by
  classical
  have pos : 0<Row314CompSixRank.price b := by
    unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
    split_ifs <;> decide
  unfold price Row314FootRank.price
  split_ifs <;> first | exact Nat.mul_pos (by decide : 0<Row314FootRank.high) pos | exact Nat.pow_pos (by decide) | decide

private theorem old_cap (G : ℕ → ℕ) (b : ℕ) (off : ¬Row314OwnThreeFourFive.Raised b) : Row314FootRank.price G b ≤ baseCharge := by
  classical
  have fac (k : ℕ) : Row314FootRank.factor k ≤ baseCharge := by
    unfold Row314FootRank.factor baseCharge
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.min_le_left 15 k
    omega
  simp only [Row314FootRank.price,if_neg off]
  split_ifs <;> first | exact fac _ | decide

theorem tariff (A X : ℕ → Prop) (G : ℕ → ℕ) : Row314CompFiveHigh.Tariff (price A X G) baseCharge := by
  classical
  have ord (b : ℕ) (h : Row314CompFiveHigh.Ordinary b) : ¬Row314OwnThreeFourFive.Raised b := by
    rintro (bad|bad|bad|bad) <;> rcases h with ⟨h1,h2,h3,h4⟩ <;> contradiction
  refine ⟨by decide,?_,?_⟩
  · intro b h
    unfold price
    split
    · split_ifs <;> decide
    · exact (old_cap G b (ord b h)).trans (by decide)
  · intro b h off
    rw [at_noncomp5 G off]
    exact old_cap G b (ord b h)

open private dominated from Collatz.Community.Ledger.Row314FootCore
private theorem prior_bound (A X : ℕ → Prop) (G : ℕ → ℕ) (b : ℕ) : price A X G b≤Row314FootRank.high*Row314CompSixRank.price b := by
  classical
  unfold price
  split
  · have pos : 0<Row314CompSixRank.price b := by
      unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
      split_ifs <;> decide
    apply le_trans _ (Nat.le_mul_of_pos_right _ pos)
    split_ifs <;> decide
  · exact dominated G b

theorem bounded (A X : ℕ → Prop) (G : ℕ → ℕ) (b : ℕ) : price A X G b ≤ ceiling :=
  (prior_bound A X G b).trans (Nat.mul_le_mul_left _ (Row314CompSixRank.bounded b))

private theorem old_weight_bound (A X : ℕ → Prop) (G : ℕ → ℕ) (L c : ℕ) : weight A X G L c ≤ Row314FootRank.high * Row314CompSixRank.weight L c := by
  by_cases active : Live c ∧ c%288=82
  · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_open314 active.1 active.2,
      ThreeRow314Price.at_open314 active.1 active.2,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (prior_bound A X G c)
  · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_protected active,
      ThreeRow314Price.at_protected active,ceiling,Row314FootRank.ceiling,Nat.mul_assoc]


private theorem retained {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} {L b : ℕ} (raised : Row314OwnThreeFourFive.Raised b)
    (below : TriplingAgreementBelowWith (weight A X G L) P b) :
    TriplingAgreementBelowWith (Row314CompSixRank.weight L) P b := by
  have eq : Row314FootRank.high * Row314CompSixRank.weight L b = weight A X G L b := by
    by_cases live : Live b ∧ b%288=82
    · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_open314 live.1 live.2,
        ThreeRow314Price.at_open314 live.1 live.2,←Nat.mul_assoc,at_protected G raised,Row314FootRank.price,if_pos raised]
    · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_protected live,
        ThreeRow314Price.at_protected live,ceiling,Row314FootRank.ceiling,Nat.mul_assoc]
  intro c cp cr lt
  exact below c cp cr ((old_weight_bound A X G L c).trans_lt
    ((Nat.mul_lt_mul_of_pos_left lt (by decide : 0<Row314FootRank.high)).trans_eq eq))

theorem ownFour_paid {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%16=1) (below : TriplingAgreementBelowWith (weight A X G L) P (82+288*h)) : Q P (82+288*h) :=
  Row314CompSixRank.ownFour_paid inv ok (retained (by unfold Row314OwnThreeFourFive.Raised; omega) below)

theorem ownFive_paid {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%32=9) (below : TriplingAgreementBelowWith (weight A X G L) P (82+288*h)) : Q P (82+288*h) :=
  Row314CompSixRank.ownFive_paid inv ok (retained (by unfold Row314OwnThreeFourFive.Raised; omega) below)

theorem special_paid {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%32768=20871) (below : TriplingAgreementBelowWith (weight A X G L) P (82+288*h)) : Q P (82+288*h) :=
  Row314CompSixRank.special_paid inv ok (retained (by unfold Row314OwnThreeFourFive.Raised; omega) below)
theorem ownThree_paid {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%8=5) (below : TriplingAgreementBelowWith (weight A X G L) P (82+288*h)) : Q P (82+288*h) :=
  Row314CompSixRank.ownThree_paid inv ok (retained (by unfold Row314OwnThreeFourFive.Raised; omega) below)

theorem compFive_off_keep {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ} (family : h%8=7)
    (off : ¬Keep A X (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (weight A X G L) P (82+288*h)) : Q P (82+288*h) := by
  apply Row314CompFiveHigh.compFive_paid (tariff A X G) inv family live _ below
  classical
  by_cases raised : Row314OwnThreeFourFive.Raised (82+288*h)
  · rw [at_protected G raised,Row314FootRank.price,if_pos raised]
    have pos : 0<Row314CompSixRank.price (82+288*h) := by
      unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
      split_ifs <;> decide
    exact (by decide : baseCharge*Row314CompFiveHigh.unit≤Row314FootRank.high).trans
      (Nat.le_mul_of_pos_right _ pos)
  · change highCharge ≤ price A X G (82+288*h)
    rw [at_high G (by omega) raised off]

#print axioms compFive_off_keep
#print axioms of_X
end CollatzConjecture.Row314StratifiedPrice
