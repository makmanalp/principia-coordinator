import Collatz.Community.Ledger.Row314FootCore
import Collatz.Community.Ledger.Row314CompFiveHighCore

namespace CollatzConjecture.Row314JointPrice
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private Allowed lower upperPrice lower_ok upper_ok live from Collatz.Community.Ledger.Row314CompSixCore
open private replay low_at from Collatz.Community.Ledger.Row314FootCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

abbrev parent (h : ℕ) := 82+288*h

/-- The existing companion-six donor support and any extra donor progressions selected by the other books. -/
def Base (E : ℕ → Prop) (b : ℕ) : Prop := Row314FootRank.Foot b ∨ E b

/-- The two extra donor images preserve the earlier single-transfer certificates. Their indices are odd,
whereas the input index (h−7)/8 in the second image is even. -/
def Keep (E : ℕ → Prop) (b : ℕ) : Prop := Base E b ∨
  (∃ t : ℕ, b=parent (127+288*t) ∧ Row314FootRank.Foot (parent (226+512*t))) ∨
  (∃ t : ℕ, b=parent (1007+1728*t) ∧ Base E (parent (4775+8192*t)))

theorem keep_of_base {E b} (hit : Base E b) : Keep E b := Or.inl hit
theorem keep_of_extra {E b} (hit : E b) : Keep E b := Or.inl (Or.inr hit)
theorem keep_of_foot {E b} (hit : Row314FootRank.Foot b) : Keep E b := Or.inl (Or.inl hit)

def baseCharge : ℕ := 2^600
def highCharge : ℕ := baseCharge * Row314CompFiveHigh.unit
abbrev ceiling : ℕ := Row314FootRank.ceiling
noncomputable def price (E : ℕ → Prop) (G : ℕ → ℕ) (b : ℕ) : ℕ := by
  classical
  exact if b%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised b ∧ ¬Keep E b then highCharge else Row314FootRank.price G b
noncomputable abbrev weight (E : ℕ → Prop) (G : ℕ → ℕ) (L : ℕ) := ThreeRow314Price.weight L (price E G) ceiling

theorem at_keep {E b} (G : ℕ → ℕ) (hit : Keep E b) : price E G b=Row314FootRank.price G b := by
  classical
  simp [price,hit]
theorem at_noncomp5 {E b} (G : ℕ → ℕ) (off : b%2304≠2098) : price E G b=Row314FootRank.price G b := by
  classical
  simp [price,off]
theorem at_protected {E b} (G : ℕ → ℕ) (raised : Row314OwnThreeFourFive.Raised b) : price E G b=Row314FootRank.price G b := by
  classical
  simp [price,raised]
theorem at_high {E b} (G : ℕ → ℕ) (five : b%2304=2098) (good : ¬Row314OwnThreeFourFive.Raised b) (off : ¬Keep E b) : price E G b=highCharge := by
  classical
  simp [price,five,good,off]

theorem positive (E : ℕ → Prop) (G : ℕ → ℕ) (b : ℕ) : 0<price E G b := by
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

theorem tariff (E : ℕ → Prop) (G : ℕ → ℕ) : Row314CompFiveHigh.Tariff (price E G) baseCharge := by
  classical
  have ord (b : ℕ) (h : Row314CompFiveHigh.Ordinary b) : ¬Row314OwnThreeFourFive.Raised b := by
    rintro (bad|bad|bad|bad) <;> rcases h with ⟨h1,h2,h3,h4⟩ <;> contradiction
  refine ⟨by decide,?_,?_⟩
  · intro b h
    unfold price
    split
    · exact le_rfl
    · exact (old_cap G b (ord b h)).trans (by decide)
  · intro b h off
    rw [at_noncomp5 G off]
    exact old_cap G b (ord b h)

open private dominated from Collatz.Community.Ledger.Row314FootCore
private theorem prior_bound (E : ℕ → Prop) (G : ℕ → ℕ) (b : ℕ) : price E G b≤Row314FootRank.high*Row314CompSixRank.price b := by
  classical
  unfold price
  split
  · have pos : 0<Row314CompSixRank.price b := by
      unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
      split_ifs <;> decide
    exact (by decide : highCharge≤Row314FootRank.high).trans (Nat.le_mul_of_pos_right _ pos)
  · exact dominated G b

theorem bounded (E : ℕ → Prop) (G : ℕ → ℕ) (b : ℕ) : price E G b ≤ ceiling :=
  (prior_bound E G b).trans (Nat.mul_le_mul_left _ (Row314CompSixRank.bounded b))

private theorem old_weight_bound (E : ℕ → Prop) (G : ℕ → ℕ) (L c : ℕ) : weight E G L c ≤ Row314FootRank.high * Row314CompSixRank.weight L c := by
  by_cases active : Live c ∧ c%288=82
  · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_open314 active.1 active.2,
      ThreeRow314Price.at_open314 active.1 active.2,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (prior_bound E G c)
  · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_protected active,
      ThreeRow314Price.at_protected active,ceiling,Row314FootRank.ceiling,Nat.mul_assoc]


private theorem retained {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} {L b : ℕ} (raised : Row314OwnThreeFourFive.Raised b)
    (below : TriplingAgreementBelowWith (weight E G L) P b) :
    TriplingAgreementBelowWith (Row314CompSixRank.weight L) P b := by
  have eq : Row314FootRank.high * Row314CompSixRank.weight L b = weight E G L b := by
    by_cases live : Live b ∧ b%288=82
    · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_open314 live.1 live.2,
        ThreeRow314Price.at_open314 live.1 live.2,←Nat.mul_assoc,at_protected G raised,Row314FootRank.price,if_pos raised]
    · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_protected live,
        ThreeRow314Price.at_protected live,ceiling,Row314FootRank.ceiling,Nat.mul_assoc]
  intro c cp cr lt
  exact below c cp cr ((old_weight_bound E G L c).trans_lt
    ((Nat.mul_lt_mul_of_pos_left lt (by decide : 0<Row314FootRank.high)).trans_eq eq))

theorem ownFour_paid {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%16=1) (below : TriplingAgreementBelowWith (weight E G L) P (82+288*h)) : Q P (82+288*h) :=
  Row314CompSixRank.ownFour_paid inv ok (retained (by unfold Row314OwnThreeFourFive.Raised; omega) below)

theorem ownFive_paid {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%32=9) (below : TriplingAgreementBelowWith (weight E G L) P (82+288*h)) : Q P (82+288*h) :=
  Row314CompSixRank.ownFive_paid inv ok (retained (by unfold Row314OwnThreeFourFive.Raised; omega) below)

theorem special_paid {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%32768=20871) (below : TriplingAgreementBelowWith (weight E G L) P (82+288*h)) : Q P (82+288*h) :=
  Row314CompSixRank.special_paid inv ok (retained (by unfold Row314OwnThreeFourFive.Raised; omega) below)
theorem ownThree_paid {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%8=5) (below : TriplingAgreementBelowWith (weight E G L) P (82+288*h)) : Q P (82+288*h) :=
  Row314CompSixRank.ownThree_paid inv ok (retained (by unfold Row314OwnThreeFourFive.Raised; omega) below)

#print axioms tariff
#print axioms ownThree_paid
end CollatzConjecture.Row314JointPrice
