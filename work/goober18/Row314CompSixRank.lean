import Collatz.Community.Ledger.Row314CompSixJoin0
import Collatz.Community.Ledger.Row314CompSixJoin1
import Collatz.Community.Ledger.Row314CompSixJoin2
import Collatz.Community.Ledger.Row314CompSixJoin3
import Collatz.Community.Ledger.Row314CompSixJoin4
import Collatz.Community.Ledger.Row314CompSixJoin5
import Collatz.Community.Ledger.Row314CompSixJoin6
import Collatz.Community.Ledger.Row314CompSixJoin7
import Collatz.Community.Ledger.Row314CompSixJoin8

namespace CollatzConjecture.Row314CompSixRank
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem node3_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (946+13824*z)) (below : TriplingAgreementBelowWith (weight L) P (946+13824*z)) :
    Q P (946+13824*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 946+13824*z=946+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_0 inv _ live below
  · have e : 946+13824*z=14770+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_3 inv _ live below
  · have e : 946+13824*z=28594+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_6 inv _ live below

theorem node3_1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (5554+13824*z)) (below : TriplingAgreementBelowWith (weight L) P (5554+13824*z)) :
    Q P (5554+13824*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5554+13824*z=5554+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_1 inv _ live below
  · have e : 5554+13824*z=19378+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_4 inv _ live below
  · have e : 5554+13824*z=33202+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_7 inv _ live below

theorem node3_2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (10162+13824*z)) (below : TriplingAgreementBelowWith (weight L) P (10162+13824*z)) :
    Q P (10162+13824*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10162+13824*z=10162+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_2 inv _ live below
  · have e : 10162+13824*z=23986+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_5 inv _ live below
  · have e : 10162+13824*z=37810+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_8 inv _ live below

theorem node1_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (946+4608*z)) (below : TriplingAgreementBelowWith (weight L) P (946+4608*z)) :
    Q P (946+4608*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 946+4608*z=946+13824*(z/3) := by omega
    rw [e] at live below ⊢
    exact node3_0 inv _ live below
  · have e : 946+4608*z=5554+13824*(z/3) := by omega
    rw [e] at live below ⊢
    exact node3_1 inv _ live below
  · have e : 946+4608*z=10162+13824*(z/3) := by omega
    rw [e] at live below ⊢
    exact node3_2 inv _ live below
theorem compSix_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (hh : h%16=3) (live : Live (82+288*h)) (below : TriplingAgreementBelowWith (weight L) P (82+288*h)) :
    Q P (82+288*h) := by
  have eq : 82+288*h=946+4608*(h/16) := by omega
  rw [eq] at live below ⊢
  exact node1_0 inv _ live below

def Row314 (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬(2^6∣46+162*h ∨ 2^7∣56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
    h%16 ≠ 3 → h%8 ≠ 5 → h%16 ≠ 1 → h%32 ≠ 9 → h%32768 ≠ 20871 → TriplingAgreementBelowWith (weight L) P (82+288*h) → Q P (82+288*h)

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ t, TriplingAgreementBelowWith (weight L) P (244+576*t) → Q P (244+576*t)) ∧ Row314 L P

theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (big : 2^30<L) : (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ Remaining L P := by
  constructor
  · intro all
    exact ⟨fun t _ => all _ (by omega) (by omega), fun h _ _ _ _ _ _ _ => all _ (by omega) (by omega)⟩
  rintro ⟨three,other⟩
  have lp : 0<L := by omega
  have cap (c : ℕ) : ThreeRow314Price.coefficient L price ceiling c ≤ ceiling*L^4 := by
    unfold ThreeRow314Price.coefficient
    split
    · exact (bounded c).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos lp))
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lp (Row224FourHeights.grade_le c))
  apply (ThreeRow224Price.criterion inv (Nat.mul_pos (by decide) (Nat.pow_pos lp)) cap).mpr
  intro b liveB below
  rcases liveB.1 with ⟨k,rfl,lo⟩ | ⟨i,rfl,_⟩ | ⟨h,rfl,need⟩
  · by_cases a : k%2=0
    · have e : 244+288*k = 244+576*(k/2) := by omega
      rw [e] at below ⊢
      exact three _ below
    have old := ThreeRow314Price.below_preserved (by decide : 0<ceiling) bounded
      (by rintro ⟨_,bad⟩; omega : ¬(Live (244+288*k) ∧ (244+288*k)%288=82)) below
    by_cases d : k%4=3
    · have e : 244+288*k = 1108+1152*(k/4) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.four inv big _ old
    by_cases f : k%8=5
    · have e : 244+288*k = 1684+2304*(k/8) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.five inv big _ old
    by_cases s : k%16=9
    · have e : 244+288*k = 2836+4608*(k/16) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.six inv big _ old
    have e : 244+288*k = 532+9216*(k/32) := by omega
    rw [e] at old ⊢
    exact Row224FourHeights.seven inv big _ old
  · rcases liveB.2 with r|r <;> omega
  · by_cases eq : h % 32768 = 20871
    · exact special_paid inv eq below
    by_cases five : h%32 = 9
    · exact ownFive_paid inv five below
    by_cases four : h%16=1
    · exact ownFour_paid inv four below
    by_cases third : h%8=5
    · exact ownThree_paid inv third below
    by_cases sixth : h%16=3
    · have live : Live (82+288*h) := ⟨Or.inr (Or.inr ⟨h,rfl,need⟩),Or.inr (by omega)⟩
      exact compSix_paid inv sixth live below
    exact other h need sixth third four five eq below

theorem collatz_iff_remaining {L : ℕ} (big : 2^30<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining L ReachesOne :=
  ⟨fun all => (residue_agreement_iff_remaining invariant big).mp
    (fun n pos _ => ⟨fun _ => all (9*n-1) (by omega), fun _ => all n pos⟩),
   fun h => EvenCoverCert.collatz_iff_low0.mpr fun k =>
    (residue_agreement_iff_remaining invariant big).mpr h (10+288*k) (by omega) (by omega)⟩

theorem open_steps_iff_remaining {L : ℕ} (big : 2^30<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  ⟨fun h => (collatz_iff_remaining big).mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz ((collatz_iff_remaining big).mpr h)⟩


theorem collatz_iff_row {L : ℕ} (big : 2^77<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Row314 L ReachesOne := by
  rw [collatz_iff_remaining (L:=L) (by omega)]
  refine ⟨And.right,fun row => ⟨?_,row⟩⟩
  intro t below
  exact Row314OwnFourFive.height_three invariant big t (ThreeRow314Price.below_preserved (by decide : 0<ceiling) bounded
    (by rintro ⟨_,bad⟩; omega : ¬(Live (244+576*t) ∧ (244+576*t)%288=82)) below)

theorem open_steps_iff_row {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Row314 L ReachesOne :=
  ⟨fun h => (collatz_iff_row big).mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz ((collatz_iff_row big).mpr h)⟩


#print axioms compSix_paid
#print axioms collatz_iff_row
#print axioms open_steps_iff_row
end CollatzConjecture.Row314CompSixRank
