import Collatz.Community.Ledger.ThreeRow224Price
import Collatz.Community.Ledger.Row224HeightFourCover
import Collatz.Community.Ledger.Row224HeightFiveCover
import Collatz.Community.Ledger.Row224HeightSixFullCover
import Collatz.Community.Ledger.Row224HeightSevenCover

namespace CollatzConjecture.Row224FourHeights
open ThreeLowPairRank (Q)
open ThreeCompanionSevenRank (Cheap7)
open ThreeRow224Price (Live live_of_cheap)
open LowRowAffineCover (Buy Low)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 24000

/-- On the live menu the grades are 0 for row 314 and 1,2,3,4,4 for
row 224 heights 3,4,5,6,7. Previously settled callers retain their old order. -/
def grade (b : ℕ) : ℕ :=
  if b%288=82 then 0 else if b%64≠20 then 1 else
    if b%128≠20 then 2 else if b%256≠20 then 3 else 4

noncomputable abbrev weight (L : ℕ) := ThreeRow224Price.W (fun b => L^(grade b)) (L^4)

theorem grade_le (b : ℕ) : grade b ≤ 4 := by unfold grade; split_ifs <;> decide

theorem cheaper {L cap b c : ℕ} (margin : cap<L) (bp : 0<b) (bl : Live b) (cl : Live c)
    (g : grade c < grade b) (bound : c ≤ cap*b) : weight L c < weight L b := by
  have lp : 0<L := by omega
  rw [weight, ThreeRow224Price.at_live cl, ThreeRow224Price.at_live bl]
  calc L^grade c*c ≤ L^grade c*(cap*b) := Nat.mul_le_mul_left _ bound
       _ < L^grade c*(L*b) := Nat.mul_lt_mul_of_pos_left
         (Nat.mul_lt_mul_of_pos_right margin bp) (Nat.pow_pos lp)
       _ = L^(grade c+1)*b := by rw [Nat.pow_succ, Nat.mul_assoc]
       _ ≤ L^grade b*b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right lp g)

theorem same_grade {L b c : ℕ} (pos : 0<L) (bl : Live b) (cl : Live c)
    (g : grade c = grade b) (smaller : c<b) : weight L c < weight L b := by
  rw [weight, ThreeRow224Price.at_live cl, ThreeRow224Price.at_live bl, g]
  exact Nat.mul_lt_mul_of_pos_left smaller (Nat.pow_pos pos)

private theorem live224 {b : ℕ} (row : b%288=244) (lo : b%1024≠20) : Live b :=
  live_of_cheap (Or.inl ⟨row,by omega⟩) (Or.inl row)

private theorem buyer {L cap b : ℕ} {deny : List (ℕ × ℕ)} {P : ℕ → Prop}
    (margin : cap<L) (bp : 0<b) (live : Live b)
    (lower : ∀ c, Cheap7 c → Low deny c → grade c < grade b)
    (below : TriplingAgreementBelowWith (weight L) P b) : Buy cap deny P b := by
  intro c cheap low pos unit size
  have rows := low.elim (fun r => Or.inl r.1) Or.inr
  exact below c pos unit (cheaper margin bp live (live_of_cheap cheap rows)
    (lower c cheap low) size)

theorem four {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (big : 2^30<L)
    (t : ℕ) (below : TriplingAgreementBelowWith (weight L) P (1108+1152*t)) :
    Q P (1108+1152*t) := by
  apply Row224HeightFourCover.pay inv t
  apply buyer (by change 2^29<L; omega) (by omega) (live224 (by omega) (by omega)) ?_ below
  intro c _ low
  rcases low with ⟨r,h⟩|r
  · have hc := h (64,20) (by decide)
    change c%64≠20 at hc
    unfold grade
    split_ifs <;> omega
  · unfold grade
    split_ifs <;> omega

theorem five {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (big : 2^30<L)
    (t : ℕ) (below : TriplingAgreementBelowWith (weight L) P (1684+2304*t)) :
    Q P (1684+2304*t) := by
  apply Row224HeightFiveCover.pay inv t
  apply buyer (by change 2^28<L; omega) (by omega) (live224 (by omega) (by omega)) ?_ below
  intro c _ low
  rcases low with ⟨r,h⟩|r
  · have hc := h (128,20) (by decide)
    change c%128≠20 at hc
    unfold grade
    split_ifs <;> omega
  · unfold grade
    split_ifs <;> omega

theorem six {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (big : 2^30<L)
    (t : ℕ) (below : TriplingAgreementBelowWith (weight L) P (2836+4608*t)) :
    Q P (2836+4608*t) := by
  apply Row224HeightSixFullCover.pay inv t
  apply buyer (by omega) (by omega) (live224 (by omega) (by omega)) ?_ below
  intro c cheap low
  rcases low with ⟨r,h⟩|r
  · have h6 := h (512,276) (by decide)
    have h7 := h (1024,532) (by decide)
    change c%512≠276 at h6
    change c%1024≠532 at h7
    have hc : c%256≠20 := by
      rcases cheap with ⟨_,lo⟩|⟨bad,_⟩|⟨bad,_⟩ <;> omega
    unfold grade
    split_ifs <;> omega
  · unfold grade
    split_ifs <;> omega

theorem seven {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (big : 2^30<L)
    (t : ℕ) (below : TriplingAgreementBelowWith (weight L) P (532+9216*t)) :
    Q P (532+9216*t) := by
  apply Row224HeightSevenCover.pay inv t
  apply buyer big (by omega) (live224 (by omega) (by omega)) ?_ below
  intro c _ low
  rcases low with ⟨r,h⟩|r
  · have hc := h (256,20) (by decide)
    change c%256≠20 at hc
    unfold grade
    split_ifs <;> omega
  · unfold grade
    split_ifs <;> omega

def Row314 (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬(2^6∣46+162*h ∨ 2^7∣56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
    TriplingAgreementBelowWith (weight L) P (82+288*h) → Q P (82+288*h)

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ t, TriplingAgreementBelowWith (weight L) P (244+576*t) → Q P (244+576*t)) ∧ Row314 L P

theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (big : 2^30<L) : (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ Remaining L P := by
  constructor
  · intro all
    exact ⟨fun t _ => all _ (by omega) (by omega), fun h _ _ => all _ (by omega) (by omega)⟩
  rintro ⟨three,other⟩
  have lp : 0<L := by omega
  apply (ThreeRow224Price.criterion inv (Nat.pow_pos lp)
    (fun n => Nat.pow_le_pow_right lp (grade_le n))).mpr
  intro b live below
  rcases live.1 with ⟨k,rfl,lo⟩ | ⟨i,rfl,_⟩ | ⟨h,rfl,need⟩
  · by_cases a : k%2=0
    · have e : 244+288*k = 244+576*(k/2) := by omega
      rw [e] at below ⊢
      exact three _ below
    by_cases d : k%4=3
    · have e : 244+288*k = 1108+1152*(k/4) := by omega
      rw [e] at below ⊢
      exact four inv big _ below
    by_cases f : k%8=5
    · have e : 244+288*k = 1684+2304*(k/8) := by omega
      rw [e] at below ⊢
      exact five inv big _ below
    by_cases s : k%16=9
    · have e : 244+288*k = 2836+4608*(k/16) := by omega
      rw [e] at below ⊢
      exact six inv big _ below
    have e : 244+288*k = 532+9216*(k/32) := by omega
    rw [e] at below ⊢
    exact seven inv big _ below
  · rcases live.2 with r|r <;> omega
  · exact other h need below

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

/-- Any finite bound on the size of plain row-314 helpers may be used, including
bounds larger than those in the four complete height certificates. -/
theorem buy314 {P : ℕ → Prop} {L D : ℕ} (margin : D<L) (t : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (244+576*t)) {c : ℕ}
    (cheap : Cheap7 c) (row : c%288=82) (pos : 0<c) (unit : c%9=1) (size : c≤D*(244+576*t)) :
    Q P c :=
  below c pos unit (cheaper margin (by omega) (live224 (by omega) (by omega))
    (live_of_cheap cheap (Or.inr row)) (by unfold grade; split_ifs <;> omega) size)

def Cut (L : ℕ) (S : ℕ → Prop) (P : ℕ → Prop) : Prop :=
  (∀ t, ¬S t → TriplingAgreementBelowWith (weight L) P (244+576*t) → Q P (244+576*t)) ∧
    Row314 L P

theorem remaining_iff_cut {L : ℕ} {S : ℕ → Prop} {P : ℕ → Prop}
    (pays : ∀ t, S t → TriplingAgreementBelowWith (weight L) P (244+576*t) → Q P (244+576*t)) :
    Remaining L P ↔ Cut L S P := by
  constructor
  · rintro ⟨three,rest⟩
    exact ⟨fun t _ => three t, rest⟩
  rintro ⟨three,rest⟩
  exact ⟨fun t => by classical exact if h : S t then pays t h else three t h, rest⟩

#print axioms four
#print axioms five
#print axioms six
#print axioms seven
#print axioms residue_agreement_iff_remaining
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
#print axioms buy314
#print axioms remaining_iff_cut
end CollatzConjecture.Row224FourHeights
