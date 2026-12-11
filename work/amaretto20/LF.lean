import Collatz.Community.Ledger.Row314StratifiedBottom
import Collatz.Community.Ledger.Row314StratifiedCompSix
import Collatz.Community.Ledger.Row314StratifiedOwnOne
import Collatz.Community.Ledger.Row314FootCallerCheapCuts
import Collatz.Community.Ledger.Row314StratifiedInterior
import Collatz.Community.Ledger.Row314LocalizedDirectPlus
import Collatz.Community.Ledger.Row314VirtualLocalRays
import Collatz.Community.Ledger.Row314StratifiedFootprints

namespace CollatzConjecture.Row314LocalizedFootprints
open ThreeLowPairRank (Q)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (parent weight Keep)
open Row314FootRank (Foot)
open Row314CommonRank (Paid)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

/-- The lowest fee protects helpers bought by floor-priced own-one sources. -/
def LowDonors (b : ℕ) : Prop := Row314FootCallerCheap.Called b ∨ Row314JointInterior.Donors b ∨ Row314DirectSupport.Donors b ∨ Row314VirtualLocalRays.Donors b

abbrev GradedDonors := Row314JointOwnOne.Donors

def Checked (h : ℕ) : Prop :=
  Row314CheapOne.Cheap h ∨ Row314CheapOneSplice.Splice h ∨ Row314JointInterior.Interior h ∨
    ∃ v, h=7+8*v ∧ (Row314StratDirectPlus.Cells LowDonors GradedDonors grade v ∨ Row314VirtualLocalRays.Cells LowDonors GradedDonors grade v)

theorem lowDonors_subset {b : ℕ} (hit : LowDonors b) : Row314StratifiedFootprints.LowDonors b := by
  rcases hit with cheap|inside|direct|virtual
  · exact Or.inl (Row314FootCallerCheap.called_in_original cheap)
  · exact Or.inr inside
  · exact Or.inl (Row314DirectSupport.subset_cheap direct)
  · exact Or.inl (Row314VirtualLocalRays.donors_are_extraCheap virtual)

private theorem base_subset {b : ℕ}
    (hit : Row314JointPrice.Base (Row314StratifiedPrice.Extra LowDonors GradedDonors) b) :
    Row314JointPrice.Base (Row314StratifiedPrice.Extra Row314StratifiedFootprints.LowDonors GradedDonors) b := by
  rcases hit with f|l|g
  · exact Or.inl f
  · exact Or.inr (Or.inl (lowDonors_subset l))
  · exact Or.inr (Or.inr g)

theorem keep_subset {b : ℕ} (hit : Keep LowDonors GradedDonors b) :
    Keep Row314StratifiedFootprints.LowDonors GradedDonors b := by
  rcases hit with base|first|⟨t,eq,base⟩
  · exact Or.inl (base_subset base)
  · exact Or.inr (Or.inl first)
  · exact Or.inr (Or.inr ⟨t,eq,base_subset base⟩)

private theorem floor_subset {b : ℕ} (hit : Row314StratifiedPrice.Floor LowDonors b) :
    Row314StratifiedPrice.Floor Row314StratifiedFootprints.LowDonors b := by
  rcases hit with cheap|first|⟨t,eq,cheap⟩
  · exact Or.inl (lowDonors_subset cheap)
  · exact Or.inr (Or.inl first)
  · exact Or.inr (Or.inr ⟨t,eq,lowDonors_subset cheap⟩)

theorem compFive_price_mono (b : ℕ) : Row314StratifiedPrice.price Row314StratifiedFootprints.LowDonors GradedDonors grade b ≤
    Row314StratifiedPrice.price LowDonors GradedDonors grade b := by
  classical
  by_cases tag : b%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised b
  · simp only [Row314StratifiedPrice.price,if_pos tag]
    by_cases kn : Keep LowDonors GradedDonors b
    · have ko := keep_subset kn
      simp only [if_neg (not_not_intro kn),if_neg (not_not_intro ko)]
      by_cases fn : Row314StratifiedPrice.Floor LowDonors b
      · simp [fn,floor_subset fn]
      simp only [if_neg fn]
      by_cases fo : Row314StratifiedPrice.Floor Row314StratifiedFootprints.LowDonors b
      · simp only [if_pos fo]
        split <;> decide
      simp [fo]
    simp only [if_pos kn]
    split_ifs <;> decide
  · simp [Row314StratifiedPrice.price,tag]

/-- The exact residual at the joint rank. Only own-one parents in their
donor footprint, or nonspecial companion-five parents in theirs, can
remain. Named and additional affordable paths are excluded at this rank. -/
def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ((h%2=0 ∧ Foot (parent h)) ∨ (h%8=7 ∧ Keep LowDonors GradedDonors (parent h))) →
    h%32768≠20871 → ¬Row314CompSixCuts.Six h →
    ¬Paid (weight LowDonors GradedDonors grade L) h → ¬Checked h →
    TriplingAgreementBelowWith (weight LowDonors GradedDonors grade L) P (parent h) → Q P (parent h)

private theorem settleSix {L : ℕ} :
    Row314StratifiedBottom.SettledSix LowDonors GradedDonors grade L ReachesOne :=
  fun _ six live below => Row314StratifiedPrice.compSix_paid invariant six live below

private theorem cheap_even {h : ℕ} (hit : Row314CheapOne.Cheap h) : h%2=0 := by
  rcases hit with ⟨t,cell⟩
  rcases cell with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem splice_even {h : ℕ} (hit : Row314CheapOneSplice.Splice h) : h%2=0 := by
  rcases hit with ⟨t,cell⟩
  rcases cell with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem row_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} :
    Row314StratifiedBottom.Row314 LowDonors GradedDonors grade L P ↔ Remaining L P := by
  apply Row314StratifiedBottom.reduce inv
  · intro h own outside live below
    exact Row314StratifiedOwnOne.paid (fun _ hit => hit) inv own outside live below
  · intro h five _ outside live below
    exact Row314StratifiedPrice.compFive_off_keep inv five outside live below
  · intro h paid live below
    rcases paid with cheap|splice|interior|⟨v,rfl,cell⟩
    · by_cases foot : Foot (parent h)
      · exact Row314FootCallerCheap.cheap_paid inv (fun _ hit => Or.inl hit) cheap foot live below
      exact Row314StratifiedOwnOne.paid (fun _ hit => hit) inv (cheap_even cheap) foot live below
    · by_cases foot : Foot (parent h)
      · exact Row314FootCallerCheap.splice_paid inv (fun _ hit => Or.inl hit) splice foot live below
      exact Row314StratifiedOwnOne.paid (fun _ hit => hit) inv (splice_even splice) foot live below
    · exact Row314StratifiedInterior.paid (fun _ hit => Or.inr (Or.inl hit)) inv interior live below
    · have eq : parent (7+8*v)=2098+2304*v := by unfold parent Row314JointPrice.parent; omega
      rw [eq] at live below ⊢
      rcases cell with direct|virtual
      · exact Row314LocalizedDirectPlus.covered inv (fun _ hit => Or.inr (Or.inr (Or.inl hit))) direct live below
      · exact Row314VirtualLocalRays.covered inv (fun _ hit => Or.inr (Or.inr (Or.inr hit))) virtual live below

theorem collatz_iff_remaining {L : ℕ} (big : 2^77<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining L ReachesOne :=
  (Row314StratifiedBottom.collatz_iff_row big settleSix).trans (row_iff_remaining invariant)

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314StratifiedBottom.open_steps_iff_row big settleSix).trans (row_iff_remaining invariant)

#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314LocalizedFootprints
