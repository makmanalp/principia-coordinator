import Collatz.Community.Ledger.Row314MiddleRaise
namespace CollatzConjecture.Row314MiddleLegacy
open Row314StratifiedPrice
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314CommonRank (Paid)
open private donorLive from Collatz.Community.Ledger.Row314SmallerTransfers
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
def Legacy (b : ℕ) : Prop := ∃ t, b=parent (1007+1728*t) ∧ Keep LowDonors Donors (parent (4775+8192*t))
private theorem source226 {E : ℕ → Prop} {L : ℕ}
    (t : ℕ) (required : Row314FootRank.Foot (parent (226+512*t))) : Paid (Row314MiddleRaise.weight E L) (226+512*t) := by
  let a : TriplingLowerAffineForm := ⟨65170,147456⟩
  let c : TriplingLowerAffineForm := ⟨36658,82944⟩
  apply Row314CompSixCuts.path (a:=a) (c:=c) (j:=127+288*t) (i:=10) (k:=6) (n:=14) (l:=10) t
  · dsimp [a,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · dsimp [c,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · have keep : Keep LowDonors Donors (parent (127+288*t)) := Or.inr (Or.inl ⟨t,rfl,required⟩)
    have helper : price LowDonors Donors grade (parent (127+288*t))=1 :=
      at_floor grade (by unfold parent Row314JointPrice.parent; omega)
        (by unfold Row314OwnThreeFourFive.Raised parent Row314JointPrice.parent; omega)
        keep (.inr (.inl ⟨t,rfl,required⟩))
    have floor : Floor LowDonors (parent (127+288*t)) := Or.inr (Or.inl ⟨t,rfl,required⟩)
    rw [Row314MiddleRaise.at_floor floor]
    apply le_trans _ (Row314MiddleRaise.old_le E _)
    unfold Row314MiddleRaise.old
    rw [Row314TwoFamilyPrice.off_six grade (by change (82+288*_)%4608≠946; omega),Row314FlexiblePrice.at_not_one grade (by change (82+288*_)%576≠82; omega),helper]
    exact Row314TwoFamilyPrice.positive CheapSix Shield LowDonors Donors grade _
  · exact Row314MiddleRaise.positive E _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega

private theorem source4775 {E : ℕ → Prop} {L : ℕ} (guard : ∀ b, Legacy b → ¬Row314MiddleRaise.Promoted E b)
    (t : ℕ) (required : Keep LowDonors Donors (parent (4775+8192*t))) : Paid (Row314MiddleRaise.weight E L) (4775+8192*t) := by
  let a : TriplingLowerAffineForm := ⟨1375282,2359296⟩
  let c : TriplingLowerAffineForm := ⟨290098,497664⟩
  apply Row314CompSixCuts.path (a:=a) (c:=c) (j:=1007+1728*t) (i:=14) (k:=7) (n:=18) (l:=11) t
  · dsimp [a,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · dsimp [c,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · classical
    rw [Row314MiddleRaise.off (guard _ ⟨t,rfl,required⟩)]
    apply le_trans _ (Row314MiddleRaise.old_le E _)
    unfold Row314MiddleRaise.old
    rw [Row314TwoFamilyPrice.off_six grade (by change (82+288*_)%4608≠946; omega),Row314FlexiblePrice.at_not_one grade (by change (82+288*_)%576≠82; omega),
        Row314TwoFamilyPrice.off_six grade (by change (82+288*_)%4608≠946; omega),Row314FlexiblePrice.at_not_one grade (by change (82+288*_)%576≠82; omega)]
    have base : Row314JointPrice.Base (Row314StratifiedPrice.Extra LowDonors Donors) (parent (4775+8192*t)) := by
      rcases required with b|⟨j,e,_⟩|⟨j,e,_⟩
      · exact b
      all_goals change 82+288*(4775+8192*t)=82+288*(_) at e; omega
    have keep : Keep LowDonors Donors (parent (1007+1728*t)) := .inr (.inr ⟨t,rfl,base⟩)
    have hd : parent (1007+1728*t)%2304=2098 := by unfold parent Row314JointPrice.parent; omega
    have hs : parent (4775+8192*t)%2304=2098 := by unfold parent Row314JointPrice.parent; omega
    have gd : ¬Row314OwnThreeFourFive.Raised (parent (1007+1728*t)) := by
      unfold Row314OwnThreeFourFive.Raised parent Row314JointPrice.parent; omega
    have gs : ¬Row314OwnThreeFourFive.Raised (parent (4775+8192*t)) := by
      unfold Row314OwnThreeFourFive.Raised parent Row314JointPrice.parent; omega
    by_cases low : Floor LowDonors (parent (4775+8192*t))
    · have srcA : LowDonors (parent (4775+8192*t)) := by
        rcases low with v|⟨u,e,_⟩|⟨u,e,_⟩
        · exact v
        all_goals change 82+288*(4775+8192*t)=82+288*(_) at e; omega
      have hp := at_floor grade hd gd keep (.inr (.inr ⟨t,rfl,srcA⟩))
      exact hp.symm ▸ positive LowDonors Donors grade _
    by_cases mid : Middle (parent (4775+8192*t))
    · have foot : Row314FootRank.Foot (parent (4775+8192*t)) := by
        rcases mid with f|⟨u,e,_⟩
        · exact f
        change 82+288*(4775+8192*t)=82+288*(_) at e
        omega
      have hp := at_middle grade hd gd keep (.inr ⟨t,rfl,foot⟩)
      have sp : price LowDonors Donors grade (parent (4775+8192*t))=middleCharge := by simp [price,hs,gs,required,low,mid]
      exact sp.symm ▸ hp
    have sp : price LowDonors Donors grade (parent (4775+8192*t))=gradeCharge := by simp [price,hs,gs,required,low,mid]
    exact sp.symm ▸ at_kept grade hd gd keep
  · exact Row314MiddleRaise.positive E _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega


theorem paid {E P : ℕ → Prop} {L : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (guard : ∀ b, Legacy b → ¬Row314MiddleRaise.Promoted E b) {h : ℕ}
    (tight : Row314TariffBottom.Tight Shield (Keep LowDonors Donors) h) (named : Row314CompSixCuts.Six h) :
    Row314TariffBottom.Goal (Row314MiddleRaise.weight E L) P h := by
  obtain ⟨t,tag⟩ := named
  rcases tag with e|e|e|e|e|e <;> subst h <;> rcases tight with ⟨one,fo⟩|⟨five,keep⟩
  all_goals first | omega | skip
  · exact Row314CommonRank.pay inv (source226 t (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset fo)))
  · exact Row314CommonRank.pay inv (source4775 guard t keep)
#print axioms paid
end CollatzConjecture.Row314MiddleLegacy
