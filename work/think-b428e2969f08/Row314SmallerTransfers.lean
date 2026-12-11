import Collatz.Community.Ledger.ThreeRow314Price
import Collatz.Community.Ledger.Row224FourHeights
import Collatz.Ledger.TriplingLowerPositiveAffine

namespace CollatzConjecture.Row314SmallerTransfers

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open private iterate_value label upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

/-- The two comparison arms of the source run into the two arms of the donor.
Each trajectory can use its own clock. -/
def Meets (x y : ℕ) : Prop := ∃ i j : ℕ, shortcutStep^[i] x = shortcutStep^[j] y

def Descends (b : ℕ) : Prop :=
  ∃ c : ℕ, 0<c ∧ c<b ∧ c%288=82 ∧ Live c ∧ Meets b c ∧ Meets (9*b-1) (9*c-1)

private theorem meet_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b c : ℕ} (meet : Meets b c) : P b ↔ P c := by
  obtain ⟨i,j,eq⟩ := meet
  exact (label inv eq).trans (label inv (rfl : shortcutStep^[j] c = shortcutStep^[j] c)).symm

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L b : ℕ} (lp : 0<L) (bl : Live b) (row : b%288=82) (d : Descends b)
    (below : TriplingAgreementBelowWith (Row224FourHeights.weight L) P b) : Q P b := by
  obtain ⟨c,cp,lt,cr,cl,lo,hi⟩ := d
  have grade : Row224FourHeights.grade c=Row224FourHeights.grade b := by
    simp [Row224FourHeights.grade,cr,row]
  have small := Row224FourHeights.same_grade lp bl cl grade lt
  exact ((meet_labels inv lo).trans (below c cp (by omega) small)).trans (meet_labels inv hi).symm

private theorem donorLive (k : ℕ) (hv : ¬2^6∣46+162*k) (cv : ¬2^7∣56+216*k)
    (seed : ¬4^11∣3*(82+288*k)-278) : Live (82+288*k) := by
  refine ⟨Or.inr (Or.inr ⟨k,rfl,?_⟩),Or.inr (by omega)⟩
  rintro (e|e|⟨g,w,eq,_⟩)
  · exact hv e
  · exact cv e
  · apply seed
    obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow 4 (by omega : 11≤g+11))
    exact ⟨v*w,by rw [hv,Nat.mul_assoc] at eq; omega⟩

private theorem affineMeet {a b : TriplingLowerAffineForm} {i j : ℕ}
    (join : a.Joins b i j) (t : ℕ) : Meets (a.value t) (b.value t) := by
  obtain ⟨left,right,head,rate⟩ := join
  exact ⟨i,j,by rw [iterate_value a i t left,iterate_value b j t right,head,rate]⟩

private theorem fromJoins {a c : TriplingLowerAffineForm} {i j k l : ℕ}
    (ap : 0<a.seed) (cp : 0<c.seed) (lo : a.Joins c i j)
    (hi : a.upper.Joins c.upper k l) (t : ℕ) (less : c.value t<a.value t)
    (row : c.value t%288=82) (live : Live (c.value t)) : Descends (a.value t) := by
  have pos : 0<c.value t := by unfold TriplingLowerAffineForm.value; omega
  have high := affineMeet hi t
  rw [upper_value ap t,upper_value cp t] at high
  exact ⟨c.value t,pos,less,row,live,affineMeet lo t,high⟩

def Unpaid (L : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ t, TriplingAgreementBelowWith (Row224FourHeights.weight L) P (244+576*t) → Q P (244+576*t)) ∧
  (∀ h, ¬(2^6∣46+162*h ∨ 2^7∣56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
    ¬Descends (82+288*h) →
    TriplingAgreementBelowWith (Row224FourHeights.weight L) P (82+288*h) → Q P (82+288*h))

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (lp : 0<L) : Row224FourHeights.Remaining L P ↔ Unpaid L P := by
  constructor
  · rintro ⟨old,all⟩
    exact ⟨old,fun h live _ below => all h live below⟩
  rintro ⟨old,other⟩
  refine ⟨old,?_⟩
  intro h guard below
  by_cases d : Descends (82+288*h)
  · exact pay inv lp ⟨Or.inr (Or.inr ⟨h,rfl,guard⟩),Or.inr (by omega)⟩
      (by omega) d below
  · exact other h guard d below

theorem source226 (t : ℕ) : Descends (82+288*(226+512*t)) := by
  let a : TriplingLowerAffineForm := ⟨65170,147456⟩
  let c : TriplingLowerAffineForm := ⟨36658,82944⟩
  have live := donorLive (127+288*t) (by omega) (by omega) (by omega)
  rw [show 82+288*(127+288*t)=c.value t by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(226+512*t)=a.value t by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=10) (j:=6) (k:=14) (l:=10) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source307 (t : ℕ) : Descends (82+288*(307+2048*t)) := by
  let a : TriplingLowerAffineForm := ⟨88498,589824⟩
  let c : TriplingLowerAffineForm := ⟨74674,497664⟩
  have live := donorLive (259+1728*t) (by omega) (by omega) (by omega)
  rw [show 82+288*(259+1728*t)=c.value t by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(307+2048*t)=a.value t by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=16) (j:=11) (k:=14) (l:=9) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source4775 (t : ℕ) : Descends (82+288*(4775+8192*t)) := by
  let a : TriplingLowerAffineForm := ⟨1375282,2359296⟩
  let c : TriplingLowerAffineForm := ⟨290098,497664⟩
  have live := donorLive (1007+1728*t) (by omega) (by omega) (by omega)
  rw [show 82+288*(1007+1728*t)=c.value t by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(4775+8192*t)=a.value t by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=14) (j:=7) (k:=18) (l:=11) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source6661 (t : ℕ) : Descends (82+288*(6661+9216*t)) := by
  let a : TriplingLowerAffineForm := ⟨1918450,2654208⟩
  let c : TriplingLowerAffineForm := ⟨426322,589824⟩
  have live := donorLive (1480+2048*t) (by omega) (by omega) (by omega)
  rw [show 82+288*(1480+2048*t)=c.value t by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(6661+9216*t)=a.value t by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=15) (j:=16) (k:=14) (l:=15) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source3921 (t : ℕ) : Descends (82+288*(3921+20736*t)) := by
  let a : TriplingLowerAffineForm := ⟨1129330,5971968⟩
  let c : TriplingLowerAffineForm := ⟨892306,4718592⟩
  have live := donorLive (3098+16384*t) (by omega) (by omega) (by omega)
  rw [show 82+288*(3098+16384*t)=c.value t by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(3921+20736*t)=a.value t by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=13) (j:=19) (k:=11) (l:=17) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source937 (t : ℕ) : Descends (82+288*(937+73728*t)) := by
  let a : TriplingLowerAffineForm := ⟨269938,21233664⟩
  let c : TriplingLowerAffineForm := ⟨59986,4718592⟩
  have live := donorLive (208+16384*t) (by omega) (by omega) (by omega)
  rw [show 82+288*(208+16384*t)=c.value t by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(937+73728*t)=a.value t by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=18) (j:=19) (k:=15) (l:=16) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

#print axioms remaining_iff
#print axioms pay
#print axioms source226
#print axioms source307
#print axioms source4775
#print axioms source6661
#print axioms source3921
#print axioms source937
end CollatzConjecture.Row314SmallerTransfers
