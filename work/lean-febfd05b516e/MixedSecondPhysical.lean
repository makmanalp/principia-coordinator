import Collatz.Community.Ledger.MixedPhysicalMember
import Collatz.Community.Ledger.MixedSecondTrajectory

namespace CollatzConjecture.MixedSecondPhysical
open Function Finset EvenCoverActualParent TriplingNineStackedThree
open MixedNamedEvenHelper (a B c)
open MixedSecondTrajectory (m d)

theorem paid_false (t : ℕ) : EvenCallbackSizeRecursion.Paid (d t)=false :=
  MixedPhysicalMember.excluding (MixedSecondTrajectory.residual t)

theorem phase (t : ℕ) : d t%3456=2026 := by
  have p:=Nat.two_pow_pos (m t-7)
  have f : (2:ℕ)^(m t)=128*2^(m t-7) := by
    rw [show (128:ℕ)=2^7 by decide,←pow_add];congr 1;unfold m;omega
  unfold d;omega

private theorem scale (t z : ℕ) (lim : z≤ m t) :
    (2:ℕ)^(m t)=2^z*2^(m t-z) := by rw [←pow_add,Nat.add_sub_of_le lim]

private theorem forms (t : ℕ) : B t=2*2^(m t)-12 ∧ c t=144*2^(m t)-854 := by
  unfold B c;rw [show a t=m t+1 by unfold a m;omega,pow_succ];omega

theorem ascending (t : ℕ) : B t<c t ∧ c t<d t ∧ W (B t)<W (c t) ∧ W (c t)<W (d t) := by
  obtain ⟨b,cc⟩:=forms t
  have pp:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤ m t by unfold m;omega)
  have growth : c t<d t := by unfold d;omega
  refine ⟨by omega,growth,(MixedPhysicalMember.required t).2.2,?_⟩
  have pc : W (c t)=ExactEvenGatePrice.rate*c t := by rw [MixedNamedEvenHelper.named,ExactEvenGatePrice.price]
  have pd : W (d t)=ExactEvenGatePrice.rate*d t := by rw [MixedSecondTrajectory.named,ExactEvenGatePrice.price]
  rw [pc,pd];exact Nat.mul_lt_mul_of_pos_left growth (by decide +kernel)

def cutoff (t : ℕ) := 196609*(shortcutStep^[9] (c t))

theorem remaining (t : ℕ) : d t∈EvenCallbackSizeRecursion.unpaid (cutoff t) ∧
    d t∈HeightThreeOuterWallet.residual (c t) (cutoff t) ∧
    d t∈HeightThreeOuterWallet.residual (B t) (cutoff t) := by
  have row := phase t
  have low := (MixedNamedEvenHelper.residual t 9 (by omega)).1
  have inside : d t<cutoff t := by rw [MixedSecondTrajectory.named];unfold cutoff;omega
  obtain ⟨_,_,bc,cd⟩:=ascending t
  have both:=MixedPhysicalMember.membership (by omega : d t%288=10) inside cd.le (paid_false t)
  exact ⟨both.1,both.2,(MixedPhysicalMember.membership (by omega) inside (bc.trans cd).le (paid_false t)).2⟩

private theorem cap_first (t : ℕ) : 0<shortcutStep^[9] (c t) ∧ shortcutStep^[9] (c t)≤B t/2 ∧
    0<shortcutStep^[62] (9*c t-1) ∧ shortcutStep^[62] (9*c t-1)≤B t/2 := by
  have shape:=(forms t).1
  have first:=MixedNamedEvenHelper.lower9 t
  rw [show a t-6=m t-5 by unfold a m;omega] at first
  have five:=scale t 5 (by unfold m;omega)
  have small:=MixedNamedEvenHelper.upper62 t
  have p:=Nat.two_pow_pos (a t-59)
  have room:=(MixedNamedEvenHelper.outer_sizes t).2
  omega

private theorem cap_second (t : ℕ) : 0<shortcutStep^[19] (d t) ∧ shortcutStep^[19] (d t)≤2*B t ∧
    0<shortcutStep^[24] (9*d t-1) ∧ shortcutStep^[24] (9*d t-1)≤2*B t := by
  have shape:=(forms t).1
  have first:=MixedSecondTrajectory.lower19 t
  have second:=MixedSecondTrajectory.upper24 t
  have f:=scale t 19 (by unfold m;omega)
  have s:=scale t 24 (by unfold m;omega)
  have u:=Nat.two_pow_pos (m t-19)
  have v:=Nat.two_pow_pos (m t-24)
  omega

private theorem orbit {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j x : ℕ) :
    P x ↔ P (shortcutStep^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

private theorem purchase {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b n N i j : ℕ}
    (room : 196609*N≤152*W b+2) (below : TriplingAgreementBelowWith W P b)
    (holes : ∀ e∈HeightThreeOuterWallet.residual b (196609*N), P e ↔ P (9*e-1))
    (sizes : 0<shortcutStep^[i] n ∧ shortcutStep^[i] n≤N ∧
      0<shortcutStep^[j] (9*n-1) ∧ shortcutStep^[j] (9*n-1)≤N) : P n ↔ P (9*n-1) := by
  obtain ⟨px,lx,py,ly⟩:=sizes
  exact ((orbit inv i n).trans (ScaledOuterWallet.funded inv room below holes px lx)).trans
    ((orbit inv j (9*n-1)).trans (ScaledOuterWallet.funded inv room below holes py ly)).symm

/-- The scaled purchase needs the remaining comparisons only through one half
of the original caller on the first callback, and twice that caller on the second. -/
theorem reductions {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (B t)) :
    ((∀ e∈HeightThreeOuterWallet.residual (B t) (196609*(B t/2)), P e ↔ P (9*e-1)) →
      (P (c t) ↔ P (9*c t-1))) ∧
    ((∀ e∈HeightThreeOuterWallet.residual (B t) (196609*(2*B t)), P e ↔ P (9*e-1)) →
      (P (d t) ↔ P (9*d t-1))) := by
  have pr:=MixedPhysicalMember.price t
  exact ⟨fun h => purchase inv (by omega) below h (cap_first t),
    fun h => purchase inv (by omega) below h (cap_second t)⟩

#print axioms paid_false
#print axioms phase
#print axioms ascending
#print axioms remaining
#print axioms reductions
end CollatzConjecture.MixedSecondPhysical
