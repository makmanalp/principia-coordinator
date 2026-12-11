import Collatz.Community.Ledger.EvenCallbackSizeRecursion
import Collatz.Community.Ledger.MixedNamedEvenHelper
import Collatz.Community.Ledger.ScaledOuterWallet

namespace CollatzConjecture.MixedPhysicalMember
open Function Finset EvenCoverActualParent TriplingNineStackedThree
open MixedNamedEvenHelper (a B c)

theorem excluding {n : ℕ} (wall : ∀ j≤ max 768 n.log2, 2<shortcutStep^[j] n ∧
    n<196609*shortcutStep^[j] n ∧ shortcutStep^[j] n≠shortcutStep^[j] (9*n-1)) :
    EvenCallbackSizeRecursion.Paid n=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases Bool.or_eq_true_iff.mp yes with hit|pair
  · obtain ⟨j,mem,v⟩:=List.any_eq_true.mp hit
    have lim:=List.mem_range.mp mem
    obtain ⟨lo,_,ne⟩:=wall j (by omega)
    unfold EvenCoverParentDensity.contact at v
    rcases of_decide_eq_true v with eq|⟨one,_⟩|⟨two,_⟩ <;> omega
  obtain ⟨i,mem,v⟩:=List.any_eq_true.mp pair
  obtain ⟨j,_,endp⟩:=List.any_eq_true.mp v
  have lim:=List.mem_range.mp mem
  obtain ⟨_,expensive,_⟩:=wall i (by omega)
  unfold EvenCallbackSizeRecursion.ends at endp
  exact (Nat.not_le_of_lt expensive) (of_decide_eq_true endp).2.2.1

theorem paid_false (t : ℕ) : EvenCallbackSizeRecursion.Paid (c t)=false :=
  excluding (MixedNamedEvenHelper.residual t)

theorem chart (t : ℕ) : B t=HeightThreeNormalForm.source (B t/576) := by
  have phase : ∀ i, (2:ℕ)^(a i)%576=256 := by
    intro i
    induction i with
    | zero => decide +kernel
    | succ i ih =>
      rw [show a (i+1)=a i+6 by unfold a;omega,pow_add,Nat.mul_mod,ih]
      decide
  have h:=phase t
  have split:=Nat.mod_add_div ((2:ℕ)^(a t)) 576
  unfold HeightThreeNormalForm.source B
  omega

theorem price (t : ℕ) : W (B t)=81000*B t := by
  simpa only [←chart t] using HeightThreeNormalForm.price (B t/576)

theorem clock_two (t : ℕ) : shortcutStep^[2] (B t)=B t/4 := by
  simpa only [←chart t] using HeightThreeOuterWallet.two (B t/576)

theorem required (t : ℕ) : c t=10+288*(shortcutStep^[2] (B t)) ∧
    c t<196609*(shortcutStep^[2] (B t)) ∧ W (B t)<W (c t) := by
  have h:=chart t
  unfold HeightThreeNormalForm.source at h
  have bot : Bottom (B t) := Or.inl (by omega)
  have gate:=EvenCoverStrictPrice.blocked_helper (x:=B t/4) bot (by omega) (by omega)
  rw [clock_two,MixedNamedEvenHelper.named]
  exact ⟨rfl,gate.2.2⟩

theorem membership {b x n : ℕ} (row : n%288=10) (inside : n<x)
    (rank : W b≤W n) (off : EvenCallbackSizeRecursion.Paid n=false) :
    n∈EvenCallbackSizeRecursion.unpaid x ∧ n∈HeightThreeOuterWallet.residual b x := by
  have no : EvenCoverParentDensity.Accepted n≠true := by
    intro yes
    rw [EvenCallbackSizeRecursion.accepted_paid yes] at off
    contradiction
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,inside.le⟩,by simp [off]⟩,
    mem_filter.mpr ⟨mem_range.mpr inside,row,rank,no⟩⟩

theorem remaining (t : ℕ) : c t∈EvenCallbackSizeRecursion.unpaid (196609*(B t/4)) ∧
    c t∈HeightThreeOuterWallet.residual (B t) (196609*(B t/4)) ∧
    c t∈ScaledOuterWallet.outstanding (B t) := by
  obtain ⟨_,short,high⟩:=required t
  rw [clock_two] at short
  have phase : c t%288=10 := by rw [MixedNamedEvenHelper.named];omega
  have small:=membership phase short high.le (paid_false t)
  have ch:=chart t
  unfold HeightThreeNormalForm.source at ch
  have top:=(ScaledOuterTrajectories.compact (B:=B t) (Or.inl (by omega))).2.1
  exact ⟨small.1,small.2,(membership phase (show c t<196609*ScaledOuterTrajectories.top (B t) by omega)
    high.le (paid_false t)).2⟩

theorem outer_endpoints (t : ℕ) : W (B t)+300<196609*shortcutStep^[9] (c t) ∧
    196609*shortcutStep^[62] (9*c t-1)≤W (B t) := by
  rw [price]
  exact MixedNamedEvenHelper.outer_sizes t

#print axioms excluding
#print axioms paid_false
#print axioms required
#print axioms remaining
#print axioms outer_endpoints
end CollatzConjecture.MixedPhysicalMember
