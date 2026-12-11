import Collatz.Community.Ledger.SeparateWalletCriterion

namespace CollatzConjecture.HeightThreeNormalForm
open Function TriplingNineStackedThree EvenCoverActualParent SeparateWalletCriterion
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank
open private minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxHeartbeats 1200000

def source (i : ℕ) := 244+576*i
def u (i : ℕ) := 35+81*i
def horizon (i : ℕ) := max 768 (source i).log2

theorem all_height (b : ℕ) :
    (∃ k, b=244+288*k ∧ (56+72*k)%16=8) ↔ ∃ i,b=source i := by
  constructor
  · rintro ⟨k,eq,h⟩
    exact ⟨k/2,by unfold source;omega⟩
  · rintro ⟨i,eq⟩
    exact ⟨2*i,by unfold source at eq;omega,by omega⟩

theorem price (i : ℕ) : W (source i)=81000*source i := by
  let k:=2*i
  have form : source i=244+288*k := by dsimp [source,k];omega
  have small : ¬2^19 ∣ 56+72*k := by
    intro d
    obtain ⟨z,h⟩:=(by decide : (16:ℕ) ∣ 2^19).trans d
    dsimp [k] at h;omega
  have base : ThreeExtendedSkipRank.W (244+288*k)=81*(244+288*k) := by
    rw [low224 k small,residueRank_224,ite_eq_right (by dsimp [k];omega : k%12≠9)]
  have high : ¬((244+288*k)%288=244 ∧ 2^39 ∣ 56+72*((244+288*k)/288)) := by
    rintro ⟨_,d⟩
    obtain ⟨z,h⟩:=(by decide : (16:ℕ) ∣ 2^39).trans d
    dsimp [k] at h;omega
  rw [form]
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right high]
  split <;> rw [base] <;> ring

theorem six (i : ℕ) : shortcutStep^[6] (source i)=u i ∧
    shortcutStep^[6] (9*source i-1)=81*u i-55 := by
  have lo : source i=244+2^6*(9*i) := by unfold source;omega
  have hi : 9*source i-1=2195+2^6*(81*i) := by unfold source;omega
  constructor
  · rw [lo,shortcutIterate_add_pow,show shortcutStep^[6] 244=35 by decide,
      show shortcutSlope 6 244=9 by decide];unfold u;omega
  · rw [hi,shortcutIterate_add_pow,show shortcutStep^[6] 2195=2780 by decide,
      show shortcutSlope 6 2195=81 by decide];unfold u;omega

def receipt (H cash x : ℕ) : Prop := ∃ j ≤ H,
  0 < shortcutStep^[j] x ∧ cost*shortcutStep^[j] x ≤ cash
abbrev contact (x y : ℕ) : Prop := x=y ∨ (x=1 ∧ y=2) ∨ (x=2 ∧ y=1)
def meet (H x y : ℕ) : Prop := ∃ j ≤ H, contact (shortcutStep^[j] x) (shortcutStep^[j] y)

private theorem expand (b : ℕ) (bot : Bottom b) : passes b=true ↔
    (receipt (max 768 b.log2) (W b) b ∧ receipt (max 768 b.log2) (W b) (9*b-1)) ∨
    meet (max 768 b.log2) b (9*b-1) := by
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with old|both
    · rcases Bool.or_eq_true_iff.mp old with ready|met
      · obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp ready
        have bound:=List.mem_range.mp mem
        change j < max 768 b.log2+1 at bound
        obtain ⟨px,py,cx,cy⟩:=of_decide_eq_true ok
        have eq : cost=CommonRankParentTail.budget := by decide +kernel
        exact Or.inl ⟨⟨j,by omega,px,by rw [eq];exact cx.le.trans (bottom_floor bot)⟩,
          ⟨j,by omega,py,by rw [eq];exact cy.le.trans (bottom_floor bot)⟩⟩
      · obtain ⟨j,mem,v⟩:=List.any_eq_true.mp met
        have bound:=List.mem_range.mp mem
        change j < max 768 b.log2+1 at bound
        exact Or.inr ⟨j,by omega,of_decide_eq_true v⟩
    · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
      exact Or.inl ⟨(arm_iff _ _).mp l,(arm_iff _ _).mp r⟩
  · rintro (⟨l,r⟩|⟨j,bound,met⟩)
    · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨(arm_iff _ _).mpr l,(arm_iff _ _).mpr r⟩))
    · apply before
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by omega),decide_eq_true met⟩))

private theorem skip {H : ℕ} (h : 6 ≤ H) (Q : ℕ→Prop) (early : ∀ j < 6, ¬Q j) :
    (∃ j ≤ H,Q j) ↔ ∃ r ≤ H-6,Q (r+6) := by
  constructor
  · rintro ⟨j,le,ok⟩
    have lower : 6≤j := by by_contra! small;exact early j small ok
    exact ⟨j-6,by omega,by rwa [Nat.sub_add_cancel lower]⟩
  · rintro ⟨r,le,ok⟩;exact ⟨r+6,by omega,ok⟩

/-- Complete normal form of the existing finite test for EVERY exact
height-three caller. The two receipts may use independent clocks. -/
theorem normal (i : ℕ) : passes (source i)=true ↔
    (receipt (horizon i-6) (81000*source i) (u i) ∧
     receipt (horizon i-6) (81000*source i) (81*u i-55)) ∨
    meet (horizon i-6) (u i) (81*u i-55) := by
  let b:=source i
  let H:=horizon i
  have minb : 244 ≤ b := by dsimp [b,source];omega
  have bot : Bottom b := Or.inl (by dsimp [b,source];omega)
  have hH : 6 ≤ H := (by decide : 6≤768).trans (le_max_left _ _)
  obtain ⟨left,right⟩:=six i
  change shortcutStep^[6] b=u i at left
  change shortcutStep^[6] (9*b-1)=81*u i-55 at right
  have early (x j : ℕ) (wide : b ≤ x) (clock : j<6) :
      2 < shortcutStep^[j] x ∧ 81000*b < cost*shortcutStep^[j] x := by
    have f:=wide.trans ((minimum x j).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega : j≤5))))
    change b ≤ 32*shortcutStep^[j] x at f
    have pos : 0 < shortcutStep^[j] x := by omega
    have mul:=Nat.mul_le_mul_left 81000 f
    rw [←Nat.mul_assoc] at mul
    exact ⟨by omega,mul.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide +kernel) pos)⟩
  have shift (x y : ℕ) (wide : b ≤ x) (f : shortcutStep^[6] x=y) :
      receipt H (81000*b) x ↔ receipt (H-6) (81000*b) y := by
    unfold receipt
    rw [skip hH _ (fun j hj h => (Nat.not_le_of_lt (early x j wide hj).2) h.2)]
    simp only [iterate_add_apply,f]
  have met : meet H b (9*b-1) ↔ meet (H-6) (u i) (81*u i-55) := by
    unfold meet
    apply (skip hH _ ?_).trans
    · simp only [iterate_add_apply,left,right]
    intro j hj h
    have ab:=(early b j le_rfl hj).1
    rcases h with equal|⟨e,_⟩|⟨e,_⟩
    · have same : shortcutStep^[6] b=shortcutStep^[6] (9*b-1) := by
        rw [show (6:ℕ)=(6-j)+j by omega,iterate_add_apply,iterate_add_apply,equal]
      rw [left,right] at same;unfold u at same;omega
    · omega
    · omega
  rw [expand _ bot,price]
  exact or_congr (and_congr (shift _ _ le_rfl left) (shift _ _ (by omega) right)) met

#print axioms normal
#print axioms price
#print axioms all_height
end CollatzConjecture.HeightThreeNormalForm
