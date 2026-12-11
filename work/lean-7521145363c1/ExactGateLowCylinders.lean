import Collatz.Community.Ledger.ExactGateLowCylindersOrbit
import Collatz.Community.Ledger.ExactEvenGateCriterion
import Collatz.Community.Ledger.MixedHeightThreeTypedCriterion

namespace CollatzConjecture.ExactGateLowCylinders
open Function TriplingNineStackedThree ExactGateLowCylindersOrbit
open EvenCoverActualParent (W cost)
open MixedThreeHelperRank (R Discount)
open private helper_row dom from Collatz.Community.Ledger.MixedHeightThreeRank
open private reject from Collatz.Community.Ledger.SeparateWalletStrict

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

private theorem phase {d z b : ℕ} (res : z%9=4) (small : d ≤ 2^484*4)
    (head : (2^484*4-d)%1152=b) : input d 484 z%1152=b := by
  have f : z=4+9*(z/9) := by omega
  have e : input d 484 z=(2^484*4-d)+(2^484*9)*(z/9) := by
    unfold input
    conv_lhs => rw [f,Nat.mul_add,←Nat.mul_assoc]
    omega
  rw [e,Nat.add_mod,Nat.mul_mod,head,
    show (2:ℕ)^484*9%1152=0 by decide +kernel]
  have hb : b < 1152 := head ▸ Nat.mod_lt _ (by decide)
  simp [Nat.mod_eq_of_lt hb]

theorem row303 {z : ℕ} (r : z%9=4) : cylinder303 z%1152=91 :=
  phase r (by decide +kernel) (by decide +kernel)

theorem row314 {z : ℕ} (r : z%9=4) : cylinder314 z%1152=82 :=
  phase r (by decide +kernel) (by decide +kernel)

private theorem no303_high {b : ℕ} (h : b%1152=91) : ¬2^23 ∣ 3*b-1 := by
  intro bad
  obtain ⟨m,hm⟩ := (by norm_num : (32:ℕ) ∣ 2^23).trans bad
  clear bad
  omega

private theorem no314_height {h : ℕ} (phase : h%4=0) : ¬4 ∣ 46+162*h := by
  rintro ⟨m,hm⟩
  omega

private theorem paid_false314 {h : ℕ} (phase : h%4=0) :
    ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
      ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) := by
  rintro (high|comp|⟨g,w,seed,_⟩)
  · exact no314_height phase ((by norm_num : (4:ℕ) ∣ 2^22).trans high)
  · obtain ⟨m,hm⟩ := (by norm_num : (32:ℕ) ∣ 2^61).trans comp
    clear comp
    omega
  · have eq : 4^(g+11)*w=128*(4^g*32768*w) := by rw [pow_add];norm_num;ring
    rw [eq] at seed
    omega

private theorem price303 {b : ℕ} (row : b%1152=91) : W b=81000*b := by
  have form : b=91+144*(b/144) := by omega
  have blk : b%144=91 := by omega
  have high := no303_high row
  have old : ThreeExtendedSkipRank.W b=81*b := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨ne,_,_⟩|⟨_,bad⟩|⟨ne,_⟩)
      · exact off (Or.inr (Or.inl blk))
      · omega
      · exact high bad
      · omega),ite_eq_right (by rintro ⟨bad,_,_⟩;omega)]
    conv_lhs => rw [form,residueRank_303,ite_eq_right (by omega)]
    rw [←form]
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩;omega)]
  split <;> rw [old] <;> ring

private theorem price314 {b : ℕ} (row : b%1152=82) : W b=243000*b := by
  have form : b=82+288*(b/288) := by omega
  have blk : b%288=82 := by omega
  have phase : (b/288)%4=0 := by omega
  have low : ¬4 ∣ 46+162*(b/288) := no314_height phase
  have old : ThreeExtendedSkipRank.W b=243*b := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨ne,_,_⟩|⟨ne,_⟩|⟨_,bad⟩)
      · exact off (Or.inr (Or.inr blk))
      · omega
      · omega
      · exact low ((by norm_num : (4:ℕ) ∣ 2^22).trans bad)),
      ite_eq_right (by rintro ⟨_,bad,_⟩;exact low bad)]
    conv_lhs => rw [form,residueRank_314,ite_eq_right (by omega)]
    rw [←form]
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩;omega)]
  split <;> rw [old] <;> ring

theorem open303 {z : ℕ} (r : z%9=4) :
    ∃ i, cylinder303 z=91+144*i ∧ ¬2^23 ∣ 272+432*i := by
  have row:=row303 r
  let i:=cylinder303 z/144
  have form : cylinder303 z=91+144*i := by unfold i;omega
  refine ⟨i,form,fun bad => no303_high row ?_⟩
  convert bad using 1
  omega

theorem open314 {z : ℕ} (r : z%9=4) :
    ∃ h, cylinder314 z=82+288*h ∧
      ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
        ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) := by
  have row:=row314 r
  let h:=cylinder314 z/288
  refine ⟨h,by unfold h;omega,paid_false314 ?_⟩
  unfold h
  omega

theorem original_price303 {z : ℕ} (r : z%9=4) : W (cylinder303 z)=81000*cylinder303 z :=
  price303 (row303 r)

theorem original_price314 {z : ℕ} (r : z%9=4) : W (cylinder314 z)=243000*cylinder314 z :=
  price314 (row314 r)

/-- The two payment cylinders lie outside the three height-specific
discounts in the accepted common successor rank. -/
private theorem unchanged_on {b : ℕ} (row : b%1152=91 ∨ b%1152=82) : ¬Discount b := by
  intro paid
  obtain ⟨t,i,_,kind⟩:=paid.1
  obtain ⟨g,p⟩:=dom t i
  obtain ⟨a,c,e⟩:=helper_row _ _ g p
  rcases kind with rfl|rfl|rfl <;> omega

private theorem continuous {d m s tariff z : ℕ} (pos : 0 < z) (positive : m<s)
    (price : W (input d 484 z)=tariff*input d 484 z)
    (margin : (CommonRankParentTail.budget/152)*s+tariff*d ≤ tariff*2^484) :
    0 < s*z-m ∧ (CommonRankParentTail.budget/152)*(s*z-m) ≤ W (input d 484 z) := by
  let fee := CommonRankParentTail.budget/152
  have zp := Nat.le_mul_of_pos_right s pos
  have gain := Nat.mul_le_mul_right z margin
  change (fee*s+tariff*d)*z ≤ (tariff*2^484)*z at gain
  rw [Nat.add_mul,Nat.mul_assoc fee,Nat.mul_assoc tariff (2^484)] at gain
  have large : tariff*d ≤ (tariff*d)*z := Nat.le_mul_of_pos_right _ pos
  have cash : fee*(s*z-m) ≤ fee*(s*z) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h : fee*(s*z-m)+tariff*d ≤ tariff*(2^484*z) := by omega
  refine ⟨by omega,?_⟩
  rw [price]
  change fee*(s*z-m) ≤ tariff*(2^484*z-d)
  rw [Nat.mul_sub tariff (2^484*z) d]
  exact Nat.le_sub_of_add_le h

theorem full303 {z : ℕ} (res : z%9=4) : ExactEvenGateCriterion.accepts (cylinder303 z)=true := by
  have pos : 0 < z := by omega
  obtain ⟨l,r⟩:=cylinder303_endpoints pos
  apply ExactEvenGateCriterion.of_receipts (i:=347) (j:=484) (by omega) (by omega)
  · rw [l]
    exact continuous (s:=3^160*2^137) pos (by decide +kernel)
      (original_price303 res) (by decide +kernel)
  · rw [r]
    exact continuous (s:=9*3^244) pos (by decide +kernel)
      (original_price303 res) (by decide +kernel)

theorem full314 {z : ℕ} (res : z%9=4) : ExactEvenGateCriterion.accepts (cylinder314 z)=true := by
  have pos : 0 < z := by omega
  obtain ⟨l,r⟩:=cylinder314_endpoints pos
  apply ExactEvenGateCriterion.of_receipts (i:=484) (j:=347) (by omega) (by omega)
  · rw [l]
    exact continuous (s:=3^247) pos (by decide +kernel)
      (original_price314 res) (by decide +kernel)
  · rw [r]
    exact continuous (s:=9*3^159*2^137) pos (by decide +kernel)
      (original_price314 res) (by decide +kernel)

theorem pay303 {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (res : z%9=4)
    (below : TriplingAgreementBelowWith R P (cylinder303 z)) :
    P (cylinder303 z) ↔ P (9*cylinder303 z-1) := by
  have row:=row303 res
  exact ExactEvenGateCriterion.paid inv (Or.inr (Or.inl (by omega)))
    (MixedThreeHelperRank.below_at_unchanged (unchanged_on (Or.inl row)) below) (full303 res)

theorem pay314 {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (res : z%9=4)
    (below : TriplingAgreementBelowWith R P (cylinder314 z)) :
    P (cylinder314 z) ↔ P (9*cylinder314 z-1) := by
  have row:=row314 res
  exact ExactEvenGateCriterion.paid inv (Or.inr (Or.inr (by omega)))
    (MixedThreeHelperRank.below_at_unchanged (unchanged_on (Or.inr row)) below) (full314 res)

private theorem ray_size (d t : ℕ) (small : 3*d < (2:ℕ)^780) : 2*d < input d (depth t) 1 := by
  have high : (2:ℕ)^780 ≤ 2^(depth t) := Nat.pow_le_pow_right (by decide) (by unfold depth;omega)
  unfold input
  rw [Nat.mul_one]
  omega

private theorem old_reject {d t m : ℕ} (pd : 0 < d) (size : 2*d < input d (depth t) 1)
    (price : W (input d (depth t) 1)=m*input d (depth t) 1)
    (cash : m*d < cost) (budget : d ≤ CommonRankParentTail.budget)
    (apart : ∀ j ≤ depth t, shortcutStep^[j] (input d (depth t) 1) ≠
      shortcutStep^[j] (9*input d (depth t) 1-1)) :
    SeparateWalletCriterion.passes (input d (depth t) 1)=false := by
  let b := input d (depth t) 1
  have avail : d ≤ 2^(depth t) := by
    have cut : 2*d < 2^(depth t)-d := by simpa only [input,Nat.mul_one] using size
    omega
  have floorLimit : max 768 b.log2 ≤ depth t := by
    have p : 0 < b := by omega
    have strict : b < 2^(depth t) := by
      dsimp [b,input]
      rw [Nat.mul_one]
      exact Nat.sub_lt (Nat.two_pow_pos _) pd
    have log := (Nat.log2_lt p.ne').mpr strict
    exact max_le (by unfold depth;omega) log.le
  have floor (j : ℕ) (h : j ≤ max 768 b.log2) : b ≤ d*shortcutStep^[j] b := by
    apply ExactGateReflection.bound pd
    have shape : b+d=2^(depth t) := by
      dsimp [b,input]
      rw [Nat.mul_one,Nat.sub_add_cancel avail]
    rw [shape]
    exact Nat.pow_dvd_pow 2 (h.trans floorLimit)
  have noReady : EvenCoverParentDensity.Accepted b=false := by
    apply reject
    intro j h
    have big : 2 < shortcutStep^[j] b := by
      by_contra! low
      have :=(floor j h).trans (Nat.mul_le_mul_left _ low)
      omega
    exact ⟨(floor j h).trans (Nat.mul_le_mul_right _ budget),big,apart j (h.trans floorLimit)⟩
  apply Bool.eq_false_iff.mpr
  intro v
  rcases Bool.or_eq_true_iff.mp v with old|pair
  · exact (by rw [noReady] at old;contradiction)
  obtain ⟨j,lim,p,pay⟩:=(SeparateWalletCriterion.arm_iff b b).mp (Bool.and_eq_true_iff.mp pair).1
  have eq : W b=m*b := price
  have l:=Nat.mul_le_mul_left m (floor j lim)
  have r:=Nat.mul_lt_mul_of_pos_right cash p
  rw [←Nat.mul_assoc] at l
  rw [eq] at pay
  exact (Nat.not_lt_of_ge pay) (l.trans_lt r)

private theorem lift_mod (t : ℕ) : (2:ℕ)^(depth t-484)%9=4 := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [show depth (t+1)-484=depth t-484+6 by unfold depth;omega,pow_add,Nat.mul_mod,ih]
    decide

private theorem ray_lift (d t : ℕ) :
    input d (depth t) 1=input d 484 (2^(depth t-484)) := by
  have fit : 484 ≤ depth t := by unfold depth;omega
  unfold input
  rw [Nat.mul_one,←pow_add,Nat.add_sub_of_le fit]

theorem strict303 (t : ℕ) :
    SeparateWalletCriterion.passes (ray303 t)=false ∧ ExactEvenGateCriterion.accepts (ray303 t)=true := by
  have hg : ray303 t=cylinder303 (2^(depth t-484)) := ray_lift D303 t
  have price : W (input D303 (depth t) 1)=81000*input D303 (depth t) 1 := by
    change W (ray303 t)=81000*ray303 t
    rw [hg]
    exact original_price303 (lift_mod t)
  refine ⟨old_reject (d:=D303) (t:=t) (m:=81000) (by decide +kernel)
    (ray_size _ _ (by decide +kernel))
    price (by decide +kernel) (by decide +kernel) (fun j h => (ray_apart t j h).1),?_⟩
  rw [hg]
  exact full303 (lift_mod t)

theorem strict314 (t : ℕ) :
    SeparateWalletCriterion.passes (ray314 t)=false ∧ ExactEvenGateCriterion.accepts (ray314 t)=true := by
  have hg : ray314 t=cylinder314 (2^(depth t-484)) := ray_lift D314 t
  have price : W (input D314 (depth t) 1)=243000*input D314 (depth t) 1 := by
    change W (ray314 t)=243000*ray314 t
    rw [hg]
    exact original_price314 (lift_mod t)
  refine ⟨old_reject (d:=D314) (t:=t) (m:=243000) (by decide +kernel)
    (ray_size _ _ (by decide +kernel))
    price (by decide +kernel) (by decide +kernel) (fun j h => (ray_apart t j h).2),?_⟩
  rw [hg]
  exact full314 (lift_mod t)

private theorem beyond (X d : ℕ) (small : d ≤ (2:ℕ)^810) :
    let t := X+d+6
    X < input d (depth t) 1 ∧ (2:ℕ)^810 ≤ input d (depth t) 1 := by
  let t := X+d+6
  have a1 : X+d ≤ depth t := by unfold t depth;omega
  have b1 : depth t < (2:ℕ)^(depth t) := Nat.lt_two_pow_self
  have a2 : 811 ≤ depth t := by unfold t depth;omega
  have b2 : (2:ℕ)^811 ≤ 2^(depth t) := Nat.pow_le_pow_right (by decide) a2
  rw [show (811:ℕ)=810+1 by decide,pow_succ] at b2
  change X < 2^(depth t)*1-d ∧ (2:ℕ)^810 ≤ 2^(depth t)*1-d
  omega

theorem cofinal303 (X : ℕ) : ∃ t,
    X < ray303 t ∧ SeparateWalletCriterion.passes (ray303 t)=false ∧
    ExactEvenGateCriterion.accepts (ray303 t)=true ∧
    (DeepTypedPurchase.frontier (ray303 t)).Nonempty := by
  let t:=X+D303+6
  obtain ⟨large,wide⟩ := beyond X D303 (by decide +kernel)
  obtain ⟨old,new⟩ := strict303 t
  have hg : ray303 t=cylinder303 (2^(depth t-484)) := ray_lift D303 t
  have row : ray303 t%1152=91 := by rw [hg];exact row303 (lift_mod t)
  exact ⟨t,large,old,new,MixedHeightThreeTypedCriterion.frontier_nonempty
    (Or.inr (Or.inl (by omega))) wide⟩

theorem cofinal314 (X : ℕ) : ∃ t,
    X < ray314 t ∧ SeparateWalletCriterion.passes (ray314 t)=false ∧
    ExactEvenGateCriterion.accepts (ray314 t)=true ∧
    (DeepTypedPurchase.frontier (ray314 t)).Nonempty := by
  let t:=X+D314+6
  obtain ⟨large,wide⟩ := beyond X D314 (by decide +kernel)
  obtain ⟨old,new⟩ := strict314 t
  have hg : ray314 t=cylinder314 (2^(depth t-484)) := ray_lift D314 t
  have row : ray314 t%1152=82 := by rw [hg];exact row314 (lift_mod t)
  exact ⟨t,large,old,new,MixedHeightThreeTypedCriterion.frontier_nonempty
    (Or.inr (Or.inr (by omega))) wide⟩

#print axioms original_price303
#print axioms original_price314
#print axioms full303
#print axioms full314
#print axioms pay303
#print axioms pay314
#print axioms strict303
#print axioms strict314
#print axioms cofinal303
#print axioms cofinal314
end CollatzConjecture.ExactGateLowCylinders
