import Collatz.Community.Ledger.MixedSecondPhysical
import Collatz.Community.Ledger.MixedHeightThreeRank
import Collatz.Community.Ledger.PredecessorMixedPhase
import Collatz.Community.Ledger.TernaryDonorGuard
import Collatz.Community.Ledger.ExactGateIndependentCover

namespace CollatzConjecture.MixedSecondCofinalPurchase
open Function TriplingNineStackedThree
open MixedNamedEvenHelper (a B)
open MixedSecondTrajectory (m d)
open EvenCoverActualParent (W)
open ExactEvenGatePrice (rate)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private evaluate sound from Collatz.Community.Ledger.PredecessorMixedPhase

set_option maxRecDepth 30000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

def stride : ℕ := 3^184
def seed : ℕ :=
  3345531804250572400693718348181012808801447040893897082567995686294885764817303615901177

def Phase (t : ℕ) : Prop := (2:ℕ)^(m t+12)%3^186=23987

/-- The modular certificate evaluates only small residues at its binary steps. -/
theorem modularCertificate {M n r : ℕ} (bound : n<2^300)
    (check : evaluate M 300 n=r) (range : r<M) : (2:ℕ)^n%M=r := by
  have proof := (sound M 300 n bound).symm
  rw [check] at proof
  change (2:ℕ)^n%M=r%M at proof
  simpa only [Nat.mod_eq_of_lt range] using proof

theorem phase (k : ℕ) : Phase (seed+stride*k) := by
  have start : (2:ℕ)^(781+6*seed)%3^186=23987 := by
    apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
    decide_cbv
  have period : (2:ℕ)^(6*stride)%3^186=1 := by
    apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
    decide_cbv
  induction k with
  | zero =>
    change (2:ℕ)^(m (seed+stride*0)+12)%3^186=23987
    have eq : m (seed+stride*0)+12=781+6*seed := by unfold m;omega
    simpa only [eq] using start
  | succ k ih =>
    change (2:ℕ)^(m (seed+stride*(k+1))+12)%3^186=23987
    change (2:ℕ)^(m (seed+stride*k)+12)%3^186=23987 at ih
    have eq : m (seed+stride*(k+1))+12=(m (seed+stride*k)+12)+6*stride := by
      unfold m
      rw [Nat.mul_succ]
      ring
    rw [eq,pow_add,Nat.mul_mod,ih,period,Nat.mul_one]
    decide +kernel

private theorem lowerPrefix (t : ℕ) :
    shortcutStep^[31] (2^(m t+12)-23988)=shortcutStep^[19] (d t) := by
  let p := (2:ℕ)^(m t-19)
  have pp : 0 < p := Nat.two_pow_pos _
  have fact : (2:ℕ)^(m t+12)=2^31*p := by
    change (2:ℕ)^(m t+12)=2^31*2^(m t-19)
    rw [show m t+12=31+(m t-19) by unfold m;omega,pow_add]
  have form : 2^(m t+12)-23988=2147459660+2^31*(p-1) := by
    rw [fact]
    change 2147483648*p-23988=2147459660+2147483648*(p-1)
    omega
  rw [form,shortcutIterate_add_pow,MixedSecondTrajectory.lower19,
    show shortcutStep^[31] 2147459660=1594306 by decide +kernel,
    show shortcutSlope 31 2147459660=1594323 by decide +kernel]
  change 1594306+1594323*(p-1)=1594323*p-17
  omega

private theorem upperPrefix (t : ℕ) :
    shortcutStep^[39] (2^(m t+15)-191897)=shortcutStep^[24] (9*d t-1) := by
  let p := (2:ℕ)^(m t-24)
  have pp : 0 < p := Nat.two_pow_pos _
  have fact : (2:ℕ)^(m t+15)=2^39*p := by
    change (2:ℕ)^(m t+15)=2^39*2^(m t-24)
    rw [show m t+15=39+(m t-24) by unfold m;omega,pow_add]
  have form : 2^(m t+15)-191897=549755621991+2^39*(p-1) := by
    rw [fact]
    change 549755813888*p-191897=549755621991+549755813888*(p-1)
    omega
  rw [form,shortcutIterate_add_pow,MixedSecondTrajectory.upper24,
    show shortcutStep^[39] 549755621991=14348902 by decide +kernel,
    show shortcutSlope 39 549755621991=14348907 by decide +kernel]
  change 14348902+14348907*(p-1)=14348907*p-5
  omega

private theorem quotient {t : ℕ} (hp : Phase t) :
    ∃ q : ℕ, 0<q ∧ 2^(m t+12)=23987+3^186*q ∧
      2^(m t+12)-23988=3^186*q-1 ∧
      2^(m t+15)-191897=3^186*(8*q)-1 := by
  change (2:ℕ)^(m t+12)%3^186=23987 at hp
  let q := (2:ℕ)^(m t+12)/3^186
  have form : (2:ℕ)^(m t+12)=23987+3^186*q := by
    have h := Nat.mod_add_div ((2:ℕ)^(m t+12)) (3^186)
    rw [hp] at h
    exact h.symm
  have big : (2:ℕ)^16 ≤ 2^(m t+12) := Nat.pow_le_pow_right (by decide) (by unfold m;omega)
  have pos : 0 < q := by
    by_contra stop
    have z : q=0 := by omega
    rw [z,Nat.mul_zero,Nat.add_zero] at form
    omega
  have shift : (2:ℕ)^(m t+15)=8*2^(m t+12) := by
    rw [show m t+15=3+(m t+12) by omega,pow_add] <;> rfl
  refine ⟨q,pos,form,by omega,?_⟩
  rw [shift,form]
  have assoc : (3:ℕ)^186*(8*q)=8*(3^186*q) := by ring
  rw [assoc]
  omega

private theorem label {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

private theorem ofContact {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {i j x y : ℕ} (hit : shortcutStep^[i] x=shortcutStep^[j] y) : P x ↔ P y := by
  have hl := label inv i x
  rw [hit] at hl
  exact hl.trans (label inv j y).symm

private theorem scaledCost {M E K X q : ℕ} (pos : 0<M)
    (count : M*q≤4096*X) (fee : K*E*32768≤81000*M) :
    K*(E*(8*q))≤81000*X := by
  apply Nat.le_of_mul_le_mul_left ?_ pos
  calc
    M*(K*(E*(8*q))) = (K*E*8)*(M*q) := by ring
    _ ≤ (K*E*8)*(4096*X) := Nat.mul_le_mul_left _ count
    _ = (K*E*32768)*X := by ring
    _ ≤ (81000*M)*X := Nat.mul_le_mul_right _ fee
    _ = M*(81000*X) := by ring

private theorem budgetCertificate : (rate*196609)*2^186*32768 ≤ 81000*3^186 := by
  change (3062929745080299460697985176799585597621244410717282683810293026224124690922734773812068352000:ℕ) ≤ 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449000
  decide +kernel

private theorem parentPriceBound (t : ℕ) : 81000*(2:ℕ)^(m t) ≤ W (B t) := by
  have shape : B t=2*2^(m t)-12 := by
    unfold B
    have same : a t=m t+1 := by unfold a m;omega
    rw [same,pow_succ,Nat.mul_comm ((2:ℕ)^(m t)) 2]
  have px : (2:ℕ)^4 ≤ 2^(m t) :=
    Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show (4:ℕ)≤MixedSecondTrajectory.m t by unfold m;omega)
  rw [MixedPhysicalMember.price t,shape]
  exact Nat.mul_le_mul_left 81000 (by omega)

private theorem elementCost {t q : ℕ} (qform : 2^(m t+12)=23987+3^186*q) :
    rate*196609*(2^186*(8*q)) ≤ W (B t) := by
  let X := (2:ℕ)^(m t)
  have power : (2:ℕ)^(m t+12)=4096*X := calc
    _ = (2:ℕ)^(12+m t) := congrArg (fun n : ℕ => (2:ℕ)^n) (Nat.add_comm _ _)
    _ = _ := by rw [pow_add] <;> rfl
  have count : 3^186*q ≤ 4096*X := calc
    _ ≤ 23987+3^186*q := Nat.le_add_left _ _
    _ = (2:ℕ)^(m t+12) := qform.symm
    _ = _ := power
  have scalePos : 0 < (3:ℕ)^186 := Nat.pow_pos (n:=186) (by decide : 0<(3:ℕ))
  have spend : rate*196609*(2^186*(8*q)) ≤ 81000*X :=
    scaledCost (M:=3^186) (E:=2^186) (K:=rate*196609) (X:=X) (q:=q)
      scalePos count budgetCertificate
  exact spend.trans (parentPriceBound t)

theorem receipts {t : ℕ} (hp : Phase t) :
    ∃ x y : ℕ, 0<x ∧ 0<y ∧
      rate*196609*x ≤ W (B t) ∧ rate*196609*y ≤ W (B t) ∧
      shortcutStep^[217] x=shortcutStep^[19] (d t) ∧
      shortcutStep^[225] y=shortcutStep^[24] (9*d t-1) := by
  obtain ⟨q,pos,size,lo,hi⟩ := quotient hp
  let x : ℕ := 2^186*q-1
  let y : ℕ := 2^186*(8*q)-1
  have sizePos : (1:ℕ) < 2^186 := by decide +kernel
  have q8 : 0<8*q := Nat.mul_pos (by decide) pos
  have px : 0<x :=
    Nat.sub_pos_of_lt (sizePos.trans_le (Nat.le_mul_of_pos_right _ pos))
  have py : 0<y :=
    Nat.sub_pos_of_lt (sizePos.trans_le (Nat.le_mul_of_pos_right _ q8))
  have cx : x ≤ 2^186*(8*q) :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0<(8:ℕ))))
  have cy : y ≤ 2^186*(8*q) := Nat.sub_le _ _
  have budget := elementCost size
  refine ⟨x,y,px,py,(Nat.mul_le_mul_left _ cx).trans budget,
    (Nat.mul_le_mul_left _ cy).trans budget,?_,?_⟩
  · rw [show (217:ℕ)=31+186 by decide,iterate_add_apply,
      show shortcutStep^[186] x=3^186*q-1 from run _ _ pos,←lo]
    exact lowerPrefix t
  · rw [show (225:ℕ)=39+186 by decide,iterate_add_apply,
      show shortcutStep^[186] y=3^186*(8*q)-1 from run _ _ q8,←hi]
    exact upperPrefix t

/-- The two matched positive inputs can both be bought at an arbitrary rank
dominated by the original rank, from any caller with at least the original purse. -/
theorem ofBudget {R : ℕ→ℕ} (dominated : ∀ n, R n≤W n) {P : ℕ→Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {t C : ℕ}
    (hp : Phase t) (purse : W (B t)≤R C)
    (below : TriplingAgreementBelowWith R P C) :
    P (d t) ↔ P (9*d t-1) := by
  obtain ⟨x,y,px,py,bx,byy,l,r⟩ := receipts hp
  have buy {n : ℕ} (pos : 0<n) (b : rate*196609*n≤W (B t)) : P n ↔ P 1 := by
    apply EvenCoverActualParent.wallet inv below pos
    intro k h
    apply (dominated _).trans_lt
    rw [ExactEvenGatePrice.price]
    have fee := Nat.mul_lt_mul_of_pos_left h (by decide : 0<rate)
    have bound : rate*(196609*n) ≤ W (B t) := by
      simpa only [Nat.mul_assoc] using b
    exact (fee.trans_le bound).trans_le purse
  have left := ofContact inv l
  have right := ofContact inv r
  exact left.symm.trans ((buy px bx).trans ((buy py byy).symm.trans right))

theorem atOriginalRank {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith W P (B (seed+stride*k))) :
    P (d (seed+stride*k)) ↔ P (9*d (seed+stride*k)-1) :=
  ofBudget (fun _ => le_rfl) inv (phase k) le_rfl below

#print axioms phase
#print axioms receipts
#print axioms ofBudget
#print axioms atOriginalRank
end CollatzConjecture.MixedSecondCofinalPurchase

namespace CollatzConjecture.MixedSecondGuardedCriterion
open Function Finset TriplingNineStackedThree
open MixedNamedEvenHelper (a B)
open MixedSecondTrajectory (m d)
open EvenCoverActualParent (W)
open MixedSecondCofinalPurchase (Phase stride seed)
open IndependentParentFrontier (Menu Refines Q)
open private cases_strip from Collatz.Community.Ledger.TernaryDonorWords

set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096

def index (n : ℕ) := (n.log2-776)/6

theorem index_d (t : ℕ) : index (d t)=t := by
  have p : (2:ℕ)^16 ≤ 2^(m t) := Nat.pow_le_pow_right (by decide) (by unfold m;omega)
  have low : (2:ℕ)^(m t+7) ≤ d t := by
    unfold d
    rw [pow_add]
    change 2^(m t)*128 ≤ 243*2^(m t)-1430
    omega
  have high : d t<(2:ℕ)^(m t+8) := by
    unfold d
    rw [pow_add]
    change 243*2^(m t)-1430<2^(m t)*256
    omega
  have pos : 0<d t := (Nat.two_pow_pos _).trans_le low
  have left := (Nat.le_log2 pos.ne').mpr low
  have right := (Nat.log2_lt pos.ne').mpr high
  unfold index m at *
  omega

def Buy (R : ℕ→ℕ) (b n : ℕ) : Prop :=
  n=d (index n) ∧ Phase (index n) ∧ W (B (index n))≤R b

instance (R : ℕ→ℕ) (b n : ℕ) : Decidable (Buy R b n) := by
  unfold Buy Phase
  infer_instance

theorem paid {R : ℕ→ℕ} (domination : ∀ n, R n≤W n)
    {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b n : ℕ} (below : TriplingAgreementBelowWith R P b) (buy : Buy R b n) : Q P n := by
  obtain ⟨form,phase,purse⟩ := buy
  have pay := MixedSecondCofinalPurchase.ofBudget domination inv phase purse below
  exact form.symm ▸ pay

def filter (R : ℕ→ℕ) (F : Menu) (b : ℕ) : Finset ℕ :=
  (F b).filter fun n => ¬Buy R b n

theorem refines (F : Menu) : Refines F (filter W F) := by
  apply IndependentParentFrontier.filter_paid F (Buy W)
  intro P inv b below n buy
  exact paid (fun _ => le_rfl) inv below buy

def frontier := TernaryDonorGuard.combined (filter W SingleBottomPrice.frontier) (fun _ => false)

theorem combined_criterion {F : Menu} (current : Refines ScaledResidualRecursion.frontier F)
    {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (previous : ℕ→Bool)
    (old : ∀ b, Bottom b → TriplingAgreementBelowWith W P b → previous b=true → Q P b) :
    (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔
      (∀ b, Bottom b → TriplingAgreementBelowWith W P b →
        ∀ n∈TernaryDonorGuard.combined (filter W F) previous b, Q P n) :=
  TernaryDonorGuard.combined_criterion
    (IndependentParentFrontier.trans current (refines F)) inv previous old

theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔
      (∀ b, Bottom b → TriplingAgreementBelowWith W P b → ∀ n∈frontier b, Q P n) :=
  combined_criterion IndependentTypedFrontier.receipts inv (fun _ => false) (by simp)

theorem subset (b : ℕ) : frontier b ⊆ TernaryDonorGuard.frontier b := by
  intro n mem
  by_cases root : TernaryDonorGuard.root b=true
  · simp [frontier,TernaryDonorGuard.combined,BoundedRepresentativePurchase.guarded,root] at mem
  have both : n∈filter W SingleBottomPrice.frontier b ∧ n<196609*ReverseTypedFrontier.size b := by
    simpa [frontier,TernaryDonorGuard.combined,BoundedRepresentativePurchase.guarded,
      BoundedRepresentativePurchase.cut,root] using mem
  have old := (mem_filter.mp both.1).1
  simpa [TernaryDonorGuard.frontier,ReverseTypedFrontier.guarded,BoundedRepresentativePurchase.guarded,
    BoundedRepresentativePurchase.cut,root] using
    (show n∈SingleBottomPrice.frontier b ∧ n<196609*ReverseTypedFrontier.size b from ⟨old,both.2⟩)

private theorem caller_residue (k : ℕ) : B (seed+stride*k)%19683=7525 := by
  have base : (2:ℕ)^(770+6*seed)%19683=7537 := by
    apply MixedSecondCofinalPurchase.modularCertificate (by decide +kernel) ?_ (by decide +kernel)
    decide_cbv
  have per : (2:ℕ)^(6*stride)%19683=1 := by
    apply MixedSecondCofinalPurchase.modularCertificate (by decide +kernel) ?_ (by decide +kernel)
    decide_cbv
  let t := seed+stride*k
  have height : a t=(770+6*seed)+(6*stride)*k := by
    unfold t a
    ring
  have per' : (2:ℕ)^(6*stride) ≡ 1 [MOD 19683] := per
  have base' : (2:ℕ)^(770+6*seed) ≡ 7537 [MOD 19683] := by exact base
  have rem : (2:ℕ)^(a t)%19683=7537 := by
    rw [height,pow_add,pow_mul]
    have h:=base'.mul (per'.pow k)
    simpa only [one_pow,Nat.mul_one,Nat.ModEq] using h
  have q := Nat.mod_add_div ((2:ℕ)^(a t)) 19683
  change B t%19683=7525
  unfold B
  omega

private theorem exact_root_off (k : ℕ) :
    TernaryDonorGuard.root (B (seed+stride*(11*k)))=false := by
  let t := seed+stride*(11*k)
  have rm : B t%19683=7525 := caller_residue (11*k)
  have eleven : t%11=7 := by
    unfold t
    rw [show stride*(11*k)=11*(stride*k) by ring,Nat.add_mul_mod_self_left] <;> decide +kernel
  have old := MixedPredecessorGuard.old_false eleven
  have ternary : CommonPredecessorWallet.hit (B t)=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have h : (3:ℕ)^171 ∣ 32*B t-5 := of_decide_eq_true yes
    obtain ⟨q,e⟩ := (by decide +kernel : (27:ℕ)∣3^171).trans h
    omega
  have strips : TernaryDonorGuard.covered (B t)=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨s,mem,h⟩ := List.any_eq_true.mp yes
    have equality : B t%s.span=s.base := of_decide_eq_true h
    have d1 : 9*s.modulus ∣ s.span := by
      rcases cases_strip mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have d2 : 9*s.modulus ∣ 19683 := by
      rcases cases_strip mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have mismatch : 7525%(9*s.modulus) ≠ s.base%(9*s.modulus) := by
      rcases cases_strip mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    apply mismatch
    calc
      _ = (B t%19683)%(9*s.modulus) := by rw [rm]
      _ = B t%(9*s.modulus) := Nat.mod_mod_of_dvd _ d2
      _ = (B t%s.span)%(9*s.modulus) := (Nat.mod_mod_of_dvd _ d1).symm
      _ = _ := by rw [equality]
  change TernaryDonorGuard.root (B t)=false
  simp [TernaryDonorGuard.root,MixedPredecessorGuard.root,old,ternary,strips]

private theorem before (k : ℕ) :
    let t := seed+stride*(11*k)
    d t∈TernaryDonorGuard.frontier (B t) := by
  let t := seed+stride*(11*k)
  have row : Bottom (B t) := by
    left
    have h := MixedPhysicalMember.chart t
    unfold HeightThreeNormalForm.source at h
    omega
  obtain ⟨atCut,least⟩ := ReverseParentMinimum.low t
  have larger : 3*2^(a t-5)-1 ≤ ReverseTypedFrontier.size (B t) := by
    rw [←atCut,←least]
    exact le_max_left .. 
  have pow : (2:ℕ)^(m t)=16*2^(a t-5) := by
    change (2:ℕ)^(m t)=2^4*2^(a t-5)
    rw [←pow_add]
    congr 1
    unfold m a
    omega
  have pos : 0<(2:ℕ)^(a t-5) := Nat.two_pow_pos _
  have cutoff : d t<196609*ReverseTypedFrontier.size (B t) := by
    unfold d
    rw [pow]
    omega
  have good := (ReverseTypedFrontier.short (B t)).trans (IndependentParentFrontier.cap_le_top row)
  have originalSize := MixedSecondPhysical.ascending t
  have fee : W (B t)≤ExactEvenGatePrice.rate*d t := calc
    _ = 81000*B t := MixedPhysicalMember.price t
    _ ≤ 81000*d t := Nat.mul_le_mul_left _ (originalSize.1.trans originalSize.2.1).le
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide +kernel)
  have old := EveryHeightThreeCut.old (b:=B t) (p:=m t) (by unfold m;omega)
    (show W (B t)≤ExactEvenGatePrice.rate*AllDyadicPhysicalGates.gate (m t) from fee)
    (show AllDyadicPhysicalGates.gate (m t)<196609*ScaledOuterTrajectories.top (B t) by
      change d t<_
      omega)
  have core := IndependentTypedFrontier.keep _ _ old (by
    change d t%3456≠298
    rw [MixedSecondPhysical.phase]
    decide)
  have guard : TernaryDonorGuard.root (B t)=false := exact_root_off k
  have raw : d t∈ReverseTypedFrontier.frontier (B t) := mem_filter.mpr ⟨core,cutoff⟩
  change d t∈TernaryDonorGuard.frontier (B t)
  simpa only [TernaryDonorGuard.frontier,ReverseTypedFrontier.guarded,
    BoundedRepresentativePurchase.guarded,guard,Bool.false_eq_true,if_false,
    ReverseTypedFrontier.frontier] using raw

theorem strict (k : ℕ) :
    let t := seed+stride*(11*k)
    frontier (B t) ⊂ TernaryDonorGuard.frontier (B t) := by
  let t := seed+stride*(11*k)
  change frontier (B t) ⊂ TernaryDonorGuard.frontier (B t)
  apply (Finset.ssubset_iff_of_subset (subset _)).mpr
  refine ⟨d t,before k,?_⟩
  have covered : Buy W (B t) (d t) := by
    unfold Buy
    rw [index_d]
    exact ⟨rfl,MixedSecondCofinalPurchase.phase (11*k),le_rfl⟩
  have guard : TernaryDonorGuard.root (B t)=false := exact_root_off k
  simp [frontier,TernaryDonorGuard.combined,BoundedRepresentativePurchase.guarded,
    BoundedRepresentativePurchase.cut,filter,covered,guard]

#print axioms index_d
#print axioms paid
#print axioms combined_criterion
#print axioms criterion
#print axioms strict
end CollatzConjecture.MixedSecondGuardedCriterion
