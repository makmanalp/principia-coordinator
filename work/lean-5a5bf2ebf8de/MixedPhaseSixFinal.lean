import Collatz.Community.Ledger.MixedPhaseSixContacts
import Collatz.Community.Ledger.ExactGateIndependentCover

namespace CollatzConjecture.MixedPhaseSixPurchase
open Function Finset TriplingNineStackedThree
open EvenCoverActualParent (W)
open MixedThreeHelperRank (R Discount)
open MixedPhaseSixOrbit (source donor comparison)
open MixedPhaseSixContacts (exponent sourceParameter)
open private helper_open from Collatz.Community.Ledger.MixedHeightThreeRank
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

private theorem dyadic (s : ℕ) : (2:ℕ)^(exponent s)%1152=256 := by
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    rw [show exponent (s+1)=exponent s+54 by unfold exponent;omega,pow_add,Nat.mul_mod,ih]
    decide +kernel

theorem phase (s : ℕ) : source (exponent s)%576=244 ∧ donor (exponent s)%1152=235 := by
  have d := dyadic s
  have h := Nat.mod_add_div ((2:ℕ)^(exponent s)) 1152
  rw [d] at h
  unfold source donor ExactGateLowCylindersOrbit.input
  rw [Nat.mul_one,←h]
  omega

theorem source_price (s : ℕ) : W (source (exponent s))=81000*source (exponent s) := by
  have row := (phase s).1
  have eq : source (exponent s)=HeightThreeNormalForm.source (source (exponent s)/576) := by
    unfold HeightThreeNormalForm.source
    omega
  rw [eq,HeightThreeNormalForm.price]

private theorem source_unmodified (s : ℕ) : ¬Discount (source (exponent s)) := by
  have row := (phase s).1
  intro h
  rcases helper_open h.1 with ⟨k,hk,_⟩|⟨k,hk,_⟩ <;> omega

/-- The second donor lies at the ordinary low row-303 price, on every
parameter of this exponent phase. -/
theorem donor_price (s : ℕ) : W (donor (exponent s))=81000*donor (exponent s) := by
  let b:=donor (exponent s)
  have row : b%1152=235 := (phase s).2
  have form : b=91+144*(b/144) := by omega
  have blk : b%144=91 := by omega
  have high : ¬2^23 ∣ 3*b-1 := by
    intro bad
    obtain ⟨m,hm⟩ := (by norm_num : (128:ℕ) ∣ 2^23).trans bad
    clear bad
    omega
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
  change W b=81000*b
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩;omega)]
  split <;> rw [old] <;> ring

private theorem donor_positive_lt (s : ℕ) :
    0 < donor (exponent s) ∧ donor (exponent s) < source (exponent s) := by
  have size : (2:ℕ)^8 ≤ 2^(exponent s) := Nat.pow_le_pow_right (by decide) (by unfold exponent;omega)
  unfold source donor ExactGateLowCylindersOrbit.input
  simp only [Nat.mul_one]
  omega

theorem donor_receipt (s : ℕ) :
    0 < donor (exponent s) ∧ donor (exponent s)%9=1 ∧
      W (donor (exponent s)) < W (source (exponent s)) := by
  obtain ⟨pos,smaller⟩ := donor_positive_lt s
  have row := (phase s).2
  refine ⟨pos,by omega,?_⟩
  rw [donor_price s,source_price s]
  exact Nat.mul_lt_mul_of_pos_left smaller (by decide)

private theorem of_donor {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i : Fin 17) (t : ℕ)
    (paid : P (donor (exponent (sourceParameter i t))) ↔
      P (9*donor (exponent (sourceParameter i t))-1)) :
    P (source (exponent (sourceParameter i t))) ↔
      P (9*source (exponent (sourceParameter i t))-1) := by
  let A:=exponent (sourceParameter i t)
  let g:=(A-9)/11
  let r:=(A-9)%11
  have size : 17 ≤ A := by unfold A exponent;omega
  have clock : A=11*g+9+r := by dsimp [g,r];omega
  have even : A%2=0 := by unfold A exponent;omega
  obtain ⟨gap,tail⟩ := MixedPhaseSixContacts.contacts i t
  exact comparison inv clock size even (transport inv gap) (transport inv tail) paid

theorem family {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i : Fin 17) (t : ℕ) (below : TriplingAgreementBelowWith R P
      (source (exponent (sourceParameter i t)))) :
    P (source (exponent (sourceParameter i t))) ↔
      P (9*source (exponent (sourceParameter i t))-1) := by
  let s := sourceParameter i t
  obtain ⟨pos,res,smaller⟩ := donor_receipt s
  have cmp : R (donor (exponent s)) < R (source (exponent s)) := by
    rw [MixedThreeHelperRank.unchanged (source_unmodified s)]
    exact (MixedThreeHelperRank.domination _).trans_lt smaller
  exact of_donor inv i t (below _ pos res cmp)

/-- The original fixed price also pays the only comparison used. -/
theorem family_original {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i : Fin 17) (t : ℕ) (below : TriplingAgreementBelowWith W P
      (source (exponent (sourceParameter i t)))) :
    P (source (exponent (sourceParameter i t))) ↔
      P (9*source (exponent (sourceParameter i t))-1) := by
  obtain ⟨pos,res,smaller⟩ := donor_receipt (sourceParameter i t)
  exact of_donor inv i t (below _ pos res smaller)

#print axioms source_price
#print axioms donor_price
#print axioms donor_receipt
#print axioms family
#print axioms family_original
end CollatzConjecture.MixedPhaseSixPurchase


namespace CollatzConjecture.MixedPhaseSixCriterion
open Function Finset TriplingNineStackedThree
open EvenCoverActualParent (W)
open MixedThreeHelperRank (R Discount Bundle)
open MixedPhaseSixOrbit (source v)
open MixedPhaseSixContacts (exponent sourceParameter)
open ExactGateIndependentCriterion (frontier)
open ExactEvenGateCriterion (accepts)
open MixedNamedEvenHelper (c)
open private Paid314 from Collatz.Community.Ledger.MixedHeightThreeRank
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall
open private inside_gate from Collatz.Community.Ledger.ExactGateIndependentCover
open private gate_member expensive from Collatz.Community.Ledger.MixedHeightThreeTypedCriterion
open private named_price from Collatz.Community.Ledger.EightGateOuterPurchase

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

def Covered (B : ℕ) : Prop := ∃ i : Fin 17, ∃ t : ℕ, source (exponent (sourceParameter i t))=B

private theorem source_shape (s : ℕ) : source (exponent s)+12=2^(exponent s) := by
  have size : (2:ℕ)^8 ≤ 2^(exponent s) :=
    Nat.pow_le_pow_right (by decide) (by unfold exponent;omega)
  unfold source ExactGateLowCylindersOrbit.input
  rw [Nat.mul_one]
  omega

private theorem reflected (s j : ℕ) (clock : j ≤ exponent s) :
    source (exponent s) ≤ 12*shortcutStep^[j] (source (exponent s)) := by
  apply ExactGateReflection.bound (by decide)
  rw [source_shape]
  exact Nat.pow_dvd_pow 2 clock

private theorem horizon (s : ℕ) :
    max 768 (source (exponent s)).log2 ≤ exponent s := by
  have row := (MixedPhaseSixPurchase.phase s).1
  have size : 0 < source (exponent s) := by omega
  have strict : source (exponent s) < (2:ℕ)^(exponent s) := by
    rw [←source_shape]
    omega
  have log := (Nat.log2_lt size.ne').mpr strict
  exact max_le (by unfold exponent;omega) log.le

private theorem distinct_at_cut (s : ℕ) :
    shortcutStep^[exponent s] (9*source (exponent s)-1) <
      shortcutStep^[exponent s] (source (exponent s)) := by
  let a:=exponent s
  let g:=(a-9)/11
  let r:=(a-9)%11
  have size : 806 ≤ a := by unfold a exponent;omega
  have eq : a=11*g+9+r := by dsimp [g,r];omega
  have hr : r<11 := Nat.mod_lt _ (by decide)
  have unit : (2:ℕ)^r ≤ 3^r := Nat.pow_le_pow_left (by decide) _
  obtain ⟨_,hi⟩ := MixedPhaseSixOrbit.terminal eq
  have exposed : shortcutStep^[a] (9*source a-1)=shortcutStep^[r] (27*v g r-17) := by
    calc
      _ = shortcutStep^[r+(11*g+9)] (9*source a-1) :=
        congrArg (fun n : ℕ=>shortcutStep^[n] (9*source a-1)) (by omega)
      _ = _ := by rw [iterate_add_apply,hi]
  have mpos : 0 < 27*v g r := by unfold v;positivity
  have raw := upper_bound (27*v g r-17) r
  have step : shortcutStep^[r] (27*v g r-17)+1 ≤ 3^r*(27*v g r) := calc
    _ ≤ 2^r*(shortcutStep^[r] (27*v g r-17)+1) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    _ ≤ 3^r*(27*v g r-17+1) := raw
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have scale : 3^r*(27*v g r)=3^(7*g+6+r)*2^r := by
    unfold v
    rw [pow_add (3:ℕ) (7*g+6) r,pow_add (3:ℕ) (7*g) 6,pow_mul (3:ℕ) 7 g]
    ring
  have power : 3^(7*g+6+2*r) ≤ (3:ℕ)^(a-5) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have bound : shortcutStep^[r] (27*v g r-17)+1 ≤ 3^(a-5) := calc
    _ ≤ 3^r*(27*v g r) := step
    _ = 3^(7*g+6+r)*2^r := scale
    _ ≤ 3^(7*g+6+r)*3^r := Nat.mul_le_mul_left _ unit
    _ = 3^(7*g+6+2*r) := by rw [←pow_add,show 7*g+6+r+r=7*g+6+2*r by omega]
    _ ≤ _ := power
  have l := MixedPhaseSixOrbit.source_lower (a:=a) (by omega)
  change shortcutStep^[a] (9*source a-1) < shortcutStep^[a] (source a)
  rw [exposed,l,show a-4=a-5+1 by omega,pow_succ]
  have p : 0 < (3:ℕ)^(a-5) := by positivity
  omega

private theorem no_exact (s : ℕ) : accepts (source (exponent s))=false := by
  let a:=exponent s
  let B:=source a
  have row := (MixedPhaseSixPurchase.phase s).1
  have bot : Bottom B := Or.inl (by dsimp [B,a];omega)
  have big : 24 < B := by dsimp [B,a];omega
  have absent : ∀ j ≤ max 768 B.log2, EvenCoverParentDensity.contact B j=false := by
    intro j hj
    apply Bool.eq_false_iff.mpr
    intro hit
    have lim := hj.trans (horizon s)
    have f : B ≤ 12*shortcutStep^[j] B := reflected s j lim
    have apart : shortcutStep^[j] B≠shortcutStep^[j] (9*B-1) := by
      intro equal
      have fire := distinct_at_cut s
      change shortcutStep^[a] (9*B-1)<shortcutStep^[a] B at fire
      rw [show a=(a-j)+j by omega,iterate_add_apply,iterate_add_apply,equal] at fire
      exact Nat.lt_irrefl _ fire
    have above : 2 < shortcutStep^[j] B := by omega
    rcases of_decide_eq_true hit with e|⟨e,_⟩|⟨e,_⟩
    · exact apart e
    · omega
    · omega
  apply Bool.eq_false_iff.mpr
  intro picked
  rcases (ExactEvenGateCriterion.normal bot).mp picked with met|⟨left,_⟩
  · obtain ⟨j,mem,hit⟩ := List.any_eq_true.mp met
    have m:=List.mem_range.mp mem
    change j < max 768 B.log2+1 at m
    rw [absent j (by omega)] at hit
    contradiction
  obtain ⟨j,clock,pos,cost⟩ := (ExactEvenGateCriterion.arm_iff B B).mp left
  let x:=shortcutStep^[j] B
  have floor : B ≤ 12*x := reflected s j (clock.trans (horizon s))
  have gate : x ≤ ExactEvenGatePrice.last x := by unfold ExactEvenGatePrice.last;omega
  have h : W B ≤ ExactEvenGatePrice.rate*ExactEvenGatePrice.last x := calc
    _ = 81000*B := MixedPhaseSixPurchase.source_price s
    _ ≤ 81000*(12*x) := Nat.mul_le_mul_left _ floor
    _ = (81000*12)*x := by ring
    _ ≤ ExactEvenGatePrice.rate*x := Nat.mul_le_mul_right _ (by decide +kernel)
    _ ≤ _ := Nat.mul_le_mul_left _ gate
  exact (Nat.not_lt_of_ge h) cost

private theorem no_ternary (s : ℕ) : ¬HeightThreeTernaryTrade.Bought (source (exponent s)) := by
  intro hit
  have mod : (2:ℕ)^51 ∣ source (exponent s)+908 := (dvd_mul_right _ _).trans hit
  have div : (2:ℕ)^51 ∣ source (exponent s)+12 := by
    rw [source_shape]
    exact Nat.pow_dvd_pow 2 (by unfold exponent;omega)
  obtain ⟨u,eu⟩ := mod
  obtain ⟨w,ew⟩ := div
  change source (exponent s)+908=2251799813685248*u at eu
  change source (exponent s)+12=2251799813685248*w at ew
  omega

private theorem earlier_frontier {s : ℕ} (large : (2:ℕ)^816 ≤ source (exponent s)) :
    (frontier (source (exponent s))).Nonempty := by
  let B:=source (exponent s)
  change (frontier B).Nonempty
  have largeB : (2:ℕ)^816 ≤ B := large
  obtain ⟨t,inside,pos,size⟩ := inside_gate largeB
  have row := (MixedPhaseSixPurchase.phase s).1
  have bot : Bottom B := Or.inl (by dsimp [B];omega)
  obtain ⟨i,hi,_,_,endpoint,_⟩ := IndependentParentEndpoints.clocks B
  have f : B ≤ 12*shortcutStep^[i] B := reflected s i (hi.trans (horizon s))
  have cap : B ≤ 206*IndependentParentEndpoints.cap B := by
    have h := Nat.mul_le_mul_left 12 endpoint
    omega
  have old := gate_member bot t (by omega) pos size
  have dear := expensive bot pos size (named_price t)
  have g : ThirdTypedWords.gain (c t/3456) ≤ 5120 := by
    unfold ThirdTypedWords.gain
    split <;> decide
  have typed : c t∈ThirdTypedPurchase.frontier B := mem_filter.mpr
    ⟨old,fun h => Nat.not_lt_of_ge (h.2.trans (Nat.mul_le_mul_right _ g)) dear⟩
  exact ⟨c t,mem_filter.mpr ⟨typed,by omega⟩⟩

theorem previously_open (i : Fin 17) (t : ℕ) :
    let B := source (exponent (sourceParameter i t))
    accepts B=false ∧ ¬HeightThreeTernaryTrade.Bought B ∧
    (frontier B).Nonempty := by
  let s := sourceParameter i t
  have seed : 1 ≤ (MixedPhaseSixContacts.cell i).seed := by fin_cases i <;> decide +kernel
  have low : 817 ≤ exponent s := by
    unfold s sourceParameter exponent
    omega
  have p : (2:ℕ)^817 ≤ 2^(exponent s) := Nat.pow_le_pow_right (by decide) low
  rw [show (817:ℕ)=816+1 by decide,pow_succ,←source_shape] at p
  have big : (2:ℕ)^816 ≤ source (exponent s) := by
    have z : (2:ℕ)^8 ≤ 2^816 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  exact ⟨no_exact s,no_ternary s,earlier_frontier big⟩


theorem cofinal (i : Fin 17) (X : ℕ) : ∃ B, X < B ∧ Covered B ∧
    accepts B=false ∧ ¬HeightThreeTernaryTrade.Bought B ∧ (frontier B).Nonempty := by
  let t := X+1
  let s := sourceParameter i t
  have bound : X+12 ≤ exponent s := by
    unfold s t sourceParameter exponent MixedPhaseSixContacts.stride
    omega
  have hp : exponent s < (2:ℕ)^(exponent s) := Nat.lt_two_pow_self
  have shape := source_shape s
  exact ⟨source (exponent s),by omega,⟨i,t,rfl⟩,previously_open i t⟩

/-- The larger prior bundle with the discounted rank already contains
these pure inputs. Their separate payment here uses the unchanged W₁. -/
theorem subset_discounted_bundle {B : ℕ} (covered : Covered B) : MixedThreeHelperRank.Bundle B := by
  obtain ⟨i,t,form⟩ := covered
  let s:=sourceParameter i t
  let a:=exponent s
  have seed : 1 ≤ (MixedPhaseSixContacts.cell i).seed := by fin_cases i <;> decide +kernel
  have lo : 812 ≤ a := by unfold a s exponent sourceParameter;omega
  let n:=(a-812)/66
  let r:=(a-812)%66
  have ar : a=812+66*n+r := by dsimp [n,r];omega
  have lim : r<66 := Nat.mod_lt _ (by decide)
  have rm : r%6=0 := by unfold r a exponent;omega
  let x:=(2:ℕ)^r
  have xm : x%9=1 := by
    dsimp [x]
    rw [show r=6*(r/6) by omega,pow_mul,Nat.pow_mod,show (2:ℕ)^6%9=1 by decide]
    simp
  let j:=x/9
  have xj : 1+9*j=x := by dsimp [j];omega
  have exponent_eq :
      MixedBundleTrajectory.a (MixedBundleHeight.grade n)=812+66*n := by
    unfold MixedBundleTrajectory.a MixedBundleHeight.grade
    omega
  have bound : 1+9*j ≤ MixedBundleHeight.limitV n := by
    rw [xj]
    unfold MixedBundleHeight.limitV
    dsimp [x]
    exact Nat.pow_le_pow_right (by decide) (by unfold MixedBundleHeight.grade;omega)
  refine ⟨n,j,bound,?_⟩
  rw [←form]
  unfold MixedBundleHeight.parent MixedBundleTrajectory.B source ExactGateLowCylindersOrbit.input
  rw [exponent_eq,xj,show x=(2:ℕ)^r from rfl,←pow_add,←ar,Nat.mul_one]

private abbrev Gates (P : ℕ→Prop) (B : ℕ) : Prop :=
  ∀ d∈frontier B, P d ↔ P (9*d-1)

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) →
    ¬HeightThreeTernaryTrade.Bought (244+288*k) → ¬Covered (244+288*k) →
    TriplingAgreementBelowWith W P (244+288*k) → Gates P (244+288*k)) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith W P (91+144*i) → Gates P (91+144*i)) ∧
  (∀ h, ¬Paid314 h → ¬accepts (82+288*h) →
    TriplingAgreementBelowWith W P (82+288*h) → Gates P (82+288*h))

/-- At the original W₁, all prior exact and independently minimized typed
payments are retained, and the seventeen progressions use just D. -/
theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  constructor
  · intro all
    have gates := (IndependentParentFrontier.criterion ExactGateIndependentCriterion.refines inv).mp all
    exact ⟨fun k _ _ _ _ => gates _ (Or.inl (by omega)),
      fun i _ _ => gates _ (Or.inr (Or.inl (by omega))),
      fun h _ _ => gates _ (Or.inr (Or.inr (by omega)))⟩
  intro ⟨r1,r2,r3⟩
  apply (ThreeLow224RankWindow.residue_agreement_iff_remaining 1 (by decide) inv).mpr
  have discharge {B : ℕ} (bot : Bottom B)
      (next : ¬accepts B → TriplingAgreementBelowWith W P B → Gates P B)
      (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
    by_cases yes : accepts B=true
    · exact ExactEvenGateCriterion.paid inv bot below yes
    exact IndependentParentFrontier.bottom ExactGateIndependentCriterion.refines inv bot
      below (next yes below)
  refine ⟨?_,fun i h => discharge (Or.inr (Or.inl (by omega))) (r2 i h),
    fun h g => discharge (Or.inr (Or.inr (by omega))) (r3 h g)⟩
  intro k high below
  by_cases ternary : HeightThreeTernaryTrade.Bought (244+288*k)
  · exact HeightThreeTernaryTrade.bought inv ternary below
  by_cases pay : Covered (244+288*k)
  · obtain ⟨i,t,eq⟩:=pay
    rw [←eq] at below ⊢
    exact MixedPhaseSixPurchase.family_original inv i t below
  exact discharge (Or.inl (by omega)) (fun no => r1 k high no ternary pay) below

/-- Two table rows agree with the earlier reported original-parent
classes, and fifteen lie outside those two classes. -/
theorem fresh_count :
    ((Finset.univ : Finset (Fin 17)).filter
      (fun i => (6+9*(MixedPhaseSixContacts.cell i).seed)%180224≠34 ∧
        (6+9*(MixedPhaseSixContacts.cell i).seed)%180224≠169835)).card=15 := by
  decide +kernel

#print axioms subset_discounted_bundle
#print axioms fresh_count
#print axioms previously_open
#print axioms cofinal
#print axioms criterion
end CollatzConjecture.MixedPhaseSixCriterion
