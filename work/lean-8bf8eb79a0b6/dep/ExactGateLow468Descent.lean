import Collatz.Community.Ledger.ExactGateLowCylinders483

/-!
# The whole 468-bit cylinders on rows 303 and 314, by one ninefold descent

For `w%9=1` let `B=2^468*w-D` with `D=D303` (row 303) or `D=D314` (row 314)
(`ExactGateLowCylindersOrbit`).  One endpoint is paid at its continuous price after 347
steps, as in `ExactGateLowCylinders` (@kelvinleung).  The other endpoint, after 461 steps,
equals `T^[2] (9*n-1)` for the smaller unit `n=2^9*3^k*w-197` (`k=232`, resp. `233`),
which is cheaper than `B` and whose 9-step image `3^(k+4)*w-31` is paid by the wallet.
So `P B ↔ P (9*B-1)` under `TriplingAgreementBelowWith W P B`.

Since `input D 483 z = input D 468 (2^15*z)` and `(2^15*z)%9=1` for `z%9=8`, this pays the
483-bit lift (`ExactGateLowCylinders483`) for every cofactor `z`, odd and even.
Route and exact replay: @mali's note n-52e730dfe8 (verify.py).
-/

namespace CollatzConjecture.ExactGateLow468Descent
open Function TriplingNineStackedThree ExactGateLowCylindersOrbit
open EvenCoverActualParent (W cost multiplier cap wallet)
open MixedThreeHelperRank (R Discount)
open private affineHead from Collatz.Community.Ledger.MixedHeightThreeRank
open private lowAt highAt from Collatz.Community.Ledger.ExactGateLowCylindersOrbit
open private no303_high paid_false314 price303 price314 unchanged_on from
  Collatz.Community.Ledger.ExactGateLowCylinders

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

local notation "fee" => CommonRankParentTail.budget/152

/-! ## Residues -/

private theorem phase468 {d w b : ℕ} (res : w%9=1) (small : d ≤ 2^468)
    (head : (2^468-d)%1152=b) : input d 468 w%1152=b := by
  have f : w=1+9*(w/9) := by omega
  have e : input d 468 w=(2^468-d)+(2^468*9)*(w/9) := by
    unfold input
    conv_lhs => rw [f,Nat.mul_add,←Nat.mul_assoc]
    omega
  rw [e,Nat.add_mod,Nat.mul_mod,head,
    show (2:ℕ)^468*9%1152=0 by decide +kernel]
  have hb : b < 1152 := head ▸ Nat.mod_lt _ (by decide)
  simp [Nat.mod_eq_of_lt hb]

theorem row303_468 {w : ℕ} (r : w%9=1) : input D303 468 w%1152=91 :=
  phase468 r (by decide +kernel) (by decide +kernel)

theorem row314_468 {w : ℕ} (r : w%9=1) : input D314 468 w%1152=82 :=
  phase468 r (by decide +kernel) (by decide +kernel)

theorem price303_468 {w : ℕ} (r : w%9=1) : W (input D303 468 w)=81000*input D303 468 w :=
  price303 (row303_468 r)

theorem price314_468 {w : ℕ} (r : w%9=1) : W (input D314 468 w)=243000*input D314 468 w :=
  price314 (row314_468 r)

theorem open303_468 {w : ℕ} (r : w%9=1) :
    ∃ i, input D303 468 w=91+144*i ∧ ¬2^23 ∣ 272+432*i := by
  have row:=row303_468 r
  let i:=input D303 468 w/144
  have form : input D303 468 w=91+144*i := by unfold i;omega
  refine ⟨i,form,fun bad => no303_high row ?_⟩
  convert bad using 1
  omega

theorem open314_468 {w : ℕ} (r : w%9=1) :
    ∃ h, input D314 468 w=82+288*h ∧
      ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
        ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) := by
  have row:=row314_468 r
  let h:=input D314 468 w/288
  refine ⟨h,by unfold h;omega,paid_false314 ?_⟩
  unfold h
  omega

/-! ## Arithmetic helpers (plain variables only) -/

private theorem continuous468 {G d m s tariff w : ℕ} (pos : 0 < w) (positive : m<s)
    (price : W (G*w-d)=tariff*(G*w-d))
    (margin : fee*s+tariff*d ≤ tariff*G) :
    0 < s*w-m ∧ fee*(s*w-m) ≤ W (G*w-d) := by
  have zp := Nat.le_mul_of_pos_right s pos
  have gain := Nat.mul_le_mul_right w margin
  rw [Nat.add_mul,Nat.mul_assoc fee,Nat.mul_assoc tariff G] at gain
  have large : tariff*d ≤ (tariff*d)*w := Nat.le_mul_of_pos_right _ pos
  have cash : fee*(s*w-m) ≤ fee*(s*w) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h : fee*(s*w-m)+tariff*d ≤ tariff*(G*w) := by omega
  refine ⟨by omega,?_⟩
  rw [price,Nat.mul_sub tariff (G*w) d]
  exact Nat.le_sub_of_add_le h

private theorem cheaper468 {A K t G D w X : ℕ} (hX : X=K*w) (pos : 0 < w) (pA : 0 < A)
    (hk : 197 ≤ X) (margin : A*K+t*D ≤ t*G) : A*(X-197) < t*(G*w-D) := by
  subst hX
  have gain := Nat.mul_le_mul_right w margin
  rw [Nat.add_mul,Nat.mul_assoc A,Nat.mul_assoc t G] at gain
  have large : t*D ≤ (t*D)*w := Nat.le_mul_of_pos_right _ pos
  have q : 0 < A*197 := by positivity
  have qq : A*197 ≤ A*(K*w) := Nat.mul_le_mul_left _ hk
  rw [Nat.mul_sub A,Nat.mul_sub t]
  omega

private theorem step_even {x : ℕ} (h : Even x) : shortcutStep x=x/2 := by
  show (if Even x then x/2 else (3*x+1)/2)=x/2
  rw [if_pos h]

private theorem step_odd {x : ℕ} (h : Odd x) : shortcutStep x=(3*x+1)/2 := by
  show (if Even x then x/2 else (3*x+1)/2)=(3*x+1)/2
  rw [if_neg (Nat.not_even_iff_odd.mpr h)]

private theorem twoSteps {u : ℕ} (big : 444 ≤ u) :
    shortcutStep^[2] (4*u-1774)=3*u-1330 := by
  show shortcutStep (shortcutStep (4*u-1774))=3*u-1330
  have h1 : shortcutStep (4*u-1774)=2*u-887 := by
    have ev : Even (4*u-1774) := ⟨2*u-887,by omega⟩
    rw [step_even ev]
    omega
  have h2 : shortcutStep (2*u-887)=3*u-1330 := by
    have od : Odd (2*u-887) := ⟨u-444,by omega⟩
    rw [step_odd od]
    omega
  rw [h1,h2]

private theorem iterIff {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

/-- A continuous price `fee*x ≤ W B` buys the wallet label of `x`
(the cash step of `ExactEvenGateCriterion.of_receipts`). -/
private theorem walletLabel {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {B x : ℕ}
    (below : TriplingAgreementBelowWith W P B) (pos : 0<x) (h : fee*x ≤ W B) : P x ↔ P 1 := by
  have strict:=Nat.mul_lt_mul_of_pos_left (ExactEvenGatePrice.maximum pos).1
    (by decide +kernel : 0<ExactEvenGatePrice.rate)
  rw [←Nat.mul_assoc,show ExactEvenGatePrice.rate*196609=CommonRankParentTail.budget/152 by
    decide +kernel] at strict
  exact wallet inv below pos ((ExactEvenGatePrice.exact pos).mpr (strict.trans_le h))

/-- The ninefold descent: the endpoint `3*(2^7*(9*v))-1330` is `T^[2] (9*n-1)` for the
unit `n=2^9*v-197`, which lies below `B`; its 9-step image `81*v-31` is paid. -/
private theorem ninefold {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {B v : ℕ}
    (below : TriplingAgreementBelowWith W P B) (vpos : 0 < v) (v9 : v%9=0)
    (cheap : W (2^9*v-197) < W B) (cash : fee*(81*v-31) ≤ W B) :
    P (3*(2^7*(9*v))-1330) ↔ P 1 := by
  have big : 444 ≤ 2^7*(9*v) := by omega
  have e : 9*(2^9*v-197)-1=4*(2^7*(9*v))-1774 := by omega
  have npos : 0 < 2^9*v-197 := by omega
  have nunit : (2^9*v-197)%9=1 := by omega
  have pair : P (2^9*v-197) ↔ P (9*(2^9*v-197)-1) := below _ npos nunit cheap
  have up : P (9*(2^9*v-197)-1) ↔ P (3*(2^7*(9*v))-1330) := by
    rw [iterIff inv 2 (9*(2^9*v-197)-1),e,twoSteps big]
  have nine : shortcutStep^[9] (2^9*v-197)=81*v-31 :=
    affineHead (j:=9) (c:=197) (p:=81) (m:=31) vpos (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  have tail : P (2^9*v-197) ↔ P 1 := by
    refine (iterIff inv 9 _).trans ?_
    rw [nine]
    exact walletLabel inv below (by omega) cash
  exact up.symm.trans (pair.symm.trans tail)

/-! ## Row 303 -/

theorem pay303_468 {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {w : ℕ} (res : w%9=1)
    (below : TriplingAgreementBelowWith W P (input D303 468 w)) :
    P (input D303 468 w) ↔ P (9*input D303 468 w-1) := by
  have pos : 0 < w := by omega
  have price := price303_468 res
  have lo : P (input D303 468 w) ↔ P 1 := by
    have h := lowAt (j:=347) (a:=468) (d:=D303) (v:=w) (p:=3^160) (m:=44)
      (by decide) (by decide +kernel) pos (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have e : shortcutStep^[347] (input D303 468 w)=3^160*2^121*w-44 := by
      rw [h]
      apply congrArg (fun n : ℕ => n-44)
      change 3^160*(2^121*w)=3^160*2^121*w
      exact (Nat.mul_assoc ..).symm
    obtain ⟨xp,xc⟩ := continuous468 (G:=2^468) (d:=D303) (s:=3^160*2^121) (m:=44)
      (tariff:=81000) pos (by decide +kernel) price (by decide +kernel)
    refine (iterIff inv 347 _).trans ?_
    rw [e]
    exact walletLabel inv below xp xc
  have hi : P (9*input D303 468 w-1) ↔ P 1 := by
    have h := highAt (j:=461) (a:=468) (d:=D303) (v:=w) (p:=3^233) (m:=1330)
      (by decide) (by decide +kernel) pos (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have e : shortcutStep^[461] (9*input D303 468 w-1)=3*(2^7*(9*(3^232*w)))-1330 := by
      rw [h]
      apply congrArg (fun n : ℕ => n-1330)
      change 3^233*(2^7*(9*w))=3*(2^7*(9*(3^232*w)))
      ring
    have v9 : (3^232*w)%9=0 := by
      rw [show (3:ℕ)^232*w=9*(3^230*w) by ring]
      exact Nat.mul_mod_right 9 _
    have cheap : W (2^9*(3^232*w)-197) < W (input D303 468 w) := by
      refine (cap _).trans_lt ?_
      rw [price]
      exact cheaper468 (K:=2^9*3^232) (Nat.mul_assoc ..).symm pos (by decide +kernel)
        (by have : 1 ≤ 3^232*w := Nat.one_le_iff_ne_zero.mpr (by positivity)
            omega)
        (by decide +kernel)
    have cash : fee*(81*(3^232*w)-31) ≤ W (input D303 468 w) := by
      have c := (continuous468 (G:=2^468) (d:=D303) (s:=81*3^232) (m:=31)
        (tariff:=81000) pos (by decide +kernel) price (by decide +kernel)).2
      rwa [Nat.mul_assoc 81] at c
    refine (iterIff inv 461 _).trans ?_
    rw [e]
    exact ninefold inv below (by positivity) v9 cheap cash
  exact lo.trans hi.symm

/-! ## Row 314 -/

theorem pay314_468 {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {w : ℕ} (res : w%9=1)
    (below : TriplingAgreementBelowWith W P (input D314 468 w)) :
    P (input D314 468 w) ↔ P (9*input D314 468 w-1) := by
  have pos : 0 < w := by omega
  have price := price314_468 res
  have lo : P (input D314 468 w) ↔ P 1 := by
    have h := lowAt (j:=461) (a:=468) (d:=D314) (v:=w) (p:=3^236) (m:=1330)
      (by decide) (by decide +kernel) pos (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have e : shortcutStep^[461] (input D314 468 w)=3*(2^7*(9*(3^233*w)))-1330 := by
      rw [h]
      apply congrArg (fun n : ℕ => n-1330)
      change 3^236*(2^7*w)=3*(2^7*(9*(3^233*w)))
      ring
    have v9 : (3^233*w)%9=0 := by
      rw [show (3:ℕ)^233*w=9*(3^231*w) by ring]
      exact Nat.mul_mod_right 9 _
    have cheap : W (2^9*(3^233*w)-197) < W (input D314 468 w) := by
      refine (cap _).trans_lt ?_
      rw [price]
      exact cheaper468 (K:=2^9*3^233) (Nat.mul_assoc ..).symm pos (by decide +kernel)
        (by have : 1 ≤ 3^233*w := Nat.one_le_iff_ne_zero.mpr (by positivity)
            omega)
        (by decide +kernel)
    have cash : fee*(81*(3^233*w)-31) ≤ W (input D314 468 w) := by
      have c := (continuous468 (G:=2^468) (d:=D314) (s:=81*3^233) (m:=31)
        (tariff:=243000) pos (by decide +kernel) price (by decide +kernel)).2
      rwa [Nat.mul_assoc 81] at c
    refine (iterIff inv 461 _).trans ?_
    rw [e]
    exact ninefold inv below (by positivity) v9 cheap cash
  have hi : P (9*input D314 468 w-1) ↔ P 1 := by
    have h := highAt (j:=347) (a:=468) (d:=D314) (v:=w) (p:=3^159) (m:=44)
      (by decide) (by decide +kernel) pos (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have e : shortcutStep^[347] (9*input D314 468 w-1)=3^159*2^121*9*w-44 := by
      rw [h]
      apply congrArg (fun n : ℕ => n-44)
      change 3^159*(2^121*(9*w))=3^159*2^121*9*w
      ring
    obtain ⟨xp,xc⟩ := continuous468 (G:=2^468) (d:=D314) (s:=3^159*2^121*9) (m:=44)
      (tariff:=243000) pos (by decide +kernel) price (by decide +kernel)
    refine (iterIff inv 347 _).trans ?_
    rw [e]
    exact walletLabel inv below xp xc
  exact lo.trans hi.symm

/-! ## At the accepted common successor rank `R` -/

theorem pay303_468R {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {w : ℕ} (res : w%9=1)
    (below : TriplingAgreementBelowWith R P (input D303 468 w)) :
    P (input D303 468 w) ↔ P (9*input D303 468 w-1) :=
  pay303_468 inv res
    (MixedThreeHelperRank.below_at_unchanged (unchanged_on (Or.inl (row303_468 res))) below)

theorem pay314_468R {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {w : ℕ} (res : w%9=1)
    (below : TriplingAgreementBelowWith R P (input D314 468 w)) :
    P (input D314 468 w) ↔ P (9*input D314 468 w-1) :=
  pay314_468 inv res
    (MixedThreeHelperRank.below_at_unchanged (unchanged_on (Or.inr (row314_468 res))) below)

/-! ## Every cofactor of the 483-bit lift -/

theorem lift468 (d z : ℕ) : input d 483 z=input d 468 (2^15*z) := by
  unfold input
  rw [←Nat.mul_assoc,show (2:ℕ)^468*2^15=2^483 by norm_num]

theorem unit15 {z : ℕ} (r : z%9=8) : (2^15*z)%9=1 := by
  rw [show (2:ℕ)^15=32768 by norm_num]
  omega

theorem pay303_483 {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (res : z%9=8)
    (below : TriplingAgreementBelowWith W P (ExactGateLowCylinders483.lift303 z)) :
    P (ExactGateLowCylinders483.lift303 z) ↔ P (9*ExactGateLowCylinders483.lift303 z-1) := by
  have e : ExactGateLowCylinders483.lift303 z=input D303 468 (2^15*z) := lift468 D303 z
  rw [e] at below ⊢
  exact pay303_468 inv (unit15 res) below

theorem pay314_483 {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (res : z%9=8)
    (below : TriplingAgreementBelowWith W P (ExactGateLowCylinders483.lift314 z)) :
    P (ExactGateLowCylinders483.lift314 z) ↔ P (9*ExactGateLowCylinders483.lift314 z-1) := by
  have e : ExactGateLowCylinders483.lift314 z=input D314 468 (2^15*z) := lift468 D314 z
  rw [e] at below ⊢
  exact pay314_468 inv (unit15 res) below

theorem pay303_483R {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (res : z%9=8)
    (below : TriplingAgreementBelowWith R P (ExactGateLowCylinders483.lift303 z)) :
    P (ExactGateLowCylinders483.lift303 z) ↔ P (9*ExactGateLowCylinders483.lift303 z-1) := by
  have e : ExactGateLowCylinders483.lift303 z=input D303 468 (2^15*z) := lift468 D303 z
  rw [e] at below ⊢
  exact pay303_468R inv (unit15 res) below

theorem pay314_483R {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (res : z%9=8)
    (below : TriplingAgreementBelowWith R P (ExactGateLowCylinders483.lift314 z)) :
    P (ExactGateLowCylinders483.lift314 z) ↔ P (9*ExactGateLowCylinders483.lift314 z-1) := by
  have e : ExactGateLowCylinders483.lift314 z=input D314 468 (2^15*z) := lift468 D314 z
  rw [e] at below ⊢
  exact pay314_468R inv (unit15 res) below

#print axioms pay303_468
#print axioms pay314_468
#print axioms pay303_468R
#print axioms pay314_468R
#print axioms pay303_483
#print axioms pay314_483
#print axioms pay303_483R
#print axioms pay314_483R
end CollatzConjecture.ExactGateLow468Descent
