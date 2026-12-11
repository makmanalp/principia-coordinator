import Collatz.Community.Ledger.ExactGateLowCylinders

/-!
# Three quarters of the odd 483-bit lift of the exact-gate low cylinders

Extends `ExactGateLowCylinders` (by @kelvinleung) from `2^484*z-D` with `z%9=4` to the
483-bit parent domain `B=2^483*z-D` with `z%9=8`.  The even half `z=2*w` is exactly the old
484-bit cylinder (`even_half303`, `even_half314`).  On the odd half we pay these classes:

* row 303 (`D303`), clocks `(347,485)` for `z%4=1`, `(347,487)` for `z%16=3`,
  `(347,488)` for `z%64∈{7,27,39,59}`;
* row 314 (`D314`), clocks `(485,347)` for `z%4=3`, `(487,347)` for `z%16=1`,
  `(488,347)` for `z%64∈{9,13,41,45}`.

Each long clock is a uniform 483-step head followed by 2, 4 or 5 steps that are affine on
each class `z=z0+576*n` (`shortcutIterate_add_pow`); the 24 representatives `z0<576` per row
carry exact receipts for base and slope.  Remaining odd classes (mod 64):
row 303: `11,15,23,31,43,47,55,63`; row 314: `5,21,25,29,37,53,57,61`.
-/

namespace CollatzConjecture.ExactGateLowCylinders483
open Function TriplingNineStackedThree ExactGateLowCylindersOrbit
open EvenCoverActualParent (W cost)
open MixedThreeHelperRank (R Discount)
open private lowAt highAt from Collatz.Community.Ledger.ExactGateLowCylindersOrbit
open private price303 price314 unchanged_on from Collatz.Community.Ledger.ExactGateLowCylinders

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
set_option synthInstance.maxSize 4096

local notation "fee" => CommonRankParentTail.budget/152

def lift303 (z : ℕ) := input D303 483 z
def lift314 (z : ℕ) := input D314 483 z

/-- Paid odd classes on row 303. -/
def Odd303 (z : ℕ) : Prop := z%4=1 ∨ z%16=3 ∨ z%64=7 ∨ z%64=27 ∨ z%64=39 ∨ z%64=59
/-- Paid odd classes on row 314. -/
def Odd314 (z : ℕ) : Prop := z%4=3 ∨ z%16=1 ∨ z%64=9 ∨ z%64=13 ∨ z%64=41 ∨ z%64=45

/-- The old 484-bit cylinder is the even-`z` half of the 483-bit parent. -/
theorem even_half303 (w : ℕ) : lift303 (2*w)=cylinder303 w := by
  unfold lift303 cylinder303 input
  rw [show (2:ℕ)^484*w=2^483*(2*w) by ring]

theorem even_half314 (w : ℕ) : lift314 (2*w)=cylinder314 w := by
  unfold lift314 cylinder314 input
  rw [show (2:ℕ)^484*w=2^483*(2*w) by ring]

theorem even_class {z : ℕ} : (z%9=8 ∧ z%2=0) ↔ ∃ w, z=2*w ∧ w%9=4 := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨z/2,by omega,by omega⟩
  · rintro ⟨w,rfl,h⟩
    omega

private theorem phase483 {d z b : ℕ} (res : z%9=8) (small : d ≤ 2^483*8)
    (head : (2^483*8-d)%1152=b) : input d 483 z%1152=b := by
  have f : z=8+9*(z/9) := by omega
  have e : input d 483 z=(2^483*8-d)+(2^483*9)*(z/9) := by
    unfold input
    conv_lhs => rw [f,Nat.mul_add,←Nat.mul_assoc]
    omega
  rw [e,Nat.add_mod,Nat.mul_mod,head,
    show (2:ℕ)^483*9%1152=0 by decide +kernel]
  have hb : b < 1152 := head ▸ Nat.mod_lt _ (by decide)
  simp [Nat.mod_eq_of_lt hb]

theorem row303 {z : ℕ} (r : z%9=8) : lift303 z%1152=91 :=
  phase483 r (by decide +kernel) (by decide +kernel)

theorem row314 {z : ℕ} (r : z%9=8) : lift314 z%1152=82 :=
  phase483 r (by decide +kernel) (by decide +kernel)

theorem price_lift303 {z : ℕ} (r : z%9=8) : W (lift303 z)=81000*lift303 z :=
  price303 (row303 r)

theorem price_lift314 {z : ℕ} (r : z%9=8) : W (lift314 z)=243000*lift314 z :=
  price314 (row314 r)

/-! ## Uniform clocks -/

theorem short303 {z : ℕ} (pos : 0 < z) :
    shortcutStep^[347] (lift303 z)=3^160*2^136*z-44 := by
  have h := lowAt (j:=347) (a:=483) (d:=D303) (v:=z) (p:=3^160) (m:=44)
    (by decide) (by decide +kernel) pos (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [lift303,h]
  apply congrArg (fun n : ℕ => n-44)
  change 3^160*(2^136*z)=3^160*2^136*z
  exact (Nat.mul_assoc ..).symm

theorem short314 {z : ℕ} (pos : 0 < z) :
    shortcutStep^[347] (9*lift314 z-1)=9*3^159*2^136*z-44 := by
  have h := highAt (j:=347) (a:=483) (d:=D314) (v:=z) (p:=3^159) (m:=44)
    (by decide) (by decide +kernel) pos (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [lift314,h]
  apply congrArg (fun n : ℕ => n-44)
  change 3^159*(2^136*(9*z))=9*3^159*2^136*z
  ring

theorem head303 {z : ℕ} (pos : 0 < z) :
    shortcutStep^[483] (9*lift303 z-1)=3^244*(9*z)-56 := by
  have h := highAt (j:=483) (a:=483) (d:=D303) (v:=z) (p:=3^244) (m:=56)
    (by decide) (by decide +kernel) pos (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [lift303,Nat.sub_self,pow_zero,one_mul] using h

theorem head314 {z : ℕ} (pos : 0 < z) :
    shortcutStep^[483] (lift314 z)=3^247*z-56 := by
  have h := lowAt (j:=483) (a:=483) (d:=D314) (v:=z) (p:=3^247) (m:=56)
    (by decide) (by decide +kernel) pos (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [lift314,Nat.sub_self,pow_zero,one_mul] using h

/-! ## Arithmetic helpers (plain variables only) -/

private theorem continuous483 {d m s tariff z : ℕ} (pos : 0 < z) (positive : m<s)
    (price : W (input d 483 z)=tariff*input d 483 z)
    (margin : fee*s+tariff*d ≤ tariff*2^483) :
    0 < s*z-m ∧ fee*(s*z-m) ≤ W (input d 483 z) := by
  have zp := Nat.le_mul_of_pos_right s pos
  have gain := Nat.mul_le_mul_right z margin
  rw [Nat.add_mul,Nat.mul_assoc fee,Nat.mul_assoc tariff (2^483)] at gain
  have large : tariff*d ≤ (tariff*d)*z := Nat.le_mul_of_pos_right _ pos
  have cash : fee*(s*z-m) ≤ fee*(s*z) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h : fee*(s*z-m)+tariff*d ≤ tariff*(2^483*z) := by omega
  refine ⟨by omega,?_⟩
  rw [price]
  change fee*(s*z-m) ≤ tariff*(2^483*z-d)
  rw [Nat.mul_sub tariff (2^483*z) d]
  exact Nat.le_sub_of_add_le h

private theorem shift {P M z0 n e q : ℕ} (hq : 2^e*q=576) (hm : M ≤ P*z0) :
    P*(z0+576*n)-M=(P*z0-M)+2^e*(P*q*n) := by
  have h : P*(z0+576*n)=P*z0+2^e*(P*q*n) := by rw [←hq];ring
  omega

private theorem sub_shift {K z0 n d : ℕ} (hd : d ≤ K*z0) :
    K*(z0+576*n)-d=(K*z0-d)+(K*576)*n := by
  have h : K*(z0+576*n)=K*z0+(K*576)*n := by ring
  omega

private theorem bound {f c s1 pq n t B0 Y : ℕ} (hc : f*c ≤ t*B0) (hs : f*(s1*pq) ≤ t*Y) :
    f*(c+s1*(pq*n)) ≤ t*(B0+Y*n) := by
  have hn := Nat.mul_le_mul_right n hs
  calc f*(c+s1*(pq*n)) = f*c+(f*(s1*pq))*n := by ring
    _ ≤ t*B0+(t*Y)*n := Nat.add_le_add hc hn
    _ = t*(B0+Y*n) := by ring

private theorem lift303_shift {z0 n : ℕ} (hd : D303 ≤ 2^483*z0) :
    lift303 (z0+576*n)=(2^483*z0-D303)+(2^483*576)*n := by
  unfold lift303 input
  exact sub_shift hd

private theorem lift314_shift {z0 n : ℕ} (hd : D314 ≤ 2^483*z0) :
    lift314 (z0+576*n)=(2^483*z0-D314)+(2^483*576)*n := by
  unfold lift314 input
  exact sub_shift hd

/-! ## One residue family `z=z0+576*n` -/

private theorem long303 {z0 e q n : ℕ} (hq : 2^e*q=576) (h9 : z0%9=8)
    (hd : D303 ≤ 2^483*z0) (hm : 56 ≤ 3^244*9*z0)
    (pos : 0 < shortcutStep^[e] (3^244*9*z0-56))
    (hc : fee*shortcutStep^[e] (3^244*9*z0-56) ≤ 81000*(2^483*z0-D303))
    (hs : fee*(shortcutSlope e (3^244*9*z0-56)*(3^244*9*q)) ≤ 81000*(2^483*576)) :
    0 < shortcutStep^[e+483] (9*lift303 (z0+576*n)-1) ∧
    fee*shortcutStep^[e+483] (9*lift303 (z0+576*n)-1) ≤ W (lift303 (z0+576*n)) := by
  have zpos : 0 < z0+576*n := by omega
  have res : (z0+576*n)%9=8 := by omega
  rw [Function.iterate_add_apply,head303 zpos,
    show 3^244*(9*(z0+576*n))=3^244*9*(z0+576*n) by ring,
    shift (P:=3^244*9) hq hm,shortcutIterate_add_pow,
    price_lift303 res,lift303_shift hd]
  exact ⟨Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),bound hc hs⟩

private theorem long314 {z0 e q n : ℕ} (hq : 2^e*q=576) (h9 : z0%9=8)
    (hd : D314 ≤ 2^483*z0) (hm : 56 ≤ 3^247*z0)
    (pos : 0 < shortcutStep^[e] (3^247*z0-56))
    (hc : fee*shortcutStep^[e] (3^247*z0-56) ≤ 243000*(2^483*z0-D314))
    (hs : fee*(shortcutSlope e (3^247*z0-56)*(3^247*q)) ≤ 243000*(2^483*576)) :
    0 < shortcutStep^[e+483] (lift314 (z0+576*n)) ∧
    fee*shortcutStep^[e+483] (lift314 (z0+576*n)) ≤ W (lift314 (z0+576*n)) := by
  have zpos : 0 < z0+576*n := by omega
  have res : (z0+576*n)%9=8 := by omega
  rw [Function.iterate_add_apply,head314 zpos,
    shift (P:=3^247) hq hm,shortcutIterate_add_pow,
    price_lift314 res,lift314_shift hd]
  exact ⟨Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),bound hc hs⟩

private theorem left303 {z : ℕ} (res : z%9=8) :
    0 < shortcutStep^[347] (lift303 z) ∧
    fee*shortcutStep^[347] (lift303 z) ≤ W (lift303 z) := by
  have pos : 0 < z := by omega
  rw [short303 pos]
  exact continuous483 (s:=3^160*2^136) pos (by decide +kernel)
    (price_lift303 res) (by decide +kernel)

private theorem right314 {z : ℕ} (res : z%9=8) :
    0 < shortcutStep^[347] (9*lift314 z-1) ∧
    fee*shortcutStep^[347] (9*lift314 z-1) ≤ W (lift314 z) := by
  have pos : 0 < z := by omega
  rw [short314 pos]
  exact continuous483 (s:=9*3^159*2^136) pos (by decide +kernel)
    (price_lift314 res) (by decide +kernel)

private theorem fam303 {z0 e q : ℕ} (n : ℕ)
    (ok : e ≤ 5 ∧ 2^e*q=576 ∧ z0%9=8 ∧ D303 ≤ 2^483*z0 ∧ 56 ≤ 3^244*9*z0 ∧
      0 < shortcutStep^[e] (3^244*9*z0-56) ∧
      fee*shortcutStep^[e] (3^244*9*z0-56) ≤ 81000*(2^483*z0-D303) ∧
      fee*(shortcutSlope e (3^244*9*z0-56)*(3^244*9*q)) ≤ 81000*(2^483*576)):
    ExactEvenGateCriterion.accepts (lift303 (z0+576*n))=true := by
  obtain ⟨he,hq,h9,hd,hm,pos,hc,hs⟩ := ok
  exact ExactEvenGateCriterion.of_receipts (i:=347) (j:=e+483) (by omega) (by omega)
    (left303 (by omega)) (long303 hq h9 hd hm pos hc hs)

private theorem fam314 {z0 e q : ℕ} (n : ℕ)
    (ok : e ≤ 5 ∧ 2^e*q=576 ∧ z0%9=8 ∧ D314 ≤ 2^483*z0 ∧ 56 ≤ 3^247*z0 ∧
      0 < shortcutStep^[e] (3^247*z0-56) ∧
      fee*shortcutStep^[e] (3^247*z0-56) ≤ 243000*(2^483*z0-D314) ∧
      fee*(shortcutSlope e (3^247*z0-56)*(3^247*q)) ≤ 243000*(2^483*576)):
    ExactEvenGateCriterion.accepts (lift314 (z0+576*n))=true := by
  obtain ⟨he,hq,h9,hd,hm,pos,hc,hs⟩ := ok
  exact ExactEvenGateCriterion.of_receipts (i:=e+483) (j:=347) (by omega) (by omega)
    (long314 hq h9 hd hm pos hc hs) (right314 (by omega))

private theorem of_class303 {z z0 : ℕ} (h : z%576=z0)
    (fam : ∀ n, ExactEvenGateCriterion.accepts (lift303 (z0+576*n))=true) :
    ExactEvenGateCriterion.accepts (lift303 z)=true := by
  have hf := fam (z/576)
  rwa [show z0+576*(z/576)=z by omega] at hf

private theorem of_class314 {z z0 : ℕ} (h : z%576=z0)
    (fam : ∀ n, ExactEvenGateCriterion.accepts (lift314 (z0+576*n))=true) :
    ExactEvenGateCriterion.accepts (lift314 z)=true := by
  have hf := fam (z/576)
  rwa [show z0+576*(z/576)=z by omega] at hf

/-! ## The whole positive cylinders -/

/-- CRT representatives `z0<576` of the paid classes on row 303. -/
def reps303 : List ℕ := [17,35,53,71,89,125,161,179,197,233,251,269,305,323,341,359,377,413,449,467,485,521,539,557]

theorem full303_odd {z : ℕ} (res : z%9=8) (cls : Odd303 z) :
    ExactEvenGateCriterion.accepts (lift303 z)=true := by
  have key : ∀ r, r < 576 → r%9=8 → Odd303 r → r ∈ reps303 := by
    unfold Odd303; decide +kernel
  have c' : Odd303 (z%576) := by unfold Odd303 at cls ⊢; omega
  have hm := key _ (Nat.mod_lt _ (by norm_num)) (by omega) c'
  simp only [reps303,List.mem_cons,List.mem_singleton] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals first
    | exact of_class303 h fun n => fam303 (e:=2) (q:=144) n (by decide +kernel)
    | exact of_class303 h fun n => fam303 (e:=4) (q:=36) n (by decide +kernel)
    | exact of_class303 h fun n => fam303 (e:=5) (q:=18) n (by decide +kernel)
    | simp at h

/-- CRT representatives `z0<576` of the paid classes on row 314. -/
def reps314 : List ℕ := [17,35,71,107,143,161,179,215,233,251,269,287,305,323,359,395,431,449,467,503,521,539,557,575]

theorem full314_odd {z : ℕ} (res : z%9=8) (cls : Odd314 z) :
    ExactEvenGateCriterion.accepts (lift314 z)=true := by
  have key : ∀ r, r < 576 → r%9=8 → Odd314 r → r ∈ reps314 := by
    unfold Odd314; decide +kernel
  have c' : Odd314 (z%576) := by unfold Odd314 at cls ⊢; omega
  have hm := key _ (Nat.mod_lt _ (by norm_num)) (by omega) c'
  simp only [reps314,List.mem_cons,List.mem_singleton] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals first
    | exact of_class314 h fun n => fam314 (e:=2) (q:=144) n (by decide +kernel)
    | exact of_class314 h fun n => fam314 (e:=4) (q:=36) n (by decide +kernel)
    | exact of_class314 h fun n => fam314 (e:=5) (q:=18) n (by decide +kernel)
    | simp at h

/-- Together with the even half, seven eighths of the 483-bit parent on row 303. -/
theorem seven_eighths303 {z : ℕ} (res : z%9=8) (cls : z%2=0 ∨ Odd303 z) :
    ExactEvenGateCriterion.accepts (lift303 z)=true := by
  rcases cls with ev|od
  · obtain ⟨w,rfl,hw⟩ := even_class.mp ⟨res,ev⟩
    rw [even_half303]
    exact ExactGateLowCylinders.full303 hw
  · exact full303_odd res od

theorem seven_eighths314 {z : ℕ} (res : z%9=8) (cls : z%2=0 ∨ Odd314 z) :
    ExactEvenGateCriterion.accepts (lift314 z)=true := by
  rcases cls with ev|od
  · obtain ⟨w,rfl,hw⟩ := even_class.mp ⟨res,ev⟩
    rw [even_half314]
    exact ExactGateLowCylinders.full314 hw
  · exact full314_odd res od

/-- The remaining odd classes are exactly the eight listed ones on each row. -/
theorem remaining303 (z : ℕ) : (z%2=1 ∧ ¬Odd303 z) ↔
    (z%64=11 ∨ z%64=15 ∨ z%64=23 ∨ z%64=31 ∨ z%64=43 ∨ z%64=47 ∨ z%64=55 ∨ z%64=63) := by
  unfold Odd303
  constructor <;> intro h <;> omega

theorem remaining314 (z : ℕ) : (z%2=1 ∧ ¬Odd314 z) ↔
    (z%64=5 ∨ z%64=21 ∨ z%64=25 ∨ z%64=29 ∨ z%64=37 ∨ z%64=53 ∨ z%64=57 ∨ z%64=61) := by
  unfold Odd314
  constructor <;> intro h <;> omega

theorem pay303 {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (res : z%9=8)
    (cls : z%2=0 ∨ Odd303 z) (below : TriplingAgreementBelowWith R P (lift303 z)) :
    P (lift303 z) ↔ P (9*lift303 z-1) := by
  have row:=row303 res
  exact ExactEvenGateCriterion.paid inv (Or.inr (Or.inl (by omega)))
    (MixedThreeHelperRank.below_at_unchanged (unchanged_on (Or.inl row)) below)
    (seven_eighths303 res cls)

theorem pay314 {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (res : z%9=8)
    (cls : z%2=0 ∨ Odd314 z) (below : TriplingAgreementBelowWith R P (lift314 z)) :
    P (lift314 z) ↔ P (9*lift314 z-1) := by
  have row:=row314 res
  exact ExactEvenGateCriterion.paid inv (Or.inr (Or.inr (by omega)))
    (MixedThreeHelperRank.below_at_unchanged (unchanged_on (Or.inr row)) below)
    (seven_eighths314 res cls)

end CollatzConjecture.ExactGateLowCylinders483
