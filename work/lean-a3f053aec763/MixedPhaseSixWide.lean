import Collatz.Community.Ledger.MixedPhaseSixFinal

/-!
# Phase-six one-donor contacts with a wide cofactor

Extends `MixedPhaseSixOrbit`, `MixedPhaseSixContacts` and `MixedPhaseSixFinal`
(cofactor `1`) to every positive cofactor `u ≡ 1 mod 9*2^17`:
`B = 2^a*u-12`, donor `D = 2^a*u-21`, `a = exponent (sourceParameter i t)`.

* `family` / `family_original`: `P B ↔ P (9*B-1)` from agreement below `B`
  at the discounted rank `R` (resp. the original `W`).
* `range_open`: for `2^h < u < 2^(h+1)`, `h = 4g-2`, `g = (a-9)/11`, the source
  passes the 224 physical-row condition, lies outside
  `MixedThreeHelperRank.Bundle`, is not exactly accepted, not ternary-bought,
  and has a nonempty latest independently minimized typed frontier.
* `cofinal`: each of the 17 cells has such sources above every bound.
* `criterion`: the latest criterion with all older payments retained
  (`strengthens`) and every `Wide` source removed.
-/

namespace CollatzConjecture.MixedPhaseSixWide
open Function Finset TriplingNineStackedThree
open EvenCoverActualParent (W)
open MixedThreeHelperRank (R Discount Bundle)
open MixedPhaseSixOrbit (v)
open MixedPhaseSixContacts (exponent sourceParameter cell)
open ExactGateIndependentCriterion (frontier)
open ExactEvenGateCriterion (accepts)
open MixedNamedEvenHelper (c)
open ExactGateLowCylindersOrbit (input)
open TriplingProfile214MersennePurchase (odd_power_mod_four)
open private lowAt highAt from Collatz.Community.Ledger.ExactGateLowCylindersOrbit
open private run minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
open private blocks from Collatz.Community.Ledger.CommonRankMixedCentre
open private short_join label transport from Collatz.Community.Ledger.MixedPhaseSixOrbit
open private valid validation power_mod scaled_shape same_word from Collatz.Community.Ledger.MixedPhaseSixContacts
open private helper_open Paid314 from Collatz.Community.Ledger.MixedHeightThreeRank
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall
open private inside_gate from Collatz.Community.Ledger.ExactGateIndependentCover
open private gate_member expensive from Collatz.Community.Ledger.MixedHeightThreeTypedCriterion
open private named_price from Collatz.Community.Ledger.EightGateOuterPurchase

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

def source (a u : ℕ) := input 12 a u
def donor (a u : ℕ) := input 21 a u

/-! ## Orbit endpoints with cofactor `u` -/

private theorem shift {x a j p : ℕ} (fits : j ≤ a) (pos : 0 < p)
    (head : shortcutStep^[j] x=p*2^(a-j)-1) :
    shortcutStep^[a] x=3^(a-j)*p-1 := by
  calc
    _ = shortcutStep^[(a-j)+j] x :=
      congrArg (fun n : ℕ => shortcutStep^[n] x) (by omega)
    _ = _ := by rw [iterate_add_apply,head,Nat.mul_comm p (2^(a-j)),run _ _ pos]

theorem source_lower {a u : ℕ} (fit : 5 ≤ a) (pu : 0 < u) :
    shortcutStep^[a] (source a u)=3^(a-4)*u-1 := by
  have head := lowAt (j:=5) (a:=a) (d:=12) (v:=u) (p:=3) (m:=1)
    fit (by decide) pu (by decide) (by decide) (by decide)
  have h2 : shortcutStep^[5] (source a u)=(3*u)*2^(a-5)-1 := by
    unfold source
    rw [head]
    congr 1
    ring
  rw [shift fit (by omega) h2,show a-4=a-5+1 by omega,pow_succ]
  congr 1
  ring

theorem donor_upper {a u : ℕ} (fit : 17 ≤ a) (pu : 0 < u) :
    shortcutStep^[a] (9*donor a u-1)=3^(a-9)*u-1 := by
  have head := highAt (j:=17) (a:=a) (d:=21) (v:=u) (p:=3^6) (m:=1)
    fit (by decide +kernel) pu (by decide) (by decide +kernel) (by decide +kernel)
  have start : shortcutStep^[17] (9*donor a u-1)=(3^8*u)*2^(a-17)-1 := by
    unfold donor
    rw [head]
    exact congrArg (fun n : ℕ => n-1) (by ring)
  rw [shift fit (by positivity) start,show a-9=a-17+8 by omega,pow_add]
  exact congrArg (fun n : ℕ => n-1) (by ring)

theorem terminal {a g r u : ℕ} (clock : a=11*g+9+r) (pu : 0 < u) :
    shortcutStep^[11*g+5] (donor a u)=16*(v g r*u)-17 ∧
      shortcutStep^[11*g+9] (9*source a u-1)=27*(v g r*u)-17 := by
  have headL := lowAt (j:=5) (a:=a) (d:=21) (v:=u) (p:=27) (m:=17)
    (by omega) (by decide) pu (by decide) (by decide) (by decide)
  have headU := highAt (j:=9) (a:=a) (d:=12) (v:=u) (p:=81) (m:=17)
    (by omega) (by decide) pu (by decide) (by decide) (by decide)
  have shapeL : 27*(2^(a-5)*u)=2^(11*g)*(16*(2^r*27*u)) := by
    rw [show a-5=11*g+r+4 by omega,pow_add (2:ℕ) (11*g+r) 4,pow_add (2:ℕ) (11*g) r]
    ring
  have shapeU : 81*(2^(a-9)*(9*u))=2^(11*g)*(27*(2^r*27*u)) := by
    rw [show a-9=11*g+r by omega,pow_add]
    ring
  have one : 1 ≤ 2^r*u := Nat.mul_pos (Nat.two_pow_pos _) pu
  have big : 17 ≤ 2^r*27*u := calc
    17 ≤ 27*(2^r*u) := by omega
    _ = 2^r*27*u := by ring
  constructor
  · unfold donor
    rw [iterate_add_apply,headL,shapeL,blocks _ _ (by omega)]
    congr 1
    unfold v
    ring
  · unfold source
    rw [iterate_add_apply,headU,shapeU,blocks _ _ (by omega)]
    congr 1
    unfold v
    ring

private theorem mod_four {e u : ℕ} (odd : e%2=1) (hu : u%4=1) : (3^e*u)%4=3 := by
  rw [Nat.mul_mod,odd_power_mod_four _ odd,hu]

theorem comparison {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a g r u : ℕ} (clock : a=11*g+9+r) (large : 17 ≤ a) (even : a%2=0)
    (pu : 0 < u) (hu : u%4=1)
    (gap : P (3^(a-5)*u-1) ↔ P (3^(a-8)*u-1))
    (tail : P (16*(v g r*u)-17) ↔ P (27*(v g r*u)-17))
    (paid : P (donor a u) ↔ P (9*donor a u-1)) :
    P (source a u) ↔ P (9*source a u-1) := by
  have sourceHit : shortcutStep^[a] (source a u)=3*(3^(a-5)*u)-1 := by
    rw [source_lower (by omega) pu,show a-4=a-5+1 by omega,pow_succ]
    congr 1
    ring
  have left : P (source a u) ↔ P (3*(3^(a-5)*u)-1) := by
    have h := label inv a (source a u)
    rwa [sourceHit] at h
  have low : P (3^(a-5)*u-1) ↔ P (3*(3^(a-5)*u)-1) :=
    transport inv (short_join (mod_four (by omega) hu))
  have high : P (3^(a-9)*u-1) ↔ P (3*(3^(a-9)*u)-1) :=
    transport inv (short_join (mod_four (by omega) hu))
  have hi : P (3^(a-8)*u-1) ↔ P (9*donor a u-1) := by
    rw [show 3^(a-8)*u=3*(3^(a-9)*u) by
      rw [show a-8=a-9+1 by omega,pow_succ]
      ring]
    have l := label inv a (9*donor a u-1)
    rw [donor_upper large pu] at l
    exact high.symm.trans l.symm
  obtain ⟨e1,e2⟩:=terminal clock pu
  have l2 := label inv (11*g+5) (donor a u)
  have r2 := label inv (11*g+9) (9*source a u-1)
  rw [e1] at l2
  rw [e2] at r2
  exact left.trans (low.symm.trans (gap.trans
    (hi.trans (paid.symm.trans (l2.trans (tail.trans r2.symm))))))

/-! ## The landed finite contacts survive `u ≡ 1 mod 2^17` -/

theorem contacts (i : Fin 17) (t u : ℕ) (hu : u%131072=1) :
    let a:=exponent (sourceParameter i t)
    let g:=(a-9)/11
    let r:=(a-9)%11
    let ce:=cell i
    shortcutStep^[ce.mersenneClock] (3^(a-5)*u-1)=shortcutStep^[ce.mersenneClock] (3^(a-8)*u-1) ∧
    shortcutStep^[ce.terminalClock+4] (16*(v g r*u)-17)=shortcutStep^[ce.terminalClock] (27*(v g r*u)-17) := by
  let ce:=cell i
  let A:=exponent (sourceParameter i t)
  let A0:=exponent ce.seed
  let g:=(A-9)/11
  let g0:=(A0-9)/11
  let r:=(A-9)%11
  have certificate : valid ce := validation i
  obtain ⟨rr,rx,ry,xpos,upos,hm,ht,hitM,slopeM,hitT,slopeT⟩ := certificate
  have shiftA : A=A0+9732096*t := by
    dsimp [A,A0,ce,sourceParameter,exponent,MixedPhaseSixContacts.stride]
    ring
  have boundA0 : 9 ≤ A0 := by dsimp [A0,exponent];omega
  have gShift : g=g0+884736*t := by dsimp [g,g0];rw [shiftA];omega
  have rKeep : r=ce.remainder := by
    change (A0-9)%11=ce.remainder at rr
    dsimp [r]
    rw [shiftA]
    omega
  have mx0 : (3:ℕ)^(A-8)%131072=ce.x0 := by
    rw [power_mod,show (A-8)%32768=(A0-8)%32768 by rw [shiftA];omega]
    exact rx
  have my0 : (3:ℕ)^(7*g+3)%131072=ce.y0 := by
    rw [power_mod,show (7*g+3)%32768=(7*g0+3)%32768 by rw [gShift];omega]
    exact ry
  have mx : (3^(A-8)*u)%131072=ce.x0 := by
    rw [Nat.mul_mod,mx0,hu,Nat.mul_one,←mx0,Nat.mod_mod]
  have my : (3^(7*g+3)*u)%131072=ce.y0 := by
    rw [Nat.mul_mod,my0,hu,Nat.mul_one,←my0,Nat.mod_mod]
  let q:=(3^(A-8)*u)/131072
  let w:=(3^(7*g+3)*u)/131072
  have powx : 3^(A-8)*u=ce.x0+2^17*q := by
    have e := Nat.mod_add_div (3^(A-8)*u) 131072
    rw [mx] at e
    exact e.symm
  have powy : 3^(7*g+3)*u=ce.y0+2^17*w := by
    have e := Nat.mod_add_div (3^(7*g+3)*u) 131072
    rw [my] at e
    exact e.symm
  have xm : 3^(A-5)*u=27*(3^(A-8)*u) := by
    rw [show A-5=3+(A-8) by rw [shiftA];omega,pow_add]
    ring
  have vp : v g r*u = 2^r*(3^(7*g+3)*u) := by
    unfold v
    rw [pow_add (3:ℕ) (7*g) 3,pow_mul (3:ℕ) 7 g]
    ring
  change shortcutStep^[ce.mersenneClock] (3^(A-5)*u-1)=shortcutStep^[ce.mersenneClock] (3^(A-8)*u-1) ∧
    shortcutStep^[ce.terminalClock+4] (16*(v g r*u)-17)=shortcutStep^[ce.terminalClock] (27*(v g r*u)-17)
  constructor
  · rw [xm,powx,scaled_shape hm (by omega : 1 ≤ 27*ce.x0),
      show ce.x0+2^17*q-1=1*(ce.x0+2^17*q)-1 by simp,
      scaled_shape hm (by omega : 1 ≤ 1*ce.x0)]
    simpa only [Nat.one_mul] using (same_word (k:=27) (l:=1)
      (u:=2^(17-ce.mersenneClock)*q) hitM (by simpa only [Nat.mul_one] using slopeM))
  · rw [vp,powy,rKeep]
    let rr:=ce.remainder
    let z:=2^rr*ce.y0
    have f : 2^rr*(ce.y0+2^17*w)=z+2^(rr+17)*w := by rw [pow_add];unfold z;ring
    have fl : 16*(z+2^(rr+17)*w)=16*z+2^(rr+17+4)*w := by rw [pow_add];ring
    have hv : 17 ≤ z := upos
    have hct : ce.terminalClock ≤ rr+17 := ht
    have fit : ce.terminalClock+4 ≤ rr+17+4 := by omega
    rw [f,fl,
      show 16*z+2^(rr+17+4)*w-17=1*(16*z+2^(rr+17+4)*w)-17 by simp,
      scaled_shape fit (by omega : 17 ≤ 1*(16*z)),
      scaled_shape hct (by omega : 17 ≤ 27*z),
      show rr+17+4-(ce.terminalClock+4)=rr+17-ce.terminalClock by omega]
    simpa only [Nat.one_mul] using (same_word (k:=1) (l:=27)
      (u:=2^(rr+17-ce.terminalClock)*w) hitT (by simpa only [Nat.mul_one] using slopeT))

/-! ## Prices and the one-donor purchase -/

private theorem dyadic (s : ℕ) : (2:ℕ)^(exponent s)%1152=256 := by
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    rw [show exponent (s+1)=exponent s+54 by unfold exponent;omega,pow_add,Nat.mul_mod,ih]
    decide +kernel

theorem phase (s u : ℕ) (hu : u%9=1) :
    source (exponent s) u%576=244 ∧ donor (exponent s) u%1152=235 := by
  have d := dyadic s
  obtain ⟨m,hm⟩ : ∃ m, (2:ℕ)^(exponent s)=256+1152*m :=
    ⟨(2:ℕ)^(exponent s)/1152,by omega⟩
  obtain ⟨w,hw⟩ : ∃ w, u=1+9*w := ⟨u/9,by omega⟩
  obtain ⟨K,hK⟩ : ∃ K, 2^(exponent s)*u=256+1152*K :=
    ⟨2*w+m+9*m*w,by rw [hm,hw];ring⟩
  unfold source donor input
  constructor <;> omega

theorem price_of_row {B : ℕ} (row : B%576=244) : W B=81000*B := by
  have eq : B=HeightThreeNormalForm.source (B/576) := by
    unfold HeightThreeNormalForm.source
    omega
  rw [eq,HeightThreeNormalForm.price]

private theorem unmodified_of_row {B : ℕ} (row : B%576=244) : ¬Discount B := by
  intro h
  rcases helper_open h.1 with ⟨k,hk,_⟩|⟨k,hk,_⟩ <;> omega

theorem donor_price_of_row {b : ℕ} (row : b%1152=235) : W b=81000*b := by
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
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩;omega)]
  split <;> rw [old] <;> ring

private theorem size16 {a u : ℕ} (big : 4 ≤ a) (pu : 0 < u) : 16 ≤ 2^a*u := calc
  (16:ℕ) = 2^4 := by norm_num
  _ ≤ 2^a := Nat.pow_le_pow_right (by decide) big
  _ ≤ 2^a*u := Nat.le_mul_of_pos_right _ pu

private theorem shape {a u : ℕ} (big : 4 ≤ a) (pu : 0 < u) : source a u+12=2^a*u := by
  have := size16 big pu
  unfold source input
  omega

theorem donor_receipt (s u : ℕ) (pu : 0 < u) (hu : u%9=1) :
    0 < donor (exponent s) u ∧ donor (exponent s) u%9=1 ∧
      W (donor (exponent s) u) < W (source (exponent s) u) := by
  obtain ⟨rs,rd⟩ := phase s u hu
  have big := size16 (a:=exponent s) (u:=u) (by unfold exponent;omega) pu
  have lt : donor (exponent s) u < source (exponent s) u := by
    unfold donor source input
    omega
  refine ⟨by omega,by omega,?_⟩
  rw [donor_price_of_row rd,price_of_row rs]
  exact Nat.mul_lt_mul_of_pos_left lt (by decide)

private theorem of_donor {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i : Fin 17) (t u : ℕ) (pu : 0 < u) (hu : u%1179648=1)
    (paid : P (donor (exponent (sourceParameter i t)) u) ↔
      P (9*donor (exponent (sourceParameter i t)) u-1)) :
    P (source (exponent (sourceParameter i t)) u) ↔
      P (9*source (exponent (sourceParameter i t)) u-1) := by
  let A:=exponent (sourceParameter i t)
  let g:=(A-9)/11
  let r:=(A-9)%11
  have size : 17 ≤ A := by unfold A exponent;omega
  have clock : A=11*g+9+r := by dsimp [g,r];omega
  have even : A%2=0 := by unfold A exponent;omega
  obtain ⟨gap,tail⟩ := contacts i t u (by omega)
  exact comparison inv clock size even pu (by omega) (transport inv gap) (transport inv tail) paid

/-- (1) At the same discounted rank `R`, the comparison for every wide source
follows from agreement below it. -/
theorem family {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i : Fin 17) (t u : ℕ) (pu : 0 < u) (hu : u%1179648=1)
    (below : TriplingAgreementBelowWith R P (source (exponent (sourceParameter i t)) u)) :
    P (source (exponent (sourceParameter i t)) u) ↔
      P (9*source (exponent (sourceParameter i t)) u-1) := by
  obtain ⟨pos,res,smaller⟩ := donor_receipt (sourceParameter i t) u pu (by omega)
  have cmp : R (donor (exponent (sourceParameter i t)) u) <
      R (source (exponent (sourceParameter i t)) u) := by
    rw [MixedThreeHelperRank.unchanged (unmodified_of_row (phase _ u (by omega)).1)]
    exact (MixedThreeHelperRank.domination _).trans_lt smaller
  exact of_donor inv i t u pu hu (below _ pos res cmp)

/-- The original price `W` pays the same comparison. -/
theorem family_original {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i : Fin 17) (t u : ℕ) (pu : 0 < u) (hu : u%1179648=1)
    (below : TriplingAgreementBelowWith W P (source (exponent (sourceParameter i t)) u)) :
    P (source (exponent (sourceParameter i t)) u) ↔
      P (9*source (exponent (sourceParameter i t)) u-1) := by
  obtain ⟨pos,res,smaller⟩ := donor_receipt (sourceParameter i t) u pu (by omega)
  exact of_donor inv i t u pu hu (below _ pos res smaller)

/-! ## The wide range is still open before this purchase -/

private theorem growth (g r : ℕ) : (2:ℕ)^(15*g+7+r) ≤ 3^(11*g+5+r) := by
  have q := Nat.pow_le_pow_left (by decide : (2:ℕ)^15 ≤ 3^11) g
  rw [←pow_mul,←pow_mul] at q
  have rr := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
  rw [pow_add (2:ℕ) (15*g+7) r,pow_add (2:ℕ) (15*g) 7,pow_add (3:ℕ) (11*g+5) r,
    pow_add (3:ℕ) (11*g) 5]
  exact Nat.mul_le_mul (Nat.mul_le_mul q (by decide)) rr

private theorem floor {a g r u j : ℕ} (clock : a=11*g+9+r) (pu : 0 < u)
    (gpos : 1 ≤ g) (limit : j ≤ a+(4*g-2)) :
    source a u ≤ 12*shortcutStep^[j] (source a u) := by
  have sh := shape (a:=a) (u:=u) (by omega) pu
  by_cases early : j ≤ a
  · apply ExactGateReflection.bound (by decide)
    rw [sh]
    exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 early) u
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show a ≤ j by omega)
  have hL : shortcutStep^[a] (source a u)=3^(11*g+5+r)*u-1 := by
    rw [show 11*g+5+r=a-4 by omega]
    exact source_lower (by omega) pu
  have mn := minimum (shortcutStep^[a] (source a u)) q
  have pw : (2:ℕ)^q ≤ 2^(4*g-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have e1 : 2^(4*g-2)*(2^a*u)=2^(15*g+7+r)*u := by
    rw [←Nat.mul_assoc,←pow_add,show 4*g-2+a=15*g+7+r by omega]
  have e2 : 2^(15*g+7+r)*u ≤ 3^(11*g+5+r)*u := Nat.mul_le_mul_right u (growth g r)
  have p3 : 3 ≤ 3^(11*g+5+r)*u := calc
    3 = 3^1 := rfl
    _ ≤ 3^(11*g+5+r) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ pu
  rw [hq,Nat.add_comm a q,iterate_add_apply]
  have key : 2^(4*g-2)*source a u ≤
      2^(4*g-2)*(12*shortcutStep^[q] (shortcutStep^[a] (source a u))) := calc
    2^(4*g-2)*source a u ≤ 2^(4*g-2)*(2^a*u) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 3^(11*g+5+r)*u := by rw [e1];exact e2
    _ ≤ 12*shortcutStep^[a] (source a u) := by rw [hL];omega
    _ ≤ 12*(2^q*shortcutStep^[q] (shortcutStep^[a] (source a u))) := Nat.mul_le_mul_left _ mn
    _ ≤ 12*(2^(4*g-2)*shortcutStep^[q] (shortcutStep^[a] (source a u))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pw)
    _ = 2^(4*g-2)*(12*shortcutStep^[q] (shortcutStep^[a] (source a u))) := by ring
  exact Nat.le_of_mul_le_mul_left key (Nat.two_pow_pos _)

private theorem separated {a g r u : ℕ} (clock : a=11*g+9+r) (pu : 0 < u) (gpos : 1 ≤ g) :
    shortcutStep^[a+(4*g-2)] (9*source a u-1) < shortcutStep^[a+(4*g-2)] (source a u) := by
  obtain ⟨h,hh⟩ : ∃ h, h=4*g-2 := ⟨_,rfl⟩
  rw [←hh]
  obtain ⟨_,hi⟩ := terminal clock pu
  have upper : shortcutStep^[a+h] (9*source a u-1)=shortcutStep^[r+h] (27*(v g r*u)-17) := by
    rw [show a+h=(r+h)+(11*g+9) by omega,iterate_add_apply,hi]
  have tri : 3^(11*g+5+r)*u=3*(3^(11*g+4+r)*u) := by
    rw [show 11*g+5+r=(11*g+4+r)+1 by omega,pow_succ]
    ring
  have lower : shortcutStep^[a+h] (source a u)=shortcutStep^[h] (3*(3^(11*g+4+r)*u)-1) := by
    rw [show a+h=h+a by omega,iterate_add_apply,source_lower (by omega) pu,
      show a-4=11*g+5+r by omega,tri]
  have big : 17 ≤ 27*(v g r*u) := by
    have : 1 ≤ v g r*u := Nat.mul_pos (by unfold v;positivity) pu
    omega
  have scale : 3^(r+h)*(27*(v g r*u))=2^r*(3^(11*g+4+r)*u) := by
    unfold v
    rw [show 11*g+4+r=7*g+(r+h+6) by omega,pow_add (3:ℕ) (7*g) (r+h+6),
      pow_mul (3:ℕ) 7 g,pow_add (3:ℕ) (r+h) 6]
    ring
  have ub := upper_bound (27*(v g r*u)-17) (r+h)
  have step1 : 2^r*(2^h*(shortcutStep^[r+h] (27*(v g r*u)-17)+1)) ≤ 2^r*(3^(11*g+4+r)*u) := by
    rw [←Nat.mul_assoc,←pow_add]
    calc _ ≤ 3^(r+h)*(27*(v g r*u)-17+1) := ub
      _ ≤ 3^(r+h)*(27*(v g r*u)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := scale
  have step2 := Nat.le_of_mul_le_mul_left step1 (Nat.two_pow_pos _)
  have Xpos : 1 ≤ 3^(11*g+4+r)*u := Nat.mul_pos (by positivity) pu
  have mn := minimum (3*(3^(11*g+4+r)*u)-1) h
  rw [upper,lower]
  generalize shortcutStep^[r+h] (27*(v g r*u)-17)=U at step2 ⊢
  generalize shortcutStep^[h] (3*(3^(11*g+4+r)*u)-1)=Lh at mn ⊢
  have hU : 2^h*U < 2^h*(U+1) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  generalize 3^(11*g+4+r)*u=X at step2 mn Xpos
  exact Nat.lt_of_mul_lt_mul_left (show 2^h*U < 2^h*Lh by omega)

private theorem apart {a g r u j : ℕ} (clock : a=11*g+9+r) (pu : 0 < u) (gpos : 1 ≤ g)
    (limit : j ≤ a+(4*g-2)) :
    shortcutStep^[j] (source a u) ≠ shortcutStep^[j] (9*source a u-1) := by
  intro equal
  have fire := separated clock pu gpos
  rw [show a+(4*g-2)=(a+(4*g-2)-j)+j by omega,iterate_add_apply,iterate_add_apply,equal] at fire
  exact Nat.lt_irrefl _ fire

private theorem horizon {a g r u : ℕ} (clock : a=11*g+9+r) (rlt : r < 11) (pu : 0 < u)
    (large : 768 ≤ a) (small : u < 2^(4*g-1)) :
    max 768 (source a u).log2 ≤ a+(4*g-2) := by
  have sh := shape (a:=a) (u:=u) (by omega) pu
  have b16 := size16 (a:=a) (u:=u) (by omega) pu
  have gpos : 1 ≤ g := by omega
  have strict : source a u < 2^(a+(4*g-2)+1) := by
    have lt : 2^a*u < 2^a*2^(4*g-1) := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos _)
    rw [←pow_add,show a+(4*g-1)=a+(4*g-2)+1 by omega] at lt
    omega
  have log := (Nat.log2_lt (by omega : source a u≠0)).mpr strict
  exact max_le (by omega) (by omega)

private theorem no_exact_of {B N : ℕ} (row : B%576=244) (hor : max 768 B.log2 ≤ N)
    (fl : ∀ j ≤ N, B ≤ 12*shortcutStep^[j] B)
    (ap : ∀ j ≤ N, shortcutStep^[j] B ≠ shortcutStep^[j] (9*B-1)) :
    accepts B=false := by
  have bot : Bottom B := Or.inl (by omega)
  have big : 24 < B := by omega
  have absent : ∀ j ≤ max 768 B.log2, EvenCoverParentDensity.contact B j=false := by
    intro j hj
    apply Bool.eq_false_iff.mpr
    intro hit
    have lim := hj.trans hor
    have f : B ≤ 12*shortcutStep^[j] B := fl j lim
    have sep := ap j lim
    have above : 2 < shortcutStep^[j] B := by omega
    rcases of_decide_eq_true hit with e|⟨e,_⟩|⟨e,_⟩
    · exact sep e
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
  have f : B ≤ 12*x := fl j (clock.trans hor)
  have gate : x ≤ ExactEvenGatePrice.last x := by unfold ExactEvenGatePrice.last;omega
  have h : W B ≤ ExactEvenGatePrice.rate*ExactEvenGatePrice.last x := calc
    _ = 81000*B := price_of_row row
    _ ≤ 81000*(12*x) := Nat.mul_le_mul_left _ f
    _ = (81000*12)*x := by ring
    _ ≤ ExactEvenGatePrice.rate*x := Nat.mul_le_mul_right _ (by decide +kernel)
    _ ≤ _ := Nat.mul_le_mul_left _ gate
  exact (Nat.not_lt_of_ge h) cost

private theorem no_ternary_of {B : ℕ} (div : (2:ℕ)^51 ∣ B+12) :
    ¬HeightThreeTernaryTrade.Bought B := by
  intro hit
  have mod : (2:ℕ)^51 ∣ B+908 := (dvd_mul_right _ _).trans hit
  obtain ⟨u,eu⟩ := mod
  obtain ⟨w,ew⟩ := div
  change B+908=2251799813685248*u at eu
  change B+12=2251799813685248*w at ew
  omega

private theorem frontier_of {B N : ℕ} (row : B%576=244) (large : (2:ℕ)^816 ≤ B)
    (hor : max 768 B.log2 ≤ N) (fl : ∀ j ≤ N, B ≤ 12*shortcutStep^[j] B) :
    (frontier B).Nonempty := by
  obtain ⟨t,inside,pos,size⟩ := inside_gate large
  have bot : Bottom B := Or.inl (by omega)
  obtain ⟨i,hi,_,_,endpoint,_⟩ := IndependentParentEndpoints.clocks B
  have f : B ≤ 12*shortcutStep^[i] B := fl i (hi.trans hor)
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

private theorem core {a g r u : ℕ} (clock : a=11*g+9+r) (rlt : r < 11) (large : 817 ≤ a)
    (row : source a u%576=244) (lo : 2^(4*g-2) < u) (hi : u < 2^(4*g-1)) (odd : u%2=1) :
    (∀ k, source a u=244+288*k → ¬2^19 ∣ 56+72*k) ∧ ¬Bundle (source a u) ∧
      accepts (source a u)=false ∧ ¬HeightThreeTernaryTrade.Bought (source a u) ∧
      (frontier (source a u)).Nonempty := by
  have pu : 0 < u := by omega
  have gpos : 1 ≤ g := by omega
  have sh := shape (a:=a) (u:=u) (by omega) pu
  have b16 := size16 (a:=a) (u:=u) (by omega) pu
  have hor := horizon clock rlt pu (by omega) hi
  have fl : ∀ j ≤ a+(4*g-2), source a u ≤ 12*shortcutStep^[j] (source a u) :=
    fun j hj => floor clock pu gpos hj
  refine ⟨?_,?_,no_exact_of row hor fl (fun j hj => apart clock pu gpos hj),
    no_ternary_of (by rw [sh];exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) u),?_⟩
  · intro k hk hdiv
    obtain ⟨m,hm⟩ := hdiv
    rw [show (2:ℕ)^19=524288 by norm_num] at hm
    have e : 2^a*u=2097152*(2^(a-21)*u) := by
      rw [show (2097152:ℕ)=2^21 by norm_num,←Nat.mul_assoc,←pow_add,show 21+(a-21)=a by omega]
    omega
  · rintro ⟨t',i',lim,eq⟩
    unfold MixedBundleHeight.parent MixedBundleTrajectory.B MixedBundleTrajectory.a at eq
    unfold MixedBundleHeight.limitV at lim
    generalize MixedBundleHeight.grade t'=k at eq lim
    have pV : 0 < 1+9*i' := by omega
    have b1 : 512 ≤ 2^(11*k+9)*(1+9*i') := calc
      (512:ℕ) = 2^9 := by norm_num
      _ ≤ 2^(11*k+9) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ pV
    have prod : 2^(11*k+9)*(1+9*i')=2^a*u := by omega
    by_cases le : 11*k+9 ≤ a
    · have split : 2^a*u=2^(11*k+9)*(2^(a-(11*k+9))*u) := by
        rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le le]
      rw [split] at prod
      have hv := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) prod
      have ge : u ≤ 1+9*i' := by
        rw [hv]
        exact Nat.le_mul_of_pos_left u (Nat.two_pow_pos _)
      have mono : (2:ℕ)^(4*k-2) ≤ 2^(4*g-2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have e : (2:ℕ)^(11*k+9)=2^a*(2*2^(11*k+9-(a+1))) := by
        rw [←Nat.mul_assoc,←pow_succ,←pow_add]
        congr 1
        omega
      rw [e] at prod
      have hv : 2*(2^(11*k+9-(a+1))*(1+9*i'))=u :=
        Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) (by rw [←prod];ring)
      omega
  · apply frontier_of row _ hor fl
    have p : (2:ℕ)^817 ≤ 2^a*u :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_right _ pu)
    rw [show (817:ℕ)=816+1 by decide,pow_succ] at p
    have z : (2:ℕ)^8 ≤ 2^816 := Nat.pow_le_pow_right (by decide) (by decide)
    omega

/-- (2) Every wide source with `2^h<u<2^(h+1)`, `h=4g-2`, passes the 224
physical-row condition, is outside the discounted mixed bundle, is neither
exactly accepted nor ternary-bought, and has a nonempty latest frontier. -/
theorem range_open (i : Fin 17) (t u : ℕ)
    (lo : 2^(4*((exponent (sourceParameter i t)-9)/11)-2) < u)
    (hi : u < 2^(4*((exponent (sourceParameter i t)-9)/11)-1)) (hu : u%1179648=1) :
    (∀ k, source (exponent (sourceParameter i t)) u=244+288*k → ¬2^19 ∣ 56+72*k) ∧
    ¬Bundle (source (exponent (sourceParameter i t)) u) ∧
    accepts (source (exponent (sourceParameter i t)) u)=false ∧
    ¬HeightThreeTernaryTrade.Bought (source (exponent (sourceParameter i t)) u) ∧
    (frontier (source (exponent (sourceParameter i t)) u)).Nonempty := by
  have seed : 1 ≤ (cell i).seed := by fin_cases i <;> decide +kernel
  have large : 817 ≤ exponent (sourceParameter i t) := by
    unfold exponent sourceParameter
    omega
  exact core (g:=(exponent (sourceParameter i t)-9)/11) (r:=(exponent (sourceParameter i t)-9)%11)
    (by omega) (Nat.mod_lt _ (by decide)) large (phase _ u (by omega)).1 lo hi (by omega)

/-- The wide cofinal sources newly removed. -/
def Range (B : ℕ) : Prop := ∃ i : Fin 17, ∃ t u : ℕ,
  2^(4*((exponent (sourceParameter i t)-9)/11)-2) < u ∧
  u < 2^(4*((exponent (sourceParameter i t)-9)/11)-1) ∧ u%1179648=1 ∧
  source (exponent (sourceParameter i t)) u=B

/-- All sources paid by `family_original`. -/
def Wide (B : ℕ) : Prop := ∃ i : Fin 17, ∃ t u : ℕ, 0 < u ∧ u%1179648=1 ∧
  source (exponent (sourceParameter i t)) u=B

theorem range_wide {B : ℕ} (hit : Range B) : Wide B := by
  obtain ⟨i,t,u,lo,_,hu,eq⟩ := hit
  exact ⟨i,t,u,by omega,hu,eq⟩

theorem covered_wide {B : ℕ} (hit : MixedPhaseSixCriterion.Covered B) : Wide B := by
  obtain ⟨i,t,eq⟩ := hit
  exact ⟨i,t,1,by decide,by decide,eq⟩

/-- Each of the seventeen cells has wide sources above every bound, all
outside the discounted bundle and still open before this purchase. -/
theorem cofinal (i : Fin 17) (X : ℕ) : ∃ B, X < B ∧ Range B ∧ ¬Bundle B ∧
    accepts B=false ∧ ¬HeightThreeTernaryTrade.Bought B ∧ (frontier B).Nonempty := by
  obtain ⟨a,ha⟩ : ∃ a, a=exponent (sourceParameter i (X+1)) := ⟨_,rfl⟩
  obtain ⟨g,hg⟩ : ∃ g, g=(a-9)/11 := ⟨_,rfl⟩
  have large : X+12 ≤ a := by
    rw [ha]
    unfold sourceParameter exponent MixedPhaseSixContacts.stride
    omega
  have big : 806 ≤ a := by
    rw [ha]
    unfold exponent
    omega
  have pe : (2:ℕ)^(4*g-2)=1048576*2^(4*g-22) := by
    rw [show (1048576:ℕ)=2^20 by norm_num,←pow_add]
    congr 1
    omega
  have pe' : (2:ℕ)^(4*g-1)=2097152*2^(4*g-22) := by
    rw [show (2097152:ℕ)=2^21 by norm_num,←pow_add]
    congr 1
    omega
  have pp : 0 < (2:ℕ)^(4*g-22) := Nat.two_pow_pos _
  obtain ⟨u,hu0⟩ : ∃ u, u=1+1179648*2^(4*g-22) := ⟨_,rfl⟩
  have lo : 2^(4*g-2) < u := by rw [pe];omega
  have hi : u < 2^(4*g-1) := by rw [pe'];omega
  have hu : u%1179648=1 := by omega
  rw [ha] at hg
  rw [hg] at lo hi
  obtain ⟨_,o2,o3,o4,o5⟩ := range_open i (X+1) u lo hi hu
  have sh := shape (a:=exponent (sourceParameter i (X+1))) (u:=u) (by omega) (by omega)
  have grow : exponent (sourceParameter i (X+1)) < 2^(exponent (sourceParameter i (X+1))) :=
    Nat.lt_two_pow_self
  have mul : 2^(exponent (sourceParameter i (X+1))) ≤ 2^(exponent (sourceParameter i (X+1)))*u :=
    Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨_,by omega,⟨i,X+1,u,lo,hi,hu,rfl⟩,o2,o3,o4,o5⟩

/-! ## The strengthened latest criterion -/

private abbrev Gates (P : ℕ→Prop) (B : ℕ) : Prop :=
  ∀ d∈frontier B, P d ↔ P (9*d-1)

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) →
    ¬HeightThreeTernaryTrade.Bought (244+288*k) → ¬Wide (244+288*k) →
    TriplingAgreementBelowWith W P (244+288*k) → Gates P (244+288*k)) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith W P (91+144*i) → Gates P (91+144*i)) ∧
  (∀ h, ¬Paid314 h → ¬accepts (82+288*h) →
    TriplingAgreementBelowWith W P (82+288*h) → Gates P (82+288*h))

/-- Every older remaining obligation implies the new one. -/
theorem strengthens {P : ℕ→Prop} (old : MixedPhaseSixCriterion.Remaining P) : Remaining P :=
  ⟨fun k h1 h2 h3 wide => old.1 k h1 h2 h3 (fun cov => wide (covered_wide cov)),old.2.1,old.2.2⟩

/-- (3) The latest criterion, all prior exact, ternary, one-donor and
independently minimized typed payments retained, with every wide source removed. -/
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
  by_cases pay : Wide (244+288*k)
  · obtain ⟨i,t,u,pu,hu,eq⟩:=pay
    rw [←eq] at below ⊢
    exact family_original inv i t u pu hu below
  exact discharge (Or.inl (by omega)) (fun no => r1 k high no ternary pay) below

#print axioms source_lower
#print axioms donor_upper
#print axioms terminal
#print axioms comparison
#print axioms contacts
#print axioms phase
#print axioms family
#print axioms family_original
#print axioms range_open
#print axioms range_wide
#print axioms covered_wide
#print axioms cofinal
#print axioms strengthens
#print axioms criterion
end CollatzConjecture.MixedPhaseSixWide
