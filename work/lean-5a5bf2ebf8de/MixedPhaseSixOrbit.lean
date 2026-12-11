import Collatz.Community.Ledger.ExactGateLowCylindersOrbit
import Collatz.Community.Ledger.TriplingProfile214MersennePurchase
import Collatz.Community.Ledger.CommonRankMixedCentre

namespace CollatzConjecture.MixedPhaseSixOrbit
open Function
open ExactGateLowCylindersOrbit (input)
open private lowAt highAt from Collatz.Community.Ledger.ExactGateLowCylindersOrbit
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private blocks from Collatz.Community.Ledger.CommonRankMixedCentre
open TriplingProfile214MersennePurchase (odd_power_mod_four)

set_option maxRecDepth 22000
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 4096

def source (a : ℕ) := input 12 a 1
def donor (a : ℕ) := input 21 a 1
def v (g r : ℕ) := 2^r*(2187^g*27)

private theorem shiftOne {a j d p : ℕ} (fits : j ≤ a) (pos : 0 < p)
    (head : shortcutStep^[j] (input d a 1)=p*2^(a-j)-1) :
    shortcutStep^[a] (input d a 1)=3^(a-j)*p-1 := by
  calc
    _ = shortcutStep^[(a-j)+j] (input d a 1) :=
      congrArg (fun n : ℕ => shortcutStep^[n] (input d a 1)) (by omega)
    _ = _ := by rw [iterate_add_apply,head,Nat.mul_comm p (2^(a-j)),run _ _ pos]

private theorem shiftUpper {a j d p : ℕ} (fits : j ≤ a) (pos : 0 < p)
    (head : shortcutStep^[j] (9*input d a 1-1)=p*2^(a-j)-1) :
    shortcutStep^[a] (9*input d a 1-1)=3^(a-j)*p-1 := by
  calc
    _ = shortcutStep^[(a-j)+j] (9*input d a 1-1) :=
      congrArg (fun n : ℕ => shortcutStep^[n] (9*input d a 1-1)) (by omega)
    _ = _ := by rw [iterate_add_apply,head,Nat.mul_comm p (2^(a-j)),run _ _ pos]

theorem source_lower {a : ℕ} (fit : 5 ≤ a) :
    shortcutStep^[a] (source a)=3^(a-4)-1 := by
  have head := lowAt (j:=5) (a:=a) (d:=12) (v:=1) (p:=3) (m:=1)
    fit (by decide) (by decide) (by decide) (by decide) (by decide)
  have eq := shiftOne fit (by decide : 0 < (3:ℕ)) (by simpa only [Nat.mul_one] using head)
  unfold source
  rw [eq,show a-4=a-5+1 by omega,pow_succ]

theorem donor_upper {a : ℕ} (fit : 17 ≤ a) :
    shortcutStep^[a] (9*donor a-1)=3^(a-9)-1 := by
  have head := highAt (j:=17) (a:=a) (d:=21) (v:=1) (p:=3^6) (m:=1)
    fit (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have start : shortcutStep^[17] (9*input 21 a 1-1)=3^8*2^(a-17)-1 := by
    rw [head]
    apply congrArg (fun n : ℕ => n-1)
    norm_num
    ring
  have eq := shiftUpper fit (by decide : 0 < (3:ℕ)^8) start
  unfold donor
  rw [eq,show a-9=a-17+8 by omega,pow_add]

theorem terminal {a g r : ℕ} (clock : a=11*g+9+r) :
    shortcutStep^[11*g+5] (donor a)=16*v g r-17 ∧
      shortcutStep^[11*g+9] (9*source a-1)=27*v g r-17 := by
  have headL := lowAt (j:=5) (a:=a) (d:=21) (v:=1) (p:=27) (m:=17)
    (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  have headU := highAt (j:=9) (a:=a) (d:=12) (v:=1) (p:=81) (m:=17)
    (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  have shapeL : 27*(2^(a-5)*1)=2^(11*g)*(16*(2^r*27)) := by
    rw [show a-5=11*g+r+4 by omega,pow_add (2:ℕ) (11*g+r) 4,pow_add (2:ℕ) (11*g) r]
    ring
  have shapeU : 81*(2^(a-9)*(9*1))=2^(11*g)*(27*(2^r*27)) := by
    rw [show a-9=11*g+r by omega,pow_add]
    ring
  constructor
  · unfold donor
    rw [iterate_add_apply,headL,shapeL,blocks _ _ (by
      have p : 0 < (2:ℕ)^r := Nat.two_pow_pos _
      omega)]
    apply congrArg (fun n : ℕ => n-17)
    unfold v
    ring
  · unfold source
    rw [iterate_add_apply,headU,shapeU,blocks _ _ (by
      have p : 0 < (2:ℕ)^r := Nat.two_pow_pos _
      omega)]
    apply congrArg (fun n : ℕ => n-17)
    unfold v
    ring

private theorem short_join {x : ℕ} (phase : x%4=3) :
    shortcutStep^[2] (x-1)=shortcutStep^[2] (3*x-1) := by
  have eq1 : x-1=2+2^2*(x/4) := by change x-1=2+4*(x/4);omega
  have eq2 : 3*x-1=0+2^2*(3*(x/4)+2) := by change 3*x-1=0+4*(3*(x/4)+2);omega
  rw [eq1,eq2,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[2] 2=2 by decide,show shortcutSlope 2 2=3 by decide,
    show shortcutStep^[2] 0=0 by decide,show shortcutSlope 2 0=1 by decide]
  omega

private theorem label {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

private theorem transport {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y i j : ℕ} (hit : shortcutStep^[i] x=shortcutStep^[j] y) : P x ↔ P y := by
  have first := label inv i x
  rw [hit] at first
  exact first.trans (label inv j y).symm

/-- Only the second actual donor is needed when the two scalar terminal
comparisons are already certified by positive ordinary contacts. -/
theorem comparison {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a g r : ℕ} (clock : a=11*g+9+r) (large : 17 ≤ a) (even : a%2=0)
    (gap : P (3^(a-5)-1) ↔ P (3^(a-8)-1))
    (tail : P (16*v g r-17) ↔ P (27*v g r-17))
    (paid : P (donor a) ↔ P (9*donor a-1)) :
    P (source a) ↔ P (9*source a-1) := by
  have sourceHit : shortcutStep^[a] (source a)=3*(3^(a-5))-1 := by
    rw [source_lower (by omega),show a-4=a-5+1 by omega,pow_succ,Nat.mul_comm]
  have left : P (source a) ↔ P (3*(3^(a-5))-1) := by
    have h := label inv a (source a)
    rwa [sourceHit] at h
  have low : P (3^(a-5)-1) ↔ P (3*(3^(a-5))-1) :=
    transport inv (short_join (odd_power_mod_four _ (by omega)))
  have high : P (3^(a-9)-1) ↔ P (3*(3^(a-9))-1) :=
    transport inv (short_join (odd_power_mod_four _ (by omega)))
  have hi : P (3^(a-8)-1) ↔ P (9*donor a-1) := by
    rw [show 3^(a-8)=3*(3^(a-9)) by
      rw [show a-8=a-9+1 by omega,pow_succ,Nat.mul_comm]]
    have l := label inv a (9*donor a-1)
    rw [donor_upper large] at l
    exact high.symm.trans l.symm
  obtain ⟨e1,e2⟩:=terminal clock
  have l2 := label inv (11*g+5) (donor a)
  have r2 := label inv (11*g+9) (9*source a-1)
  rw [e1] at l2
  rw [e2] at r2
  exact left.trans (low.symm.trans (gap.trans
    (hi.trans (paid.symm.trans (l2.trans (tail.trans r2.symm))))))

#print axioms source_lower
#print axioms donor_upper
#print axioms terminal
#print axioms comparison
end CollatzConjecture.MixedPhaseSixOrbit
