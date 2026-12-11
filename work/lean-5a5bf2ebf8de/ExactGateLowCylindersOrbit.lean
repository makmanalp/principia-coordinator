import Collatz.Community.Ledger.MixedHeightThreeRank
import Collatz.Community.Ledger.ExactGateReflection

namespace CollatzConjecture.ExactGateLowCylindersOrbit
open Function
open private affineHead from Collatz.Community.Ledger.MixedHeightThreeRank
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

def D303 : ℕ := 596135824484527865051498132901
def D314 : ℕ := 198711941494842621683832655278
def input (d a v : ℕ) := 2^a*v-d
def cylinder303 (z : ℕ) := input D303 484 z
def cylinder314 (z : ℕ) := input D314 484 z
def depth (t : ℕ) := 780+6*t
def ray303 (t : ℕ) := input D303 (depth t) 1
def ray314 (t : ℕ) := input D314 (depth t) 1

private theorem size_mul {a j d v : ℕ} (fits : j ≤ a) (size : d ≤ 2^j) (pos : 0 < v) :
    d ≤ 2^a*v :=
  size.trans ((Nat.pow_le_pow_right (by decide) fits).trans
    (Nat.le_mul_of_pos_right _ pos))

private theorem lowAt {j a d v p m : ℕ} (fits : j ≤ a)
    (size : d ≤ 2^j) (pos : 0 < v) (pr : m ≤ p)
    (head : shortcutStep^[j] (2^j-d)=p-m)
    (slope : shortcutSlope j (2^j-d)=p) :
    shortcutStep^[j] (input d a v)=p*(2^(a-j)*v)-m := by
  have split : 2^a*v=2^j*(2^(a-j)*v) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le fits]
  unfold input
  rw [split]
  exact affineHead (by positivity) size pr head slope

private theorem highAt {j a d v p m : ℕ} (fits : j ≤ a)
    (size : 9*d+1 ≤ 2^j) (pos : 0 < v) (pr : m ≤ p)
    (head : shortcutStep^[j] (2^j-(9*d+1))=p-m)
    (slope : shortcutSlope j (2^j-(9*d+1))=p) :
    shortcutStep^[j] (9*input d a v-1)=p*(2^(a-j)*(9*v))-m := by
  have lb := size_mul fits size pos
  have shape : 9*input d a v-1=input (9*d+1) a (9*v) := by
    unfold input
    have eq : 2^a*(9*v)=9*(2^a*v) := by ring
    rw [eq]
    omega
  rw [shape]
  exact lowAt fits size (by omega) pr head slope

theorem cylinder303_endpoints {z : ℕ} (pos : 0 < z) :
    shortcutStep^[347] (cylinder303 z)=3^160*2^137*z-44 ∧
    shortcutStep^[484] (9*cylinder303 z-1)=9*3^244*z-28 := by
  constructor
  · have h := lowAt (j:=347) (a:=484) (d:=D303) (v:=z) (p:=3^160) (m:=44)
      (by decide) (by decide +kernel) pos (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [cylinder303,h]
    apply congrArg (fun n : ℕ => n-44)
    change 3^160*(2^137*z)=3^160*2^137*z
    exact (Nat.mul_assoc ..).symm
  · have h := highAt (j:=484) (a:=484) (d:=D303) (v:=z) (p:=3^244) (m:=28)
      (by decide) (by decide +kernel) pos (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [cylinder303,h]
    apply congrArg (fun n : ℕ => n-28)
    simp only [Nat.sub_self,pow_zero,one_mul]
    ring

theorem cylinder314_endpoints {z : ℕ} (pos : 0 < z) :
    shortcutStep^[484] (cylinder314 z)=3^247*z-28 ∧
    shortcutStep^[347] (9*cylinder314 z-1)=9*3^159*2^137*z-44 := by
  constructor
  · have h := lowAt (j:=484) (a:=484) (d:=D314) (v:=z) (p:=3^247) (m:=28)
      (by decide) (by decide +kernel) pos (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [cylinder314,Nat.sub_self,pow_zero,one_mul] using h
  · have h := highAt (j:=347) (a:=484) (d:=D314) (v:=z) (p:=3^159) (m:=44)
      (by decide) (by decide +kernel) pos (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [cylinder314,h]
    apply congrArg (fun n : ℕ => n-44)
    change 3^159*(2^137*(9*z))=9*3^159*2^137*z
    ring

private theorem triple {v : ℕ} (pos : 0 < v) :
    shortcutStep^[3] (8*v-7)=9*v-7 :=
  affineHead (j:=3) (c:=7) (p:=9) (m:=7) pos (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem cycle (k v : ℕ) (pos : 0 < v) :
    shortcutStep^[3*k] (2^(3*k)*v-7)=9^k*v-7 := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,iterate_add_apply,pow_add (2:ℕ) (3*k) 3,
      show 2^(3*k)*2^3*v=8*(2^(3*k)*v) by ring,triple (by positivity),
      show 9*(2^(3*k)*v)=2^(3*k)*(9*v) by ring,ih _ (by positivity),pow_succ]
    congr 1
    ring

private theorem ray_states (t : ℕ) :
    (shortcutStep^[depth t] (ray303 t)%9=8 ∧ shortcutStep^[depth t] (9*ray303 t-1)%9=2) ∧
    (shortcutStep^[depth t] (ray314 t)%9=2 ∧ shortcutStep^[depth t] (9*ray314 t-1)%9=8) := by
  let a:=depth t
  let u:=a-354
  let k:=98+2*t
  have h354 : 354 ≤ a := by unfold a depth;omega
  have h486 : 486 ≤ a := by unfold a depth;omega
  have e354 : u+354=a := Nat.sub_add_cancel h354
  have e486 : 3*k+486=a := by unfold a depth k;omega
  have minus354 : a-354=u := rfl
  have minus486 : a-486=3*k := by omega
  have lo303 := lowAt (j:=354) (a:=a) (d:=D303) (v:=1) (p:=3^161) (m:=1)
    h354 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi303 := highAt (j:=486) (a:=a) (d:=D303) (v:=1) (p:=3^244) (m:=7)
    h486 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have lo314 := lowAt (j:=486) (a:=a) (d:=D314) (v:=1) (p:=3^247) (m:=7)
    h486 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi314 := highAt (j:=354) (a:=a) (d:=D314) (v:=1) (p:=3^160) (m:=1)
    h354 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [minus354,minus486,Nat.mul_one] at lo303 hi303 lo314 hi314
  have l3 : shortcutStep^[a] (ray303 t)=3^u*3^161-1 := by
    conv_lhs => rw [←e354,iterate_add_apply]
    rw [show shortcutStep^[354] (ray303 t)=_ from lo303,
      Nat.mul_comm (3^161) (2^u),run _ _ (by positivity)]
  have h3 : shortcutStep^[a] (9*ray303 t-1)=9^k*(3^244*9)-7 := by
    conv_lhs => rw [←e486,iterate_add_apply]
    rw [show shortcutStep^[486] (9*ray303 t-1)=_ from hi303,
      show (3:ℕ)^244*(2^(3*k)*9)=2^(3*k)*(3^244*9) by ring,
      cycle _ _ (by positivity)]
  have l4 : shortcutStep^[a] (ray314 t)=9^k*3^247-7 := by
    conv_lhs => rw [←e486,iterate_add_apply]
    rw [show shortcutStep^[486] (ray314 t)=_ from lo314,
      Nat.mul_comm (3^247) (2^(3*k)),cycle _ _ (by positivity)]
  have h4 : shortcutStep^[a] (9*ray314 t-1)=3^u*(3^160*9)-1 := by
    conv_lhs => rw [←e354,iterate_add_apply]
    rw [show shortcutStep^[354] (9*ray314 t-1)=_ from hi314,
      show (3:ℕ)^160*(2^u*9)=2^u*(3^160*9) by ring,run _ _ (by positivity)]
  change (shortcutStep^[a] (ray303 t)%9=8 ∧ shortcutStep^[a] (9*ray303 t-1)%9=2) ∧
    (shortcutStep^[a] (ray314 t)%9=2 ∧ shortcutStep^[a] (9*ray314 t-1)%9=8)
  rw [l3,h3,l4,h4]
  have m161 : (3:ℕ)^161=9*3^159 := by rw [show (161:ℕ)=2+159 by decide,pow_add];rfl
  have m247 : (3:ℕ)^247=9*3^245 := by rw [show (247:ℕ)=2+245 by decide,pow_add];rfl
  rw [m161,m247]
  have e1 : (3:ℕ)^u*(9*3^159)=9*(3^u*3^159) := by ring
  have e2 : (9:ℕ)^k*(3^244*9)=9*(9^k*3^244) := by ring
  have e3 : (9:ℕ)^k*(9*3^245)=9*(9^k*3^245) := by ring
  have e4 : (3:ℕ)^u*(3^160*9)=9*(3^u*3^160) := by ring
  rw [e1,e2,e3,e4]
  have p1 : 0 < (3:ℕ)^u*3^159 := by positivity
  have p2 : 0 < (9:ℕ)^k*3^244 := by positivity
  have p3 : 0 < (9:ℕ)^k*3^245 := by positivity
  have p4 : 0 < (3:ℕ)^u*3^160 := by positivity
  omega

theorem ray_apart (t j : ℕ) (limit : j ≤ depth t) :
    shortcutStep^[j] (ray303 t)≠shortcutStep^[j] (9*ray303 t-1) ∧
    shortcutStep^[j] (ray314 t)≠shortcutStep^[j] (9*ray314 t-1) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := ray_states t
  have advance (x y : ℕ) (met : shortcutStep^[j] x=shortcutStep^[j] y) :
      shortcutStep^[depth t] x=shortcutStep^[depth t] y := by
    rw [show depth t=(depth t-j)+j by omega,iterate_add_apply,iterate_add_apply,met]
  constructor
  · intro met
    rw [advance _ _ met] at a
    omega
  · intro met
    rw [advance _ _ met] at c
    omega

#print axioms cylinder303_endpoints
#print axioms cylinder314_endpoints
#print axioms ray_apart
end CollatzConjecture.ExactGateLowCylindersOrbit
