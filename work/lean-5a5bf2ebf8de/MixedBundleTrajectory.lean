import Collatz.Community.Ledger.CommonRankIndependentWall

namespace CollatzConjecture.MixedBundleTrajectory
open Function
open private minimum run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private blocks from Collatz.Community.Ledger.CommonRankMixedCentre
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall

def a (k : ℕ) := 11*k+9
def B (k v : ℕ) := 2^(a k)*v-12

private theorem factor (k v j : ℕ) (le : j ≤ a k) :
    2^(a k)*v=2^j*(2^(a k-j)*v) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le le]

private theorem lo5 (k v : ℕ) (pv : 0 < v) :
    shortcutStep^[5] (B k v)=3*(2^(a k-5)*v)-1 := by
  let u:=2^(a k-5)*v
  have p : 0 < u := Nat.mul_pos (Nat.two_pow_pos _) pv
  have h:=factor k v 5 (by unfold a;omega)
  change 2^(a k)*v=32*u at h
  have eq : B k v=20+2^5*(u-1) := by unfold B;omega
  rw [eq,shortcutIterate_add_pow,show shortcutStep^[5] 20=2 by decide,show shortcutSlope 5 20=3 by decide]
  change 2+3*(u-1)=3*u-1;omega

private theorem low (k v j : ℕ) (pv : 0 < v) (lo : 5 ≤ j) (hi : j ≤ a k) :
    let u:=3*(2^(a k-j)*v)
    shortcutStep^[j] (B k v)=3^(j-5)*u-1 ∧ shortcutStep^[5] (B k v) ≤ shortcutStep^[j] (B k v) := by
  let u:=3*(2^(a k-j)*v)
  have pos : 0 < u := by dsimp [u];positivity
  have pw : (2:ℕ)^(a k-5)=2^(j-5)*2^(a k-j) := by rw [←pow_add];exact congrArg (fun e : ℕ=>2^e) (by omega)
  have f : 3*(2^(a k-5)*v)=2^(j-5)*u := by rw [pw];dsimp [u];ring
  have out : shortcutStep^[j] (B k v)=3^(j-5)*u-1 := by
    conv_lhs => rw [show j=(j-5)+5 by omega,iterate_add_apply,lo5 _ _ pv,f,run _ _ pos]
  refine ⟨out,?_⟩
  have inc:=Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) (j-5))
  rw [lo5 _ _ pv,f,out];omega

theorem early_floor (k v j : ℕ) (pv : 0 < v) (limit : j ≤ a k) :
    B k v ≤ 32*shortcutStep^[j] (B k v) := by
  by_cases e : j ≤ 5
  · exact (minimum _ j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) e))
  exact (minimum _ 5).trans (Nat.mul_le_mul_left _ (low k v j pv (by omega) limit).2)

theorem endpoints (k v : ℕ) (pv : 0 < v) :
    shortcutStep^[a k] (B k v)=3^(11*k+5)*v-1 ∧
    shortcutStep^[a k] (9*B k v-1)=3^(7*k+6)*v-17 := by
  constructor
  · have h:=(low k v (a k) pv (by unfold a;omega) le_rfl).1
    simp only [Nat.sub_self,pow_zero,one_mul] at h
    rw [h,show 11*k+5=(a k-5)+1 by unfold a;omega,pow_succ (3:ℕ) (a k-5),Nat.mul_assoc]
  · let u:=2^(a k-9)*v
    have pu : 0 < u := Nat.mul_pos (Nat.two_pow_pos _) pv
    have f:=factor k v 9 (by unfold a;omega)
    change 2^(a k)*v=512*u at f
    have form : 9*B k v-1=4499+2^9*(9*(u-1)) := by unfold B;omega
    have head : shortcutStep^[9] (9*B k v-1)=729*u-17 := by
      rw [form,shortcutIterate_add_pow,show shortcutStep^[9] 4499=712 by decide,show shortcutSlope 9 4499=81 by decide];omega
    have scale : 729*u=2^(11*k)*(729*v) := by dsimp [u];rw [show a k-9=11*k by unfold a;omega];ring
    change shortcutStep^[11*k+9] _=_
    rw [iterate_add_apply,head,scale,blocks _ _ (by omega),pow_add (3:ℕ) (7*k) 6,pow_mul (3:ℕ) 7 k]
    congr 1
    change 2187^k*(729*v)=2187^k*729*v
    ring

/-- On the extra clocks needed by a variable positive multiplier, the lower
arm stays above its actual parent and more than one above the upper arm. -/
theorem late (k v r : ℕ) (pv : 0 < v) (extra : r+2 ≤ 4*k) :
    B k v ≤ shortcutStep^[a k+r] (B k v) ∧
    shortcutStep^[a k+r] (9*B k v-1)+1 < shortcutStep^[a k+r] (B k v) := by
  let L:=shortcutStep^[a k] (B k v)
  let U:=shortcutStep^[a k] (9*B k v-1)
  obtain ⟨lo,hi⟩:=endpoints k v pv
  change L=3^(11*k+5)*v-1 at lo
  change U=3^(7*k+6)*v-17 at hi
  have hiPos:=Nat.pow_pos (by decide : 0 < (3:ℕ)) (n:=7*k+6)
  have lp : 0 < 3^(11*k+4)*v := Nat.mul_pos (by positivity) pv
  have inc : 3^r*(U+1) ≤ 3^(11*k+4)*v := by
    have bound : U+1 ≤ 3^(7*k+6)*v := by have :=Nat.mul_pos hiPos pv;omega
    apply (Nat.mul_le_mul_left _ bound).trans
    rw [←Nat.mul_assoc,←pow_add]
    exact Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide) (by omega))
  have room : 3^(11*k+4)*v < L := by
    have pw : (3:ℕ)^(11*k+5)*v=(3^(11*k+4)*v)*3 := by rw [show 11*k+5=(11*k+4)+1 by omega,pow_succ (3:ℕ) (11*k+4)];ring
    rw [lo,pw];omega
  have order:=(upper_bound U r).trans_lt ((inc.trans_lt room).trans_le (minimum L r))
  have grow : 2^r*B k v ≤ L := by
    have q:=Nat.pow_le_pow_left (by decide : (2:ℕ)^15 ≤ 3^11) k
    rw [←pow_mul,←pow_mul] at q
    have rpow : (2:ℕ)^(r+a k) ≤ 2^(15*k+7) := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
    have strict : (2:ℕ)^(15*k+7) < 3^(11*k+5) := by
      rw [pow_add (2:ℕ) (15*k) 7,pow_add (3:ℕ) (11*k) 5]
      exact (Nat.mul_le_mul_right _ q).trans_lt (Nat.mul_lt_mul_of_pos_left (by decide) (by positivity))
    have b:=Nat.mul_le_mul_left (2^r) (Nat.sub_le (2^(a k)*v) 12)
    rw [←Nat.mul_assoc,←pow_add] at b
    have less:=b.trans_lt (Nat.mul_lt_mul_of_pos_right (rpow.trans_lt strict) pv)
    change 2^r*B k v < 3^(11*k+5)*v at less
    omega
  rw [Nat.add_comm (a k) r,iterate_add_apply,iterate_add_apply]
  exact ⟨Nat.le_of_mul_le_mul_left (grow.trans (minimum L r)) (Nat.two_pow_pos _),Nat.lt_of_mul_lt_mul_left order⟩

#print axioms endpoints
#print axioms early_floor
#print axioms late
end CollatzConjecture.MixedBundleTrajectory
