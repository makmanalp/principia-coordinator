import Collatz.Community.Ledger.PositiveShadowLift
import Collatz.Community.Ledger.MixedSecondTrajectory

namespace CollatzConjecture.AllDyadicPhysicalGates
open Function SignedOrbitRatio
open MixedSecondTrajectory (m d)
open private low_at_m high_at_m from Collatz.Community.Ledger.MixedSecondTrajectory
open private minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall
set_option maxHeartbeats 1600000

def gate (p : ℕ) := 243*2^p-1430

theorem phase (p : ℕ) (large : 769 ≤ p) : gate p%3456=2026 := by
  have h:=Nat.two_pow_pos (p-7)
  have f : (2:ℕ)^p=128*2^(p-7) := by rw [show (128:ℕ)=2^7 by decide,←pow_add];congr 1;omega
  unfold gate;omega

private theorem margin (t : ℕ) :
    3^12*(shortcutStep^[m t] (d t)+1431)<shortcutStep^[m t] (9*d t-1) := by
  let i:=23+7*((m t-19)/11)
  have low : shortcutStep^[m t] (d t)+1 ≤ 3^i := low_at_m t
  have high:=high_at_m t
  have exp : 12+i+1 ≤ 16+2*(248+2*t)  := by
    let r:=t%11
    have lo : r < 11 := Nat.mod_lt _ (by decide)
    have eq : t=11*(t/11)+r := by dsimp [r];omega
    dsimp [i,m]
    interval_cases r <;> omega
  have big:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) exp
  rw [pow_succ,pow_add] at big
  have pad:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 8 ≤ i by dsimp [i];omega)
  omega

private theorem lift_margin (t r : ℕ) :
    3^12*(shortcutStep^[m t] (gate (m t+r))+1)<shortcutStep^[m t] (9*gate (m t+r)-1) := by
  let v:=2^r-1
  have pow : 2^r=v+1 := by have:=Nat.two_pow_pos r;dsimp [v];omega
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16 ≤  m t by unfold m;omega)
  have base : d t+1430=2^(m t)*243 := by unfold d;omega
  have up : 9*d t-1+12871=2^(m t)*2187 := by omega
  have shifted : gate (m t+r)=d t+2^(m t)*(243*v) := by
    have h : 243*((2:ℕ)^(m t)*2^r)=243*2^(m t)+2^(m t)*(243*v) := by rw [pow];ring
    unfold gate;rw [pow_add,h];omega
  have shifted2 : 9*gate (m t+r)-1=9*d t-1+2^(m t)*(2187*v) := by
    rw [shifted,show 2^(m t)*(2187*v)=9*(2^(m t)*(243*v)) by ring];omega
  have left:=PositiveShadowLift.lift (by decide : 0<1430) base v
  have right:=PositiveShadowLift.lift (by decide : 0<12871) up v
  rw [←shifted] at left;rw [←shifted2] at right
  let x:=shortcutStep^[m t] (d t)
  let y:=shortcutStep^[m t] (9*d t-1)
  let l:=shortcutStep^[m t] (gate (m t+r))
  let u:=shortcutStep^[m t] (9*gate (m t+r)-1)
  let s:=neg^[m t] 1430
  let z:=neg^[m t] 12871
  change l+s=(v+1)*(x+s) at left
  change u+z=(v+1)*(y+z) at right
  have small : s ≤ 1430 := PositiveShadowLift.bounded _
  have lower : l+1 ≤ (v+1)*(x+1431) := by
    have g:=Nat.mul_le_mul_left (v+1) (show x+s+1 ≤ x+1431 by omega)
    rw [Nat.mul_add (v+1) (x+s) 1,Nat.mul_one] at g;omega
  have upper : (v+1)*y ≤ u := by
    rw [Nat.mul_add,Nat.add_mul v 1 z,Nat.one_mul] at right
    omega
  have fee : 3^12*(x+1431)<y := margin t
  calc
    3^12*(l+1)  ≤  3^12*((v+1)*(x+1431)) := Nat.mul_le_mul_left _ lower
    _ = (v+1)*(3^12*(x+1431)) := by ring
    _ < (v+1)*y := Nat.mul_lt_mul_of_pos_left fee (Nat.succ_pos _)
    _  ≤  u := upper

theorem apart (p j : ℕ) (big : 769 ≤ p) (hj : j ≤ p+7) :
    shortcutStep^[j] (gate p)≠shortcutStep^[j] (9*gate p-1) := by
  let t:=(p-769)/6
  let r:=(p-769)%6
  have form : p=m t+r := by dsimp [t,r,m];omega
  have h:=lift_margin t r
  rw [←form] at h
  let x:=shortcutStep^[m t] (gate p)
  let y:=shortcutStep^[m t] (9*gate p-1)
  have room : 3^12*(x+1)<y := h
  have rigorous:=(upper_bound x 12).trans_lt (room.trans_le (minimum y 12))
  have far : shortcutStep^[12+m t] (gate p)≠shortcutStep^[12+m t] (9*gate p-1) := by
    rw [iterate_add_apply _ 12 (m t) (gate p),iterate_add_apply _ 12 (m t) (9*gate p-1)]
    change shortcutStep^[12] x≠shortcutStep^[12] y;omega
  have lim : j ≤ 12+m t := by dsimp [r] at form;omega
  intro same;apply far
  rw [show 12+m t=(12+m t-j)+j by omega,iterate_add_apply _ (12+m t-j) j (gate p),
    iterate_add_apply _ (12+m t-j) j (9*gate p-1),same]

theorem residual (p j : ℕ) (big : 769 ≤ p) (hj : j ≤  max 768 (gate p).log2) :
    2<shortcutStep^[j] (gate p) ∧ gate p<196609*shortcutStep^[j] (gate p) ∧
    shortcutStep^[j] (gate p)≠shortcutStep^[j] (9*gate p-1) := by
  have pow:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16 ≤ p by omega)
  have large : 500000<gate p := by unfold gate;omega
  have log : (gate p).log2<p+8 := by
    apply (Nat.log2_lt (by omega : gate p≠0)).mpr
    unfold gate;rw [pow_add];omega
  have lim : j ≤ p+7 := by omega
  have bound (k : ℕ) (lea : k ≤ p) : gate p ≤ 1430*shortcutStep^[k] (gate p) := by
    apply ExactGateReflection.bound (by decide)
    refine ⟨2^(p-k)*243,?_⟩
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le lea];unfold gate;omega
  have fl : gate p ≤ 183040*shortcutStep^[j] (gate p) := by
    by_cases early : j ≤ p
    · have:=bound j early;omega
    let r:=j-p
    have rem : r ≤ 7 := by dsimp [r];omega
    have f:=minimum (shortcutStep^[p] (gate p)) r
    have eq : r+p=j := by dsimp [r];omega
    rw [←iterate_add_apply,eq] at f
    have mul:=Nat.mul_le_mul_right (shortcutStep^[j] (gate p)) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) rem)
    have:=bound p le_rfl;omega
  exact ⟨by omega,by omega,apart p j big lim⟩

#print axioms phase
#print axioms apart
#print axioms residual
end CollatzConjecture.AllDyadicPhysicalGates
