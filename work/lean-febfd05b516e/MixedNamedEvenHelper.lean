import Collatz.Community.Ledger.SeparateWalletWitness
import Collatz.Community.Ledger.CommonRankIndependentWall
namespace CollatzConjecture.MixedNamedEvenHelper
open Function
open private minimum run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall
open private triple from Collatz.Community.Ledger.SeparateWalletWitness
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

def a (t : ℕ) := 770+6*t
def B (t : ℕ) := 2^(a t)-12
def c (t : ℕ) := 72*2^(a t)-854
private theorem factor (t j : ℕ) (h : j ≤ a t) :
    (2:ℕ)^(a t)=2^j*2^(a t-j) := by rw [←pow_add,Nat.add_sub_of_le h]

theorem named (t : ℕ) : c t=10+288*(B t/4) := by
  have f:=factor t 2 (by unfold a;omega)
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 12 ≤ a t by unfold a;omega)
  unfold c B;change 2^(a t)=4*_ at f;omega

theorem lower9 (t : ℕ) : shortcutStep^[9] (c t)=27*2^(a t-6)-5 := by
  let u:=(2:ℕ)^(a t-6)
  have p : 0<u := Nat.two_pow_pos _
  have f:=factor t 6 (by unfold a;omega)
  change 2^(a t)=64*u at f
  have eq : c t=3754+2^9*(9*(u-1)) := by unfold c;omega
  rw [eq,shortcutIterate_add_pow,show shortcutStep^[9] 3754=22 by decide +kernel,
    show shortcutSlope 9 3754=3 by decide +kernel]
  change 22+3*(9*(u-1))=27*u-5;omega

theorem upper62 (t : ℕ) : shortcutStep^[62] (9*c t-1)=3^35*2^(a t-59)-1 := by
  let u:=(2:ℕ)^(a t-59)
  have p : 0<u := Nat.two_pow_pos _
  have f:=factor t 59 (by unfold a;omega)
  change 2^(a t)=576460752303423488*u at f
  let d : ℕ:=2^62*81-7687
  have eq : 9*c t-1=d+2^62*(81*(u-1)) := by unfold c d;omega
  rw [eq,shortcutIterate_add_pow,show shortcutStep^[62] d=3^35-1 by decide +kernel,
    show shortcutSlope 62 d=3^31 by decide +kernel]
  change (3:ℕ)^35-1+3^31*(81*(u-1))=3^35*u-1;omega

theorem outer_sizes (t : ℕ) :
    81000*B t+300<196609*shortcutStep^[9] (c t) ∧
    196609*shortcutStep^[62] (9*c t-1)≤81000*B t := by
  rw [lower9,upper62];unfold B
  have f:=factor t 6 (by unfold a;omega)
  have h:=factor t 59 (by unfold a;omega)
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 12≤a t-6 by unfold a;omega)
  have q:=Nat.two_pow_pos (a t-59)
  omega

private theorem block (t m : ℕ) (lim : 3*m≤a t-6) :
    let v:=27*2^(a t-6-3*m)
    shortcutStep^[3*m+9] (c t)=9^m*v-5 ∧
    shortcutStep^[9] (c t)≤ shortcutStep^[3*m+9] (c t) := by
  let v:=27*2^(a t-6-3*m)
  have vp : 5≤v := by have:=Nat.two_pow_pos (a t-6-3*m);dsimp [v];omega
  have pow : (2:ℕ)^(a t-6)=2^(3*m)*2^(a t-6-3*m) := by rw [←pow_add];congr 1;omega
  have f : 27*2^(a t-6)=2^(3*m)*v := by rw [pow];dsimp [v];ring
  have e : shortcutStep^[3*m+9] (c t)=9^m*v-5 := by rw [iterate_add_apply,lower9,f,triple m v vp]
  refine ⟨e,?_⟩;rw [lower9,f,e]
  have le : (2:ℕ)^(3*m)≤9^m := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right v le) _

private theorem floor0 (t j : ℕ) (lim : j≤a t+3) : c t≤2048*shortcutStep^[j] (c t) := by
  by_cases early : j≤9
  · exact (minimum _ j).trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) early).trans (by decide)))
  let m:=(j-9)/3
  let r:=(j-9)%3
  have sum : j=r+(3*m+9) := by dsimp [r,m];omega
  have room : 3*m≤a t-6 := by dsimp [m];omega
  have rem : r≤2 := by dsimp [r];omega
  have small:=minimum (shortcutStep^[3*m+9] (c t)) r
  have rwit : shortcutStep^[r] (shortcutStep^[3*m+9] (c t))=shortcutStep^[j] (c t) := by
    rw [←iterate_add_apply,←sum]
  rw [rwit] at small
  have cap := Nat.mul_le_mul_right (shortcutStep^[j] (c t)) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) rem)
  have low:=(block t m room).2
  have ini:=minimum (c t) 9
  omega

theorem lower_floor (t j : ℕ) (lim : j≤a t+7) : c t≤32768*shortcutStep^[j] (c t) := by
  by_cases h : j≤a t+3
  · have:=floor0 t j h;omega
  let d:=j-(a t+3)
  have dm : d≤4 := by dsimp [d];omega
  have eq : j=d+(a t+3) := by dsimp [d];omega
  have e : shortcutStep^[d] (shortcutStep^[a t+3] (c t))=shortcutStep^[j] (c t) := by rw [←iterate_add_apply,←eq]
  have s:=minimum (shortcutStep^[a t+3] (c t)) d
  rw [e] at s
  have cap:=Nat.mul_le_mul_right (shortcutStep^[j] (c t)) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) dm)
  have ini:=floor0 t (a t+3) (by omega)
  omega

private theorem exits (t : ℕ) :
    let g:=254+2*t
    shortcutStep^[a t+3] (c t)=243*9^g-10 ∧
    shortcutStep^[a t+3] (9*c t-1)=3^(a t-24)-1 := by
  let g:=254+2*t
  have aa : a t=3*g+8 := by dsimp [g,a];omega
  have b:=(block t g (by omega)).1
  rw [show a t-6-3*g=2 by omega] at b
  change shortcutStep^[3*g+9] (c t)=9^g*108-5 at b
  constructor
  · rw [show a t+3=2+(3*g+9) by omega,iterate_add_apply,b]
    have p:=Nat.pow_pos (by decide : 0<(9:ℕ)) (n:=g)
    rw [show 9^g*108-5=103+2^2*(27*(9^g-1)) by omega,shortcutIterate_add_pow,
      show shortcutStep^[2] 103=233 by decide,show shortcutSlope 2 103=9 by decide]
    change 233+9*(27*(9^g-1))=243*9^g-10;omega
  · conv_lhs => rw [show a t+3=(a t-59)+62 by omega,iterate_add_apply,upper62,Nat.mul_comm (3^35),run _ _ (by decide)]
    rw [←pow_add];congr 2;omega

theorem no_contact (t j : ℕ) (lim : j≤a t+7) :
    shortcutStep^[j] (c t)≠shortcutStep^[j] (9*c t-1) := by
  let g:=254+2*t
  let L:=shortcutStep^[a t+3] (c t)
  let U:=shortcutStep^[a t+3] (9*c t-1)
  have f : L=243*9^g-10 := (exits t).1
  have h : U=3^(a t-24)-1 := (exits t).2
  have exp : 2*g+10≤a t-24 := by dsimp [g,a];omega
  have pw:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) exp
  rw [pow_add,pow_mul,show (3:ℕ)^2=9 by decide] at pw
  have p:=Nat.pow_pos (by decide : 0<(9:ℕ)) (n:=g)
  have room : 3^4*(L+1)<U := by omega
  have z:=(upper_bound L 4).trans_lt (room.trans_le (minimum U 4))
  have neq : shortcutStep^[a t+7] (c t)≠shortcutStep^[a t+7] (9*c t-1) := by
    rw [show a t+7=4+(a t+3) by omega,iterate_add_apply _ 4 (a t+3) (c t),iterate_add_apply _ 4 (a t+3) (9*c t-1)]
    change shortcutStep^[4] L≠shortcutStep^[4] U
    omega
  intro e;apply neq
  rw [show a t+7=(a t+7-j)+j by omega,iterate_add_apply _ (a t+7-j) j (c t),iterate_add_apply _ (a t+7-j) j (9*c t-1),e]

theorem residual (t j : ℕ) (lim : j ≤ max 768 (c t).log2) :
    2<shortcutStep^[j] (c t) ∧ c t<196609*shortcutStep^[j] (c t) ∧
    shortcutStep^[j] (c t)≠shortcutStep^[j] (9*c t-1) := by
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤a t by unfold a;omega)
  have cpos : 100000<c t := by unfold c;omega
  have log : (c t).log2<a t+7 := by
    apply (Nat.log2_lt (by omega : c t≠0)).mpr
    rw [pow_add];unfold c;omega
  have h : j≤a t+7 := by
    have biga : 770 ≤ a t := by unfold a;omega
    omega
  have fl:=lower_floor t j h
  exact ⟨by omega,by omega,no_contact t j h⟩
#print axioms named
#print axioms outer_sizes
#print axioms residual
end CollatzConjecture.MixedNamedEvenHelper
