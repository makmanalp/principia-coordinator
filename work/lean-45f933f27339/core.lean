import Mathlib
import Mathlib.Data.Nat.Size
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-! # Bounded clocks on the sparse Mersenne progression

This formalizes the bounded-clock obstruction of @adriendeliege (Principia
findings n-73285e5f4e). All arithmetic and dynamics use the ordinary
project shortcutStep. The certificate-data identification is separate.
-/

/-! Arithmetic of the sparse Mersenne witnesses from findings n-73285e5f4e.
The two coordinates in request_coordinates are the index requested by the
one-family certificate and the orbit whose survival licenses that request. -/
namespace CollatzConjecture.TriplingMersenneArithmetic

def exponent (j : ℕ) : ℕ := 253 + 4374*j

def parentIndex (j : ℕ) : ℕ := (2^(exponent j+1)-4)/27

theorem power_eq (j : ℕ) : 2^(exponent j+1) = 27*parentIndex j+4 := by
  have base : 2^254 ≡ 4 [MOD 27] := by decide
  have period : 2^4374 ≡ 1 [MOD 27] := by
    rw [show 4374=18*243 by decide, pow_mul]
    simpa using (show 2^18 ≡ 1 [MOD 27] by decide).pow 243
  have residue : 2^(exponent j+1) ≡ 4 [MOD 27] := by
    rw [show exponent j+1=254+4374*j by unfold exponent; omega, pow_add, pow_mul]
    simpa only [one_pow, Nat.mul_one] using base.mul (period.pow j)
  change 2^(exponent j+1)%27=4%27 at residue
  unfold parentIndex
  generalize h : 2^(exponent j+1) = n at residue ⊢
  have split := Nat.mod_add_div n 27
  rw [residue] at split
  have eq : n=27*(n/27)+4 := by omega
  conv_rhs => rw [eq]
  simpa using eq

theorem start_eq (j : ℕ) : 3*(5+72*parentIndex j)+17=2^(exponent j+4) := by
  rw [show exponent j+4=(exponent j+1)+3 by omega, pow_add, power_eq]
  ring

theorem request_coordinates (j : ℕ) :
    ∃ t : ℕ, parentIndex j = 948+512*t ∧ 2^(exponent j)-1=12799+6912*t := by
  have bud : 15 ≤ exponent j+1 := by unfold exponent; omega
  have large : (2:ℕ)^15 ≤ 2^(exponent j+1) :=
    Nat.pow_le_pow_right (by decide) bud
  have hp := power_eq j
  have split : 2^(exponent j+1)=512*2^(exponent j+1-9) := by
    conv_lhs => rw [show exponent j+1=9+(exponent j+1-9) by omega, pow_add]
    norm_num
  have hc := congrArg (fun n : ℕ => 19*n) (hp.symm.trans split)
  let t := (parentIndex j-948)/512
  have ht : parentIndex j=948+512*t := by
    dsimp [t]
    omega
  refine ⟨t,ht,?_⟩
  rw [pow_succ] at hp
  omega

#print axioms power_eq
#print axioms start_eq
#print axioms request_coordinates
end CollatzConjecture.TriplingMersenneArithmetic

/-! Natural offsets for the signed Mersenne germs of the one-family obstruction.
The offsets are the negatives of three times the signed shortcut orbits of
-17/3 and -459. The associated leading factors are positive odd numbers. -/
namespace CollatzConjecture.TriplingMersenneOffsets

def bit (x : ℕ) : ℕ := if x % 2 = 0 then 0 else 1

def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x-3) / 2

def z (start : ℕ) : ℕ → ℕ
  | 0 => start
  | i+1 => step (z start i)

def odds (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => odds start i + bit (z start i)

/-- After hitting offset 3, its value stays fixed and every tick is odd. -/
theorem fixed_tail {s m : ℕ} (h : z s m = 3) (t : ℕ) :
    z s (m+t) = 3 ∧ odds s (m+t) = odds s m + t := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    change step (z s (m+t)) = 3 ∧ odds s (m+t) + bit (z s (m+t)) = _
    rw [ih.1, ih.2]
    simp [bit, step, Nat.add_assoc]

theorem left_tail (t : ℕ) :
    z 17 (4+t) = 3 ∧ odds 17 (4+t) = 1+t := by
  exact fixed_tail (s := 17) (m := 4) (by decide) t

theorem right_tail (t : ℕ) :
    z 1377 (12+t) = 3 ∧ odds 1377 (12+t) = 2+t := by
  exact fixed_tail (s := 1377) (m := 12) (by decide) t

private theorem left_range (i : ℕ) : 0 < z 17 i ∧ z 17 i ≤ 2064 := by
  by_cases h : i < 4
  · interval_cases i <;> decide
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
    rw [(left_tail t).1]
    decide

private theorem right_range (i : ℕ) : 0 < z 1377 i ∧ z 1377 i ≤ 2064 := by
  by_cases h : i < 12
  · interval_cases i <;> decide
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    rw [(right_tail t).1]
    decide

theorem left_positive (i : ℕ) : 0 < z 17 i := (left_range i).1

theorem right_positive (i : ℕ) : 0 < z 1377 i := (right_range i).1

theorem left_bounded (i : ℕ) : z 17 i ≤ 2064 := (left_range i).2

theorem right_bounded (i : ℕ) : z 1377 i ≤ 2064 := (right_range i).2

theorem coeff_odd (s i : ℕ) : Odd ((3:ℕ)^(odds s i)) :=
  (show Odd (3:ℕ) by decide).pow

theorem right_coeff_odd (i : ℕ) : Odd (81*(3:ℕ)^(odds 1377 i)) :=
  (show Odd (81:ℕ) by decide).mul (coeff_odd 1377 i)

/-- The left leading factor is exactly 27 times the right leading factor once
both signed arms have entered their common fixed point. -/
theorem coeff_ratio (t : ℕ) :
    3^(odds 17 (12+t)) = 27*(81*3^(odds 1377 (12+t))) := by
  have hl := (fixed_tail (s := 17) (m := 12) (by decide) t).2
  rw [hl, (right_tail t).2]
  change 3^(9+t) = 27*(81*3^(2+t))
  rw [pow_add, pow_add]
  ring

theorem separated (i : ℕ) :
    z 17 i ≠ z 1377 i ∨ (3:ℕ)^(odds 17 i) ≠ 81*3^(odds 1377 i) := by
  by_cases h : i < 12
  · left
    interval_cases i <;> decide
  · right
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    rw [coeff_ratio]
    have hp : 0 < (3:ℕ)^(odds 1377 (12+t)) := by positivity
    omega

#print axioms separated
#print axioms left_bounded
#print axioms right_bounded
end CollatzConjecture.TriplingMersenneOffsets

namespace CollatzConjecture.TriplingMersenneNoMeet
open TriplingMersenneOffsets

/-- One shortcut step preserves the affine identity after updating the offset. -/
private theorem one_step {x q y : ℕ} (h : 3*x+q = 2*y) :
    3*shortcutStep x + step q = 3^(bit q)*y := by
  by_cases eq : q%2=0
  · have even : Even x := Nat.even_iff.mpr (by omega)
    simp only [shortcutStep, ite_eq_left even, step, bit, ite_eq_left eq, pow_zero, one_mul]
    omega
  · have odd : ¬Even x := fun h₀ => by have := Nat.even_iff.mp h₀; omega
    simp only [shortcutStep, ite_eq_right odd, step, bit, ite_eq_right eq, pow_one]
    omega

/-- Clearing the starting denominator three gives an exact physical iterate. -/
theorem lift {m b A E : ℕ} (h : 3*m+b=A*2^E) (i : ℕ) (hi : i≤E) :
    3*shortcutStep^[i] m + z b i = (A*3^(odds b i))*2^(E-i) := by
  induction i with
  | zero => simpa [z, odds] using h
  | succ i ih =>
    have old := ih (by omega)
    have evenLift : 3*shortcutStep^[i] m+z b i =
        2*((A*3^(odds b i))*2^(E-(i+1))) := by
      rw [old, show E-i = (E-(i+1))+1 by omega, pow_succ]
      ring
    rw [Function.iterate_succ_apply']
    change 3*shortcutStep (shortcutStep^[i] m)+step (z b i) =
      (A*3^(odds b i + bit (z b i)))*2^(E-(i+1))
    rw [one_step evenLift, pow_add]
    ring

/-- Two physical iterates cannot agree in the first H shortcut steps of
the Mersenne family, given sixteen bits of reserve beyond H. -/
theorem no_meet {H E u i g : ℕ} (reserve : H+16≤E) (eqn : 3*u+17=2^E)
    (hi : i≤H) (hg : g≤H) : shortcutStep^[i] u ≠ shortcutStep^[g] (81*u) := by
  have startR : 3*(81*u)+1377 = 81*2^E := by
    calc 3*(81*u)+1377 = 81*(3*u+17) := by ring
         _ = 81*2^E := by rw [eqn]
  have hl := lift (A:=1) (by simpa using eqn) i (show i≤E by omega)
  have hr := lift startR g (show g≤E by omega)
  simp only [one_mul] at hl
  rw [Nat.mul_comm (3^(odds 17 i)) _] at hl
  rw [Nat.mul_comm (81*3^(odds 1377 g)) _] at hr
  intro meet
  rw [← meet] at hr
  have zl : 4096 ∣ 3*shortcutStep^[i] u + z 17 i := by
    rw [hl]
    exact ((pow_dvd_pow 2 (show 12 ≤ E-i by omega)) :
      (2:ℕ)^12 ∣ 2^(E-i)).trans (dvd_mul_right _ _)
  have zr : 4096 ∣ 3*shortcutStep^[i] u + z 1377 g := by
    rw [hr]
    exact ((pow_dvd_pow 2 (show 12 ≤ E-g by omega)) :
      (2:ℕ)^12 ∣ 2^(E-g)).trans (dvd_mul_right _ _)
  have modEq : z 17 i ≡ z 1377 g [MOD 4096] :=
    Nat.ModEq.add_left_cancel' _ ((Nat.modEq_zero_iff_dvd.mpr zl).trans
      (Nat.modEq_zero_iff_dvd.mpr zr).symm)
  have sameOffset : z 17 i = z 1377 g := by
    change z 17 i % 4096 = z 1377 g % 4096 at modEq
    have := left_bounded i
    have := right_bounded g
    omega
  rw [← sameOffset] at hr
  have same := hl.symm.trans hr
  have sameClock : i=g := by
    rcases lt_trichotomy i g with hlt|h|hgt
    · exfalso
      apply adaptive_not_dvd_of_short (show E-g < E-i by omega)
        ((by decide : Odd 81).mul (coeff_odd 1377 g))
      rw [← same]
      exact dvd_mul_right _ _
    · exact h
    · exfalso
      apply adaptive_not_dvd_of_short (show E-i < E-g by omega) (coeff_odd 17 i)
      rw [same]
      exact dvd_mul_right _ _
  subst g
  have sameCoeff := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (E-i)) same
  exact (separated i).elim (fun bad => bad sameOffset) (fun bad => bad sameCoeff)

#print axioms lift
#print axioms no_meet
end CollatzConjecture.TriplingMersenneNoMeet

/-! Bounded forward meetings for the six purchase-free letters of n-73285e5f4e.
The odd fork A expands to ODDI, and its reverse J to OHHI. -/

namespace CollatzConjecture.TriplingPurchaseFreeMeet

open Function

inductive Letter
  | H | D | O | I | A | J
  deriving DecidableEq

def step : Letter → ℕ → Option ℕ
  | .H, x => if x%2=0 then some (x/2) else none
  | .D, x => some (2*x)
  | .O, x => if x%2=1 then some ((3*x+1)/2) else none
  | .I, x => if x%3=2 then some ((2*x-1)/3) else none
  | .A, x => if x%2=1 then some (4*x+1) else none
  | .J, x => if x%8=5 then some ((x-1)/4) else none

def follow : List Letter → ℕ → Option ℕ
  | [], x => some x
  | l :: w, x => (step l x).bind (follow w)

theorem expand_A {x : ℕ} (odd : x%2=1) :
    follow [.O,.D,.D,.I] x = step .A x := by
  have adm : (2*(2*((3*x+1)/2)))%3=2 := by omega
  simp [follow, step, odd, adm]
  omega

theorem expand_J {x : ℕ} (guard : x%8=5) :
    follow [.O,.H,.H,.I] x = step .J x := by
  have odd : x%2=1 := by omega
  have e₁ : ((3*x+1)/2)%2=0 := by omega
  have e₂ : ((3*x+1)/2/2)%2=0 := by omega
  have r : ((3*x+1)/2/2/2)%3=2 := by omega
  simp only [follow, step, guard, odd, e₁, e₂, r, ite_true, Option.bind_some]
  congr 1
  omega

/-- The sum of the two forward iteration counts is at most k. -/
def MeetWithin (k x y : ℕ) : Prop :=
  ∃ a b : ℕ, a+b ≤ k ∧ shortcutStep^[a] x = shortcutStep^[b] y

private theorem symm {k x y : ℕ} (h : MeetWithin k x y) : MeetWithin k y x := by
  obtain ⟨a,b,h,e⟩ := h
  exact ⟨b,a,by omega,e.symm⟩

private theorem join {k l x y z : ℕ} (xy : MeetWithin k x y) (yz : MeetWithin l y z) :
    MeetWithin (k+l) x z := by
  obtain ⟨a,b,hab,e⟩ := xy
  obtain ⟨c,d,hcd,e'⟩ := yz
  refine ⟨c+a,b+d,by omega,?_⟩
  calc
    shortcutStep^[c+a] x = shortcutStep^[c] (shortcutStep^[a] x) := iterate_add_apply ..
    _ = shortcutStep^[c] (shortcutStep^[b] y) := congrArg _ e
    _ = shortcutStep^[b] (shortcutStep^[c] y) := by
      rw [← iterate_add_apply, Nat.add_comm c b, iterate_add_apply]
    _ = shortcutStep^[b] (shortcutStep^[d] z) := congrArg _ e'
    _ = shortcutStep^[b+d] z := (iterate_add_apply ..).symm

private theorem even_step {x : ℕ} (h : x%2=0) : shortcutStep x = x/2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem odd_step {x : ℕ} (h : x%2=1) : shortcutStep x = (3*x+1)/2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem forward {x y : ℕ} (h : shortcutStep x = y) : MeetWithin 4 x y :=
  ⟨1,0,by decide,h⟩

private theorem fork {x : ℕ} (odd : x%2=1) : MeetWithin 4 x (4*x+1) := by
  have a : shortcutStep (4*x+1)=6*x+2 := by rw [odd_step (by omega)]; omega
  have b : shortcutStep (6*x+2)=3*x+1 := by rw [even_step (by omega)]; omega
  have c : shortcutStep (3*x+1)=shortcutStep x := by rw [even_step (by omega),odd_step odd]
  refine ⟨1,3,by decide,?_⟩
  change shortcutStep x = shortcutStep (shortcutStep (shortcutStep (4*x+1)))
  rw [a,b,c]

private theorem one_letter {l : Letter} {x y : ℕ} (ok : step l x=some y) :
    MeetWithin 4 x y := by
  cases l with
  | H =>
    by_cases h : x%2=0 <;> simp [step,h] at ok
    exact forward ((even_step h).trans ok)
  | D =>
    simp [step] at ok
    subst y
    apply symm <| forward ?_
    rw [even_step (by omega)]
    omega
  | O =>
    by_cases h : x%2=1 <;> simp [step,h] at ok
    exact forward ((odd_step h).trans ok)
  | I =>
    by_cases h : x%3=2 <;> simp [step,h] at ok
    subst y
    apply symm <| forward ?_
    rw [odd_step (by omega)]
    omega
  | A =>
    by_cases h : x%2=1 <;> simp [step,h] at ok
    subst y
    exact fork h
  | J =>
    by_cases h : x%8=5 <;> simp [step,h] at ok
    have ho : y%2=1 := by omega
    rw [show x=4*y+1 by omega]
    exact symm (fork ho)

theorem one_arm {w : List Letter} {x y : ℕ} (ok : follow w x=some y) :
    MeetWithin (4*w.length) x y := by
  induction w generalizing x with
  | nil =>
    simp [follow] at ok
    exact ⟨0,0,by decide,ok⟩
  | cons l w ih =>
    cases hs : step l x with
    | none => simp [follow,hs] at ok
    | some z =>
      have tail : follow w z=some y := by simpa [follow,hs] using ok
      simpa [Nat.mul_add, Nat.add_comm] using join (one_letter hs) (ih tail)

theorem two_arm {wx wy : List Letter} {x y z : ℕ}
    (hx : follow wx x=some z) (hy : follow wy y=some z) :
    ∃ i j : ℕ, i+j ≤ 4*(wx.length+wy.length) ∧ shortcutStep^[i] x=shortcutStep^[j] y := by
  simpa only [MeetWithin, Nat.mul_add] using join (one_arm hx) (symm (one_arm hy))

theorem bounded_two_arm {L x y z : ℕ} {wx wy : List Letter}
    (lx : wx.length≤L) (ly : wy.length≤L)
    (hx : follow wx x=some z) (hy : follow wy y=some z) :
    ∃ i ≤ 8*L, ∃ j ≤ 8*L, shortcutStep^[i] x=shortcutStep^[j] y := by
  obtain ⟨i,j,bound,e⟩ := two_arm hx hy
  exact ⟨i,by omega,j,by omega,e⟩

#print axioms expand_A
#print axioms expand_J
#print axioms two_arm
#print axioms bounded_two_arm

end CollatzConjecture.TriplingPurchaseFreeMeet

/-! Mersenne sources survive the exact ordinary descent filter used in the
one-family certificate. The first f shortcuts from a positive multiple of 2^f
minus one follow the odd branch. -/
namespace CollatzConjecture.TriplingMersenneSurvival

open TriplingOneFamilySparseRequests

private theorem odd_step {v : ℕ} (hv : 0<v) :
    shortcutStep (2*v-1) = 3*v-1 := by
  have h : ¬ Even (2*v-1) := by
    rintro ⟨w,hw⟩
    omega
  rw [shortcutStep, ite_eq_right h]
  omega

/-- No descent below n occurs within f ticks from a*2^f−1 when the
initial value is already at least n. -/
theorem survives_prefix (n f a : ℕ) (ha : 0<a) (hn : n≤a*2^f-1) :
    drops n f (a*2^f-1) = false := by
  induction f generalizing a with
  | zero => simp only [drops, Nat.not_lt.mpr hn, and_false, decide_false]
  | succ f ih =>
    have e : a*2^(f+1) = 2*(a*2^f) := by rw [pow_succ]; ring
    have e' : (3*a)*2^f = 3*(a*2^f) := by ring
    have hv : 0<a*2^f := by positivity
    have nxt : shortcutStep (a*2^(f+1)-1) = (3*a)*2^f-1 := by
      rw [e, e', odd_step hv]
    have hnext : n ≤ (3*a)*2^f-1 := by rw [e] at hn; rw [e']; omega
    simp only [drops, Nat.not_lt.mpr hn, and_false, decide_false, Bool.false_or, nxt]
    exact ih (3*a) (by positivity) hnext

/-- Actual sparse-support fuel, including the endpoint and J=0. -/
theorem survives (J : ℕ) : drops (2^J-1) (Nat.size (2^J-1)) (2^J-1) = false := by
  have hfull : drops (2^J-1) J (2^J-1) = false := by
    simpa using survives_prefix (2^J-1) J 1 (by decide) (by simp)
  have hle : Nat.size (2^J-1) ≤ J := by
    apply Nat.size_le.mpr
    have pos : 0 < (2:ℕ)^J := by positivity
    omega
  cases h : drops (2^J-1) (Nat.size (2^J-1)) (2^J-1) with
  | false => rfl
  | true =>
    have hp := drops_mono (2^J-1) J _ _ hle h
    simp [hfull] at hp

#print axioms survives
end CollatzConjecture.TriplingMersenneSurvival

namespace CollatzConjecture.TriplingMersenneClockCore
open TriplingMersenneArithmetic
open TriplingPurchaseFreeMeet

/-- On the explicit parent progression, the two ordinary arms miss each
other throughout every clock interval for which sixteen reserve bits remain. -/
theorem no_meeting {H j : ℕ} (large : H+16 ≤ exponent j+4) {i g : ℕ}
    (hi : i ≤ H) (hg : g ≤ H) :
    shortcutStep^[i] (5+72*parentIndex j) ≠ shortcutStep^[g] (81*(5+72*parentIndex j)) :=
  TriplingMersenneNoMeet.no_meet large (start_eq j) hi hg

/-- Legal four-move shortcuts and inverse edges cannot give bounded-word
connections on the Mersenne subfamily either. -/
theorem no_word_pair {L j : ℕ} (large : 8*L+16 ≤ exponent j+4)
    {wx wy : List Letter} {v : ℕ} (lx : wx.length≤L) (ly : wy.length≤L)
    (hx : follow wx (5+72*parentIndex j)=some v) :
    follow wy (81*(5+72*parentIndex j)) ≠ some v := by
  intro hy
  obtain ⟨i,hi,g,hg,meet⟩ := bounded_two_arm lx ly hx hy
  exact no_meeting large hi hg meet

theorem sufficient_index (H : ℕ) : 8*H+16 ≤ exponent H+4 := by
  unfold exponent
  omega

#print axioms no_meeting
#print axioms no_word_pair
end CollatzConjecture.TriplingMersenneClockCore
