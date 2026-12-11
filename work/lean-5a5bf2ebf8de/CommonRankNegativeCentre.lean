import Collatz.Community.Ledger.CommonRankParentTail

namespace CollatzConjecture.CommonRankNegativeCentre
open Function CommonRankParentTail

/-- A positive ordinary word for the row-224 residue −1548. -/
theorem merge (w : ℕ) :
    let B:=2095604+2^21*w
    shortcutStep^[21] B=shortcutStep^[21] (9*B-1) := by
  dsimp only
  have form : 9*(2095604+2^21*w)-1=18860435+2^21*(9*w) := by omega
  rw [form,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[21] 2095604=59006 by decide +kernel,
    show shortcutStep^[21] 18860435=59006 by decide +kernel,
    show shortcutSlope 21 2095604=59049 by decide +kernel,
    show shortcutSlope 21 18860435=6561 by decide +kernel]
  ring

private theorem minimum (x k : ℕ) : x ≤ 2^k*shortcutStep^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have e : x ≤ 2*shortcutStep x := by simp only [shortcutStep,Nat.even_iff];split <;> omega
    have f:=Nat.mul_le_mul_left 2 (ih (shortcutStep x))
    rw [pow_succ,iterate_succ_apply]
    exact e.trans (f.trans_eq (by ring))

private theorem run (k u : ℕ) (pu : 0<u) : shortcutStep^[k] (2^k*u-1)=3^k*u-1 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have pos : 0<2^k*u := Nat.mul_pos (Nat.two_pow_pos _) pu
    have step : shortcutStep (2^(k+1)*u-1) = 2^k*(3*u)-1 := by
      have e : 2^(k+1)*u=2*(2^k*u) := by rw [pow_succ];ring
      have f : 2^k*(3*u)=3*(2^k*u) := by ring
      rw [e,f];simp only [shortcutStep,Nat.even_iff]
      split <;> omega
    rw [iterate_succ_apply,step,ih _ (by omega),pow_succ]
    congr 1;ring

def source (a : ℕ) := 2^a-1548

private theorem forms (a : ℕ) (large : 28 ≤ a) :
    (∃ w : ℕ, source a=2095604+2^21*w) ∧
    shortcutStep^[28] (source a)=3^11*2^(a-28)-1 := by
  let D:=2^(a-28)
  have dp : 0<D := Nat.two_pow_pos _
  have form : 2^a=268435456*D := by
    calc
      2^a=2^(28+(a-28)) := congrArg (fun e : ℕ => 2^e) (by omega)
      _=_ := by rw [pow_add];rfl
  have exactS : source a=268433908+2^28*(D-1) := by unfold source;omega
  refine ⟨⟨128*D-1,by unfold source;omega⟩,?_⟩
  rw [exactS,shortcutIterate_add_pow,
    show shortcutStep^[28] 268433908=177146 by decide +kernel,
    show shortcutSlope 28 268433908=177147 by decide +kernel]
  change 177146+177147*(D-1)=177147*D-1
  omega

/-- The discounted endpoints alone cannot pay at any clock up to the
source exponent, even though the two arms already agree at clock 21. -/
theorem survives {a j : ℕ} (large : 28 ≤ a) (limit : j ≤ a) :
    source a ≤ budget*shortcutStep^[j] (source a) := by
  by_cases early : j ≤ 28
  · exact (minimum _ j).trans (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) early).trans (by decide : 2^28 ≤ budget)))
  obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le (show 28 ≤ j by omega)
  have rem : k ≤ a-28 := by omega
  let u:=3^11*2^(a-28-k)
  have up : 0<u := by dsimp [u];positivity
  have split : 3^11*2^(a-28)=2^k*u := by
    have pw : (2:ℕ)^k*2^(a-28-k)=2^(a-28) := by rw [←pow_add,Nat.add_sub_of_le rem]
    change 3^11*2^(a-28)=2^k*(3^11*2^(a-28-k))
    rw [←pw];ring
  have at28:=(forms a large).2
  have tail : shortcutStep^[j] (source a)=3^k*u-1 := by
    rw [show j=k+28 by omega,iterate_add_apply,at28,split,run _ _ up]
  have more:=Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) k)
  have monotone : shortcutStep^[28] (source a) ≤ shortcutStep^[j] (source a) := by
    rw [at28,split,tail];omega
  exact (minimum _ 28).trans (Nat.mul_le_mul (by decide : (2:ℕ)^28 ≤ budget) monotone)

def exponent (t : ℕ) := 774+6*t

theorem row (t : ℕ) :
    let a:=exponent t
    ∃ k : ℕ, source a=244+288*k ∧ ¬2^19 ∣ 56+72*k ∧
      shortcutStep^[21] (source a)=shortcutStep^[21] (9*source a-1) ∧
      ∀ j ≤ max 768 (source a).log2, source a ≤ budget*shortcutStep^[j] (source a) := by
  dsimp only
  let a:=exponent t
  have large : 774 ≤ a := by dsimp [a,exponent];omega
  have mod (t : ℕ) : 2^(exponent t)%576=64 := by
    induction t with
    | zero => decide +kernel
    | succ t ih =>
      have step : exponent (t+1)=exponent t+6 := by unfold exponent;omega
      rw [step,pow_add,Nat.mul_mod,ih];decide
  have md:=mod t
  change 2^a%576=64 at md
  have lo:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 12 ≤ a)
  change 4096 ≤ 2^a at lo
  have form : source a=244+288*(source a/288) ∧ (source a/288)%2=0 := by
    dsimp [source];omega
  have miss : ¬2^19 ∣ 56+72*(source a/288) := by
    intro h
    obtain ⟨q,eq⟩:=(by decide : (16:ℕ) ∣ 2^19).trans h
    omega
  obtain ⟨⟨w,ew⟩,_⟩:=forms a (by omega)
  have join:=merge w
  change shortcutStep^[21] (2095604+2^21*w)=shortcutStep^[21] (9*(2095604+2^21*w)-1) at join
  rw [←ew] at join
  have sp : source a ≠ 0 := by dsimp [source];omega
  have log : (source a).log2<a := (Nat.log2_lt sp).mpr (by dsimp [source];omega)
  refine ⟨_,form.1,miss,join,?_⟩
  intro j hj
  change j ≤ max 768 (source a).log2 at hj
  exact survives (by omega : 28 ≤ a) (hj.trans (max_le (by omega) log.le))
#print axioms merge
#print axioms survives
#print axioms row
end CollatzConjecture.CommonRankNegativeCentre
