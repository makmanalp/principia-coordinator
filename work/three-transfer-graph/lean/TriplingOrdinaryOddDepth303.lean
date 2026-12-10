import Collatz.Ledger.MixedResiduesMore

/-! # An ordinary meeting on the guarded odd-depth 303 family

The two physical inputs meet after the same number of ordinary shortcut
steps. The length is 2e+6 at every admitted depth 2e+1. -/

namespace CollatzConjecture.TriplingOrdinaryOddDepth303

private theorem turn (u : ℕ) : shortcutStep^[2] (1+4*u) = 1+3*u := by
  have h := shortcutIterate_add_pow 2 1 u
  rw [show shortcutStep^[2] 1 = 1 by decide +kernel,
      show shortcutSlope 2 1 = 3 by decide +kernel] at h
  exact h

/-- Each OH consumes two factors of 2 from the perturbation and contributes one 3. -/
private theorem turns (e n : ℕ) :
    shortcutStep^[2*e] (1+2^(2*e)*n) = 1+3^e*n := by
  induction e generalizing n with
  | zero => simp
  | succ e ih =>
    have index : 2*(e+1)=2*e+2 := by omega
    have start : 1+2^(2*e+2)*n=1+4*(2^(2*e)*n) := by rw [pow_add]; ring
    have after : 1+3*(2^(2*e)*n)=1+2^(2*e)*(3*n) := by ring
    rw [index, Function.iterate_add_apply, start, turn, after, ih, pow_succ]
    ring

private theorem tails (m : ℕ) :
    shortcutStep^[5] (6+32*m)=2+9*m ∧
    shortcutStep^[5] (16+96*m)=2+9*m := by
  have lower := shortcutIterate_add_pow 5 6 m
  have upper := shortcutIterate_add_pow 5 16 (3*m)
  rw [show shortcutStep^[5] 6 = 2 by decide +kernel,
      show shortcutSlope 5 6 = 9 by decide +kernel] at lower
  rw [show shortcutStep^[5] 16 = 2 by decide +kernel,
      show shortcutSlope 5 16 = 3 by decide +kernel] at upper
  constructor
  · exact lower
  · norm_num [← Nat.mul_assoc] at upper
    exact upper

private theorem join_steps (e b y z dest : ℕ) (first : shortcutStep b=y)
    (middle : shortcutStep^[2*e] y=z) (last : shortcutStep^[5] z=dest) :
    shortcutStep^[2*e+6] b=dest := by
  have at_middle : shortcutStep^[2*e+1] b=z := by
    rw [Function.iterate_succ_apply, first, middle]
  rw [show 2*e+6=5+(2*e+1) by omega, Function.iterate_add_apply, at_middle, last]

/-- The quotient is a positive 303 parent, and both exact physical iterates meet. -/
theorem ordinary_meet (e n : ℕ) (he : 2≤e) (hn : 0<n)
    (binary : 3^(e+2)*n%32=13) (ternary : 2^(2*e+1)*n%27=2) :
    let C := (2^(2*e+1)*n+1)/3
    0<C ∧ C%144=91 ∧
      shortcutStep^[2*e+6] C = (3^(e+2)*n+19)/32 ∧
      shortcutStep^[2*e+6] (9*C-1) = (3^(e+2)*n+19)/32 := by
  let y := 2^(2*e)*n
  let x := 3^e*n
  let C := (2^(2*e+1)*n+1)/3
  change 0<C ∧ C%144=91 ∧ _ ∧ _
  have twice : 2^(2*e+1)*n=2*y := by dsimp [y]; rw [pow_succ]; ring
  have nine : 3^(e+2)*n=9*x := by dsimp [x]; rw [pow_add]; ring
  rw [twice] at ternary
  rw [nine] at binary
  have quotient : C=(2*y+1)/3 := by dsimp only [C]; rw [twice]
  have split27 : 2*y=27*((2*y)/27)+2 := by omega
  have mod9 : C=9*((2*y)/27)+1 := by omega
  have triple : 3*C=2*y+1 := by omega
  obtain ⟨d,hd⟩ : ∃ d : ℕ, 2*e=4+d := ⟨2*e-4,by omega⟩
  have mul16 : y=16*(2^d*n) := by dsimp only [y]; rw [hd,pow_add]; ring
  have mod16 : C%16=11 := by omega
  have row : C%144=91 := by omega
  have y_pos : 0<y := Nat.mul_pos (by positivity) hn
  have c_pos : 0<C := by omega
  have lower : shortcutStep C=1+y := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have upper : shortcutStep (9*C-1)=1+3*y := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  have up_middle : shortcutStep^[2*e] (1+3*y)=1+3*x := by
    rw [show 1+3*y=1+2^(2*e)*(3*n) by dsimp only [y]; ring,turns]
    dsimp only [x]
    ring
  -- Since 25*9=1+7*32, the binary guard is exactly x=5 mod32.
  have residue : x%32=5 := by
    have mult : (25*(9*x))%32=5 := by rw [Nat.mul_mod, binary]
    have eq : 25*(9*x)=32*(7*x)+x := by ring
    rw [eq] at mult
    omega
  let m := x/32
  have rep : x=5+32*m := by dsimp only [m]; omega
  have lo_last : shortcutStep^[5] (1+x)=2+9*m := by
    rw [show 1+x=6+32*m by omega]
    exact (tails m).1
  have hi_last : shortcutStep^[5] (1+3*x)=2+9*m := by
    rw [show 1+3*x=16+96*m by omega]
    exact (tails m).2
  have endval : (3^(e+2)*n+19)/32=2+9*m := by rw [nine,rep]; omega
  refine ⟨c_pos,row,?_,?_⟩
  · rw [endval]
    exact join_steps e C _ _ _ lower (turns e n) lo_last
  · rw [endval]
    exact join_steps e (9*C-1) _ _ _ upper up_middle hi_last

private theorem iterate_label {P : ℕ → Prop} (hp : ∀ q, P q ↔ P (shortcutStep q))
    (m q : ℕ) : P q ↔ P (shortcutStep^[m] q) := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (hp q).trans (ih _)

/-- The guarded physical 303 comparison follows from ordinary invariance alone. -/
theorem physical_q {P : ℕ → Prop} (hp : ∀ q, P q ↔ P (shortcutStep q))
    (e n : ℕ) (he : 2≤e) (hn : 0<n)
    (binary : 3^(e+2)*n%32=13) (ternary : 2^(2*e+1)*n%27=2) :
    let C := (2^(2*e+1)*n+1)/3
    P C ↔ P (9*C-1) := by
  let C := (2^(2*e+1)*n+1)/3
  obtain ⟨_,_,lo,hi⟩ := ordinary_meet e n he hn binary ternary
  have left := iterate_label hp (2*e+6) C
  have right := iterate_label hp (2*e+6) (9*C-1)
  rw [lo] at left
  rw [hi] at right
  exact left.trans right.symm

#print axioms ordinary_meet
#print axioms physical_q

end CollatzConjecture.TriplingOrdinaryOddDepth303
