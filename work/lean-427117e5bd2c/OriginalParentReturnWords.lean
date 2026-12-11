import Collatz.Ledger.MixedResiduesMore

/-!
# Ordinary returns of the original pair to a smaller original pair

Two finite shortcut calculations certify affine returns. One begins
on the original physical parent profile and preserves the arm order.
The other exchanges the arms. The new parent is always positive and
one modulo nine. Every subsequent dyadic entrance has an address in
the preceding parameter.
-/
namespace CollatzConjecture.OriginalParentReturnWords

open Function

def orient {α : Type*} (reversed : Bool) (x y : α) : α × α :=
  match reversed with
  | false => (x,y)
  | true => (y,x)

/-- The two finite endpoint checks and the two finite slope checks
extend simultaneously to the entire dyadic parent progression. -/
structure ReturnWord where
  clock : ℕ
  parentBase : ℕ
  childBase : ℕ
  odds : ℕ
  gain : ℕ
  reversed : Bool
  arithmetic : 0<parentBase ∧ parentBase<2^clock ∧ 0<childBase ∧
    childBase%9=1 ∧ 2≤odds ∧ 10≤gain ∧ gain*childBase≤parentBase ∧ gain*3^odds≤2^clock
  values : (shortcutStep^[clock] parentBase,shortcutStep^[clock] (9*parentBase-1)) =
    orient reversed childBase (9*childBase-1)
  slopes : (shortcutSlope clock parentBase,9*shortcutSlope clock (9*parentBase-1)) =
    orient reversed (3^odds) (9*3^odds)

def ReturnWord.parent (w : ReturnWord) (t : ℕ) := w.parentBase+2^w.clock*t
def ReturnWord.child (w : ReturnWord) (t : ℕ) := w.childBase+3^w.odds*t

private theorem nine_add {a : ℕ} (pos : 0<a) (b : ℕ) :
    9*(a+b)-1=(9*a-1)+9*b := by rw [Nat.mul_add];omega

theorem ReturnWord.endpoints (w : ReturnWord) (t : ℕ) :
    (shortcutStep^[w.clock] (w.parent t),shortcutStep^[w.clock] (9*w.parent t-1)) =
      orient w.reversed (w.child t) (9*w.child t-1) := by
  have low := shortcutIterate_add_pow w.clock w.parentBase t
  have high : shortcutStep^[w.clock] (9*w.parent t-1) =
      shortcutStep^[w.clock] (9*w.parentBase-1)+(9*shortcutSlope w.clock (9*w.parentBase-1))*t := by
    rw [parent,nine_add w.arithmetic.1,
      show 9*(2^w.clock*t)=2^w.clock*(9*t) by ring,shortcutIterate_add_pow]
    ring
  have target : 9*w.child t-1=(9*w.childBase-1)+(9*3^w.odds)*t := by
    rw [child,nine_add w.arithmetic.2.2.1];ring
  change shortcutStep^[w.clock] (w.parent t)=_ at low
  rw [low,high,target]
  have values := w.values
  have slopes := w.slopes
  cases rev : w.reversed <;>
    simp only [rev,orient,Prod.mk.injEq] at values slopes ⊢ <;>
    obtain ⟨vl,vr⟩ := values <;> obtain ⟨sl,sr⟩ := slopes <;>
    simp only [vl,vr,sl,sr,child,and_self]

theorem ReturnWord.parent_address (w : ReturnWord) (t : ℕ) :
    w.parent t ≡ w.parentBase [MOD 2^w.clock] := by
  change w.parentBase+2^w.clock*t ≡ w.parentBase [MOD 2^w.clock]
  rw [Nat.add_comm]
  exact Nat.ModEq.modulus_mul_add

theorem ReturnWord.child_phase (w : ReturnWord) (t : ℕ) : 0<w.child t ∧ (w.child t)%9=1 := by
  obtain ⟨_,_,cp,phase,odds,_⟩ := w.arithmetic
  have div : 9 ∣ 3^w.odds*t :=
    (show (3:ℕ)^2 ∣ 3^w.odds from pow_dvd_pow 3 odds).trans (dvd_mul_right _ _)
  have hm := ((Nat.modEq_zero_iff_dvd.mpr div).add_left w.childBase)
  change (w.childBase+3^w.odds*t)%9=(w.childBase+0)%9 at hm
  exact ⟨by unfold child;omega,by simpa only [child,Nat.add_zero] using hm.trans phase⟩

theorem ReturnWord.contracts (w : ReturnWord) (t : ℕ) : w.gain*w.child t≤w.parent t := by
  obtain ⟨_,_,_,_,_,_,base,slope⟩ := w.arithmetic
  simpa only [child,parent,Nat.mul_add,←Nat.mul_assoc] using
    Nat.add_le_add base (Nat.mul_le_mul_right t slope)

theorem ReturnWord.smaller (w : ReturnWord) (t : ℕ) : w.child t < w.parent t := by
  have cap := w.contracts t
  have lower := Nat.mul_le_mul_right (w.child t) w.arithmetic.2.2.2.2.2.1
  have pos := (w.child_phase t).1
  omega

def Meet (x y : ℕ) : Prop := ∃ i j : ℕ, shortcutStep^[i] x=shortcutStep^[j] y

private theorem meet_symm (x y : ℕ) : Meet x y ↔ Meet y x :=
  ⟨fun ⟨i,j,h⟩ => ⟨j,i,h.symm⟩,fun ⟨i,j,h⟩ => ⟨j,i,h.symm⟩⟩

private theorem advance (d x y : ℕ) :
    Meet x y ↔ Meet (shortcutStep^[d] x) (shortcutStep^[d] y) := by
  constructor
  · rintro ⟨i,j,eq⟩
    refine ⟨i,j,?_⟩
    rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm i d,Nat.add_comm j d,
      iterate_add_apply,iterate_add_apply,eq]
  · rintro ⟨i,j,eq⟩
    exact ⟨i+d,j+d,by simpa only [iterate_add_apply] using eq⟩

/-- Ordinary meeting of the physical pair is equivalent to ordinary
meeting of the strictly smaller pair, including for a reversed return. -/
theorem ReturnWord.meeting_iff (w : ReturnWord) (t : ℕ) :
    Meet (w.parent t) (9*w.parent t-1) ↔ Meet (w.child t) (9*w.child t-1) := by
  have e := w.endpoints t
  rw [advance w.clock]
  cases rev : w.reversed <;> simp only [rev,orient,Prod.mk.injEq] at e
  · rw [e.1,e.2]
  · rw [e.1,e.2]
    exact meet_symm _ _

/-- Any dyadic address of the returned parent selects exactly one
dyadic class of parameters, since the child stride is odd. -/
theorem ReturnWord.child_address (w : ReturnWord) (d a : ℕ) :
    ∃ r<2^d, ∀ t, w.child t ≡ a [MOD 2^d] ↔ t ≡ r [MOD 2^d] := by
  let p := (2:ℕ)^d
  have pp : 0<p := by dsimp [p];positivity
  have cp : p.Coprime (3^w.odds) := (by decide : Nat.Coprime 2 3).pow _ _
  let f (t : Fin p) : Fin p := ⟨(w.child t.val)%p,Nat.mod_lt _ pp⟩
  have cancel {x y : ℕ} (h : w.child x ≡ w.child y [MOD p]) : x ≡ y [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_left_cancel' w.childBase h)
  have inj : Injective f := by
    intro i j eq
    have hm := cancel (show w.child i.val ≡ w.child j.val [MOD p] from congrArg Fin.val eq)
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hm
  obtain ⟨r,hr⟩ := (Finite.injective_iff_surjective.mp inj) ⟨a%p,Nat.mod_lt _ pp⟩
  have at_r : w.child r.val ≡ a [MOD p] := congrArg Fin.val hr
  exact ⟨r.val,r.isLt,fun t => ⟨fun h => cancel (h.trans at_r.symm),
    fun h => ((h.mul_left (3^w.odds)).add_left w.childBase).trans at_r⟩⟩

/-- Fifteen ordinary steps preserve the arm order on the physical branch. -/
def physical : ReturnWord where
  clock := 15
  parentBase := 3978
  childBase := 10
  odds := 4
  gain := 397
  reversed := false
  arithmetic := by decide +kernel
  values := by decide +kernel
  slopes := by decide +kernel

/-- Nine ordinary steps exchange the arms. -/
def flipped : ReturnWord where
  clock := 9
  parentBase := 185
  childBase := 10
  odds := 3
  gain := 18
  reversed := true
  arithmetic := by decide +kernel
  values := by decide +kernel
  slopes := by decide +kernel

/-- On the original physical profile the child shrinks by a factor
of at least 404, and remains a legal residue-one callback address. -/
theorem physical_profile (s : ℕ) : let B := 10+144*(1848+2048*s); let C := 658+729*s
    shortcutStep^[15] B=C ∧ shortcutStep^[15] (9*B-1)=9*C-1 ∧
      C%9=1 ∧ 404*C≤B ∧ (Meet B (9*B-1) ↔ Meet C (9*C-1)) := by
  have p : physical.parent (8+9*s)=10+144*(1848+2048*s) := by
    change 3978+32768*(8+9*s)=_;omega
  have c : physical.child (8+9*s)=658+729*s := by
    change 10+81*(8+9*s)=_;omega
  have ends := physical.endpoints (8+9*s)
  have meets := physical.meeting_iff (8+9*s)
  change (shortcutStep^[15] (physical.parent (8+9*s)),shortcutStep^[15] (9*physical.parent (8+9*s)-1)) =
    (physical.child (8+9*s),9*physical.child (8+9*s)-1) at ends
  rw [p,c,Prod.mk.injEq] at ends
  rw [p,c] at meets
  exact ⟨ends.1,ends.2,by omega,by omega,meets⟩

#print axioms ReturnWord.meeting_iff
#print axioms physical_profile
#print axioms flipped

end CollatzConjecture.OriginalParentReturnWords
