import Collatz.Community.Ledger.SymmetricShare

/-! Convert the class-window lower count for live sources into a count of
    physical parents. The source offset may exceed its period. -/

namespace CollatzConjecture.AffinePhysicalShare

open Finset FullHorizonOccupancy FullHorizonShare

/-- Numerical hypotheses for sources N+(2^h*v)t and parents A+D*t.
    The last bound places the entire parent window below 2^(m+shift). -/
structure Bounds (N h v C r A D shift : ℕ) : Prop where
  odd : Odd v
  noncontracting : ∀ i, i ≤ h → 2^i ≤ shortcutSlope i N
  overhead : N+2*(2^h*v) ≤ 2^(h+C)
  reserve : 2^(r+1+C) ≤ 3^(r+1)
  parentStride : 0 < D
  parentCap : A+2*D*2^(r+1) ≤ 2^shift

/-- Positive physical parents with the indicated property up to X, including X. -/
noncomputable def upTo (target : ℕ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter target

/-- The physical parent has an actual live source on the indicated progression. -/
def LiveParent (N q A D B : ℕ) : Prop :=
  ∃ t, B = A+D*t ∧ Live (N+q*t)

private noncomputable def window (N h v r m : ℕ) : Finset ℕ := by
  classical
  exact (Ico (N+2^h*(v*2^(m+r+1))) (N+2^h*(v*(2*2^(m+r+1))))).filter
    (fun n => Nat.ModEq (2^h*v) n N ∧ Live n)

/-- A congruence and a lower bound recover the cofactor even when N ≥ q. -/
theorem recover_cofactor {n N q : ℕ} (lower : N ≤ n) (same : Nat.ModEq q n N) :
    n = N+q*((n-N)/q) := by
  have multiple : q ∣ n-N := (Nat.modEq_iff_dvd' lower).mp same.symm
  have eq := Nat.mul_div_cancel' multiple
  omega

private theorem coordinates {N h v r m n : ℕ} (hv : Odd v) (mem : n ∈ window N h v r m) :
    let t := (n-N)/(2^h*v)
    n = N+(2^h*v)*t ∧ 2^(m+r+1) ≤ t ∧ t < 2*2^(m+r+1) ∧ Live n := by
  classical
  dsimp only
  obtain ⟨interval,congruence,alive⟩ := mem_filter.mp mem
  have lo : N+(2^h*v)*2^(m+r+1) ≤ n := by
    simpa only [Nat.mul_assoc] using (mem_Ico.mp interval).1
  have hi : n < N+(2^h*v)*(2*2^(m+r+1)) := by
    simpa only [Nat.mul_assoc] using (mem_Ico.mp interval).2
  have eq := recover_cofactor ((Nat.le_add_right ..).trans lo) congruence
  have pq : 0 < 2^h*v := Nat.mul_pos (Nat.pow_pos (by decide)) hv.pos
  refine ⟨eq,?_,?_,alive⟩
  · rw [eq] at lo
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left lo) pq
  · rw [eq] at hi
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hi)

private theorem parent_bound {A D r shift m t : ℕ} (cap : A+2*D*2^(r+1) ≤ 2^shift)
    (before : t < 2*2^(m+r+1)) : A+D*t ≤ 2^(m+shift) := by
  have base : A ≤ 2^m*A := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right A (Nat.pow_pos (by decide : 0 < (2:ℕ)) : 1 ≤ 2^m)
  calc
    _ ≤ 2^m*A+D*(2*2^(m+r+1)) := Nat.add_le_add base (Nat.mul_le_mul_left D before.le)
    _ = 2^m*(A+2*D*2^(r+1)) := by
      rw [show m+r+1=m+(r+1) by omega,pow_add 2 m (r+1)]
      ring
    _ ≤ 2^m*2^shift := Nat.mul_le_mul_left _ cap
    _ = _ := (pow_add ..).symm

/-- A quarter of the ballot count becomes distinct positive physical parents
    in any target finset containing this family's live parents up to X. -/
theorem count_window {N h v C r A D shift m X : ℕ}
    (b : Bounds N h v C r A D shift) (parents : Finset ℕ)
    (branch : ∀ t, Live (N+(2^h*v)*t) → 0 < A+D*t → A+D*t ≤ X → A+D*t ∈ parents)
    (cutoff : 2^(m+shift) ≤ X) :
    tot dyadicBarrier m ≤ 4*parents.card := by
  classical
  have count : tot dyadicBarrier m ≤ 4*(window N h v r m).card :=
    class_window_lower N h v C r m b.odd b.noncontracting b.overhead b.reserve
  apply count.trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun n => A+D*((n-N)/(2^h*v)))
  · intro n mem
    let t := (n-N)/(2^h*v)
    obtain ⟨eq,lo,hi,alive⟩ := coordinates b.odd mem
    have pos : 0 < t := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (2:ℕ))) lo
    have parentPos : 0 < A+D*t := Nat.lt_of_lt_of_le
      (Nat.mul_pos b.parentStride pos) (Nat.le_add_left ..)
    exact branch t (eq ▸ alive) parentPos ((parent_bound b.parentCap hi).trans cutoff)
  · intro x hx y hy same
    have coordinate : (x-N)/(2^h*v) = (y-N)/(2^h*v) :=
      Nat.eq_of_mul_eq_mul_left b.parentStride (Nat.add_left_cancel same)
    exact (coordinates b.odd hx).1.trans
      ((congrArg (fun t => N+(2^h*v)*t) coordinate).trans (coordinates b.odd hy).1.symm)

/-- Compare with any denominator bounded at X by factor times the
    length-(log₂ X + lag) ballot count. -/
theorem share_of_upper {N h v C r A D shift X denominator factor lag : ℕ}
    (b : Bounds N h v C r A D shift) (parents : Finset ℕ)
    (branch : ∀ t, Live (N+(2^h*v)*t) → 0 < A+D*t → A+D*t ≤ X → A+D*t ∈ parents)
    (large : 2^shift ≤ X) (upper : denominator ≤ factor*tot dyadicBarrier (X.log2+lag)) :
    denominator ≤ factor*4*2^(shift+lag)*parents.card := by
  have pos : 0 < X := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (2:ℕ))) large
  have logs : shift ≤ X.log2 := (Nat.le_log2 pos.ne').mpr large
  let m := X.log2-shift
  have eq : m+shift = X.log2 := by dsimp only [m]; omega
  have cutoff : 2^(m+shift) ≤ X := eq ▸ Nat.log2_self_le pos.ne'
  have lower := count_window b parents branch cutoff
  have growth := tot_add_le dyadicBarrier m (shift+lag)
  rw [show m+(shift+lag)=X.log2+lag by omega] at growth
  calc
    _ ≤ factor*(2^(shift+lag)*(4*parents.card)) :=
      upper.trans (Nat.mul_le_mul_left _ (growth.trans (Nat.mul_le_mul_left _ lower)))
    _ = _ := by ring

/-- The published upper count for the original paper support supplies the denominator. -/
theorem sparse_share_finset {N h v C r A D shift X : ℕ}
    (b : Bounds N h v C r A D shift) (parents : Finset ℕ)
    (branch : ∀ t, Live (N+(2^h*v)*t) → 0 < A+D*t → A+D*t ≤ X → A+D*t ∈ parents)
    (large : 2^shift ≤ X) (paper : 51208120046 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^(shift+5)*parents.card := by
  have upper : (SymmetricShare.sparseUpTo X).card ≤ (18822*6)*tot dyadicBarrier (X.log2+5) := by
    simpa only [Nat.mul_assoc] using SymmetricShare.sparse_le_tot X paper
  exact share_of_upper b parents branch large upper

/-- An arbitrary predicate on physical parents needs only the live-source implication. -/
theorem sparse_share {N h v C r A D shift X : ℕ}
    (b : Bounds N h v C r A D shift) (target : ℕ → Prop)
    (branch : ∀ t, Live (N+(2^h*v)*t) → target (A+D*t))
    (large : 2^shift ≤ X) (paper : 51208120046 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^(shift+5)*(upTo target X).card := by
  classical
  apply sparse_share_finset b (upTo target X) _ large paper
  exact fun t live pos cap => mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,cap⟩,branch t live⟩

/-- Count only target members accounted for by live sources on this actual affine family. -/
theorem sparse_family_share {N h v C r A D shift X : ℕ}
    (b : Bounds N h v C r A D shift) (target : ℕ → Prop)
    (branch : ∀ t, Live (N+(2^h*v)*t) → target (A+D*t))
    (large : 2^shift ≤ X) (paper : 51208120046 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^(shift+5)*
      (upTo (fun B => LiveParent N (2^h*v) A D B ∧ target B) X).card :=
  sparse_share b _ (fun t live => ⟨⟨t,rfl,live⟩,branch t live⟩) large paper

/-- Kelvin Leung's row 1398 branch t = 5+12u. -/
theorem row1398_bounds : Bounds 3043419 13 729 11 18 692547130 1358954496 51 := by
  refine ⟨⟨364,by decide⟩,?_,by decide,by decide,by decide,by decide⟩
  have finite : ∀ i : Fin 14, 2^i.val ≤ shortcutSlope i.val 3043419 := by decide +kernel
  exact fun i hi => finite ⟨i,by omega⟩

theorem row1398_share (target : ℕ → Prop)
    (branch : ∀ u, Live (3043419+5971968*u) → target (692547130+1358954496*u))
    (X : ℕ) (large : 2^51 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^56*(upTo target X).card :=
  sparse_share row1398_bounds target branch large
    ((by decide : 51208120046 ≤ 2^51).trans large)

theorem row1398_family_share (target : ℕ → Prop)
    (branch : ∀ u, Live (3043419+5971968*u) → target (692547130+1358954496*u))
    (X : ℕ) (large : 2^51 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^56*
      (upTo (fun B => LiveParent 3043419 5971968 692547130 1358954496 B ∧ target B) X).card :=
  sparse_family_share row1398_bounds target branch large
    ((by decide : 51208120046 ≤ 2^51).trans large)

#print axioms count_window
#print axioms share_of_upper
#print axioms sparse_share
#print axioms row1398_share
#print axioms row1398_family_share

end CollatzConjecture.AffinePhysicalShare
