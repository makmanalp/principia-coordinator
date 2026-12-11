import Collatz.Community.Ledger.MixedSecondTrajectory

namespace CollatzConjecture.IndependentParentEndpoints
open Function

/-- Least positive endpoint among all the allowed clocks, including zero. -/
def least (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => min (least n k) (shortcutStep^[k+1] n)

theorem minimal (n k j : ℕ) (hj : j ≤ k) : least n k ≤ shortcutStep^[j] n := by
  induction k with
  | zero => have e : j=0 := by omega
            subst j;rfl
  | succ k ih =>
    by_cases h : j ≤ k
    · exact (min_le_left ..).trans (ih h)
    have e : j=k+1 := by omega
    subst j;exact min_le_right .. 

theorem attains (n k : ℕ) : ∃ j ≤ k, shortcutStep^[j] n=least n k := by
  induction k with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ k ih =>
    by_cases cmp : least n k ≤ shortcutStep^[k+1] n
    · obtain ⟨j,lim,eq⟩:=ih
      exact ⟨j,by omega,eq.trans (min_eq_left cmp).symm⟩
    exact ⟨k+1,le_rfl,(min_eq_right (Nat.le_of_not_ge cmp)).symm⟩

def horizon (b : ℕ) := max 768 b.log2
def cap (b : ℕ) := max (least b (horizon b)) (least (9*b-1) (horizon b))

theorem optimal {b i j : ℕ} (lo : i ≤ horizon b) (hi : j ≤ horizon b) :
    cap b ≤ max (shortcutStep^[i] b) (shortcutStep^[j] (9*b-1)) :=
  max_le_max (minimal _ _ _ lo) (minimal _ _ _ hi)

theorem clocks (b : ℕ) : ∃ i ≤ horizon b,∃ j ≤ horizon b,
    shortcutStep^[i] b ≤ cap b ∧ shortcutStep^[j] (9*b-1) ≤ cap b := by
  obtain ⟨i,hi,ei⟩:=attains b (horizon b)
  obtain ⟨j,hj,ej⟩:=attains (9*b-1) (horizon b)
  exact ⟨i,hi,j,hj,ei.le.trans (le_max_left _ _),ej.le.trans (le_max_right _ _)⟩

open MixedNamedEvenHelper (a B c)
open MixedSecondTrajectory (m d)

/-- At upper clock nine the mixed row-224 parent already costs less than twice
its original size. The old fixed upper clock four costs more than four times. -/
theorem mixed (t : ℕ) : cap (B t) ≤ 2*B t ∧ 4*B t<shortcutStep^[4] (9*B t-1) := by
  let u:=(2:ℕ)^(a t-9)
  have pu : 0<u := Nat.two_pow_pos _
  have split : (2:ℕ)^(a t)=512*u := by
    change 2^(a t)=2^9*2^(a t-9);rw [←pow_add];congr 1;unfold a;omega
  have shape : 9*B t-1=403+2^9*(9*u-1) := by unfold B;omega
  have eq : shortcutStep^[9] (9*B t-1)=729*u-17 := by
    rw [shape,shortcutIterate_add_pow,show shortcutStep^[9] 403=64 by decide,
      show shortcutSlope 9 403=81 by decide];omega
  have f : 9*B t-1=3+2^4*(288*u-7) := by unfold B;omega
  have e : shortcutStep^[4] (9*B t-1)=2592*u-61 := by
    rw [f,shortcutIterate_add_pow,show shortcutStep^[4] 3=2 by decide,
      show shortcutSlope 4 3=9 by decide];omega
  have bound:=optimal (b:=B t) (i:=0) (j:=9) (Nat.zero_le _) (by unfold horizon;omega)
  change cap (B t) ≤ max (B t) (shortcutStep^[9] (9*B t-1)) at bound
  rw [eq] at bound
  have b : B t=2^(a t)-12 := rfl
  omega

theorem displaced (t : ℕ) : 196609*cap (B t) ≤ d (t+2) ∧
    d (t+2)<196609*shortcutStep^[4] (9*B t-1) := by
  obtain ⟨new,old⟩:=mixed t
  have form : d (t+2)=995328*2^(m t)-1430 := by
    unfold d;rw [show m (t+2)=m t+12 by unfold m;omega,pow_add];ring_nf
  have b : B t=2*2^(m t)-12 := by unfold B;rw [show a t=m t+1 by unfold a m;omega,pow_succ];omega
  have large:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16 ≤  m t by unfold m;omega)
  omega

#print axioms optimal
#print axioms clocks
#print axioms mixed
#print axioms displaced
end CollatzConjecture.IndependentParentEndpoints
