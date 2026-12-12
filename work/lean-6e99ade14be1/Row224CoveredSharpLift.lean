import Collatz.Community.Ledger.Row224TwoAnchorDescent

/-! Sharp lift threshold for `Row224TwoAnchorDescent.Covered`.

Around a centre `a ≥ 71758` whose two sides `a` and `9a-1` both sit on the
cycle point 1 or 2 after `g` shortcut steps, every lift `a + 2^g w` with
`w > 0` is `Covered`. The caps of `Side` are paid by the centre's own
stopping identity `3^s * x ≤ 2^(g+1)`, so no separate price hypothesis is
needed (compare `covered_of_clocks`). Consequently the threshold in
`eventual_cover` drops to `max A B + 48`.

This only moves the obligation from a caller `b` to its truncations
`b mod 2^g`: callers with no truncation that stops within `g` steps are not
touched. See n-a7526ded08 (Lemma 1).
-/
namespace CollatzConjecture

open Function
open Row224TwoAnchorDescent (Covered up delta)

namespace Row224CoveredSharpLift

private theorem slope_succ (k x : ℕ) :
    shortcutSlope (k+1) x =
      (if Even x then 1 else 3) * shortcutSlope k (shortcutStep x) := rfl

private theorem step_bound (x : ℕ) :
    x * (if Even x then 1 else 3) ≤ 2 * shortcutStep x := by
  unfold shortcutStep
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    omega
  · omega

/-- The affine iterate dominates the slope term. -/
theorem slope_bound (k : ℕ) : ∀ x : ℕ,
    x * shortcutSlope k x ≤ 2^k * shortcutStep^[k] x := by
  induction k with
  | zero =>
    intro x
    rw [pow_zero, iterate_zero_apply, one_mul]
    show x * 1 ≤ x
    omega
  | succ k ih =>
    intro x
    rw [slope_succ, iterate_succ_apply]
    calc x * ((if Even x then 1 else 3) * shortcutSlope k (shortcutStep x))
        = (x * (if Even x then 1 else 3)) * shortcutSlope k (shortcutStep x) := by ring
      _ ≤ (2 * shortcutStep x) * shortcutSlope k (shortcutStep x) :=
          Nat.mul_le_mul_right _ (step_bound x)
      _ = 2 * (shortcutStep x * shortcutSlope k (shortcutStep x)) := by ring
      _ ≤ 2 * (2^k * shortcutStep^[k] (shortcutStep x)) :=
          Nat.mul_le_mul_left _ (ih _)
      _ = 2^(k+1) * shortcutStep^[k] (shortcutStep x) := by ring

theorem slope_add (j : ℕ) : ∀ k x : ℕ,
    shortcutSlope (k + j) x = shortcutSlope j x * shortcutSlope k (shortcutStep^[j] x) := by
  induction j with
  | zero =>
    intro k x
    show shortcutSlope k x = 1 * shortcutSlope k x
    rw [one_mul]
  | succ j ih =>
    intro k x
    have e1 : shortcutSlope (k + (j+1)) x =
        (if Even x then 1 else 3) * shortcutSlope (k + j) (shortcutStep x) := rfl
    rw [e1, slope_succ, ih, iterate_succ_apply, mul_assoc]

theorem slope_pow (k : ℕ) : ∀ x : ℕ, ∃ o, shortcutSlope k x = 3^o := by
  induction k with
  | zero => intro x; exact ⟨0, rfl⟩
  | succ k ih =>
    intro x
    obtain ⟨o, ho⟩ := ih (shortcutStep x)
    by_cases h : Even x
    · exact ⟨o, by rw [slope_succ, if_pos h, ho, one_mul]⟩
    · exact ⟨o+1, by rw [slope_succ, if_neg h, ho, pow_succ, mul_comm]⟩

/-- The slope and position along the cycle 1 → 2 → 1. -/
theorem cycle (m : ℕ) : ∃ e, shortcutSlope m 1 = 3^e ∧
    ((shortcutStep^[m] 1 = 1 ∧ 2*e = m) ∨ (shortcutStep^[m] 1 = 2 ∧ 2*e = m+1)) := by
  induction m with
  | zero => exact ⟨0, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | succ m ih =>
    obtain ⟨e, he, h⟩ := ih
    have hs : shortcutSlope (m+1) 1 = shortcutSlope m 1 * shortcutSlope 1 (shortcutStep^[m] 1) := by
      rw [show m+1 = 1+m by omega, slope_add]
    rw [hs, iterate_succ_apply']
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨e+1, ?_, Or.inr ⟨?_, by omega⟩⟩
      · rw [he, h1, show shortcutSlope 1 1 = 3 by decide, pow_succ]
      · rw [h1]; decide
    · refine ⟨e, ?_, Or.inl ⟨?_, by omega⟩⟩
      · rw [he, h1, show shortcutSlope 1 2 = 1 by decide, mul_one]
      · rw [h1]; decide

/-- After the stopping clock plus `2s` further steps the orbit is on the
cycle and the slope has collected at least `s` factors of three. -/
theorem tail {x A g s : ℕ} (stop : shortcutStep^[A] x = 1) (hg : A + 2*s ≤ g) :
    (shortcutStep^[g] x = 1 ∨ shortcutStep^[g] x = 2) ∧
      ∃ e, s ≤ e ∧ shortcutSlope g x = 3^e := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + A := ⟨g - A, by omega⟩
  obtain ⟨o, ho⟩ := slope_pow A x
  obtain ⟨e, he, h⟩ := cycle m
  rw [iterate_add_apply, stop, slope_add, stop, ho, he]
  refine ⟨h.imp (fun h => h.1) (fun h => h.1), o + e, ?_, by rw [pow_add]⟩
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- The cap paid by the stopping identity. -/
private theorem cap_gen {x g w e m K : ℕ} (hK : 2^(e+1) ≤ 3^K * x)
    (hs : 3^(K+m) * x ≤ 2*2^g) : 2^e*3^m*w ≤ 2^g*w := by
  apply Nat.mul_le_mul_right
  have h1 : 2*(2^e*3^m) ≤ 2*2^g := calc
    2*(2^e*3^m) = 2^(e+1)*3^m := by ring
    _ ≤ 3^K*x*3^m := Nat.mul_le_mul_right _ hK
    _ = 3^(K+m)*x := by ring
    _ ≤ 2*2^g := hs
  exact Nat.le_of_mul_le_mul_left h1 (by norm_num)

private theorem mono {x g s t : ℕ} (hs : 3^s * x ≤ 2*2^g) (le : t ≤ s) :
    3^t * x ≤ 2*2^g :=
  le_trans (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by norm_num) le)) hs

private theorem stop_cap {x g s : ℕ} (end2 : shortcutStep^[g] x = 1 ∨ shortcutStep^[g] x = 2)
    (sl : shortcutSlope g x = 3^s) : 3^s * x ≤ 2*2^g := by
  have b := slope_bound g x
  rw [sl] at b
  have le2 : shortcutStep^[g] x ≤ 2 := by rcases end2 with h | h <;> omega
  calc 3^s * x = x * 3^s := mul_comm _ _
    _ ≤ 2^g * shortcutStep^[g] x := b
    _ ≤ 2^g * 2 := Nat.mul_le_mul_left _ le2
    _ = 2*2^g := mul_comm _ _

end Row224CoveredSharpLift

open Row224CoveredSharpLift in
/-- Lemma 1 of n-a7526ded08: the centre's own stopping identity pays every
cap of both sides of the lift. -/
theorem covered_of_stop {a g w n n' : ℕ} (big : 71758 ≤ a) (wp : 0 < w)
    (low : shortcutStep^[g] a = 1 ∨ shortcutStep^[g] a = 2)
    (high : shortcutStep^[g] (9*a-1) = 1 ∨ shortcutStep^[g] (9*a-1) = 2)
    (sl : shortcutSlope g a = 3^(24+n)) (sh : shortcutSlope g (9*a-1) = 3^(22+n')) :
    Covered (a + 2^g*w) := by
  have sa := stop_cap low sl
  have sb := stop_cap high sh
  have k1 : 2^(48+1) ≤ 3^23 * a :=
    le_trans (by norm_num : 2^(48+1) ≤ 3^23 * 71758) (Nat.mul_le_mul_left _ big)
  have k2 : 2^(50+1) ≤ 3^22 * a :=
    le_trans (by norm_num : 2^(50+1) ≤ 3^22 * 71758) (Nat.mul_le_mul_left _ big)
  have k3 : 2^(48+1) ≤ 3^21 * (9*a-1) :=
    le_trans (by norm_num : 2^(48+1) ≤ 3^21 * (9*71758-1))
      (Nat.mul_le_mul_left _ (by omega))
  have k4 : 2^(50+1) ≤ 3^20 * (9*a-1) :=
    le_trans (by norm_num : 2^(50+1) ≤ 3^20 * (9*71758-1))
      (Nat.mul_le_mul_left _ (by omega))
  have upLo : ∀ i, i < n → up (3^i*w) < a + 2^g*w := by
    intro i hi
    have c := cap_gen (w := w) (e := 48) (m := i+2) k1 (mono sa (by omega))
    calc up (3^i*w) = 2548 + 2^48*3^(i+2)*w := by unfold up; ring
      _ ≤ 2548 + 2^g*w := Nat.add_le_add_left c _
      _ < a + 2^g*w := Nat.add_lt_add_right (by omega) _
  have upHi : ∀ i, i < n' → up (3^i*w) < a + 2^g*w := by
    intro i hi
    have c := cap_gen (w := w) (e := 48) (m := i+2) k3 (mono sb (by omega))
    calc up (3^i*w) = 2548 + 2^48*3^(i+2)*w := by unfold up; ring
      _ ≤ 2548 + 2^g*w := Nat.add_le_add_left c _
      _ < a + 2^g*w := Nat.add_lt_add_right (by omega) _
  have flipLo : Row224TwoAnchorDescent.flip (3^n*w) < a + 2^g*w := by
    have c := cap_gen (w := w) (e := 50) (m := n+2) k2 (mono sa (by omega))
    calc Row224TwoAnchorDescent.flip (3^n*w) = 32500 + 2^50*3^(n+2)*w := by unfold Row224TwoAnchorDescent.flip; ring
      _ ≤ 32500 + 2^g*w := Nat.add_le_add_left c _
      _ < a + 2^g*w := Nat.add_lt_add_right (by omega) _
  have flipHi : Row224TwoAnchorDescent.flip (3^n'*w) < a + 2^g*w := by
    have c := cap_gen (w := w) (e := 50) (m := n'+2) k4 (mono sb (by omega))
    calc Row224TwoAnchorDescent.flip (3^n'*w) = 32500 + 2^50*3^(n'+2)*w := by unfold Row224TwoAnchorDescent.flip; ring
      _ ≤ 32500 + 2^g*w := Nat.add_le_add_left c _
      _ < a + 2^g*w := Nat.add_lt_add_right (by omega) _
  have e9 : 9*(a+2^g*w)-1 = (9*a-1) + 2^g*(9*w) := by
    rw [show 2^g*(9*w) = 9*(2^g*w) by ring]
    omega
  have dl : delta (3^n*w) = 3^(24+n)*w := by unfold delta; ring
  have dh : delta (3^n'*w) = 3^(22+n')*(9*w) := by unfold delta; ring
  refine ⟨w, wp, ⟨g, n, upLo, ?_⟩, ⟨g, n', upHi, ?_⟩⟩
  · rw [shortcutIterate_add_pow, sl, dl]
    rcases low with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨by rw [h], flipLo⟩
  · rw [e9, shortcutIterate_add_pow, sh, dh]
    rcases high with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨by rw [h], flipHi⟩

open Row224CoveredSharpLift in
/-- `eventual_cover` with the threshold equal to the stopping clocks plus 48
and no price hypothesis. -/
theorem eventual_cover_sharp {a A B : ℕ} (big : 71758 ≤ a)
    (low : shortcutStep^[A] a = 1) (high : shortcutStep^[B] (9*a-1) = 1) :
    ∀ g ≥ max A B + 48, ∀ w : ℕ, 0 < w → Covered (a + 2^g*w) := by
  intro g hg w wp
  obtain ⟨endA, e, le, he⟩ := tail (s := 24) low (by omega : A + 2*24 ≤ g)
  obtain ⟨endB, e', le', he'⟩ := tail (s := 24) high (by omega : B + 2*24 ≤ g)
  exact covered_of_stop (n := e - 24) (n' := e' - 22) big wp endA endB
    (by rw [he, show 24 + (e-24) = e by omega])
    (by rw [he', show 22 + (e'-22) = e' by omega])

#print axioms covered_of_stop
#print axioms eventual_cover_sharp

end CollatzConjecture
