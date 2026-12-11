import Collatz.Community.Ledger.TowerJumpIsCollatz

/-!
# The level-one tower jump suffices

It suffices to know the forward implication at positive crests divisible by three.
Odd multiples of three in the other residue class have a common second iterate.
The ordinary steps from `2x - 1` and `6x - 1` extend the implication to even
multiples. This gives a smaller predecessor for every input of the form
`4a - 1`. This is a reduction in the absence of any rank hypothesis.
-/

namespace CollatzConjecture.DeepTowerJumpOne

open TowerJumpIsCollatz

/-- The open crest implication restricted to tower levels at least one. -/
def LevelOne (P : ℕ → Prop) : Prop :=
  ∀ c : ℕ, 5 ≤ c → 3 ∣ c → c % 4 = 1 → P (c - 1) → P (3*c - 1)

private abbrev Jump (P : ℕ → Prop) (c : ℕ) : Prop :=
  P (c - 1) → P (3*c - 1)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))

include hp

private theorem oddStep (a : ℕ) (ha : 0 < a) :
    P (2*a - 1) ↔ P (3*a - 1) := by
  have e : shortcutStep (2*a-1) = 3*a-1 := by
    rw [ss_odd _ (by omega)]; omega
  simpa only [e] using hp (2*a-1)

private theorem oddJump (h : LevelOne P) (c : ℕ) (hc : c % 2 = 1) (h3 : 3 ∣ c) :
    Jump P c := by
  rcases Nat.mod_two_eq_zero_or_one (c/2) with he | ho
  · apply h c (by omega) h3 (by omega)
  · let b := c / 4
    have eqc : c = 4*b+3 := by dsimp [b]; omega
    have e1 : shortcutStep (c-1) = 2*b+1 := by rw [ss_even _ (by omega)]; omega
    have e2 : shortcutStep (2*b+1) = 3*b+2 := by rw [ss_odd _ (by omega)]; omega
    have e3 : shortcutStep (3*c-1) = 6*b+4 := by rw [ss_even _ (by omega)]; omega
    have e4 : shortcutStep (6*b+4) = 3*b+2 := by rw [ss_even _ (by omega)]; omega
    have l := hp (c-1)
    have r := hp (3*c-1)
    rw [e1] at l
    rw [e3] at r
    have l' := hp (2*b+1)
    have r' := hp (6*b+4)
    rw [e2] at l'
    rw [e4] at r'
    exact fun hx => r.mpr (r'.mpr (l'.mp (l.mp hx)))

/-- Halving the index while multiplying its odd coefficient by three decreases the
induction variable. At an even index, one odd shortcut step transports each side. -/
private theorem liftJump (h : LevelOne P) (m : ℕ) :
    0 < m → ∀ a : ℕ, a % 2 = 1 → 3 ∣ a → Jump P (a*m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm a ha h3
    rcases Nat.mod_two_eq_zero_or_one m with even | odd
    · let v := m / 2
      have hv : 0 < v := by dsimp [v]; omega
      have hvm : v < m := by dsimp [v]; omega
      have em : m = 2*v := by dsimp [v]; omega
      have ha0 : 0 < a := by omega
      have hav : 0 < a*v := Nat.mul_pos ha0 hv
      have mid := ih v hvm hv (3*a) (by omega) (show 3 ∣ 3*a from ⟨a, rfl⟩)
      have hl := oddStep hp (a*v) hav
      have hr := oddStep hp (3*(a*v)) (by omega)
      rw [em]
      dsimp [Jump] at mid ⊢
      rw [show a*(2*v) = 2*(a*v) by ring, show 3*(2*(a*v)) = 2*(3*(a*v)) by ring]
      rw [show 3*a*v = 3*(a*v) by ring] at mid
      exact fun hx => hr.mpr (mid (hl.mp hx))
    · apply oddJump hp h (a*m)
      · rw [Nat.mul_mod, ha, odd] <;> decide
      · exact Nat.dvd_trans h3 (show a ∣ a*m from ⟨m, rfl⟩)

/-- Under the level-one hypothesis every positive label follows from the label at one. -/
theorem label_of_level_one (h : LevelOne P) (h1 : P 1) (n : ℕ) (hn : 0 < n) : P n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases e : n = 1
    · simpa only [e] using h1
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · have e := ss_even n he
        exact (hp n).mpr (by rw [e]; exact ih (n/2) (by omega) (by omega))
      · rcases Nat.mod_two_eq_zero_or_one (n/2) with h2 | h2
        · let b := n/4
          have en : n = 4*b+1 := by dsimp [b]; omega
          have e1 : shortcutStep n = 6*b+2 := by rw [ss_odd n ho]; omega
          have e2 : shortcutStep (6*b+2) = 3*b+1 := by rw [ss_even _ (by omega)]; omega
          have small := ih (3*b+1) (by omega) (by omega)
          exact (hp n).mpr (by rw [e1]; exact (hp _).mpr (by rwa [e2]))
        · let a := n/4 + 1
          have ha : 0 < a := by dsimp [a]; omega
          have en : n = 4*a-1 := by dsimp [a]; omega
          have small := ih (2*a-1) (by omega) (by omega)
          have mid := liftJump hp h a ha 3 (by decide) (by decide)
          have upper : P (2*(3*a)-1) :=
            (oddStep hp (3*a) (by omega)).mpr (mid ((oddStep hp a ha).mp small))
          rw [en, show 4*a = 2*(2*a) by ring]
          apply (oddStep hp (2*a) (by omega)).mpr
          simpa only [show 3*(2*a) = 2*(3*a) by ring] using upper

omit hp in
/-- The G=1 restriction of the tower jump is equivalent to Collatz, even one way. -/
theorem collatz_iff_level_one :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ LevelOne ReachesOne := by
  constructor
  · intro all c hc _ _ _
    apply all
    omega
  · intro h n hn
    apply label_of_level_one (P := ReachesOne) _ h _ n hn
    · intro x
      rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
      exact (shortcutReachesOne_step_iff x).symm
    · exact (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

#print axioms collatz_iff_level_one

end CollatzConjecture.DeepTowerJumpOne
