import Collatz.Community.Ledger.TowerJumpLevelFourPart0
import Collatz.Community.Ledger.TowerJumpLevelFourPart1
import Collatz.Community.Ledger.TowerJumpLevelFourPart2
import Collatz.Community.Ledger.TowerJumpLevelFourPart3
import Collatz.Community.Ledger.TowerJumpLevelFourPart4

/-!
# The level-4 tower jump is the Collatz conjecture

The certificate lives in `TowerJumpLevelFourCore` (checker and soundness) and the files
`TowerJumpLevelFourPart*` (the split tree, each piece checked by the kernel). This file assembles it.
-/

namespace CollatzConjecture.TowerJumpLevelFour

open TowerJumpIsCollatz TowerJumpLevelFourCore
open TowerJumpLevelFourPart0
open TowerJumpLevelFourPart1
open TowerJumpLevelFourPart2
open TowerJumpLevelFourPart3
open TowerJumpLevelFourPart4

theorem root_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 1 3 :=
  (splitTwo (c0_ok hp hb) (splitTwo (splitTwo (splitTwo (c1_ok hp hb) (splitTwo (c2_ok hp hb) (splitTwo (splitThree (c3_ok hp hb) (c4_ok hp hb) (c5_ok hp hb)) (splitThree (c6_ok hp hb) (c7_ok hp hb) (c8_ok hp hb))))) (splitTwo (splitTwo (splitTwo (splitThree (c9_ok hp hb) (c10_ok hp hb) (c11_ok hp hb)) (splitThree (c12_ok hp hb) (c13_ok hp hb) (c14_ok hp hb))) (c15_ok hp hb)) (splitTwo (splitTwo (c16_ok hp hb) (splitThree (c17_ok hp hb) (c18_ok hp hb) (c19_ok hp hb))) (c20_ok hp hb)))) (c21_ok hp hb)))

/-- **Level 4 suffices.** A shortcut-invariant label with `P 1` and the level-4 binary comparison
holds at every positive integer. -/
theorem label_of_binary {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) (h1 : P 1) : ∀ n, 0 < n → P n := by
  have D := root_sound hp hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with small | big
    · have : n = 1 := by omega
      subst this; exact h1
    · obtain ⟨y, y2, ylt, imp⟩ := D (n-2)
      have ex : 1*(n-2)+3 = n+1 := by omega
      rw [ex] at ylt imp
      have hy : P (y-1) := ih (y-1) (by omega) (by omega)
      have := imp hy
      simpa [F] using this

theorem reaches_invariant (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- The Collatz conjecture is equivalent to the level-4 binary comparison. -/
theorem collatz_iff_binary :
    (∀ n, 0 < n → ReachesOne n) ↔ Binary ReachesOne := by
  constructor
  · intro H u hu _
    exact H _ (by omega)
  · intro h
    exact label_of_binary reaches_invariant h ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

/-- The Collatz conjecture is equivalent to the forward tower jump at crests divisible by `3^4`. -/
theorem collatz_iff_level :
    (∀ n, 0 < n → ReachesOne n) ↔ DeepTowerJumpTwo.LevelAt 4 ReachesOne := by
  rw [DeepTowerJumpTwo.levelAt_iff_binary_compression reaches_invariant 4 (by decide)]
  exact collatz_iff_binary

#print axioms label_of_binary
#print axioms collatz_iff_binary
#print axioms collatz_iff_level

end CollatzConjecture.TowerJumpLevelFour
