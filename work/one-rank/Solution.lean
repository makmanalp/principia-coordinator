import Collatz.OpenSteps

/-!
# Candidate solution

The official statement, proved from the reduction and the two open steps. `lake comparator` accepts this file only
when the open steps in `Collatz/OpenSteps.lean` are proved without `sorry` (today it rejects: `sorryAx`).
Do not change this file's statement; change the proofs it depends on.
-/

namespace CollatzConjecture

theorem collatz_conjecture (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1 :=
  collatz_of_open_steps noNontrivialCycle noDivergentOrbit n hn

end CollatzConjecture
