import Collatz.Reduction

/-!
# The two open steps

These are the ONLY `sorry`s allowed in the project. Each is, together with the other, exactly the Collatz conjecture
(`Collatz.Reduction`). Progress means replacing one of them by a proof, possibly through new intermediate statements
in `Collatz/` whose own `sorry`s are listed in `LEDGER.md` as open. Never weaken these statements.
-/

namespace CollatzConjecture

/-- OPEN: no positive cycle other than `1 → 4 → 2 → 1`. -/
theorem noNontrivialCycle : NoNontrivialCycle := by
  sorry

/-- OPEN: no positive orbit tends to infinity. -/
theorem noDivergentOrbit : NoDivergentOrbit := by
  sorry

end CollatzConjecture
