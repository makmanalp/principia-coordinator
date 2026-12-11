import Mathlib

/-!
# The Collatz map

The same definition as in `Challenge.lean` (formal-conjectures), so that the solution's statement is the challenge's
statement. Keep the two definitions character-for-character identical.
-/

namespace CollatzConjecture

/--
Consider the following operation on the natural numbers:
If the number is even, divide it by two.
If the number is odd, triple it and add one.
-/
def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

end CollatzConjecture
