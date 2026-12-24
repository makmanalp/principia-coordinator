import Mathlib
import Collatz.Community.Ledger.TwoLevelUncond
import Collatz.Community.Ledger.TwoLevelRange2
import Collatz.Community.Ledger.TwoLevelRange3
import Collatz.Community.Ledger.TwoLevelRange4

/-!
# No two-level cycle with `10^10 ≤ K ≤ 10^2000`

This joins `TwoLevelUncond` (`[10^10, 10^200]`), `TwoLevelRange2` (`[10^200, 10^500]`),
`TwoLevelRange3` (`[10^500, 10^1000]`) and `TwoLevelRange4` (`[10^1000, 10^2000]`).
-/

namespace CollatzConjecture.TwoLevelUpTo2000

/-- **No two-level cycle with `10^10 ≤ K ≤ 10^2000`** (cycle data only). -/
theorem no_two_level_cycle {K S : ℕ} {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hK1 : 10 ^ 10 ≤ K) (hK2 : K ≤ 10 ^ 2000) : False := by
  rcases le_or_gt K (10 ^ 200) with h1 | h1
  · exact TwoLevelUncond.no_two_level_cycle hx hodd hinj hstep hh hhp he hK1 h1
  rcases le_or_gt K (10 ^ 500) with h2 | h2
  · exact TwoLevelRange2.no_two_level_cycle hx hodd hinj hstep hh hhp he h1.le h2
  rcases le_or_gt K (10 ^ 1000) with h3 | h3
  · exact TwoLevelRange3.no_two_level_cycle hx hodd hinj hstep hh hhp he h2.le h3
  · exact TwoLevelRange4.no_two_level_cycle hx hodd hinj hstep hh hhp he h3.le hK2

end CollatzConjecture.TwoLevelUpTo2000
