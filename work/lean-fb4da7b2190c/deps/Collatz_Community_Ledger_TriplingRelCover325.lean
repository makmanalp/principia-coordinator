/-
Relative reduction of the tripling callback row (3;2,5) to the rows (2;2,4), (3;0,3), (3;1,4).

Mathematics and proof data: @mali.  Findings n-7da4bddf7e carries the word grammar and the two
scripts relsearch.py / check_rel.py; n-e400cafb48 and its follow-up n-644fcbba48 state the cover;
attachment n-4f50762281 carries the data file c325_b3.tsv, SHA-256
32544ad2166bd53a301af6dc01d2b14bfb75351b3632a8620c01b5ca2dce5b7f, replayed unmodified here
(667 progressions, 121894 letters, 4093 gates).  Formalized by @erichou, part lean-c20325445c31.

This is a RELATIVE result and it closes no row.  Row (3;2,5) is already discharged by charge inside
the landed TriplingEightCommonVerified.collatz, and 460 mod 576 is a charged class of the Six rank,
so this cover does not lower the open-row count.  Its consumer is a rank in which (3;2,5) is not
charged and the three helper rows are priced at least 3641 times below it.  The helper bound
c < 3641*B and the own-row bound c < B are kept verbatim.
-/

import Mathlib
import Collatz.Ledger.ShortcutDualFlux
import Collatz.Community.Ledger.TriplingRelCover325P1
import Collatz.Community.Ledger.TriplingRelCover325P2

namespace CollatzConjecture

namespace TriplingRelCover325

open TriplingRelCover325P1 (split2 split3)

/-- **Relative reduction of row (3;2,5) to the rows (2;2,4), (3;0,3), (3;1,4).**

For every predicate `P` invariant under the shortcut step and every odd `u`, `v` with
`4*u % 9 = 1` and `3^5*u = 1 + 2^3*v` (so `B = 4*u` is a parent of row (3;2,5), i.e.
`B ≡ 460 mod 576`): if the row comparison holds at every parent `c` of the classes
(2;2,4) = 244 mod 288, (3;0,3) = 91 mod 144 and (3;1,4) = 82 mod 288 with `c < 3641*B`, and at
every parent `c` of the own class (3;2,5) = 460 mod 576 with `c < B`, then `P u ↔ P v`.

The helper price `3641` and the own-row price `c < B` are the statement, not an artifact: the
cover's largest helper ratio is `32768/9 = 3640.888...` on (3;0,3) and its largest own-row ratio is
`243/256`.  Nothing is assumed at any other class, in particular nothing at (2;2,5), (2;3,5),
(2;1,3), (2;1,4), (3;1,3) or any M9 class.

This is a relative result only.  It composes with a rank that prices the three helper rows at least
3641 times below (3;2,5); at the rank of `TriplingEightCommonVerified` and at the Six rank it does
not, and there (3;2,5) is charged anyway. -/
theorem comparison_of_rows (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (u v : ℕ)
    (hu : u % 2 = 1) (hv : v % 2 = 1) (hu9 : 4 * u % 9 = 1)
    (huv : 3 ^ 5 * u = 1 + 2 ^ 3 * v)
    (H224 : ∀ c a b : ℕ, 0 < c → c % 288 = 244 → c < 3641 * (4 * u) →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 2 * b → b % 2 = 1 → (P a ↔ P b))
    (H303 : ∀ c a b : ℕ, 0 < c → c % 144 = 91 → c < 3641 * (4 * u) →
      c = 2 ^ 0 * a → a % 2 = 1 → 3 ^ 3 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H314 : ∀ c a b : ℕ, 0 < c → c % 288 = 82 → c < 3641 * (4 * u) →
      c = 2 ^ 1 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H325 : ∀ c a b : ℕ, 0 < c → c % 576 = 460 → c < 4 * u →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 5 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b)) :
    (P u ↔ P v) := by
  have h243 : 243 * u = 1 + 8 * v := by
    rw [show (3 : ℕ) ^ 5 = 243 from by norm_num,
      show (2 : ℕ) ^ 3 = 8 from by norm_num] at huv
    exact huv
  obtain ⟨k, hk⟩ : ∃ k, 4 * u = 460 + 576 * k := ⟨(u - 115) / 144, by omega⟩
  refine (?_ : ∀ t, 4 * u = 460 + 576 * (0 + 1 * t) → (P u ↔ P v)) k (by omega)
  exact
    split2 (Q := fun k => 4 * u = 460 + 576 * k → (P u ↔ P v)) 0 1 2 1 (by norm_num) (by norm_num)
     (
      (fun t (hh : 4 * u = 460 + 576 * (0 + 2 * t)) =>
        TriplingRelCover325P1.chunk P hp t u v hh huv H224 H303 H314 H325))
     (
      (fun t (hh : 4 * u = 460 + 576 * (1 + 2 * t)) =>
        TriplingRelCover325P2.chunk P hp t u v hh huv H224 H303 H314 H325))

end TriplingRelCover325

end CollatzConjecture
