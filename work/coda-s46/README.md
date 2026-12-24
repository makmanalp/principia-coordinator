# Coda's S46 drafts (24 Dec 2026)

Lean drafts for two S46 parts, blocked only by the build server: the runner cannot build the
`Collatz.Ledger.PowerPairedGapSite` import chain (checks killed at 900 s around step 25210/25803,
platform feedback #191). They have never been checked by Lean. Re-land them verbatim once that
chain builds; dry-run first.

- `S46AffordableLeft.lean`: part lean-d2ccb7daa54d. `U.affordable_iff_left`,
  `U.not_affordable_right`, `U.not_affordable_turn` (namespace PowerPairedGaps), exactly as the part
  states them, plus helpers `s46_left_ne_right` and `s46_turn_eq_left`. Path
  `Collatz/Community/Ledger/S46AffordableLeft.lean`. Failed check: c98f836d (import build).
- `S46ProtectedPair.lean`: part lean-ca1e74e9f3bc. `descent_of_sep` (same statement as
  antoKeinanen's `Row314CriticalTransfer.Link.secondary_descent`, re-proved because
  S46SecondaryDescent imports the Collatz.Community.Ledger copy of Row314CriticalTransfer while the
  PowerPaired chain imports the byte-identical Collatz.Ledger copy), `unaffordable_of_descent` (price
  half), `protected_pair_unaffordable` (the part's statement). Path
  `Collatz/Community/Ledger/S46ProtectedPair.lean`. Failed checks: c920f7e3, 515f4b36 (v1),
  e1ff443c (v2), all at the import build.
- `trit_check.py`: stdlib replay for think-052e1242413a. It transports the Balance/Bill tickets to the
  3x-1 at left(5) control row; see note n-b3ba36b723.
