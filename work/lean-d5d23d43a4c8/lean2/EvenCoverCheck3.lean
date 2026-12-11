import Collatz.Community.Ledger.EvenCoverData

/-! Kernel checks of subtrees 12 to 17 (3799 leaf classes) of the even-index one-family certificate. -/

namespace CollatzConjecture.EvenCoverCert
open CollatzConjecture.OneFamilyEvenCover

theorem ok12 : (tree table (9 + nr) wordStream 64 (toks tk12) 39 48).isSome = true := by decide +kernel
theorem row12 {P : ℕ → Prop} (L : Laws P) : AtRow P 39 48 := tree_ok L table_ok ok12

theorem ok13 : (tree table (9 + nr) wordStream 64 (toks tk13) 7 72).isSome = true := by decide +kernel
theorem row13 {P : ℕ → Prop} (L : Laws P) : AtRow P 7 72 := tree_ok L table_ok ok13

theorem ok14 : (tree table (9 + nr) wordStream 64 (toks tk14) 31 72).isSome = true := by decide +kernel
theorem row14 {P : ℕ → Prop} (L : Laws P) : AtRow P 31 72 := tree_ok L table_ok ok14

theorem ok15 : (tree table (9 + nr) wordStream 64 (toks tk15) 55 72).isSome = true := by decide +kernel
theorem row15 {P : ℕ → Prop} (L : Laws P) : AtRow P 55 72 := tree_ok L table_ok ok15

theorem ok16 : (tree table (9 + nr) wordStream 64 (toks tk16) 19 24).isSome = true := by decide +kernel
theorem row16 {P : ℕ → Prop} (L : Laws P) : AtRow P 19 24 := tree_ok L table_ok ok16

theorem ok17 : (tree table (9 + nr) wordStream 64 (toks tk17) 11 12).isSome = true := by decide +kernel
theorem row17 {P : ℕ → Prop} (L : Laws P) : AtRow P 11 12 := tree_ok L table_ok ok17

end CollatzConjecture.EvenCoverCert
