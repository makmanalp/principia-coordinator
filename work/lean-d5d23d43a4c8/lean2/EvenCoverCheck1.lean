import Collatz.Community.Ledger.EvenCoverData

/-! Kernel checks of subtrees 0 to 6 (4291 leaf classes) of the even-index one-family certificate. -/

namespace CollatzConjecture.EvenCoverCert
open CollatzConjecture.OneFamilyEvenCover

theorem ok0 : (tree table (9 + nr) wordStream 64 (toks tk0) 0 4).isSome = true := by decide +kernel
theorem row0 {P : ℕ → Prop} (L : Laws P) : AtRow P 0 4 := tree_ok L table_ok ok0

theorem ok1 : (tree table (9 + nr) wordStream 64 (toks tk1) 2 12).isSome = true := by decide +kernel
theorem row1 {P : ℕ → Prop} (L : Laws P) : AtRow P 2 12 := tree_ok L table_ok ok1

theorem ok2 : (tree table (9 + nr) wordStream 64 (toks tk2) 6 48).isSome = true := by decide +kernel
theorem row2 {P : ℕ → Prop} (L : Laws P) : AtRow P 6 48 := tree_ok L table_ok ok2

theorem ok3 : (tree table (9 + nr) wordStream 64 (toks tk3) 30 48).isSome = true := by decide +kernel
theorem row3 {P : ℕ → Prop} (L : Laws P) : AtRow P 30 48 := tree_ok L table_ok ok3

theorem ok4 : (tree table (9 + nr) wordStream 64 (toks tk4) 18 24).isSome = true := by decide +kernel
theorem row4 {P : ℕ → Prop} (L : Laws P) : AtRow P 18 24 := tree_ok L table_ok ok4

theorem ok5 : (tree table (9 + nr) wordStream 64 (toks tk5) 10 12).isSome = true := by decide +kernel
theorem row5 {P : ℕ → Prop} (L : Laws P) : AtRow P 10 12 := tree_ok L table_ok ok5

theorem ok6 : (tree table (9 + nr) wordStream 64 (toks tk6) 1 12).isSome = true := by decide +kernel
theorem row6 {P : ℕ → Prop} (L : Laws P) : AtRow P 1 12 := tree_ok L table_ok ok6

end CollatzConjecture.EvenCoverCert
