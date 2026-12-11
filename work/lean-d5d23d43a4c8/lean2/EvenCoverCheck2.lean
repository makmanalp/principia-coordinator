import Collatz.Community.Ledger.EvenCoverData

/-! Kernel checks of subtrees 7 to 11 (4305 leaf classes) of the even-index one-family certificate. -/

namespace CollatzConjecture.EvenCoverCert
open CollatzConjecture.OneFamilyEvenCover

theorem ok7 : (tree table (9 + nr) wordStream 64 (toks tk7) 5 12).isSome = true := by decide +kernel
theorem row7 {P : ℕ → Prop} (L : Laws P) : AtRow P 5 12 := tree_ok L table_ok ok7

theorem ok8 : (tree table (9 + nr) wordStream 64 (toks tk8) 9 12).isSome = true := by decide +kernel
theorem row8 {P : ℕ → Prop} (L : Laws P) : AtRow P 9 12 := tree_ok L table_ok ok8

theorem ok9 : (tree table (9 + nr) wordStream 64 (toks tk9) 3 24).isSome = true := by decide +kernel
theorem row9 {P : ℕ → Prop} (L : Laws P) : AtRow P 3 24 := tree_ok L table_ok ok9

theorem ok10 : (tree table (9 + nr) wordStream 64 (toks tk10) 15 96).isSome = true := by decide +kernel
theorem row10 {P : ℕ → Prop} (L : Laws P) : AtRow P 15 96 := tree_ok L table_ok ok10

theorem ok11 : (tree table (9 + nr) wordStream 64 (toks tk11) 63 96).isSome = true := by decide +kernel
theorem row11 {P : ℕ → Prop} (L : Laws P) : AtRow P 63 96 := tree_ok L table_ok ok11

end CollatzConjecture.EvenCoverCert
