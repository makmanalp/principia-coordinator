import Collatz.Community.Ledger.MixedAffineSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! Exact lengths of the forward and mixed reductions on the paper request table (part 1).

Data lemma requested by @Neil-001 (part lean-b9c249610a0d). With
`R₁ = SourcePriceReduction.retained`,
`R₂ = R₁.filter (fun r => !(ForwardSourceReduction.forwardTest 30 r))` and
`R₃ = R₂.filter (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r))`,
the final file proves `R₂.length = 18774` and `R₃.length = 18722`.
The predicates are used exactly as defined (no re-implementation). The table is consumed through
`OneFamilyPaperRequestBounds.decodeChunk` (the author's decoder, unchanged); each of the
295 chunks is checked separately by the kernel. Only finite table facts.
-/
namespace CollatzConjecture.ForwardMixedReductionLengths
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- Per-chunk survivors of the source-price and forward filters. -/
def G (c : ℕ × ℕ × String) : List RequestRay :=
  ((decodeChunk c).filter SourcePriceReduction.keep).filter
    (fun r => !(ForwardSourceReduction.forwardTest 30 r))

/-- Per-chunk survivors of all three filters. -/
def H (c : ℕ × ℕ × String) : List RequestRay :=
  (G c).filter (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r))

/-- Per-chunk lengths of `R₂` (computed offline, checked chunk by chunk). -/
def count2 : List ℕ := [64,64,64,64,64,62,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,61,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,62,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,63,63,64,63,61,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,63,64,64,64,62,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,62,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,62,62,64,64,64,64,64,64,64,64,64,63,64,64,64,64,64,64,63,63,62,64,64,64,64,64,64,62,64,64,64,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,59,61,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,61,64,59,3]

/-- Per-chunk lengths of `R₃`. -/
def count3 : List ℕ := [64,64,64,64,64,61,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,57,61,64,64,64,64,64,64,64,64,63,64,64,64,64,64,64,64,63,64,64,64,64,64,64,64,64,64,64,64,64,64,62,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,63,63,64,63,61,64,64,64,64,64,64,61,64,64,58,64,64,64,64,64,64,64,64,64,64,64,64,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,61,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,62,64,64,61,63,64,64,62,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,63,64,64,64,64,63,64,64,64,64,64,64,64,61,62,64,64,64,64,64,64,64,63,64,64,64,64,64,64,64,64,63,64,64,62,64,61,64,64,64,62,62,63,64,64,64,64,64,64,64,64,63,64,64,63,64,64,62,62,63,61,64,64,64,64,64,64,62,64,64,64,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64,62,59,61,64,64,64,64,64,64,64,63,64,64,63,62,64,64,64,64,64,61,64,58,3]

theorem count2_length : count2.length = 295 := by decide
theorem count3_length : count3.length = 295 := by decide
theorem count2_sum : count2.sum = 18772 := by decide
theorem count3_sum : count3.sum = 18720 := by decide
theorem chunks_length : chunks.length = 295 := by decide +kernel

def goodAt (i : ℕ) : Bool :=
  (G chunks[i]!).length == count2[i]! && (H chunks[i]!).length == count3[i]!

theorem good000 : goodAt 0 = true := by decide +kernel
theorem good001 : goodAt 1 = true := by decide +kernel
theorem good002 : goodAt 2 = true := by decide +kernel
theorem good003 : goodAt 3 = true := by decide +kernel
theorem good004 : goodAt 4 = true := by decide +kernel
theorem good005 : goodAt 5 = true := by decide +kernel
theorem good006 : goodAt 6 = true := by decide +kernel
theorem good007 : goodAt 7 = true := by decide +kernel
theorem good008 : goodAt 8 = true := by decide +kernel
theorem good009 : goodAt 9 = true := by decide +kernel
theorem good010 : goodAt 10 = true := by decide +kernel
theorem good011 : goodAt 11 = true := by decide +kernel
theorem good012 : goodAt 12 = true := by decide +kernel
theorem good013 : goodAt 13 = true := by decide +kernel
theorem good014 : goodAt 14 = true := by decide +kernel
theorem good015 : goodAt 15 = true := by decide +kernel
theorem good016 : goodAt 16 = true := by decide +kernel
theorem good017 : goodAt 17 = true := by decide +kernel
theorem good018 : goodAt 18 = true := by decide +kernel
theorem good019 : goodAt 19 = true := by decide +kernel
theorem good020 : goodAt 20 = true := by decide +kernel
theorem good021 : goodAt 21 = true := by decide +kernel
theorem good022 : goodAt 22 = true := by decide +kernel
theorem good023 : goodAt 23 = true := by decide +kernel
theorem good024 : goodAt 24 = true := by decide +kernel
theorem good025 : goodAt 25 = true := by decide +kernel
theorem good026 : goodAt 26 = true := by decide +kernel
theorem good027 : goodAt 27 = true := by decide +kernel
theorem good028 : goodAt 28 = true := by decide +kernel
theorem good029 : goodAt 29 = true := by decide +kernel
theorem good030 : goodAt 30 = true := by decide +kernel
theorem good031 : goodAt 31 = true := by decide +kernel
theorem good032 : goodAt 32 = true := by decide +kernel
theorem good033 : goodAt 33 = true := by decide +kernel
theorem good034 : goodAt 34 = true := by decide +kernel
theorem good035 : goodAt 35 = true := by decide +kernel
theorem good036 : goodAt 36 = true := by decide +kernel
theorem good037 : goodAt 37 = true := by decide +kernel
theorem good038 : goodAt 38 = true := by decide +kernel
theorem good039 : goodAt 39 = true := by decide +kernel
theorem good040 : goodAt 40 = true := by decide +kernel
theorem good041 : goodAt 41 = true := by decide +kernel
theorem good042 : goodAt 42 = true := by decide +kernel
theorem good043 : goodAt 43 = true := by decide +kernel
theorem good044 : goodAt 44 = true := by decide +kernel
theorem good045 : goodAt 45 = true := by decide +kernel
theorem good046 : goodAt 46 = true := by decide +kernel
theorem good047 : goodAt 47 = true := by decide +kernel
theorem good048 : goodAt 48 = true := by decide +kernel
theorem good049 : goodAt 49 = true := by decide +kernel
theorem good050 : goodAt 50 = true := by decide +kernel
theorem good051 : goodAt 51 = true := by decide +kernel
theorem good052 : goodAt 52 = true := by decide +kernel
theorem good053 : goodAt 53 = true := by decide +kernel
theorem good054 : goodAt 54 = true := by decide +kernel
theorem good055 : goodAt 55 = true := by decide +kernel
theorem good056 : goodAt 56 = true := by decide +kernel
theorem good057 : goodAt 57 = true := by decide +kernel
theorem good058 : goodAt 58 = true := by decide +kernel

end CollatzConjecture.ForwardMixedReductionLengths
