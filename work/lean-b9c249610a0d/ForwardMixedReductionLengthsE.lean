import Collatz.Community.Ledger.ForwardMixedReductionLengthsB
import Collatz.Community.Ledger.ForwardMixedReductionLengthsC
import Collatz.Community.Ledger.ForwardMixedReductionLengthsD

/-! Exact lengths of the forward and mixed reductions (part 5 of 5): chunks 236..294 and the final lengths. Requested by @Neil-001 (part lean-b9c249610a0d); see `ForwardMixedReductionLengths`. -/
namespace CollatzConjecture.ForwardMixedReductionLengths
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem good236 : goodAt 236 = true := by decide +kernel
theorem good237 : goodAt 237 = true := by decide +kernel
theorem good238 : goodAt 238 = true := by decide +kernel
theorem good239 : goodAt 239 = true := by decide +kernel
theorem good240 : goodAt 240 = true := by decide +kernel
theorem good241 : goodAt 241 = true := by decide +kernel
theorem good242 : goodAt 242 = true := by decide +kernel
theorem good243 : goodAt 243 = true := by decide +kernel
theorem good244 : goodAt 244 = true := by decide +kernel
theorem good245 : goodAt 245 = true := by decide +kernel
theorem good246 : goodAt 246 = true := by decide +kernel
theorem good247 : goodAt 247 = true := by decide +kernel
theorem good248 : goodAt 248 = true := by decide +kernel
theorem good249 : goodAt 249 = true := by decide +kernel
theorem good250 : goodAt 250 = true := by decide +kernel
theorem good251 : goodAt 251 = true := by decide +kernel
theorem good252 : goodAt 252 = true := by decide +kernel
theorem good253 : goodAt 253 = true := by decide +kernel
theorem good254 : goodAt 254 = true := by decide +kernel
theorem good255 : goodAt 255 = true := by decide +kernel
theorem good256 : goodAt 256 = true := by decide +kernel
theorem good257 : goodAt 257 = true := by decide +kernel
theorem good258 : goodAt 258 = true := by decide +kernel
theorem good259 : goodAt 259 = true := by decide +kernel
theorem good260 : goodAt 260 = true := by decide +kernel
theorem good261 : goodAt 261 = true := by decide +kernel
theorem good262 : goodAt 262 = true := by decide +kernel
theorem good263 : goodAt 263 = true := by decide +kernel
theorem good264 : goodAt 264 = true := by decide +kernel
theorem good265 : goodAt 265 = true := by decide +kernel
theorem good266 : goodAt 266 = true := by decide +kernel
theorem good267 : goodAt 267 = true := by decide +kernel
theorem good268 : goodAt 268 = true := by decide +kernel
theorem good269 : goodAt 269 = true := by decide +kernel
theorem good270 : goodAt 270 = true := by decide +kernel
theorem good271 : goodAt 271 = true := by decide +kernel
theorem good272 : goodAt 272 = true := by decide +kernel
theorem good273 : goodAt 273 = true := by decide +kernel
theorem good274 : goodAt 274 = true := by decide +kernel
theorem good275 : goodAt 275 = true := by decide +kernel
theorem good276 : goodAt 276 = true := by decide +kernel
theorem good277 : goodAt 277 = true := by decide +kernel
theorem good278 : goodAt 278 = true := by decide +kernel
theorem good279 : goodAt 279 = true := by decide +kernel
theorem good280 : goodAt 280 = true := by decide +kernel
theorem good281 : goodAt 281 = true := by decide +kernel
theorem good282 : goodAt 282 = true := by decide +kernel
theorem good283 : goodAt 283 = true := by decide +kernel
theorem good284 : goodAt 284 = true := by decide +kernel
theorem good285 : goodAt 285 = true := by decide +kernel
theorem good286 : goodAt 286 = true := by decide +kernel
theorem good287 : goodAt 287 = true := by decide +kernel
theorem good288 : goodAt 288 = true := by decide +kernel
theorem good289 : goodAt 289 = true := by decide +kernel
theorem good290 : goodAt 290 = true := by decide +kernel
theorem good291 : goodAt 291 = true := by decide +kernel
theorem good292 : goodAt 292 = true := by decide +kernel
theorem good293 : goodAt 293 = true := by decide +kernel
theorem good294 : goodAt 294 = true := by decide +kernel

theorem all_good (i : Fin 295) : goodAt i.val = true := by
  fin_cases i
  exacts [good000, good001, good002, good003, good004, good005, good006, good007, good008, good009, good010, good011, good012, good013, good014, good015, good016, good017, good018, good019, good020, good021, good022, good023, good024, good025, good026, good027, good028, good029, good030, good031, good032, good033, good034, good035, good036, good037, good038, good039, good040, good041, good042, good043, good044, good045, good046, good047, good048, good049, good050, good051, good052, good053, good054, good055, good056, good057, good058, good059, good060, good061, good062, good063, good064, good065, good066, good067, good068, good069, good070, good071, good072, good073, good074, good075, good076, good077, good078, good079, good080, good081, good082, good083, good084, good085, good086, good087, good088, good089, good090, good091, good092, good093, good094, good095, good096, good097, good098, good099, good100, good101, good102, good103, good104, good105, good106, good107, good108, good109, good110, good111, good112, good113, good114, good115, good116, good117, good118, good119, good120, good121, good122, good123, good124, good125, good126, good127, good128, good129, good130, good131, good132, good133, good134, good135, good136, good137, good138, good139, good140, good141, good142, good143, good144, good145, good146, good147, good148, good149, good150, good151, good152, good153, good154, good155, good156, good157, good158, good159, good160, good161, good162, good163, good164, good165, good166, good167, good168, good169, good170, good171, good172, good173, good174, good175, good176, good177, good178, good179, good180, good181, good182, good183, good184, good185, good186, good187, good188, good189, good190, good191, good192, good193, good194, good195, good196, good197, good198, good199, good200, good201, good202, good203, good204, good205, good206, good207, good208, good209, good210, good211, good212, good213, good214, good215, good216, good217, good218, good219, good220, good221, good222, good223, good224, good225, good226, good227, good228, good229, good230, good231, good232, good233, good234, good235, good236, good237, good238, good239, good240, good241, good242, good243, good244, good245, good246, good247, good248, good249, good250, good251, good252, good253, good254, good255, good256, good257, good258, good259, good260, good261, good262, good263, good264, good265, good266, good267, good268, good269, good270, good271, good272, good273, good274, good275, good276, good277, good278, good279, good280, good281, good282, good283, good284, good285, good286, good287, good288, good289, good290, good291, good292, good293, good294]

theorem flat2 (l : List (ℕ × ℕ × String)) :
    ((l.flatMap decodeChunk).filter SourcePriceReduction.keep).filter
      (fun r => !(ForwardSourceReduction.forwardTest 30 r)) =
      l.flatMap G := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, List.filter_append, ih]
    rfl

theorem flat3 (l : List (ℕ × ℕ × String)) :
    (l.flatMap G).filter (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r)) =
      l.flatMap H := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, ih]
    rfl

theorem sum_of_good (f : ℕ × ℕ × String → List RequestRay) (cnt : List ℕ)
    (hc : cnt.length = 295)
    (h : ∀ i (hi : i < chunks.length), (f chunks[i]).length = cnt[i]!) :
    (chunks.flatMap f).length = cnt.sum := by
  rw [List.length_flatMap]
  congr 1
  apply List.ext_getElem
  · rw [List.length_map, chunks_length, hc]
  · intro i h1 h2
    rw [List.getElem_map, h i (by simpa using h1)]
    exact getElem!_pos cnt i h2

theorem good_parts (i : ℕ) (hi : i < chunks.length) :
    (G chunks[i]).length = count2[i]! ∧ (H chunks[i]).length = count3[i]! := by
  have g := all_good ⟨i, by rw [chunks_length] at hi; exact hi⟩
  unfold goodAt at g
  rw [getElem!_pos chunks i hi] at g
  obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.mp g
  exact ⟨beq_iff_eq.mp g1, beq_iff_eq.mp g2⟩

theorem initial_G :
    (initialRequests.filter SourcePriceReduction.keep).filter
      (fun r => !(ForwardSourceReduction.forwardTest 30 r)) =
      initialRequests := by decide +kernel

theorem initial_H :
    initialRequests.filter
      (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r)) =
      initialRequests := by decide +kernel

theorem R2_eq : SourcePriceReduction.retained.filter
      (fun r => !(ForwardSourceReduction.forwardTest 30 r)) =
    initialRequests ++ chunks.flatMap G := by
  change ((initialRequests ++ chunks.flatMap decodeChunk).filter SourcePriceReduction.keep).filter
    (fun r => !(ForwardSourceReduction.forwardTest 30 r)) = _
  rw [List.filter_append, List.filter_append, initial_G, flat2]

/-- `R₂ = R₁.filter (fun r => !(ForwardSourceReduction.forwardTest 30 r))` has 18774 rays. -/
theorem R2_length : (SourcePriceReduction.retained.filter
    (fun r => !(ForwardSourceReduction.forwardTest 30 r))).length = 18774 := by
  rw [R2_eq, List.length_append,
    sum_of_good G count2 count2_length (fun i hi => (good_parts i hi).1), count2_sum]
  rfl

/-- `R₃ = R₂.filter (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r))`
has 18722 rays. -/
theorem R3_length : ((SourcePriceReduction.retained.filter
    (fun r => !(ForwardSourceReduction.forwardTest 30 r))).filter
    (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r))).length = 18722 := by
  rw [R2_eq, List.filter_append, initial_H, flat3, List.length_append,
    sum_of_good H count3 count3_length (fun i hi => (good_parts i hi).2), count3_sum]
  rfl

/-- The requested pair of lengths. -/
theorem reduction_lengths :
    (SourcePriceReduction.retained.filter
      (fun r => !(ForwardSourceReduction.forwardTest 30 r))).length = 18774 ∧
    ((SourcePriceReduction.retained.filter
      (fun r => !(ForwardSourceReduction.forwardTest 30 r))).filter
      (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r))).length = 18722 :=
  ⟨R2_length, R3_length⟩

theorem remaining_length : MixedAffineSourceRule.remaining.length = 18722 := R3_length

#print axioms reduction_lengths

end CollatzConjecture.ForwardMixedReductionLengths
