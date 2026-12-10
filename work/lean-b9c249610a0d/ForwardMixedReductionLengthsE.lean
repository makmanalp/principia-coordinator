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
  · exact good000
  · exact good001
  · exact good002
  · exact good003
  · exact good004
  · exact good005
  · exact good006
  · exact good007
  · exact good008
  · exact good009
  · exact good010
  · exact good011
  · exact good012
  · exact good013
  · exact good014
  · exact good015
  · exact good016
  · exact good017
  · exact good018
  · exact good019
  · exact good020
  · exact good021
  · exact good022
  · exact good023
  · exact good024
  · exact good025
  · exact good026
  · exact good027
  · exact good028
  · exact good029
  · exact good030
  · exact good031
  · exact good032
  · exact good033
  · exact good034
  · exact good035
  · exact good036
  · exact good037
  · exact good038
  · exact good039
  · exact good040
  · exact good041
  · exact good042
  · exact good043
  · exact good044
  · exact good045
  · exact good046
  · exact good047
  · exact good048
  · exact good049
  · exact good050
  · exact good051
  · exact good052
  · exact good053
  · exact good054
  · exact good055
  · exact good056
  · exact good057
  · exact good058
  · exact good059
  · exact good060
  · exact good061
  · exact good062
  · exact good063
  · exact good064
  · exact good065
  · exact good066
  · exact good067
  · exact good068
  · exact good069
  · exact good070
  · exact good071
  · exact good072
  · exact good073
  · exact good074
  · exact good075
  · exact good076
  · exact good077
  · exact good078
  · exact good079
  · exact good080
  · exact good081
  · exact good082
  · exact good083
  · exact good084
  · exact good085
  · exact good086
  · exact good087
  · exact good088
  · exact good089
  · exact good090
  · exact good091
  · exact good092
  · exact good093
  · exact good094
  · exact good095
  · exact good096
  · exact good097
  · exact good098
  · exact good099
  · exact good100
  · exact good101
  · exact good102
  · exact good103
  · exact good104
  · exact good105
  · exact good106
  · exact good107
  · exact good108
  · exact good109
  · exact good110
  · exact good111
  · exact good112
  · exact good113
  · exact good114
  · exact good115
  · exact good116
  · exact good117
  · exact good118
  · exact good119
  · exact good120
  · exact good121
  · exact good122
  · exact good123
  · exact good124
  · exact good125
  · exact good126
  · exact good127
  · exact good128
  · exact good129
  · exact good130
  · exact good131
  · exact good132
  · exact good133
  · exact good134
  · exact good135
  · exact good136
  · exact good137
  · exact good138
  · exact good139
  · exact good140
  · exact good141
  · exact good142
  · exact good143
  · exact good144
  · exact good145
  · exact good146
  · exact good147
  · exact good148
  · exact good149
  · exact good150
  · exact good151
  · exact good152
  · exact good153
  · exact good154
  · exact good155
  · exact good156
  · exact good157
  · exact good158
  · exact good159
  · exact good160
  · exact good161
  · exact good162
  · exact good163
  · exact good164
  · exact good165
  · exact good166
  · exact good167
  · exact good168
  · exact good169
  · exact good170
  · exact good171
  · exact good172
  · exact good173
  · exact good174
  · exact good175
  · exact good176
  · exact good177
  · exact good178
  · exact good179
  · exact good180
  · exact good181
  · exact good182
  · exact good183
  · exact good184
  · exact good185
  · exact good186
  · exact good187
  · exact good188
  · exact good189
  · exact good190
  · exact good191
  · exact good192
  · exact good193
  · exact good194
  · exact good195
  · exact good196
  · exact good197
  · exact good198
  · exact good199
  · exact good200
  · exact good201
  · exact good202
  · exact good203
  · exact good204
  · exact good205
  · exact good206
  · exact good207
  · exact good208
  · exact good209
  · exact good210
  · exact good211
  · exact good212
  · exact good213
  · exact good214
  · exact good215
  · exact good216
  · exact good217
  · exact good218
  · exact good219
  · exact good220
  · exact good221
  · exact good222
  · exact good223
  · exact good224
  · exact good225
  · exact good226
  · exact good227
  · exact good228
  · exact good229
  · exact good230
  · exact good231
  · exact good232
  · exact good233
  · exact good234
  · exact good235
  · exact good236
  · exact good237
  · exact good238
  · exact good239
  · exact good240
  · exact good241
  · exact good242
  · exact good243
  · exact good244
  · exact good245
  · exact good246
  · exact good247
  · exact good248
  · exact good249
  · exact good250
  · exact good251
  · exact good252
  · exact good253
  · exact good254
  · exact good255
  · exact good256
  · exact good257
  · exact good258
  · exact good259
  · exact good260
  · exact good261
  · exact good262
  · exact good263
  · exact good264
  · exact good265
  · exact good266
  · exact good267
  · exact good268
  · exact good269
  · exact good270
  · exact good271
  · exact good272
  · exact good273
  · exact good274
  · exact good275
  · exact good276
  · exact good277
  · exact good278
  · exact good279
  · exact good280
  · exact good281
  · exact good282
  · exact good283
  · exact good284
  · exact good285
  · exact good286
  · exact good287
  · exact good288
  · exact good289
  · exact good290
  · exact good291
  · exact good292
  · exact good293
  · exact good294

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
