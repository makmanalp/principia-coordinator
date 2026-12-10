import Collatz.Community.Ledger.SparseSourcePriceDeletion

/-! Strict deletion of 19 source-price rays (part 2 of 2): chunks 147..294 and the final
data lemma `strict_deletion`, requested by @Neil-001 (part lean-74f98317a051). See
`SparseSourcePriceDeletion` for the definitions. -/
namespace CollatzConjecture.SparseSourcePriceDeletion
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem good147 : goodAt 147 = true := by decide +kernel
theorem good148 : goodAt 148 = true := by decide +kernel
theorem good149 : goodAt 149 = true := by decide +kernel
theorem good150 : goodAt 150 = true := by decide +kernel
theorem good151 : goodAt 151 = true := by decide +kernel
theorem good152 : goodAt 152 = true := by decide +kernel
theorem good153 : goodAt 153 = true := by decide +kernel
theorem good154 : goodAt 154 = true := by decide +kernel
theorem good155 : goodAt 155 = true := by decide +kernel
theorem good156 : goodAt 156 = true := by decide +kernel
theorem good157 : goodAt 157 = true := by decide +kernel
theorem good158 : goodAt 158 = true := by decide +kernel
theorem good159 : goodAt 159 = true := by decide +kernel
theorem good160 : goodAt 160 = true := by decide +kernel
theorem good161 : goodAt 161 = true := by decide +kernel
theorem good162 : goodAt 162 = true := by decide +kernel
theorem good163 : goodAt 163 = true := by decide +kernel
theorem good164 : goodAt 164 = true := by decide +kernel
theorem good165 : goodAt 165 = true := by decide +kernel
theorem good166 : goodAt 166 = true := by decide +kernel
theorem good167 : goodAt 167 = true := by decide +kernel
theorem good168 : goodAt 168 = true := by decide +kernel
theorem good169 : goodAt 169 = true := by decide +kernel
theorem good170 : goodAt 170 = true := by decide +kernel
theorem good171 : goodAt 171 = true := by decide +kernel
theorem good172 : goodAt 172 = true := by decide +kernel
theorem good173 : goodAt 173 = true := by decide +kernel
theorem good174 : goodAt 174 = true := by decide +kernel
theorem good175 : goodAt 175 = true := by decide +kernel
theorem good176 : goodAt 176 = true := by decide +kernel
theorem good177 : goodAt 177 = true := by decide +kernel
theorem good178 : goodAt 178 = true := by decide +kernel
theorem good179 : goodAt 179 = true := by decide +kernel
theorem good180 : goodAt 180 = true := by decide +kernel
theorem good181 : goodAt 181 = true := by decide +kernel
theorem good182 : goodAt 182 = true := by decide +kernel
theorem good183 : goodAt 183 = true := by decide +kernel
theorem good184 : goodAt 184 = true := by decide +kernel
theorem good185 : goodAt 185 = true := by decide +kernel
theorem good186 : goodAt 186 = true := by decide +kernel
theorem good187 : goodAt 187 = true := by decide +kernel
theorem good188 : goodAt 188 = true := by decide +kernel
theorem good189 : goodAt 189 = true := by decide +kernel
theorem good190 : goodAt 190 = true := by decide +kernel
theorem good191 : goodAt 191 = true := by decide +kernel
theorem good192 : goodAt 192 = true := by decide +kernel
theorem good193 : goodAt 193 = true := by decide +kernel
theorem good194 : goodAt 194 = true := by decide +kernel
theorem good195 : goodAt 195 = true := by decide +kernel
theorem good196 : goodAt 196 = true := by decide +kernel
theorem good197 : goodAt 197 = true := by decide +kernel
theorem good198 : goodAt 198 = true := by decide +kernel
theorem good199 : goodAt 199 = true := by decide +kernel
theorem good200 : goodAt 200 = true := by decide +kernel
theorem good201 : goodAt 201 = true := by decide +kernel
theorem good202 : goodAt 202 = true := by decide +kernel
theorem good203 : goodAt 203 = true := by decide +kernel
theorem good204 : goodAt 204 = true := by decide +kernel
theorem good205 : goodAt 205 = true := by decide +kernel
theorem good206 : goodAt 206 = true := by decide +kernel
theorem good207 : goodAt 207 = true := by decide +kernel
theorem good208 : goodAt 208 = true := by decide +kernel
theorem good209 : goodAt 209 = true := by decide +kernel
theorem good210 : goodAt 210 = true := by decide +kernel
theorem good211 : goodAt 211 = true := by decide +kernel
theorem good212 : goodAt 212 = true := by decide +kernel
theorem good213 : goodAt 213 = true := by decide +kernel
theorem good214 : goodAt 214 = true := by decide +kernel
theorem good215 : goodAt 215 = true := by decide +kernel
theorem good216 : goodAt 216 = true := by decide +kernel
theorem good217 : goodAt 217 = true := by decide +kernel
theorem good218 : goodAt 218 = true := by decide +kernel
theorem good219 : goodAt 219 = true := by decide +kernel
theorem good220 : goodAt 220 = true := by decide +kernel
theorem good221 : goodAt 221 = true := by decide +kernel
theorem good222 : goodAt 222 = true := by decide +kernel
theorem good223 : goodAt 223 = true := by decide +kernel
theorem good224 : goodAt 224 = true := by decide +kernel
theorem good225 : goodAt 225 = true := by decide +kernel
theorem good226 : goodAt 226 = true := by decide +kernel
theorem good227 : goodAt 227 = true := by decide +kernel
theorem good228 : goodAt 228 = true := by decide +kernel
theorem good229 : goodAt 229 = true := by decide +kernel
theorem good230 : goodAt 230 = true := by decide +kernel
theorem good231 : goodAt 231 = true := by decide +kernel
theorem good232 : goodAt 232 = true := by decide +kernel
theorem good233 : goodAt 233 = true := by decide +kernel
theorem good234 : goodAt 234 = true := by decide +kernel
theorem good235 : goodAt 235 = true := by decide +kernel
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
  exacts [good0, good1, good2, good3, good4, good5, good6, good7, good8, good9, good10, good11, good12, good13, good14, good15, good16, good17, good18, good19, good20, good21, good22, good23, good24, good25, good26, good27, good28, good29, good30, good31, good32, good33, good34, good35, good36, good37, good38, good39, good40, good41, good42, good43, good44, good45, good46, good47, good48, good49, good50, good51, good52, good53, good54, good55, good56, good57, good58, good59, good60, good61, good62, good63, good64, good65, good66, good67, good68, good69, good70, good71, good72, good73, good74, good75, good76, good77, good78, good79, good80, good81, good82, good83, good84, good85, good86, good87, good88, good89, good90, good91, good92, good93, good94, good95, good96, good97, good98, good99, good100, good101, good102, good103, good104, good105, good106, good107, good108, good109, good110, good111, good112, good113, good114, good115, good116, good117, good118, good119, good120, good121, good122, good123, good124, good125, good126, good127, good128, good129, good130, good131, good132, good133, good134, good135, good136, good137, good138, good139, good140, good141, good142, good143, good144, good145, good146, good147, good148, good149, good150, good151, good152, good153, good154, good155, good156, good157, good158, good159, good160, good161, good162, good163, good164, good165, good166, good167, good168, good169, good170, good171, good172, good173, good174, good175, good176, good177, good178, good179, good180, good181, good182, good183, good184, good185, good186, good187, good188, good189, good190, good191, good192, good193, good194, good195, good196, good197, good198, good199, good200, good201, good202, good203, good204, good205, good206, good207, good208, good209, good210, good211, good212, good213, good214, good215, good216, good217, good218, good219, good220, good221, good222, good223, good224, good225, good226, good227, good228, good229, good230, good231, good232, good233, good234, good235, good236, good237, good238, good239, good240, good241, good242, good243, good244, good245, good246, good247, good248, good249, good250, good251, good252, good253, good254, good255, good256, good257, good258, good259, good260, good261, good262, good263, good264, good265, good266, good267, good268, good269, good270, good271, good272, good273, good274, good275, good276, good277, good278, good279, good280, good281, good282, good283, good284, good285, good286, good287, good288, good289, good290, good291, good292, good293, good294]

theorem deleted_count : (paperRequests.filter (fun r => !keep r)).length = 19 := by
  change ((initialRequests ++ chunks.flatMap decodeChunk).filter (fun r => !keep r)).length = 19
  rw [List.filter_append, List.length_append, List.filter_flatMap, initial_deleted,
    List.length_nil, Nat.zero_add]
  exact (chunks_of_good all_good).1

theorem kept_not_sparse : sparse Nat.size (paperRequests.filter keep) 171946 = false := by
  unfold sparse
  change ((initialRequests ++ chunks.flatMap decodeChunk).filter keep).any
    (fun r => liveRay Nat.size r 171946) = false
  rw [List.filter_append, List.any_append, initial_kept_dead, Bool.false_or,
    List.filter_flatMap]
  exact (chunks_of_good all_good).2

/-- The requested data lemma: exactly 19 source-priced rays are deleted, the parent
171946 is in the paper survivor set, and it is not a survivor of the retained rays. -/
theorem strict_deletion :
    ((paperRequests.filter (fun r => !keep r)).length = 19) ∧ S 171946 ∧
    sparse Nat.size (paperRequests.filter keep) 171946 = false :=
  ⟨deleted_count, S_171946, kept_not_sparse⟩

#print axioms strict_deletion
end CollatzConjecture.SparseSourcePriceDeletion
