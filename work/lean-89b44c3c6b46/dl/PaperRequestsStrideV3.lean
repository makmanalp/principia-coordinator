import Collatz.Community.Ledger.TriplingPaperPackedTable

/-!
# The 3-adic valuation of every source stride of the original request table

A weighted kernel pass over the nineteen verified packed groups of
`TriplingPaperOccupancyCensus.original_numeric_rows`, of the shape of
`SparseShare.paper_rows_ok_all`.  It certifies, for all 18,822 physical request
rays of the one-family certificate at once, that

* every source stride is divisible by `9`, and
* all but 282 of them are divisible by `3 ^ 5`,

in the single form a sharper sparse upper count consumes: the sum over the table
of the per-row cost `strideW` is at most `23052`.

The 282 exceptional rows are the shallow head of the table (3-adic valuations
`2, 3, 4` on `1, 8, 273` rows); the other valuations are `5, 6, 7, 8, 9, 10` on
`15204, 2491, 604, 214, 23, 4` rows.  Two of the exceptional rows are
`initialRequests`, the other 280 lie in group `00`.

Consumer: counting a sparse parent's live source in the shell by the odd class of
its own ray (`FullHorizonOccupancy.live_odd_modulus_ballot m Q r` with
`Q = 3 ^ v3 (sourceStride)` instead of a uniform `Q = 9`) moves the barrier
argument of `SymmetricShare.sparse_le_tot` four more levels down at a constant
larger by `23052 / 18822 = 2 ^ 0.293`.  Note n-b309c0e0dc section 3.
-/

namespace CollatzConjecture.PaperRequestsStrideV3

open TriplingMersenneSupport TriplingOneFamilySparseRequests FullHorizonOccupancy
open TriplingPaperOccupancyCensus

/-- The cost of one request ray at the normalising level `log2 X + 3 - 7`.

A row whose source stride carries `3 ^ 5` may be counted with the odd modulus
`Q = 3 ^ 5` (seven dyadic levels, `2 ^ 7 < 3 ^ 5`), so it costs `1`.  A row
carrying only `3 ^ 2` may be counted with `Q = 9` alone (three levels), so
raising it back to the common level costs `2 ^ (7 - 3) = 16`.  A row carrying no
`9` at all is given a cost larger than the whole budget, which is why the single
sum bound below also proves that every row's stride is divisible by `9`.

The divisibility tests are written as `% = 0` so that the kernel evaluates two
`Nat.mod` steps per row and no `Decidable` instance for `Dvd`. -/
def strideW (r : RequestRay) : ℕ :=
  if r.sourceStride % 243 = 0 then 1 else if r.sourceStride % 9 = 0 then 16 else 1000000000

private def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits

private def groupW (xs : List PackedChunk) : ℕ := ((xs.flatMap readChunk).map strideW).sum

private theorem groups_sum (xss : List (List PackedChunk)) :
    ((xss.flatten.flatMap readChunk).map strideW).sum = (xss.map groupW).sum := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.flatten_cons, List.flatMap_append, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons, groupW]

private theorem le_sum_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons b t ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
set_option Elab.async false

/-! ### The kernel pass, one theorem per numeric group of `original_numeric_rows`

Group `00` holds the 1024 rows of chunks 0 to 15, which contain all 280 shallow
rows of the table that are not divisible by `3 ^ 5` (`280 * 16 + 744 = 5224`).
Groups `01` to `17` hold 1024 rows each and group `18` holds 388 rows, every one
of them divisible by `3 ^ 5`. -/

private theorem winit : (initialRequests.map strideW).sum ≤ 32 := by decide +kernel
private theorem w00 : groupW numericGroup00 ≤ 5224 := by decide +kernel
private theorem w01 : groupW numericGroup01 ≤ 1024 := by decide +kernel
private theorem w02 : groupW numericGroup02 ≤ 1024 := by decide +kernel
private theorem w03 : groupW numericGroup03 ≤ 1024 := by decide +kernel
private theorem w04 : groupW numericGroup04 ≤ 1024 := by decide +kernel
private theorem w05 : groupW numericGroup05 ≤ 1024 := by decide +kernel
private theorem w06 : groupW numericGroup06 ≤ 1024 := by decide +kernel
private theorem w07 : groupW numericGroup07 ≤ 1024 := by decide +kernel
private theorem w08 : groupW numericGroup08 ≤ 1024 := by decide +kernel
private theorem w09 : groupW numericGroup09 ≤ 1024 := by decide +kernel
private theorem w10 : groupW numericGroup10 ≤ 1024 := by decide +kernel
private theorem w11 : groupW numericGroup11 ≤ 1024 := by decide +kernel
private theorem w12 : groupW numericGroup12 ≤ 1024 := by decide +kernel
private theorem w13 : groupW numericGroup13 ≤ 1024 := by decide +kernel
private theorem w14 : groupW numericGroup14 ≤ 1024 := by decide +kernel
private theorem w15 : groupW numericGroup15 ≤ 1024 := by decide +kernel
private theorem w16 : groupW numericGroup16 ≤ 1024 := by decide +kernel
private theorem w17 : groupW numericGroup17 ≤ 1024 := by decide +kernel
private theorem w18 : groupW numericGroup18 ≤ 388 := by decide +kernel

/-- The weighted table pass: summed over all 18,822 rows of the original request
table, the cost of counting each row at the odd modulus its own source stride
supports is at most `23052 = 18540 + 282 * 16`. -/
theorem paper_stride_weight_sum : (paperRequests.map strideW).sum ≤ 23052 := by
  rw [original_numeric_rows, List.map_append, List.sum_append]
  change (initialRequests.map strideW).sum
    + ((verifiedPackedGroups.flatten.flatMap readChunk).map strideW).sum ≤ 23052
  rw [groups_sum]
  have grp : (verifiedPackedGroups.map groupW).sum ≤ 23020 := by
    delta verifiedPackedGroups
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have h00 := w00; have h01 := w01; have h02 := w02; have h03 := w03; have h04 := w04
    have h05 := w05; have h06 := w06; have h07 := w07; have h08 := w08; have h09 := w09
    have h10 := w10; have h11 := w11; have h12 := w12; have h13 := w13; have h14 := w14
    have h15 := w15; have h16 := w16; have h17 := w17; have h18 := w18
    omega
  have hi := winit
  omega

/-- Every row of the original table has `9 ∣ sourceStride`: a row without it
would cost `1000000000`, more than the whole budget. -/
theorem paper_stride_mod {r : RequestRay} (hr : r ∈ paperRequests) : r.sourceStride % 9 = 0 := by
  have hmem : strideW r ∈ paperRequests.map strideW := List.mem_map.mpr ⟨r, hr, rfl⟩
  have hle : strideW r ≤ 23052 := le_trans (le_sum_of_mem hmem) paper_stride_weight_sum
  unfold strideW at hle
  split_ifs at hle with h1 h2
  · omega
  · exact h2
  · omega

/-- The `tern` hypothesis of a sharper sparse upper count, discharged. -/
theorem paper_stride_nine : ∀ r ∈ paperRequests, 9 ∣ r.sourceStride :=
  fun _ hr => Nat.dvd_of_mod_eq_zero (paper_stride_mod hr)

/-- No row of the table is charged the sentinel cost. -/
theorem strideW_le_sixteen {r : RequestRay} (hr : r ∈ paperRequests) : strideW r ≤ 16 := by
  have h9 := paper_stride_mod hr
  unfold strideW
  split_ifs <;> omega

/-- A row carrying `3 ^ 5` costs one. -/
theorem strideW_eq_one {r : RequestRay} (h : r.sourceStride % 243 = 0) : strideW r = 1 := by
  unfold strideW
  rw [if_pos h]

/-- A row carrying only `3 ^ 2` costs sixteen. -/
theorem strideW_eq_sixteen {r : RequestRay} (h : r.sourceStride % 243 ≠ 0)
    (h9 : r.sourceStride % 9 = 0) : strideW r = 16 := by
  unfold strideW
  rw [if_neg h, if_pos h9]

#print axioms paper_stride_weight_sum
#print axioms paper_stride_nine
#print axioms strideW_le_sixteen

end CollatzConjecture.PaperRequestsStrideV3
