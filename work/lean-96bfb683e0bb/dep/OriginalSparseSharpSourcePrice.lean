import Collatz.Community.Ledger.OriginalSparseSourceWallet
import Collatz.Community.Ledger.ForwardSourceCofinal
import Collatz.Community.Ledger.OriginalSparseSharpPriceChunks0
import Collatz.Community.Ledger.OriginalSparseSharpPriceChunks1
import Collatz.Community.Ledger.OriginalSparseSharpPriceChunks2
import Collatz.Community.Ledger.OriginalSparseSharpPriceChunks3
import Collatz.Community.Ledger.OriginalSparseSharpPriceChunks4
import Collatz.Community.Ledger.OriginalSparseSharpPriceChunks5
import Collatz.Community.Ledger.OriginalSparseSharpPriceChunks6
import Collatz.Community.Ledger.OriginalSparseSharpPriceChunks7

/-!
The original paper requests satisfy a sharp affine price bound. Two actual
request rays attain it, with cofinally many full-horizon live sources.
-/

namespace CollatzConjecture.OriginalSparseSharpSourcePrice

open TriplingOneFamilySparseRequests TriplingMersenneSupport FullHorizonOccupancy
open OneFamilyPaperRequestBounds (decodeChunk)
open OriginalSparseFirstFailure (Sparse)
open OriginalSparseSourceWallet (SourceWallet UnpricedSource)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

open OriginalSparseSharpPriceCheck (sharpOK sharpChunk checkAt)

private theorem chunk_count : chunks.length = 295 := by decide +kernel

private theorem all_checked (i : Fin 295) : checkAt i.val = true := by
  have range := i.isLt
  by_cases within0 : i.val < 37
  · simpa only [Nat.zero_add] using OriginalSparseSharpPriceChunks0.checked ⟨i.val, within0⟩
  by_cases within1 : i.val < 74
  · let j : Fin 37 := ⟨i.val-37, by omega⟩
    have index : 37+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseSharpPriceChunks1.checked j
  by_cases within2 : i.val < 111
  · let j : Fin 37 := ⟨i.val-74, by omega⟩
    have index : 74+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseSharpPriceChunks2.checked j
  by_cases within3 : i.val < 148
  · let j : Fin 37 := ⟨i.val-111, by omega⟩
    have index : 111+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseSharpPriceChunks3.checked j
  by_cases within4 : i.val < 185
  · let j : Fin 37 := ⟨i.val-148, by omega⟩
    have index : 148+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseSharpPriceChunks4.checked j
  by_cases within5 : i.val < 222
  · let j : Fin 37 := ⟨i.val-185, by omega⟩
    have index : 185+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseSharpPriceChunks5.checked j
  by_cases within6 : i.val < 259
  · let j : Fin 37 := ⟨i.val-222, by omega⟩
    have index : 222+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseSharpPriceChunks6.checked j
  · let j : Fin 36 := ⟨i.val-259, by omega⟩
    have index : 259+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseSharpPriceChunks7.checked j

private theorem paper_checked : paperRequests.all sharpOK = true := by
  have checkedChunks : chunks.all sharpChunk = true := by
    apply List.all_eq_true.mpr
    intro c mem
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have small : i < 295 := by simpa only [chunk_count] using hi
    have checked := all_checked ⟨i, small⟩
    change sharpChunk (chunks[i]!) = true at checked
    rw [getElem!_pos chunks i hi, eq] at checked
    exact checked
  change (initialRequests ++ chunks.flatMap decodeChunk).all sharpOK = true
  rw [List.all_append, List.all_flatMap]
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, checkedChunks⟩

/-- The sharp affine upper bound on every physical request in the paper. -/
theorem paper_affine_bound {r : RequestRay} (mem : r ∈ paperRequests) (t : ℕ) :
    parent r t ≤ 196608*source r t+212362 := by
  have ok := List.all_eq_true.mp paper_checked r mem
  change decide (r.parentBase ≤ 196608*r.sourceBase+212362 ∧
    r.parentStride ≤ 196608*r.sourceStride) = true at ok
  obtain ⟨base, stride⟩ := of_decide_eq_true ok
  unfold parent source
  calc
    _ ≤ (196608*r.sourceBase+212362)+(196608*r.sourceStride)*t :=
      Nat.add_le_add base (Nat.mul_le_mul_right _ stride)
    _ = _ := by ring

/-- The sharp affine bound gives a sufficient wallet at the original rank. -/
theorem sourceWallet_of_affine_fee {B x : ℕ} (fee : 196608*x+212362 < B) :
    SourceWallet B x := by
  intro n _ nx unpriced
  obtain ⟨r, mem, t, eq, priced, _⟩ := unpriced
  have bound := paper_affine_bound mem t
  rw [eq] at bound
  omega

abbrev row18717 : RequestRay := ⟨113994523,107495424,22412235390346,21134460321792⟩
abbrev row18808 : RequestRay := ⟨1661904667,1289945088,326743752981898,253613523861504⟩

private theorem in_paper_of_in_chunk {r : RequestRay} {i : ℕ}
    (hi : i < chunks.length) (mem : r ∈ decodeChunk (chunks[i]!)) : r ∈ paperRequests := by
  change r ∈ initialRequests ++ chunks.flatMap decodeChunk
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨chunks[i]!, ?_, mem⟩
  rw [getElem!_pos chunks i hi]
  exact List.getElem_mem hi

private theorem row18717_mem : row18717 ∈ paperRequests := by
  apply in_paper_of_in_chunk (i := 292) (by rw [chunk_count]; decide)
  have row : (decodeChunk (chunks[292]!))[27]? = some row18717 := by decide +kernel
  exact List.mem_of_getElem? row

private theorem row18808_mem : row18808 ∈ paperRequests := by
  apply in_paper_of_in_chunk (i := 293) (by rw [chunk_count]; decide)
  have row : (decodeChunk (chunks[293]!))[54]? = some row18808 := by decide +kernel
  exact List.mem_of_getElem? row

private theorem row18717_price (t : ℕ) :
    parent row18717 t = 196608*source row18717 t+212362 := by
  change 22412235390346+21134460321792*t = 196608*(113994523+107495424*t)+212362
  omega

private theorem row18808_price (t : ℕ) :
    parent row18808 t = 196608*source row18808 t+212362 := by
  change 326743752981898+253613523861504*t = 196608*(1661904667+1289945088*t)+212362
  omega

/-- The largest incidence-only interval ends just before this particular source. -/
def SaturatesSourceWallet (r : RequestRay) (t : ℕ) : Prop :=
  let B := parent r t
  let n := source r t
  B = 196608*n+212362 ∧ Sparse B ∧ SourceWallet B (n-1) ∧ UnpricedSource B n

private theorem binary_length {n : ℕ} (hn : 0 < n) : n.size = n.log2+1 :=
  Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le hn.ne'))

private theorem saturates {r : RequestRay} (mem : r ∈ paperRequests) {t : ℕ}
    (price : parent r t = 196608*source r t+212362) (live : Live (source r t)) :
    SaturatesSourceWallet r t := by
  have survives : drops (source r t) (Nat.size (source r t)) (source r t) = false := by
    rw [binary_length live.1]
    exact (live_iff_drops live.1).mp live
  obtain ⟨parentStride, allowance⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
  obtain ⟨_, profile, _⟩ := allowance t
  refine ⟨price, sparse_of_request mem parentStride profile survives, ?_,
    ⟨r, mem, t, rfl, le_rfl, survives⟩⟩
  apply sourceWallet_of_affine_fee
  rw [price]
  have pos : 0 < source r t := live.1
  omega

/-- Every live occurrence of row 18717 attains the wallet endpoint exactly. -/
theorem row18717_exact {t : ℕ} (live : Live (source row18717 t)) :
    SaturatesSourceWallet row18717 t :=
  saturates row18717_mem (row18717_price t) live

/-- Every live occurrence of row 18808 attains the wallet endpoint exactly. -/
theorem row18808_exact {t : ℕ} (live : Live (source row18808 t)) :
    SaturatesSourceWallet row18808 t :=
  saturates row18808_mem (row18808_price t) live

private theorem row18717_forced : ∀ i ≤ (107495424 : ℕ).factorization 2,
    2^i ≤ shortcutSlope i 113994523 := by
  have depth : (107495424 : ℕ).factorization 2 = 14 := by decide +kernel
  have finite : ∀ i : Fin 15, 2^(i : ℕ) ≤ shortcutSlope (i : ℕ) 113994523 := by decide +kernel
  intro i hi
  exact finite ⟨i, by omega⟩

private theorem row18808_forced : ∀ i ≤ (1289945088 : ℕ).factorization 2,
    2^i ≤ shortcutSlope i 1661904667 := by
  have depth : (1289945088 : ℕ).factorization 2 = 16 := by decide +kernel
  have finite : ∀ i : Fin 17, 2^(i : ℕ) ≤ shortcutSlope (i : ℕ) 1661904667 := by decide +kernel
  intro i hi
  exact finite ⟨i, by omega⟩

private theorem cofinal_saturation {r : RequestRay} (mem : r ∈ paperRequests)
    (pos : 0 < r.sourceStride) (price : ∀ t, parent r t = 196608*source r t+212362)
    (forced : ∀ i ≤ r.sourceStride.factorization 2, 2^i ≤ shortcutSlope i r.sourceBase)
    (M : ℕ) : ∃ t, M < parent r t ∧ Live (source r t) ∧ SaturatesSourceWallet r t := by
  obtain ⟨n, far, phase, live⟩ :=
    (progression_iff r.sourceBase r.sourceStride pos).mpr forced (M+r.sourceBase)
  have geBase : r.sourceBase ≤ n := by omega
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' geBase).mp phase.symm
  have eq : n = source r t := by unfold source; omega
  rw [eq] at far live
  refine ⟨t, ?_, live, saturates mem (price t) live⟩
  rw [price]
  omega

/-- Row 18717 gives arbitrarily large actual parents attaining the sharp price. -/
theorem row18717_cofinal (M : ℕ) :
    ∃ t, M < parent row18717 t ∧ Live (source row18717 t) ∧ SaturatesSourceWallet row18717 t :=
  cofinal_saturation row18717_mem (by decide) row18717_price row18717_forced M

/-- Row 18808 gives a second cofinal family that attains the same sharp price. -/
theorem row18808_cofinal (M : ℕ) :
    ∃ t, M < parent row18808 t ∧ Live (source row18808 t) ∧ SaturatesSourceWallet row18808 t :=
  cofinal_saturation row18808_mem (by decide) row18808_price row18808_forced M

#print axioms paper_affine_bound
#print axioms sourceWallet_of_affine_fee
#print axioms row18717_exact
#print axioms row18808_exact
#print axioms row18717_cofinal
#print axioms row18808_cofinal

end CollatzConjecture.OriginalSparseSharpSourcePrice
