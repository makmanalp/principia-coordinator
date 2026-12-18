import Mathlib
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.SteepRowNormalForm
import Collatz.Community.Ledger.SteepRowSurvival

/-!
# Steepest-row records of the paper request table (n-2d2cdff9bc, @joaobasso)

(a) The two requests of the steepest-row source ray `n = 1661904667 + 2^16·3^9·t` belong to
the accepted table `TriplingMersenneSupport.paperRequests` (chunk 293 of its Huffman encoding).
(b) On the paper table, for every surviving `n`, Step at `c₂ = 196608 n + 212362` under its
original Below is exactly `P n ↔ P 1` (`steep_paper`).
(c) The budget hypothesis of `TriplingRequestSourceRank.step_of_original_budget_meeting` fails at
every parent `B ≤ c₂` once the budget `N` reaches `n` (`steep_budget_obstruction`).
(d) Both hold on the explicit certified-live class of `SteepRowSurvival.steep_live`
(`w = 25358 + 19683 t`): `steep_paper_live`, `steep_budget_live`.
-/

namespace CollatzConjecture.SteepRowPaper
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
set_option maxRecDepth 100000

/-- First request of the steepest source ray: parent `478628544394 + 371504185344·t`. -/
def steepFirst : RequestRay := ⟨1661904667, 1289945088, 478628544394, 371504185344⟩

/-- Second request: parent `c₂ = 196608·n + 212362`, the maximal slope of the table. -/
def steepSecond : RequestRay := ⟨1661904667, 1289945088, 326743752981898, 253613523861504⟩

theorem chunks_293_lt : 293 < chunks.length := by decide +kernel

theorem mem_paper_of_chunk {r : RequestRay} {i : ℕ} (hi : i < chunks.length)
    (h : r ∈ decodeChunk (chunks[i]!)) : r ∈ paperRequests := by
  change r ∈ initialRequests ++ chunks.flatMap decodeChunk
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨chunks[i]!, ?_, h⟩
  rw [getElem!_pos chunks i hi]
  exact List.getElem_mem hi

theorem steepFirst_chunk : steepFirst ∈ decodeChunk (chunks[293]!) := by decide +kernel

theorem steepSecond_chunk : steepSecond ∈ decodeChunk (chunks[293]!) := by decide +kernel

theorem steepFirst_mem : steepFirst ∈ paperRequests :=
  mem_paper_of_chunk chunks_293_lt steepFirst_chunk

theorem steepSecond_mem : steepSecond ∈ paperRequests :=
  mem_paper_of_chunk chunks_293_lt steepSecond_chunk

theorem steep_source (t : ℕ) : source steepSecond t = 1661904667 + 1289945088 * t := rfl

theorem steep_parent (t : ℕ) :
    parent steepSecond t = 326743752981898 + 253613523861504 * t := rfl

/-- `c₂ = 196608·n + 212362` on the whole ray. -/
theorem steep_parent_eq (t : ℕ) : parent steepSecond t = 196608 * source steepSecond t + 212362 := by
  simp only [steep_parent, steep_source]; ring

/-- **Budget obstruction.** Once the budget `N` reaches a surviving source `n` of the steepest
ray, the full-budget hypothesis of `step_of_original_budget_meeting` fails at every parent
`B ≤ c₂ = 196608 n + 212362`: the live source `n` itself requests `c₂ ≥ B`. -/
theorem steep_budget_obstruction {t B N : ℕ}
    (live : drops (1661904667 + 1289945088 * t) (Nat.size (1661904667 + 1289945088 * t))
      (1661904667 + 1289945088 * t) = false)
    (hB : B ≤ 326743752981898 + 253613523861504 * t)
    (hN : 1661904667 + 1289945088 * t ≤ N) :
    ¬ (∀ r ∈ paperRequests, ∀ t', source r t' ≤ N →
      drops (source r t') (Nat.size (source r t')) (source r t') = false →
      parent r t' < B) := by
  intro paid
  have bad := paid steepSecond steepSecond_mem t (by rw [steep_source]; exact hN)
    (by rw [steep_source]; exact live)
  rw [steep_parent] at bad
  omega

/-- **(b) Normal form on the paper table.** -/
theorem steep_paper {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (raw : SourceRule paperRequests) (t : ℕ)
    (live : drops (1661904667 + 1289945088 * t) (Nat.size (1661904667 + 1289945088 * t))
      (1661904667 + 1289945088 * t) = false)
    (below : TriplingAgreementBelowWith (rank Nat.size paperRequests 196609) P
      (326743752981898 + 253613523861504 * t)) :
    Q P (326743752981898 + 253613523861504 * t) ↔ (P (1661904667 + 1289945088 * t) ↔ P 1) :=
  SteepRowNormalForm.steep_of_requests (fuel := Nat.size) raw paper_ray_bounds le_rfl hp t
    steepFirst_mem steepSecond_mem live below

theorem steep_w (t : ℕ) : 42779 + 65536 * (25358 + 19683 * t) = 1661904667 + 1289945088 * t := by
  ring

/-- The certified-live class of `SteepRowSurvival.steep_live`, read on the row. -/
theorem steep_row_live {t a M : ℕ} (ha : 0 < a)
    (h16 : 3122216 + 4782969 * (25358 + 19683 * t) + 1 = a * 2 ^ M)
    (hsize : 2 ^ Nat.size (1661904667 + 1289945088 * t) ≤ 3 ^ (M + 14)) :
    drops (1661904667 + 1289945088 * t) (Nat.size (1661904667 + 1289945088 * t))
      (1661904667 + 1289945088 * t) = false := by
  have hs : 2 ^ Nat.size (42779 + 65536 * (25358 + 19683 * t)) ≤ 3 ^ (M + 14) := by
    rw [steep_w]; exact hsize
  have live := SteepRowSurvival.steep_live (25358 + 19683 * t) a M ha h16 hs
  rw [steep_w] at live
  exact live

/-- **(d) Normal form on the certified-live class.** -/
theorem steep_paper_live {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (raw : SourceRule paperRequests) {t a M : ℕ} (ha : 0 < a)
    (h16 : 3122216 + 4782969 * (25358 + 19683 * t) + 1 = a * 2 ^ M)
    (hsize : 2 ^ Nat.size (1661904667 + 1289945088 * t) ≤ 3 ^ (M + 14))
    (below : TriplingAgreementBelowWith (rank Nat.size paperRequests 196609) P
      (326743752981898 + 253613523861504 * t)) :
    Q P (326743752981898 + 253613523861504 * t) ↔ (P (1661904667 + 1289945088 * t) ↔ P 1) :=
  steep_paper hp raw t (steep_row_live ha h16 hsize) below

/-- **(d) Budget obstruction on the certified-live class.** -/
theorem steep_budget_live {t a M B N : ℕ} (ha : 0 < a)
    (h16 : 3122216 + 4782969 * (25358 + 19683 * t) + 1 = a * 2 ^ M)
    (hsize : 2 ^ Nat.size (1661904667 + 1289945088 * t) ≤ 3 ^ (M + 14))
    (hB : B ≤ 326743752981898 + 253613523861504 * t)
    (hN : 1661904667 + 1289945088 * t ≤ N) :
    ¬ (∀ r ∈ paperRequests, ∀ t', source r t' ≤ N →
      drops (source r t') (Nat.size (source r t')) (source r t') = false →
      parent r t' < B) :=
  steep_budget_obstruction (steep_row_live ha h16 hsize) hB hN

#print axioms steepSecond_mem
#print axioms steep_budget_obstruction
#print axioms steep_paper
#print axioms steep_paper_live
#print axioms steep_budget_live

end CollatzConjecture.SteepRowPaper
