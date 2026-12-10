import json,sys
cnt=json.load(open(sys.argv[1])); full=sys.argv[2]=='full'
idx=range(295) if full else [0,79,82,280]
H='''import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! Strict deletion of 19 source-price rays from the paper sparse request table.

Data lemma requested by @Neil-001 (part lean-74f98317a051). For a request ray `r`,
`keep r` says the ray is NOT priced by its source, i.e. it is not the case that
`4*parentBase ≤ sourceBase` and `4*parentStride ≤ sourceStride`. On the exact accepted
list `TriplingMersenneSupport.paperRequests` (18,822 rows) exactly 19 rays are deleted;
the parent 171946 is in the paper survivor set `S`, but no retained ray makes it live,
so the retained support is strictly smaller. The survivor is zero-based row 5058
(first row of chunk 79): source 815151, source stride 497664, parent 171946,
parent stride 104976. The Huffman decoder is consumed unchanged through
`OneFamilyPaperRequestBounds.decodeChunk`; each chunk is checked separately by the kernel.
Only finite table facts; no source rule or reduction is proved here.
-/
namespace CollatzConjecture.SparseSourcePriceDeletion
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- A ray is kept unless it is priced by its source. -/
def keep (r : RequestRay) : Bool :=
  decide (¬(4*r.parentBase ≤ r.sourceBase ∧ 4*r.parentStride ≤ r.sourceStride))

/-- Per-chunk number of deleted rays (computed offline, checked below). -/
def deletedPerChunk : List ℕ := %s

theorem deletedPerChunk_length : deletedPerChunk.length = 295 := by decide

theorem deletedPerChunk_sum : deletedPerChunk.sum = 19 := by decide

theorem chunks_length : chunks.length = 295 := by decide +kernel

/-- One chunk: its deleted count is as tabulated and no retained ray of it is live at 171946. -/
def goodAt (i : ℕ) : Bool :=
  ((decodeChunk chunks[i]!).filter (fun r => !keep r)).length == deletedPerChunk[i]! &&
  !(((decodeChunk chunks[i]!).filter keep).any (fun r => liveRay Nat.size r 171946))

theorem chunks_of_good (h : ∀ i : Fin 295, goodAt i.val = true) :
    (chunks.flatMap fun c => (decodeChunk c).filter (fun r => !keep r)).length = 19 ∧
    (chunks.flatMap fun c => (decodeChunk c).filter keep).any
      (fun r => liveRay Nat.size r 171946) = false := by
  have H : ∀ i (hi : i < chunks.length),
      ((decodeChunk chunks[i]).filter (fun r => !keep r)).length = deletedPerChunk[i]! ∧
      ((decodeChunk chunks[i]).filter keep).any (fun r => liveRay Nat.size r 171946) = false := by
    intro i hi
    have g := h ⟨i, by rw [chunks_length] at hi; exact hi⟩
    unfold goodAt at g
    rw [getElem!_pos chunks i hi] at g
    obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.mp g
    refine ⟨beq_iff_eq.mp g1, ?_⟩
    exact Bool.eq_false_iff.mpr (fun hx => by rw [hx] at g2; exact absurd g2 (by decide))
  constructor
  · rw [List.length_flatMap]
    have hmap : chunks.map (fun c => ((decodeChunk c).filter (fun r => !keep r)).length)
        = deletedPerChunk := by
      apply List.ext_getElem
      · rw [List.length_map, chunks_length, deletedPerChunk_length]
      · intro i h1 h2
        rw [List.getElem_map, (H i (by simpa using h1)).1]
        exact getElem!_pos deletedPerChunk i h2
    change (chunks.map (fun c => ((decodeChunk c).filter (fun r => !keep r)).length)).sum = 19
    rw [hmap]
    exact deletedPerChunk_sum
  · rw [List.any_flatMap, List.any_eq_false]
    intro c mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    rw [Bool.not_eq_true]
    exact (H i hi).2

theorem liveRay_fuel_congr {f g : ℕ → ℕ} (r : RequestRay) (c : ℕ)
    (h : f (source r ((c - r.parentBase) / r.parentStride)) =
      g (source r ((c - r.parentBase) / r.parentStride))) :
    liveRay f r c = liveRay g r c := by
  unfold liveRay
  split
  · simp only [h]
  · rfl

theorem size_687783 : Nat.size 687783 = 20 :=
  le_antisymm (Nat.size_le.2 (by norm_num)) (Nat.succ_le_of_lt (Nat.lt_size.2 (by norm_num)))

theorem size_815151 : Nat.size 815151 = 20 :=
  le_antisymm (Nat.size_le.2 (by norm_num)) (Nat.succ_le_of_lt (Nat.lt_size.2 (by norm_num)))

/-- The survivor ray: zero-based row 5058 of `paperRequests`, first row of chunk 79. -/
def survivor : RequestRay := ⟨815151, 497664, 171946, 104976⟩

theorem survivor_head : (decodeChunk chunks[79]!).head? = some survivor := by decide +kernel

theorem survivor_deleted : keep survivor = false := by decide

theorem survivor_mem : survivor ∈ paperRequests := by
  change survivor ∈ initialRequests ++ chunks.flatMap decodeChunk
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨chunks[79]!, ?_, List.mem_of_mem_head? survivor_head⟩)
  rw [getElem!_pos chunks 79 (by rw [chunks_length]; decide)]
  exact List.getElem_mem ..

theorem survivor_live : liveRay Nat.size survivor 171946 = true := by
  rw [liveRay_fuel_congr (g := fun _ => 20) survivor 171946 size_815151]
  decide +kernel

theorem S_171946 : S 171946 :=
  List.any_eq_true.mpr ⟨survivor, survivor_mem, survivor_live⟩

theorem initial_deleted : initialRequests.filter (fun r => !keep r) = [] := by decide +kernel

theorem initial_kept_dead :
    (initialRequests.filter keep).any (fun r => liveRay Nat.size r 171946) = false := by
  have e : initialRequests.filter keep = initialRequests := by decide +kernel
  have h0 : liveRay Nat.size ⟨615,576,154,144⟩ 171946 = false := by
    rw [liveRay_fuel_congr (g := fun _ => 20) _ 171946 size_687783]
    decide +kernel
  have h1 : liveRay Nat.size ⟨12799,6912,136522,73728⟩ 171946 = false := by decide +kernel
  rw [e]
  show (liveRay Nat.size ⟨615,576,154,144⟩ 171946 ||
    (liveRay Nat.size ⟨12799,6912,136522,73728⟩ 171946 || false)) = false
  rw [h0, h1]; rfl

'''
out=H%json.dumps(cnt).replace(' ','')
for i in idx:
    out+="private theorem good_%03d : goodAt %d = true := by decide +kernel\n\n"%(i,i)
if full:
    out+="private theorem all_good (i : Fin 295) : goodAt i.val = true := by\n  fin_cases i\n"
    for i in idx: out+="  · exact good_%03d\n"%i
else:
    out+="private theorem all_good (i : Fin 295) : goodAt i.val = true := by\n  sorry\n"
out+='''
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
'''
open(sys.argv[3],'w').write(out)
