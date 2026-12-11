import Collatz.Community.Ledger.SparseExponentialFamily
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
import Collatz.Community.Ledger.TriplingMersenneSupport

/-! Computational pruning of request rays whose first source already exceeds
a forced contracting-prefix bound. The result preserves the original sparse
predicate pointwise, including every request at finite cofactors. -/
namespace CollatzConjecture.FullHorizonOccupancy
open TriplingOneFamilySparseRequests

/-- The largest live source allowed by this particular contracting prefix. -/
def prefixCutoff (i N : ℕ) : ℕ :=
  max (2^(i-1)-1) (offset i N / (2^i-shortcutSlope i N))

/-- Retain a ray unless a single forced contracting prefix excludes every
source at every nonnegative cofactor. -/
def keepRay (r : RequestRay) : Bool :=
  (List.range (r.sourceStride.primeFactorsList.count 2 + 1)).all (fun i =>
    decide (2^i ≤ shortcutSlope i r.sourceBase ∨ r.sourceBase ≤ prefixCutoff i r.sourceBase))

theorem keepRay_iff (r : RequestRay) :
    keepRay r = true ↔ ∀ i ≤ r.sourceStride.factorization 2,
      2^i ≤ shortcutSlope i r.sourceBase ∨ r.sourceBase ≤ prefixCutoff i r.sourceBase := by
  simp [keepRay,Nat.primeFactorsList_count_eq]

/-- Deletion certifies failure of the actual inclusive source test at every
cofactor. No condition is required on the parent or the other rays. -/
theorem source_drops_of_keepRay_false (r : RequestRay) (hr : keepRay r=false) (t : ℕ) :
    drops (source r t) ((source r t).log2+1) (source r t) = true := by
  have hn : ¬ ∀ i ≤ r.sourceStride.factorization 2,
      2^i ≤ shortcutSlope i r.sourceBase ∨ r.sourceBase ≤ prefixCutoff i r.sourceBase := by
    intro good
    have := (keepRay_iff r).2 good
    simp_all
  push Not at hn
  obtain ⟨i,hi,hs,limit⟩ := hn
  have hbase : r.sourceBase ≤ source r t := Nat.le_add_right _ _
  have hpos : 0 < source r t := by omega
  have hmod : source r t ≡ r.sourceBase [MOD r.sourceStride] := by simp [source,Nat.ModEq]
  have dp : 2^i ∣ r.sourceStride :=
    (Nat.pow_dvd_pow 2 hi).trans (Nat.ordProj_dvd r.sourceStride 2)
  cases hd : drops (source r t) ((source r t).log2+1) (source r t) with
  | true => rfl
  | false =>
    have alive := (live_iff_drops hpos).2 hd
    have cap : source r t ≤ prefixCutoff i r.sourceBase :=
      contracting_bound (Nat.ModEq.of_dvd dp hmod) hs alive
    omega

/-- The pruning transformation gives exactly the same Boolean at every
original (possibly small) parent. It also covers tables with zero strides. -/
theorem sparse_filter_keepRay (rays : List RequestRay) (c : ℕ) :
    sparse (fun n => n.log2+1) (rays.filter keepRay) c =
      sparse (fun n => n.log2+1) rays c := by
  apply Bool.eq_iff_iff.mpr
  rw [sparse_iff,sparse_iff]
  constructor
  · rintro ⟨r,hr,t,ht⟩
    exact ⟨r,(List.mem_filter.mp hr).1,t,ht⟩
  · rintro ⟨r,hr,t,ps,e,prof,hdrop⟩
    have keep : keepRay r=true := by
      cases h : keepRay r with
      | true => rfl
      | false =>
        have := source_drops_of_keepRay_false r h t
        simp_all
    exact ⟨r,List.mem_filter.mpr ⟨hr,keep⟩,t,ps,e,prof,hdrop⟩

/-- Decide whether the source side of one ray contains arbitrarily large
actual survivors, before imposing any parent congruences. -/
def sourceCofinalTest (r : RequestRay) : Bool := prefixesPass r.sourceBase r.sourceStride

theorem sourceCofinalTest_iff (r : RequestRay) (hs : 0 < r.sourceStride) :
    sourceCofinalTest r=true ↔
      ∀ K, ∃ t, K < source r t ∧ Live (source r t) := by
  have spec : sourceCofinalTest r=true ↔
      ∀ i ≤ r.sourceStride.factorization 2, 2^i ≤ shortcutSlope i r.sourceBase := by
    simp [sourceCofinalTest,prefixesPass,Nat.primeFactorsList_count_eq]
  rw [spec,←progression_iff r.sourceBase r.sourceStride hs]
  constructor
  · intro unbounded K
    obtain ⟨n,hn,congr,live⟩ := unbounded (max K r.sourceBase)
    obtain ⟨t,he⟩ := (Nat.modEq_iff_exists_eq_add (by omega : r.sourceBase≤n)).1 congr.symm
    change n = source r t at he
    exact ⟨t,by omega,he ▸ live⟩
  · intro unbounded K
    obtain ⟨t,ht,live⟩ := unbounded K
    exact ⟨source r t,ht,by simp [source,Nat.ModEq],live⟩

#print axioms source_drops_of_keepRay_false
#print axioms sparse_filter_keepRay
#print axioms sourceCofinalTest_iff
end CollatzConjecture.FullHorizonOccupancy

/-! Four source progressions whose exact first-contracting-prefix cutoffs remove
all their requests. `paper_sparse_pruned` applies to the original physical
parent table and tests every cofactor, including zero. -/
namespace CollatzConjecture.TriplingPaperOccupancyCensus
open TriplingOneFamilySparseRequests FullHorizonOccupancy TriplingMersenneSupport

set_option maxRecDepth 4000 in
private theorem count_from_reader
    (rows : ℕ → ℕ → ℕ → List RequestRay) (bits : String → ℕ)
    (hr : ∀ k n b, (rows k n b).length = k) :
    (initialRequests ++ chunks.flatMap (fun r => rows r.1 r.2.1 (bits r.2.2))).length = 18822 := by
  rw [List.length_append,List.length_flatMap]
  simp only [hr]
  decide

/-- Exact length of the original compressed physical-parent table. -/
theorem paper_count : paperRequests.length = 18822 := by
  unfold paperRequests
  apply count_from_reader
  intro k n b
  induction k generalizing n b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih _ _)

/-- (Original source base, source stride), independent of the requested parent. -/
def excludedSources : List (ℕ × ℕ) :=
  [(1936287,995328),(1435839,995328),(1100703,995328),(8074143,5971968)]

def isExcluded (r : RequestRay) : Bool :=
  excludedSources.contains (r.sourceBase,r.sourceStride)

/-- The dyadic denominator, affine slope, affine offset, and inclusive cutoff
are computed by kernel reduction on the four original source progressions. -/
theorem four_certificates :
    ([ (12,1936287), (12,1435839), (12,1100703), (13,8074143) ] : List (ℕ × ℕ)).map
      (fun (i,n) => (2^i,shortcutSlope i n,offset i n,prefixCutoff i n)) =
    [(4096,2187,2219,2047),(4096,2187,2123,2047),
     (4096,2187,2219,2047),(8192,6561,8705,4095)] := by decide

private theorem empty_of_cutoff {i n s : ℕ} (hdiv : 2^i ∣ s)
    (hcon : shortcutSlope i n < 2^i) (hcut : prefixCutoff i n < n) (t : ℕ) :
    ¬ Live (n+s*t) := by
  intro alive
  have hmod : n+s*t ≡ n [MOD s] := by simp [Nat.ModEq]
  have upper : n+s*t ≤ prefixCutoff i n :=
    contracting_bound (Nat.ModEq.of_dvd hdiv hmod) hcon alive
  omega

private theorem excluded_not_live {r : RequestRay} (hr : isExcluded r = true) (t : ℕ) :
    ¬ Live (source r t) := by
  rcases r with ⟨n,s,c,d⟩
  simp [isExcluded,excludedSources] at hr
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    dsimp only [source]
    first
    | exact empty_of_cutoff (i := 12) (by decide) (by decide) (by decide) t
    | exact empty_of_cutoff (i := 13) (by decide) (by decide) (by decide) t

private theorem size_eq_length {n : ℕ} (hn : 0<n) : n.size = n.log2+1 :=
  Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
    (Nat.lt_size.mpr (Nat.log2_self_le hn.ne'))

/-- No cofactor on any of the four source progressions passes the original
paper's inclusive test, regardless of the parent coefficients. -/
theorem excluded_drops {r : RequestRay} (hr : isExcluded r = true) (t : ℕ) :
    drops (source r t) (source r t).size (source r t) = true := by
  have hp : 0 < r.sourceBase := by
    simp [isExcluded,excludedSources] at hr
    rcases hr with h|h|h|h <;> omega
  have hpos : 0 < source r t := hp.trans_le (Nat.le_add_right _ _)
  rw [size_eq_length hpos]
  cases hd : drops (source r t) ((source r t).log2+1) (source r t) with
  | false => exact False.elim (excluded_not_live hr t ((live_iff_drops hpos).2 hd))
  | true => rfl

/-- Removing these four classes leaves the paper's sparse set pointwise unchanged. -/
theorem paper_sparse_pruned (c : ℕ) :
    sparse Nat.size (paperRequests.filter (fun r => !isExcluded r)) c =
    sparse Nat.size paperRequests c := by
  apply Bool.eq_iff_iff.mpr
  rw [sparse_iff,sparse_iff]
  constructor
  · rintro ⟨r,hr,rest⟩
    exact ⟨r,(List.mem_filter.mp hr).1,rest⟩
  · rintro ⟨r,hr,t,hp,heq,hc,hdrop⟩
    have hkeep : (!isExcluded r) = true := by
      cases h : isExcluded r with
      | false => rfl
      | true => have := excluded_drops h t; simp_all
    exact ⟨r,List.mem_filter.mpr ⟨hr,hkeep⟩,t,hp,heq,hc,hdrop⟩

/-- Computational readback on the original ordered decoder. -/
def excludedIndices : List ℕ :=
  paperRequests.zipIdx.filterMap (fun (r,i) => if isExcluded r then some i else none)

/-- Cross-check every physical parent congruence, every positive stride and both
proved source tests, with a separate pass recording the exact ordered indices. -/
def tableCheck : Bool := paperRequests.all (fun r =>
  decide (0 < r.sourceStride ∧ 0 < r.parentStride ∧ r.parentBase % 144 = 10 ∧
    r.parentStride % 144 = 0) &&
  (keepRay r == !isExcluded r) && (sourceCofinalTest r == !isExcluded r))

#print axioms paper_count
#print axioms four_certificates
#print axioms paper_sparse_pruned
end CollatzConjecture.TriplingPaperOccupancyCensus

/-! Locate the original ordered requests whose sources have the four
certified empty classes. The lookup skips earlier chunks by their row counts. -/
namespace CollatzConjecture.TriplingPaperOccupancyCensus
open TriplingOneFamilySparseRequests TriplingMersenneSupport

private abbrev Chunk := ℕ × ℕ × String

private def indexedChunk (decode : Chunk → List RequestRay) : List Chunk → ℕ → Option RequestRay
  | [], _ => none
  | r::rs, i => if i < r.1 then (decode r)[i]? else indexedChunk decode rs (i-r.1)

private theorem indexedChunk_spec (decode : Chunk → List RequestRay)
    (sizes : ∀ r, (decode r).length = r.1) (rs : List Chunk) (i : ℕ) :
    (rs.flatMap decode)[i]? = indexedChunk decode rs i := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, indexedChunk]
    split_ifs with hi
    · exact List.getElem?_append_left (by rwa [sizes])
    · rw [List.getElem?_append_right (by rw [sizes]; omega),sizes,ih]

private theorem lookup_from_reader (rows : ℕ → ℕ → ℕ → List RequestRay) (bits : String → ℕ)
    (hr : ∀ k n b, (rows k n b).length = k) (q : ℕ) :
    (initialRequests ++ chunks.flatMap (fun r => rows r.1 r.2.1 (bits r.2.2)))[2+q]? =
    indexedChunk (fun r => rows r.1 r.2.1 (bits r.2.2)) chunks q := by
  rw [List.getElem?_append_right (by change 2 ≤ 2+q; omega)]
  simp only [show initialRequests.length=2 from rfl, Nat.add_sub_cancel_left]
  exact indexedChunk_spec _ (fun _ => hr _ _ _) _ _

set_option maxRecDepth 120000 in
theorem original_15063 : paperRequests[15063]? = some ⟨1936287,995328,2349936010,1207959552⟩ := by
  unfold paperRequests
  rw [show 15063 = 2+15061 by decide, lookup_from_reader]
  · rfl
  · intro k n b
    induction k generalizing n b with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

set_option maxRecDepth 120000 in
theorem original_15064 : paperRequests[15064]? = some ⟨1936287,995328,4699872010,2415919104⟩ := by
  unfold paperRequests
  rw [show 15064 = 2+15062 by decide, lookup_from_reader]
  · rfl
  · intro k n b
    induction k generalizing n b with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

set_option maxRecDepth 120000 in
theorem original_15162 : paperRequests[15162]? = some ⟨1435839,995328,871288714,603979776⟩ := by
  unfold paperRequests
  rw [show 15162 = 2+15160 by decide, lookup_from_reader]
  · rfl
  · intro k n b
    induction k generalizing n b with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

set_option maxRecDepth 120000 in
theorem original_15163 : paperRequests[15163]? = some ⟨1435839,995328,3485153962,2415919104⟩ := by
  unfold paperRequests
  rw [show 15163 = 2+15161 by decide, lookup_from_reader]
  · rfl
  · intro k n b
    induction k generalizing n b with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

set_option maxRecDepth 120000 in
theorem original_15164 : paperRequests[15164]? = some ⟨1435839,995328,6970307914,4831838208⟩ := by
  unfold paperRequests
  rw [show 15164 = 2+15162 by decide, lookup_from_reader]
  · rfl
  · intro k n b
    induction k generalizing n b with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

set_option maxRecDepth 120000 in
theorem original_15280 : paperRequests[15280]? = some ⟨1100703,995328,1902016522,1719926784⟩ := by
  unfold paperRequests
  rw [show 15280 = 2+15278 by decide, lookup_from_reader]
  · rfl
  · intro k n b
    induction k generalizing n b with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

set_option maxRecDepth 120000 in
theorem original_15281 : paperRequests[15281]? = some ⟨1100703,995328,9628958602,8707129344⟩ := by
  unfold paperRequests
  rw [show 15281 = 2+15279 by decide, lookup_from_reader]
  · rfl
  · intro k n b
    induction k generalizing n b with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

set_option maxRecDepth 120000 in
theorem original_15282 : paperRequests[15282]? = some ⟨1100703,995328,250471306,226492416⟩ := by
  unfold paperRequests
  rw [show 15282 = 2+15280 by decide, lookup_from_reader]
  · rfl
  · intro k n b
    induction k generalizing n b with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

set_option maxRecDepth 120000 in
theorem original_17680 : paperRequests[17680]? = some ⟨8074143,5971968,117588244906,86973087744⟩ := by
  unfold paperRequests
  rw [show 17680 = 2+17678 by decide, lookup_from_reader]
  · rfl
  · intro k n b
    induction k generalizing n b with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

set_option maxRecDepth 120000 in
theorem original_17681 : paperRequests[17681]? = some ⟨8074143,5971968,872007562,644972544⟩ := by
  unfold paperRequests
  rw [show 17681 = 2+17679 by decide, lookup_from_reader]
  · rfl
  · intro k n b
    induction k generalizing n b with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

end CollatzConjecture.TriplingPaperOccupancyCensus
