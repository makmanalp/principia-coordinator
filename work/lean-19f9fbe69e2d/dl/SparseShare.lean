import Collatz.Community.Ledger.SparseShareLiveCount
import Collatz.Community.Ledger.SparseShareTable
import Collatz.Community.Ledger.TriplingFullHorizonPaperPruning
import Collatz.Community.Ledger.TriplingFullHorizonOddSaturation

/-!
# A positive share of the sparse set `S` for one class of parents

Findings note n-9044d722f8, part lean-ae00542d3a0a.

`S c` is `sparse Nat.size paperRequests c = true`, the sparse set of the one-family
reduction. The class is `c ≡ 1781866 (mod 144 * 3^9)`, that is `c = 10 + 144 k` with
`k ≡ 12374 (mod 3^9)`: the parents of `OneFamilyTernaryGateReturn.height11_step`.

`sparse_share_height11`: for every `X ≥ 51208120046`,

  `#{c ≤ X : S c} ≤ 18822 * 24 * 2^58 * #{c ≤ X : S c, c in the class}`.

Three counting steps, each an injection:

* `sparse_count`: a sparse parent `c ≤ X` is `parent r t` on one of the 18,822 rays with a
  live source `source r t ≤ 5 X` (`SparseShareTable`), and (ray, source) determines `c`;
* `live_count`: a live `n ≥ 2^61` is sent to a live member `n' < n / 2` of the class
  `18464871 (mod 2^8 * 3^11)` (`SparseShareConstruction.exists_class_live`) which remembers
  the dyadic shell of `n` and its low `log2 n - 61` binary digits, so at most `2^61`
  numbers share an image;
* `class_count`: a live member `n'` of that class is `4 c - 1` for the sparse class
  parent `c = (n' + 1) / 4` (row zero of the table).

What this does not give: an upper bound for the share of the class, which would need
equidistribution of `S` modulo `3^9`.
-/

namespace CollatzConjecture.SparseShare

open Function FullHorizonOccupancy TriplingOneFamilySparseRequests TriplingMersenneSupport
  TriplingPaperOccupancyCensus

/-! ## From a sparse parent to a live source -/

/-- A sparse parent with its ray index, its cofactor and its live source. -/
theorem sparse_data (c : ℕ) (hc : sparse Nat.size paperRequests c = true) :
    ∃ i t : ℕ, ∃ r : RequestRay, i < 18822 ∧ paperRequests[i]? = some r ∧
      parent r t = c ∧ drops (source r t) ((source r t).log2 + 1) (source r t) = false := by
  rw [sparse_size_eq_log2] at hc
  obtain ⟨r, hr, t, _, hpar, _, hd⟩ := sparse_iff.mp hc
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hr
  refine ⟨i, t, r, ?_, ?_, hpar, hd⟩
  · rw [← paper_count]
    exact hi
  · rw [List.getElem?_eq_getElem hi, hget]

/-- Counting, step 1, for any finite set of sparse parents up to `X`. The number of rays
is kept as a variable `N`: with the numeral in its place, the target
`_ ∈ Finset.range 18822 ×ˢ _` is a closed term that elaboration tries to evaluate. -/
theorem sparse_count_aux (X : ℕ) (hX : 51208120046 ≤ X) (s : Finset ℕ)
    (hs : ∀ c ∈ s, sparse Nat.size paperRequests c = true ∧ c ≤ X) (N : ℕ) (hN : N = 18822) :
    s.card ≤ N * (liveUpTo (5 * X)).card := by
  have : Inhabited RequestRay := ⟨⟨0, 0, 0, 0⟩⟩
  choose! I T R hI hget hpar hdrop using sparse_data
  have hprod : ((Finset.range N) ×ˢ (liveUpTo (5 * X))).card =
      N * (liveUpTo (5 * X)).card := by
    rw [Finset.card_product, Finset.card_range]
  rw [← hprod]
  apply Finset.card_le_card_of_injOn (fun c => (I c, source (R c) (T c)))
  · intro c hc
    have hS : sparse Nat.size paperRequests c = true := (hs c hc).1
    have hcX : c ≤ X := (hs c hc).2
    have hmem : R c ∈ paperRequests := List.mem_of_getElem? (hget c hS)
    have hrow := paper_row_bounds hmem
    have hb0 : 0 < (R c).sourceBase := hrow.1
    have hratio : 27 * (R c).sourceStride ≤ 128 * (R c).parentStride := hrow.2.2.1
    have hcap : (R c).sourceBase ≤ 13276179271 := hrow.2.2.2
    have hp : (R c).parentBase + (R c).parentStride * T c = c := hpar c hS
    have hmul : 27 * ((R c).sourceStride * T c) ≤ 128 * ((R c).parentStride * T c) := by
      calc 27 * ((R c).sourceStride * T c) = (27 * (R c).sourceStride) * T c := by ring
        _ ≤ (128 * (R c).parentStride) * T c := Nat.mul_le_mul_right _ hratio
        _ = 128 * ((R c).parentStride * T c) := by ring
    have h1 : 1 ≤ source (R c) (T c) := by
      show 1 ≤ (R c).sourceBase + (R c).sourceStride * T c
      omega
    have h5 : source (R c) (T c) ≤ 5 * X := by
      show (R c).sourceBase + (R c).sourceStride * T c ≤ 5 * X
      omega
    have hIN : I c < N := by
      rw [hN]
      exact hI c hS
    show ((I c, source (R c) (T c)) : ℕ × ℕ) ∈ (Finset.range N) ×ˢ (liveUpTo (5 * X))
    exact Finset.mk_mem_product (Finset.mem_range.2 hIN)
      (mem_liveUpTo.2 ⟨⟨h1, h5⟩, hdrop c hS⟩)
  · intro c1 hc1 c2 hc2 heq
    have hS1 : sparse Nat.size paperRequests c1 = true := (hs c1 hc1).1
    have hS2 : sparse Nat.size paperRequests c2 = true := (hs c2 hc2).1
    have hi : I c1 = I c2 := congrArg Prod.fst heq
    have hsrc : source (R c1) (T c1) = source (R c2) (T c2) := congrArg Prod.snd heq
    have hR : R c1 = R c2 := by
      have h1 := hget c1 hS1
      have h2 := hget c2 hS2
      rw [hi] at h1
      exact Option.some.inj (h1.symm.trans h2)
    have hmem : R c2 ∈ paperRequests := List.mem_of_getElem? (hget c2 hS2)
    have hs0 : 0 < (R c2).sourceStride := (paper_row_bounds hmem).2.1
    rw [hR] at hsrc
    have hT : T c1 = T c2 := by
      have h : (R c2).sourceBase + (R c2).sourceStride * T c1 =
          (R c2).sourceBase + (R c2).sourceStride * T c2 := hsrc
      exact Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel h)
    have h1 := hpar c1 hS1
    rw [hR, hT] at h1
    exact h1.symm.trans (hpar c2 hS2)

/-- **Counting, step 1.** Sparse parents up to `X` against live numbers up to `5 X`. -/
theorem sparse_count (X : ℕ) (hX : 51208120046 ≤ X) :
    ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      18822 * (liveUpTo (5 * X)).card := by
  refine sparse_count_aux X hX _ (fun c hc => ?_) 18822 rfl
  obtain ⟨hcI, hS⟩ := Finset.mem_filter.1 hc
  exact ⟨hS, (Finset.mem_Icc.1 hcI).2⟩

/-! ## From a live class member to a sparse parent of the class -/

theorem row_zero_mem : (⟨615, 576, 154, 144⟩ : RequestRay) ∈ paperRequests :=
  List.mem_of_getElem? (show paperRequests[0]? = some ⟨615, 576, 154, 144⟩ from rfl)

/-- **Counting, step 3.** Live class members up to `Z ≤ 4 X - 1` against sparse parents of
the class up to `X`. -/
theorem class_count (X Z : ℕ) (hZ : Z + 1 ≤ 4 * X) :
    (classLiveUpTo Z).card ≤
      ((Finset.Icc 1 X).filter
        (fun c => sparse Nat.size paperRequests c = true ∧
          c % (144 * 3 ^ 9) = 1781866)).card := by
  have key : ∀ n, n ∈ classLiveUpTo Z →
      n ≤ Z ∧ drops n (n.log2 + 1) n = false ∧ n % 45349632 = 18464871 := by
    intro n hn
    obtain ⟨⟨_, hZn⟩, hd, hmod⟩ := mem_classLiveUpTo.1 hn
    exact ⟨hZn, hd, hmod⟩
  apply Finset.card_le_card_of_injOn (fun n => 4616218 + 11337408 * (n / 45349632))
  · intro n hn
    obtain ⟨hZn, hd, hmod⟩ := key n hn
    obtain ⟨k, hk⟩ : ∃ k, k = n / 45349632 := ⟨_, rfl⟩
    have hnk : n = 18464871 + 45349632 * k := by omega
    show 4616218 + 11337408 * (n / 45349632) ∈ (Finset.Icc 1 X).filter
      (fun c => sparse Nat.size paperRequests c = true ∧ c % (144 * 3 ^ 9) = 1781866)
    rw [← hk, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · have hsrc : source (⟨615, 576, 154, 144⟩ : RequestRay) (32056 + 78732 * k) = n := by
        show 615 + 576 * (32056 + 78732 * k) = n
        omega
      have hpar : parent (⟨615, 576, 154, 144⟩ : RequestRay) (32056 + 78732 * k) =
          4616218 + 11337408 * k := by
        show 154 + 144 * (32056 + 78732 * k) = 4616218 + 11337408 * k
        omega
      rw [sparse_size_eq_log2, ← hpar]
      apply sparse_of_request row_zero_mem (by decide)
      · rw [hpar]
        omega
      · rw [hsrc]
        exact hd
    · have e9 : 144 * 3 ^ 9 = 2834352 := by norm_num
      rw [e9]
      omega
  · intro n1 hn1 n2 hn2 heq
    obtain ⟨_, _, hm1⟩ := key n1 hn1
    obtain ⟨_, _, hm2⟩ := key n2 hn2
    have heq' : 4616218 + 11337408 * (n1 / 45349632) =
        4616218 + 11337408 * (n2 / 45349632) := heq
    omega

/-- The smallest live member of the class: `109164135 = 4 * 27291034 - 1`. -/
theorem witness_drops :
    drops 109164135 ((109164135 : ℕ).log2 + 1) 109164135 = false := by
  have h : (109164135 : ℕ).log2 = 26 := by decide
  rw [h]
  decide +kernel

/-! ## The share -/

/-- **Positive share of the sparse set for the class of `height11_step`.**
Among the sparse parents up to `X`, at least one in `18822 * 24 * 2^58` lies in the class
`c ≡ 1781866 (mod 144 * 3^9)`, for every `X ≥ 51208120046`. -/
theorem sparse_share_height11 (X : ℕ) (hX : 51208120046 ≤ X) :
    ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      18822 * 24 * 2 ^ 58 *
        ((Finset.Icc 1 X).filter
          (fun c => sparse Nat.size paperRequests c = true ∧
            c % (144 * 3 ^ 9) = 1781866)).card := by
  have hR := sparse_count X hX
  have hC := live_count (5 * X)
  have hmono : classLiveUpTo (5 * X / 2) ⊆ classLiveUpTo (4 * X - 1) := by
    intro n hn
    rw [mem_classLiveUpTo] at hn ⊢
    exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
  have hCL := Finset.card_le_card hmono
  have hL := class_count X (4 * X - 1) (by omega)
  have hw : 0 < (classLiveUpTo (4 * X - 1)).card :=
    Finset.card_pos.2 ⟨109164135,
      mem_classLiveUpTo.2 ⟨⟨by norm_num, by omega⟩, witness_drops, by norm_num⟩⟩
  have h61 : (2 : ℕ) ^ 61 = 2305843009213693952 := by norm_num
  have h58 : (18822 * 24 * 2 ^ 58 : ℕ) = 18822 * (3 * 2305843009213693952) := by norm_num
  rw [h61] at hC
  rw [h58]
  omega

/-- The same inequality at the threshold of the task statement. -/
theorem sparse_share_height11_large (X : ℕ) (hX : 50000000000000000 ≤ X) :
    ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      18822 * 24 * 2 ^ 58 *
        ((Finset.Icc 1 X).filter
          (fun c => sparse Nat.size paperRequests c = true ∧
            c % (144 * 3 ^ 9) = 1781866)).card :=
  sparse_share_height11 X (by omega)

/-- The class in the coordinates of `height11_step`: `c = 10 + 144 (12374 + 3^9 t)`. -/
theorem class_iff (c : ℕ) :
    c % (144 * 3 ^ 9) = 1781866 ↔ ∃ t, c = 10 + 144 * (12374 + 19683 * t) := by
  have e9 : 144 * 3 ^ 9 = 2834352 := by norm_num
  rw [e9]
  constructor
  · intro h
    exact ⟨c / 2834352, by omega⟩
  · rintro ⟨t, rfl⟩
    omega

#print axioms sparse_count
#print axioms class_count
#print axioms sparse_share_height11

end CollatzConjecture.SparseShare
