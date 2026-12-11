import Collatz.Community.Ledger.TriplingOriginalSymmetricSelection
import Collatz.Community.Ledger.LowerArmSparseMembership
import Collatz.Community.Ledger.FullHorizonClassShare

/-! # Row 17311 against the old and the symmetric recognizer: facts about one source

The request row `LowerArmSparseMembership.ray = ⟨4358143, 2985984, 34865146, 23887872⟩` of the
paper table has parent `B = 8 n + 2` at the source `n` (`n ≡ -1 mod 4096`, `n ≡ 181 mod 729`).
For a live source `n` on this row (`FullHorizonOccupancy.Live`):

* `row_sparse`: `B` belongs to the sparse set `TriplingMersenneSupport.S`;
* `row_forward_false`: the lower forward test of the old recognizer fails, because the
  orbit of `B` joins the orbit of `n` after four steps and stays above `n`;
* `extended_false`: hence `TriplingShortAncestorResidual.extended k = false` unless the lower
  one-block bank `Buys B B` pays;
* `pair_of_words`: two inverse words with affordable sources, of length at most `108` and
  `810`, give `TriplingSymmetricResidual.pairSearch k = true` once `810 ≤ log₂ B`.

`recovered_of_live` combines them.  This file proves no comparison of the one-family
statement by itself; `TriplingSymmetricResidual.test_step` (not mine) turns `test k = true`
into the literal `OneFamilyBoundedRank.Step`. -/

namespace CollatzConjecture.SymmetricShare

open Function
open CollatzConjecture.FullHorizonOccupancy

/-- A source that never falls below itself fails the bounded descent test. -/
theorem no_drops {n x f : ℕ} (safe : ∀ i ≤ f, n ≤ shortcutStep^[i] x) :
    TriplingOneFamilySparseRequests.drops n f x = false := by
  induction f generalizing x with
  | zero =>
    have start : n ≤ x := safe 0 (by omega)
    simp [TriplingOneFamilySparseRequests.drops, Nat.not_lt_of_ge start]
  | succ f ih =>
    have start : n ≤ x := safe 0 (by omega)
    simp only [TriplingOneFamilySparseRequests.drops, Nat.not_lt_of_ge start, and_false,
      decide_false, Bool.false_or]
    apply ih
    intro i lim
    exact (by simpa only [iterate_succ_apply] using safe (i + 1) (by omega))

theorem live_no_drops {n : ℕ} (hl : Live n) :
    TriplingOneFamilySparseRequests.drops n (Nat.size n) n = false := by
  apply no_drops
  intro i hi
  have hsz : Nat.size n ≤ Nat.log2 n + 1 :=
    Nat.size_le.mpr ((Nat.log2_lt hl.1.ne').mp (Nat.lt_succ_self _))
  exact hl.2 i (hi.trans hsz)

/-- The two residues of a source of row 17311 give its index on the row. -/
theorem row_index {n : ℕ} (h1 : n % 4096 = 4095) (h2 : n % 729 = 181) (h3 : 4358143 ≤ n) :
    ∃ t, n = 4358143 + 2985984 * t := by
  have m1 : Nat.ModEq 4096 4358143 n := by
    unfold Nat.ModEq
    omega
  have m2 : Nat.ModEq 729 4358143 n := by
    unfold Nat.ModEq
    omega
  have m3 : Nat.ModEq (4096 * 729) 4358143 n :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4096 729)).mp ⟨m1, m2⟩
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' h3).mp m3
  exact ⟨t, by omega⟩

/-- A live source of row 17311 puts its parent `8 n + 2` in the sparse set. -/
theorem row_sparse {n t : ℕ} (hn : n = 4358143 + 2985984 * t) (hl : Live n) :
    TriplingMersenneSupport.S (8 * n + 2) := by
  have par : TriplingOneFamilySparseRequests.parent LowerArmSparseMembership.ray t =
      8 * n + 2 := by
    change 34865146 + 23887872 * t = 8 * n + 2
    omega
  have src : TriplingOneFamilySparseRequests.source LowerArmSparseMembership.ray t = n := by
    change 4358143 + 2985984 * t = n
    omega
  unfold TriplingMersenneSupport.S
  rw [← par]
  apply TriplingOneFamilySparseRequests.sparse_of_request LowerArmSparseMembership.ray_mem
    (by decide : 0 < LowerArmSparseMembership.ray.parentStride)
  · change (34865146 + 23887872 * t) % 144 = 10
    omega
  · rw [src]
    exact live_no_drops hl

/-- The forward orbit of `8 n + 2` joins the orbit of the odd source `n` after four steps, so a
live source defeats the lower forward test at the original wallet. -/
theorem row_forward_false {n : ℕ} (hodd : n % 2 = 1) (hl : Live n) :
    ResistantTwoBlockNative.forwardCheck (8 * n + 2) (8 * n + 2) = false := by
  apply Bool.eq_false_iff.mpr
  intro good
  obtain ⟨i, hi, hpos, hpaid⟩ := (ResistantTwoBlockNative.forwardCheck_true _ _).mp good
  have hn0 : 0 < n := hl.1
  have h1 : n < 2 ^ (n.log2 + 1) := (Nat.log2_lt hn0.ne').mp (Nat.lt_succ_self _)
  have hlog : (8 * n + 2).log2 < n.log2 + 4 := by
    apply (Nat.log2_lt (by omega : 8 * n + 2 ≠ 0)).mpr
    have e : 2 ^ (n.log2 + 4) = 8 * 2 ^ (n.log2 + 1) := by ring
    rw [e]
    omega
  have s1 : shortcutStep (8 * n + 2) = 4 * n + 1 := by
    have he : Even (8 * n + 2) := by
      rw [Nat.even_iff]
      omega
    rw [shortcutStep, if_pos he]
    omega
  have s2 : shortcutStep (4 * n + 1) = 6 * n + 2 := by
    have ho : ¬ Even (4 * n + 1) := by
      rw [Nat.even_iff]
      omega
    rw [shortcutStep, if_neg ho]
    omega
  have s3 : shortcutStep (6 * n + 2) = 3 * n + 1 := by
    have he : Even (6 * n + 2) := by
      rw [Nat.even_iff]
      omega
    rw [shortcutStep, if_pos he]
    omega
  have s4 : shortcutStep (3 * n + 1) = shortcutStep n := by
    have he : Even (3 * n + 1) := by
      rw [Nat.even_iff]
      omega
    have ho : ¬ Even n := by
      rw [Nat.even_iff]
      omega
    rw [shortcutStep, if_pos he, shortcutStep, if_neg ho]
  have t4 : shortcutStep^[4] (8 * n + 2) = shortcutStep n := by
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (8 * n + 2)))) = shortcutStep n
    rw [s1, s2, s3, s4]
  have key : n ≤ shortcutStep^[i] (8 * n + 2) := by
    by_cases hi4 : i < 4
    · have h0 : shortcutStep^[0] (8 * n + 2) = 8 * n + 2 := rfl
      have h1' : shortcutStep^[1] (8 * n + 2) = 4 * n + 1 := s1
      have h2' : shortcutStep^[2] (8 * n + 2) = 6 * n + 2 := by
        show shortcutStep (shortcutStep (8 * n + 2)) = 6 * n + 2
        rw [s1, s2]
      have h3' : shortcutStep^[3] (8 * n + 2) = 3 * n + 1 := by
        show shortcutStep (shortcutStep (shortcutStep (8 * n + 2))) = 3 * n + 1
        rw [s1, s2, s3]
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · rw [h0]
        omega
      · rw [h1']
        omega
      · rw [h2']
        omega
      · rw [h3']
        omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by omega⟩
      rw [iterate_add_apply, t4, ← iterate_succ_apply]
      exact hl.2 (j + 1) (by omega)
  omega

/-- The old recognizer rejects a parent whose lower forward test and lower bank both fail. -/
theorem extended_false {k : ℕ}
    (hf : ResistantTwoBlockNative.forwardCheck (10 + 144 * k) (10 + 144 * k) = false)
    (hb : ¬ TriplingExactWordDecision.Buys (10 + 144 * k) (10 + 144 * k)) :
    TriplingShortAncestorResidual.extended k = false := by
  have hbank : TriplingExactWordDecision.bank (10 + 144 * k) (10 + 144 * k) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hb ((TriplingExactWordDecision.bank_iff le_rfl).mp h)
  simp [TriplingShortAncestorResidual.extended, TriplingExactWordDecision.improved, hf, hbank]

theorem buys_native {B Z : ℕ} (h : TriplingExactWordDecision.Buys B Z) :
    ResistantTwoBlockNative.Buys B Z := by
  obtain ⟨d, h', u, y, h1, h2, h3, h4, h5⟩ := h
  exact ⟨d, h', u, y, h1, h2, h3, h4, h5⟩

/-- Two short inverse words with affordable sources pass the added symmetric search. -/
theorem pair_of_words {k : ℕ} {l u : List Bool}
    (hwl : ∃ y, 0 < y ∧ 196609 * y < 10 + 144 * k ∧
      TriplingPhysicalBitHorizonWords.Route l y (10 + 144 * k))
    (hwu : ∃ z, 0 < z ∧ 196609 * z < 10 + 144 * k ∧
      TriplingPhysicalBitHorizonWords.Route u z (9 * (10 + 144 * k) - 1))
    (ll : l.length ≤ 108) (ul : u.length ≤ 810)
    (lg : 810 ≤ (10 + 144 * k).log2) :
    TriplingSymmetricResidual.pairSearch k = true := by
  obtain ⟨y, yp, yfee, ly⟩ := hwl
  obtain ⟨z, zp, zfee, uz⟩ := hwu
  have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
  have llg : 5 ≤ (10 + 144 * k).log2.log2 := by
    apply (Nat.le_log2 (by omega : (10 + 144 * k).log2 ≠ 0)).mpr
    rw [h32]
    omega
  have cl : l.length ≤ TriplingSymmetricResidual.clock (10 + 144 * k) := by
    unfold TriplingSymmetricResidual.clock
    exact le_min (by omega) (by omega)
  have cu : u.length ≤ TriplingSymmetricResidual.clock (10 + 144 * k) := by
    unfold TriplingSymmetricResidual.clock
    exact le_min (by omega) (by omega)
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact (TriplingShortAncestorResidual.search_iff ..).mpr
      ⟨y, l.length, yp, yfee.le, cl, (TriplingPhysicalBitHorizonWords.itinerary ly).1⟩
  · exact (TriplingShortAncestorResidual.search_iff ..).mpr
      ⟨z, u.length, zp, zfee.le, cu, (TriplingPhysicalBitHorizonWords.itinerary uz).1⟩

/-- The phase of row 17311 inside the funded column: `3 ^ 8` divides `B + 8`. -/
theorem phase_dvd {n k : ℕ} (hk : n = 1 + 18 * k) (h2 : k % 729 = 91) :
    3 ^ 8 ∣ (8 * n + 2) + 8 := by
  have e : (3 : ℕ) ^ 8 = 6561 := by norm_num
  rw [e]
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- **One source.**  A live source `n = 1 + 18 k` of row 17311 in a funded column is a parent
in `S` which the old recognizer rejects and the symmetric one accepts, unless its lower
one-block bank pays. -/
theorem recovered_of_live {n k : ℕ} {l u : List Bool}
    (hk : n = 1 + 18 * k) (h1 : k % 2048 = 455) (h2 : k % 729 = 91) (hl : Live n)
    (hwl : ∃ y, 0 < y ∧ 196609 * y < 10 + 144 * k ∧
      TriplingPhysicalBitHorizonWords.Route l y (10 + 144 * k))
    (hwu : ∃ z, 0 < z ∧ 196609 * z < 10 + 144 * k ∧
      TriplingPhysicalBitHorizonWords.Route u z (9 * (10 + 144 * k) - 1))
    (ll : l.length ≤ 108) (ul : u.length ≤ 810)
    (lg : 810 ≤ (10 + 144 * k).log2)
    (hnb : ¬ ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2)) :
    TriplingMersenneSupport.S (10 + 144 * k) ∧
      TriplingShortAncestorResidual.extended k = false ∧
      TriplingSymmetricResidual.test k = true := by
  have hB : 10 + 144 * k = 8 * n + 2 := by omega
  have hodd : n % 2 = 1 := by omega
  have hbig : 2 ^ 26 ≤ 10 + 144 * k := (Nat.le_log2 (by omega)).mp (by omega)
  have e26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  rw [e26] at hbig
  have hn3 : 4358143 ≤ n := by omega
  obtain ⟨t, ht⟩ := row_index (by omega) (by omega) hn3
  refine ⟨?_, ?_, ?_⟩
  · rw [hB]
    exact row_sparse ht hl
  · apply extended_false
    · rw [hB]
      exact row_forward_false hodd hl
    · rw [hB]
      exact fun hb => hnb (buys_native hb)
  · have hp := pair_of_words hwl hwu ll ul lg
    simp [TriplingSymmetricResidual.test, hp]

#print axioms row_sparse
#print axioms row_forward_false
#print axioms extended_false
#print axioms pair_of_words
#print axioms recovered_of_live

end CollatzConjecture.SymmetricShare
