import Collatz.Community.Ledger.SymmetricShareRow
import Collatz.Community.Ledger.SymmetricSharePaid
import Collatz.Community.Ledger.SparseShare

/-! # A positive share of the sparse set recovered beyond the old recognizer

`B(k) = 10 + 144 k`.  The old recognizer is `TriplingShortAncestorResidual.extended` (its
residual `extended k = false` is called R₂), the symmetric one is
`TriplingSymmetricResidual.test` (@edwinhou, `TriplingOriginalSymmetricResidual`); `test k = true`
gives the literal `OneFamilyBoundedRank.Step P k` (`TriplingSymmetricResidual.test_step`).

Main results, for every `X ≥ 2 ^ 3280`, with `recoveredUpTo X` the set of `k` such that
`B(k) ≤ X`, `B(k)` is in the sparse set `S`, `extended k = false` and `test k = true`:

* `symmetric_share`: `#{c ≤ X : S c} ≤ 18822 * 48 * 2 ^ 2394 * #recoveredUpTo X`;
* `symmetric_share_residual`: the same bound for `#{k : B(k) ≤ X, S (B k), extended k = false}`;
* `symmetric_count`: `tot dyadicBarrier (log₂ X - 2389) ≤ 8 * #recoveredUpTo X`, the count
  against the number of barrier parity words (no asymptotic formula for it is used or proved).

Proof.  `TriplingUniformOriginalArms.uniform_joint 6 91` gives a column `k ≡ r mod 3 ^ 548`
(`r ≡ 91 mod 729`) on which two fixed inverse words fund both operands.  Intersected with
row 17311 of the paper table (`B = 8 n + 2`, `n = 1 + 18 k ≡ -1 mod 4096`) it is the class of
sources `n ≡ 1 + 18 k₀ mod 2 ^ 12 * 3 ^ 550`.  `FullHorizonShare.class_window_lower` puts at
least `tot dyadicBarrier m / 4` live sources of the class in a window `1500` levels above `m`;
each of them is a recovered parent unless its lower bank pays (`recovered_of_live`), and
`paid_shell_le` bounds the paid ones in the three dyadic shells of the window by
`tot dyadicBarrier m / 8`.  The sparse set is bounded by `SparseShare.sparse_count` and
`FullHorizonShare.live_below_pow_le`.

What this is not: the constant is about `2 ^ -2414`, any fixed class with a Step theorem has
a positive share of `S`, and the comparisons on the remaining residual are not touched. -/

namespace CollatzConjecture.SymmetricShare

open Finset
open CollatzConjecture.FullHorizonOccupancy
open CollatzConjecture.FullHorizonShare

/-- A funded column of row 17311: the sources `n = 1 + 18 (k₀ + M t)`, with the two inverse
words `l`, `u` and the numerical facts used below (`v = 3 ^ 550`, `M = 2 ^ 11 * 3 ^ 548`). -/
structure Column (v M k₀ : ℕ) (l u : List Bool) : Prop where
  odd : Odd v
  scale : 2 ^ 12 * v = 18 * M
  small : k₀ < M
  two : k₀ % 2048 = 455
  three : k₀ % 729 = 91
  mtwo : 2048 ∣ M
  mthree : 729 ∣ M
  llen : l.length ≤ 108
  ulen : u.length ≤ 810
  words : ∀ t,
    (∃ y, 0 < y ∧ 196609 * y < 10 + 144 * (k₀ + M * t) ∧
      TriplingPhysicalBitHorizonWords.Route l y (10 + 144 * (k₀ + M * t))) ∧
    (∃ z, 0 < z ∧ 196609 * z < 10 + 144 * (k₀ + M * t) ∧
      TriplingPhysicalBitHorizonWords.Route u z (9 * (10 + 144 * (k₀ + M * t)) - 1))
  lo : 2 ^ 883 ≤ 2 ^ 12 * v
  hi : 2 ^ 12 * v ≤ 2 ^ 884
  cap : 3 * (2 ^ 12 * v) ≤ 2 ^ (12 + 874)

/-- Live sources of the column in the window at level `L`. -/
abbrev window (v k₀ L : ℕ) [DecidablePred Live] : Finset ℕ :=
  (Finset.Ico (1 + 18 * k₀ + 2 ^ 12 * (v * 2 ^ L))
      (1 + 18 * k₀ + 2 ^ 12 * (v * (2 * 2 ^ L)))).filter
    (fun n => Nat.ModEq (2 ^ 12 * v) n (1 + 18 * k₀) ∧ Live n)

/-- Sparse parents up to `X` (the counting set of `SparseShare.sparse_count`). -/
abbrev sparseUpTo (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun c =>
    TriplingOneFamilySparseRequests.sparse Nat.size TriplingMersenneSupport.paperRequests c
      = true)

/-- Indices `k` with `10 + 144 k ≤ X` in the sparse set which the old recognizer rejects. -/
abbrev residualUpTo (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun k => 10 + 144 * k ≤ X ∧
    TriplingOneFamilySparseRequests.sparse Nat.size TriplingMersenneSupport.paperRequests
      (10 + 144 * k) = true ∧
    TriplingShortAncestorResidual.extended k = false)

/-- Indices `k` with `10 + 144 k ≤ X` in the sparse set which the old recognizer rejects and
the symmetric recognizer accepts. -/
abbrev recoveredUpTo (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun k => 10 + 144 * k ≤ X ∧
    TriplingOneFamilySparseRequests.sparse Nat.size TriplingMersenneSupport.paperRequests
      (10 + 144 * k) = true ∧
    TriplingShortAncestorResidual.extended k = false ∧
    TriplingSymmetricResidual.test k = true)

theorem window_bits {q p a n : ℕ} (hp : 0 < p) (ha : a ≤ q) (h1 : a + q * p ≤ n)
    (h2 : n < a + q * (2 * p)) : q * p ≤ n ∧ n < q * (2 ^ 2 * p) := by
  have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q hp
  have e2 : q * (2 * p) = 2 * (q * p) := by ring
  have e4 : q * (2 ^ 2 * p) = 4 * (q * p) := by ring
  rw [e4]
  rw [e2] at h2
  constructor <;> omega

section column

variable {v M k₀ : ℕ} {l u : List Bool}

theorem member_form {n : ℕ} (hQ : 2 ^ 12 * v = 18 * M)
    (hmod : Nat.ModEq (2 ^ 12 * v) n (1 + 18 * k₀)) (hle : 1 + 18 * k₀ ≤ n) :
    ∃ t, n = 1 + 18 * (k₀ + M * t) := by
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  rw [hQ, Nat.mul_assoc] at ht
  exact ⟨t, by omega⟩

theorem Column.res_two (col : Column v M k₀ l u) (t : ℕ) : (k₀ + M * t) % 2048 = 455 := by
  obtain ⟨a, ha⟩ := col.mtwo
  have h := col.two
  have e : k₀ + M * t = k₀ + 2048 * (a * t) := by rw [ha, Nat.mul_assoc]
  rw [e, Nat.add_mul_mod_self_left]
  exact h

theorem Column.res_three (col : Column v M k₀ l u) (t : ℕ) : (k₀ + M * t) % 729 = 91 := by
  obtain ⟨a, ha⟩ := col.mthree
  have h := col.three
  have e : k₀ + M * t = k₀ + 729 * (a * t) := by rw [ha, Nat.mul_assoc]
  rw [e, Nat.add_mul_mod_self_left]
  exact h

/-- The window at level `L` lies in the three dyadic shells `L + 883`, `L + 884`, `L + 885`. -/
theorem window_range (col : Column v M k₀ l u) {L n : ℕ} [DecidablePred Live]
    (hn : n ∈ window v k₀ L) : 2 ^ (L + 883) ≤ n ∧ n < 2 ^ (L + 886) := by
  obtain ⟨hI, -, -⟩ := Finset.mem_filter.mp hn
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hI
  have hN : 1 + 18 * k₀ ≤ 2 ^ 12 * v := by
    rw [col.scale]
    have hs := col.small
    omega
  rw [← Nat.mul_assoc (2 ^ 12) v (2 ^ L)] at h1
  rw [← Nat.mul_assoc (2 ^ 12) v (2 * 2 ^ L)] at h2
  have hb := window_bits (q := 2 ^ 12 * v) (p := 2 ^ L) (a := 1 + 18 * k₀)
    (by positivity) hN h1 h2
  constructor
  · calc 2 ^ (L + 883) = 2 ^ 883 * 2 ^ L := by rw [pow_add, Nat.mul_comm]
      _ ≤ 2 ^ 12 * v * 2 ^ L := Nat.mul_le_mul_right _ col.lo
      _ ≤ n := hb.1
  · calc n < 2 ^ 12 * v * (2 ^ 2 * 2 ^ L) := hb.2
      _ ≤ 2 ^ 884 * (2 ^ 2 * 2 ^ L) := Nat.mul_le_mul_right _ col.hi
      _ = 2 ^ (L + 886) := by
        rw [← pow_add, ← pow_add, show 884 + (2 + L) = L + 886 by omega]

set_option maxRecDepth 100000 in
/-- Sources of a window whose lower one-block bank pays. -/
theorem window_paid_le (col : Column v M k₀ l u) (L : ℕ) [DecidablePred Live]
    [DecidablePred (fun n => ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2))] :
    ((window v k₀ L).filter
      (fun n => ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2))).card ≤
      18 * tot dyadicBarrier (L + 885 - 3276) + 6 * (L + 890) := by
  have hfacts : ∀ n ∈ (window v k₀ L).filter
      (fun n => ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2)),
      (L + 883 ≤ n.log2 ∧ n.log2 < L + 886) ∧ (2 ^ n.log2 ≤ n ∧ n < 2 ^ (n.log2 + 1)) ∧
        Live n ∧ 3 ^ 8 ∣ (8 * n + 2) + 8 ∧
          ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2) := by
    intro n hn
    obtain ⟨hw, hbuy⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := window_range col hw
    obtain ⟨hI, hmod, hlive⟩ := Finset.mem_filter.mp hw
    have hle : 1 + 18 * k₀ ≤ n :=
      le_trans (Nat.le_add_right _ _) (Finset.mem_Ico.mp hI).1
    obtain ⟨t, ht⟩ := member_form col.scale hmod hle
    have hph := phase_dvd ht (col.res_three t)
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hlive.1
    exact ⟨⟨(Nat.le_log2 hn0).mpr hlo, (Nat.log2_lt hn0).mpr hhi⟩,
      ⟨Nat.log2_self_le hn0, (Nat.log2_lt hn0).mp (Nat.lt_succ_self _)⟩, hlive, hph, hbuy⟩
  have hsub : (window v k₀ L).filter
      (fun n => ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2)) ⊆
      (Finset.Ico (L + 883) (L + 886)).biUnion (fun j =>
        (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Live n ∧
          3 ^ 8 ∣ (8 * n + 2) + 8 ∧
            ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2))) := by
    intro n hn
    have hf := hfacts n hn
    have m1 : n.log2 ∈ Finset.Ico (L + 883) (L + 886) := Finset.mem_Ico.mpr hf.1
    have m2 : n ∈ Finset.Ico (2 ^ n.log2) (2 ^ (n.log2 + 1)) := Finset.mem_Ico.mpr hf.2.1
    have m3 : n ∈ (Finset.Ico (2 ^ n.log2) (2 ^ (n.log2 + 1))).filter (fun n => Live n ∧
        3 ^ 8 ∣ (8 * n + 2) + 8 ∧
          ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2)) :=
      Finset.mem_filter.mpr ⟨m2, hf.2.2⟩
    exact Finset.mem_biUnion.mpr ⟨n.log2, m1, m3⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hterm : ∀ j ∈ Finset.Ico (L + 883) (L + 886),
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Live n ∧
        3 ^ 8 ∣ (8 * n + 2) + 8 ∧
          ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2))).card ≤
      6 * tot dyadicBarrier (L + 885 - 3276) + 2 * (L + 890) := by
    intro j hj
    have hj2 : j < L + 886 := (Finset.mem_Ico.mp hj).2
    have h2 : tot dyadicBarrier (j - 3276) ≤ tot dyadicBarrier (L + 885 - 3276) :=
      totV_mono_le (by omega)
    have h3 : 2 * (j + 5) ≤ 2 * (L + 890) := by omega
    exact (paid_shell_le j).trans (Nat.add_le_add (Nat.mul_le_mul_left 6 h2) h3)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have e : L + 886 - (L + 883) = 3 := by omega
  rw [e]
  omega

/-- **One window.**  For `m ≥ 891` the window `1500` levels above `m` contains at least
`tot dyadicBarrier m / 8` live sources of the column whose lower bank does not pay. -/
theorem window_recovered (col : Column v M k₀ l u) (m : ℕ) (hm : 891 ≤ m)
    [DecidablePred Live]
    [DecidablePred (fun n => ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2))] :
    tot dyadicBarrier m ≤ 8 * ((window v k₀ (m + 1499 + 1)).filter
      (fun n => ¬ ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2))).card := by
  have hC : tot dyadicBarrier m ≤ 4 * (window v k₀ (m + 1499 + 1)).card := by
    have hN : 1 + 18 * k₀ ≤ 2 ^ 12 * v := by
      rw [col.scale]
      have hs := col.small
      omega
    have hmod : Nat.ModEq (2 ^ 12) (1 + 18 * k₀) 4095 := by
      have h2 := col.two
      have e12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
      unfold Nat.ModEq
      rw [e12]
      omega
    have hpre : ∀ i, i ≤ 12 → 2 ^ i ≤ shortcutSlope i (1 + 18 * k₀) := by
      intro i hi
      rw [slope_eq_of_modEq (hmod.of_dvd (pow_dvd_pow 2 hi))]
      interval_cases i <;> decide +kernel
    have hcap : 1 + 18 * k₀ + 2 * (2 ^ 12 * v) ≤ 2 ^ (12 + 874) :=
      le_trans (by omega) col.cap
    have hr : 2 ^ (1499 + 1 + 874) ≤ 3 ^ (1499 + 1) := by decide +kernel
    exact class_window_lower (1 + 18 * k₀) 12 v 874 1499 m col.odd hpre hcap hr
  have hP := window_paid_le col (m + 1499 + 1)
  have e1 : m + 1499 + 1 + 885 - 3276 = m - 891 := by omega
  rw [e1] at hP
  have hsplit : (window v k₀ (m + 1499 + 1)).card ≤
      ((window v k₀ (m + 1499 + 1)).filter
        (fun n => ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2))).card +
      ((window v k₀ (m + 1499 + 1)).filter
        (fun n => ¬ ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2))).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro n hn
    by_cases hb : ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hb⟩)
  have g1 := totV_pow (m - 891) 9
  have e9 : (2 : ℕ) ^ 9 = 512 := by norm_num
  rw [e9] at g1
  have g1' : tot dyadicBarrier (m - 891 + 3 * 9) ≤ tot dyadicBarrier m :=
    totV_mono_le (by omega)
  have g2 := linear_le_two_pow (m / 3) (by omega)
  have g3 := two_pow_le_totV (m / 3)
  have g4 : tot dyadicBarrier (3 * (m / 3)) ≤ tot dyadicBarrier m := totV_mono_le (by omega)
  omega

/-- The sources counted by `window_recovered` are recovered parents, one for each source. -/
theorem recovered_count (col : Column v M k₀ l u) (L X : ℕ)
    (hX : 2 ^ (L + 886) * 2 * 2 * 2 ≤ X) [DecidablePred Live]
    [DecidablePred (fun n => ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2))] :
    ((window v k₀ L).filter
      (fun n => ¬ ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2))).card ≤
      (recoveredUpTo X).card := by
  have key : ∀ n ∈ (window v k₀ L).filter
      (fun n => ¬ ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2)),
      ∃ k, n = 1 + 18 * k ∧ 10 + 144 * k ≤ X ∧
        TriplingMersenneSupport.S (10 + 144 * k) ∧
        TriplingShortAncestorResidual.extended k = false ∧
        TriplingSymmetricResidual.test k = true := by
    intro n hn
    obtain ⟨hw, hnb⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := window_range col hw
    obtain ⟨hI, hmod, hlive⟩ := Finset.mem_filter.mp hw
    have hle : 1 + 18 * k₀ ≤ n :=
      le_trans (Nat.le_add_right _ _) (Finset.mem_Ico.mp hI).1
    obtain ⟨t, ht⟩ := member_form col.scale hmod hle
    have hB : n ≤ 10 + 144 * (k₀ + M * t) := by omega
    have lg : 810 ≤ (10 + 144 * (k₀ + M * t)).log2 :=
      (Nat.le_log2 (by omega)).mpr
        (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (le_trans hlo hB))
    have hrec := recovered_of_live ht (col.res_two t) (col.res_three t) hlive
      (col.words t).1 (col.words t).2 col.llen col.ulen lg hnb
    refine ⟨k₀ + M * t, ht, ?_, hrec⟩
    omega
  choose! K hK using key
  apply Finset.card_le_card_of_injOn K
  · intro n hn
    obtain ⟨h1, h2, h3, h4, h5⟩ := hK n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2, h3, h4, h5⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    have a1 := (hK n₁ hn₁).1
    have a2 := (hK n₂ hn₂).1
    have heq' : K n₁ = K n₂ := heq
    omega

/-- The count against barrier words, for any funded column. -/
theorem count_of_column (col : Column v M k₀ l u) (X : ℕ) (hlog : 3280 ≤ X.log2)
    (hX0 : X ≠ 0) : tot dyadicBarrier (X.log2 - 2389) ≤ 8 * (recoveredUpTo X).card := by
  classical
  have h2g : 2 ^ X.log2 ≤ X := Nat.log2_self_le hX0
  obtain ⟨m, hmdef⟩ : ∃ m, m = X.log2 - 2389 := ⟨_, rfl⟩
  rw [← hmdef]
  have hm : 891 ≤ m := by omega
  obtain ⟨E, hE⟩ : ∃ E, E = m + 1499 + 1 + 886 := ⟨_, rfl⟩
  have e1 : X.log2 = E + 1 + 1 + 1 := by omega
  have hXL : 2 ^ E * 2 * 2 * 2 ≤ X := by
    have e3 : 2 ^ X.log2 = 2 ^ E * 2 * 2 * 2 := by
      rw [e1, pow_succ, pow_succ, pow_succ]
    rw [← e3]
    exact h2g
  rw [hE] at hXL
  have hA := window_recovered col m hm
  have hB := recovered_count col (m + 1499 + 1) X hXL
  exact hA.trans (Nat.mul_le_mul_left 8 hB)

end column

/-- The sparse set up to `X` against barrier words: `SparseShare.sparse_count` followed by
the upper count of live sources. -/
theorem sparse_le_tot (X : ℕ) (hX : 51208120046 ≤ X) :
    (sparseUpTo X).card ≤ 18822 * (6 * tot dyadicBarrier (X.log2 + 5)) := by
  classical
  have h1 : (sparseUpTo X).card ≤ 18822 * (SparseShare.liveUpTo (5 * X)).card :=
    SparseShare.sparse_count X hX
  have hX0 : X ≠ 0 := by omega
  have hlt : X < 2 ^ (X.log2 + 1) := (Nat.log2_lt hX0).mp (Nat.lt_succ_self _)
  have hsub : SparseShare.liveUpTo (5 * X) ⊆
      (Finset.range (2 ^ (X.log2 + 1 + 1 + 1 + 1))).filter Live := by
    intro n hn
    obtain ⟨⟨hn1, hn2⟩, hd⟩ := SparseShare.mem_liveUpTo.1 hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (live_iff_drops (by omega)).mpr hd⟩
    rw [pow_succ, pow_succ, pow_succ]
    omega
  have h2 := Finset.card_le_card hsub
  have h3 := live_below_pow_le (X.log2 + 1 + 1 + 1 + 1)
  have h4 := sumV_le_six (X.log2 + 1 + 1 + 1)
  have e : X.log2 + 1 + 1 + 1 + 1 + 1 = X.log2 + 5 := by omega
  rw [e] at h4
  omega

theorem share_of_column {v M k₀ : ℕ} {l u : List Bool} (col : Column v M k₀ l u) (X : ℕ)
    (hlog : 3280 ≤ X.log2) (hX51 : 51208120046 ≤ X) :
    (sparseUpTo X).card ≤ 18822 * 48 * 2 ^ 2394 * (recoveredUpTo X).card := by
  have hX0 : X ≠ 0 := by omega
  have hC := count_of_column col X hlog hX0
  have hS := sparse_le_tot X hX51
  have e2 : X.log2 - 2389 + 2394 = X.log2 + 5 := by omega
  have hG := tot_add_le dyadicBarrier (X.log2 - 2389) 2394
  rw [e2] at hG
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ 2394 := ⟨_, rfl⟩
  rw [← hK] at hG ⊢
  have hT : tot dyadicBarrier (X.log2 + 5) ≤ K * (8 * (recoveredUpTo X).card) :=
    hG.trans (Nat.mul_le_mul_left K hC)
  have h1 := hS.trans (Nat.mul_le_mul_left 18822 (Nat.mul_le_mul_left 6 hT))
  refine h1.trans (le_of_eq ?_)
  ring

/-- The funded column of `TriplingUniformOriginalArms.uniform_joint 6 91`, placed on row
17311 by the Chinese remainder theorem. -/
theorem funded_class : ∃ (k₀ : ℕ) (l u : List Bool),
    k₀ < 2 ^ 11 * 3 ^ 548 ∧ k₀ % 2048 = 455 ∧ k₀ % 729 = 91 ∧
    l.length ≤ 108 ∧ u.length ≤ 810 ∧
    ∀ t,
      (∃ y, 0 < y ∧ 196609 * y < 10 + 144 * (k₀ + 2 ^ 11 * 3 ^ 548 * t) ∧
        TriplingPhysicalBitHorizonWords.Route l y (10 + 144 * (k₀ + 2 ^ 11 * 3 ^ 548 * t))) ∧
      (∃ z, 0 < z ∧ 196609 * z < 10 + 144 * (k₀ + 2 ^ 11 * 3 ^ 548 * t) ∧
        TriplingPhysicalBitHorizonWords.Route u z
          (9 * (10 + 144 * (k₀ + 2 ^ 11 * 3 ^ 548 * t)) - 1)) := by
  obtain ⟨r, l, u, rc, ll, ul, pay⟩ := TriplingUniformOriginalArms.uniform_joint 6 91
  have e548 : 36 * 6 + 332 = 548 := by norm_num
  rw [e548] at pay
  have cop : Nat.Coprime (2 ^ 11) (3 ^ 548) :=
    ((by decide : Nat.Coprime 2 3).pow_left 11).pow_right 548
  obtain ⟨z, za, zb⟩ := Nat.chineseRemainder cop 455 r
  have hM : 0 < 2 ^ 11 * 3 ^ 548 := by positivity
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = z % (2 ^ 11 * 3 ^ 548) := ⟨_, rfl⟩
  have hlt : k₀ < 2 ^ 11 * 3 ^ 548 := by
    rw [hk₀]
    exact Nat.mod_lt _ hM
  have hmod : Nat.ModEq (2 ^ 11 * 3 ^ 548) k₀ z := by
    rw [hk₀]
    exact Nat.mod_modEq z _
  have a1 : Nat.ModEq (2 ^ 11) k₀ 455 := (hmod.of_dvd (dvd_mul_right _ _)).trans za
  have b1 : Nat.ModEq (3 ^ 548) k₀ r := (hmod.of_dvd (dvd_mul_left _ _)).trans zb
  have b2 : Nat.ModEq (3 ^ 6) k₀ 91 :=
    (b1.of_dvd (pow_dvd_pow 3 (by norm_num))).trans rc
  have h2048 : (2 : ℕ) ^ 11 = 2048 := by norm_num
  have h729 : (3 : ℕ) ^ 6 = 729 := by norm_num
  rw [h2048] at a1
  rw [h729] at b2
  unfold Nat.ModEq at a1 b2
  refine ⟨k₀, l, u, hlt, a1.trans (by norm_num), b2.trans (by norm_num),
    ll.trans (by norm_num), ul.trans (by norm_num), fun t => ?_⟩
  apply pay
  show (k₀ + 2 ^ 11 * 3 ^ 548 * t) % 3 ^ 548 = r % 3 ^ 548
  have e : k₀ + 2 ^ 11 * 3 ^ 548 * t = k₀ + 3 ^ 548 * (2 ^ 11 * t) := by
    rw [Nat.mul_comm (2 ^ 11) (3 ^ 548), Nat.mul_assoc]
  rw [e, Nat.add_mul_mod_self_left]
  exact b1

theorem column_exists : ∃ (k₀ : ℕ) (l u : List Bool),
    Column (3 ^ 550) (2 ^ 11 * 3 ^ 548) k₀ l u := by
  obtain ⟨k₀, l, u, hlt, h2, h3, hl, hu, hw⟩ := funded_class
  exact ⟨k₀, l, u,
    { odd := Odd.pow ⟨1, rfl⟩
      scale := by decide +kernel
      small := hlt
      two := h2
      three := h3
      mtwo := (by norm_num : (2048 : ℕ) ∣ 2 ^ 11).trans (dvd_mul_right _ _)
      mthree := (by norm_num : (729 : ℕ) ∣ 3 ^ 6).trans
        ((pow_dvd_pow 3 (by norm_num : 6 ≤ 548)).trans (dvd_mul_left _ _))
      llen := hl
      ulen := hu
      words := hw
      lo := by decide +kernel
      hi := by decide +kernel
      cap := by decide +kernel }⟩

/-- **Count.**  For `X ≥ 2 ^ 3280` the recovered parents up to `X` are at least an eighth of
the barrier words of length `log₂ X - 2389`. -/
theorem symmetric_count (X : ℕ) (hX : 2 ^ 3280 ≤ X) :
    tot dyadicBarrier (X.log2 - 2389) ≤ 8 * (recoveredUpTo X).card := by
  obtain ⟨k₀, l, u, col⟩ := column_exists
  have hX0 : X ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by positivity) hX)
  exact count_of_column col X ((Nat.le_log2 hX0).mpr hX) hX0

/-- **Positive share of the sparse set.**  For `X ≥ 2 ^ 3280`, among the sparse parents up to
`X` at least one in `18822 * 48 * 2 ^ 2394` is rejected by the old recognizer `extended` and
accepted by the symmetric recognizer `test`. -/
theorem symmetric_share (X : ℕ) (hX : 2 ^ 3280 ≤ X) :
    (sparseUpTo X).card ≤ 18822 * 48 * 2 ^ 2394 * (recoveredUpTo X).card := by
  obtain ⟨k₀, l, u, col⟩ := column_exists
  have hX0 : X ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by positivity) hX)
  exact share_of_column col X ((Nat.le_log2 hX0).mpr hX)
    (le_trans (by decide +kernel) hX)

/-- The old residual inside the sparse set is no larger than the sparse set. -/
theorem residual_le_sparse (X : ℕ) : (residualUpTo X).card ≤ (sparseUpTo X).card := by
  apply Finset.card_le_card_of_injOn (fun k => 10 + 144 * k)
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    have h1 : 10 + 144 * k ≤ X := hk'.2.1
    have h0 : 1 ≤ 10 + 144 * k := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h0, h1⟩, hk'.2.2.1⟩
  · intro a _ b _ h
    have h' : 10 + 144 * a = 10 + 144 * b := h
    omega

/-- **Positive share of the old residual.**  The same bound relative to the sparse parents
which the old recognizer rejects. -/
theorem symmetric_share_residual (X : ℕ) (hX : 2 ^ 3280 ≤ X) :
    (residualUpTo X).card ≤ 18822 * 48 * 2 ^ 2394 * (recoveredUpTo X).card :=
  (residual_le_sparse X).trans (symmetric_share X hX)

/-- Every counted index carries the literal bounded-rank step (by @edwinhou's `test_step`). -/
theorem recovered_step {X k : ℕ} (hk : k ∈ recoveredUpTo X) {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) : OneFamilyBoundedRank.Step P k :=
  TriplingSymmetricResidual.test_step (Finset.mem_filter.mp hk).2.2.2.2 hp

#print axioms symmetric_count
#print axioms symmetric_share
#print axioms symmetric_share_residual
#print axioms recovered_step

end CollatzConjecture.SymmetricShare
