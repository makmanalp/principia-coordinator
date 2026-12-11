import Mathlib

/-! # A cycle lemma for real words with bounded increments

Let `x 0, …, x (m-1)` be a cyclic real word with sum `D` and every letter `x i ≤ 1`.  Then at
least `D` of the `m` indexed starting positions `j` have every nonempty partial sum
`x j + x (j+1) + … + x (j+k-1)` (indices mod `m`, `1 ≤ k ≤ m`) strictly positive
(`rotation_lower`).  Averaging over rotations, among the words of length `n+1` with `k` ones a
fraction at least `D/(n+1)` has all nonempty prefix weights positive (`rotation_count`).  This is the core rotation lemma of Principia note n-11ee9e9240 (part
lean-d419b5a4a42c, matching dyadic concentration lower bound on literal row zero).

Proof: put `S n = ∑_{i<n} x (i % m)` and `G j = min_{k ≤ m} S (j+k)`.  Then `S (n+m) = S n + D`,
so `G (j+m) = G j + D`; and `G (j+1) - G j` is at most `1` when `j` is good and at most `0`
otherwise.  Telescoping over one period gives `D ≤ #good`.  No hypothesis on the sign of `D`
or on `m` is needed (both cases are trivial when they fail).  Nothing here concerns the
conjecture itself. -/

namespace CollatzConjecture.RowZeroCycleRotation

open Finset

/-- Partial sums of the periodic extension. -/
noncomputable def S (m : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, x (i % m)

theorem S_succ (m : ℕ) (x : ℕ → ℝ) (n : ℕ) : S m x (n + 1) = S m x n + x (n % m) := by
  unfold S; rw [sum_range_succ]

theorem S_add (m : ℕ) (x : ℕ → ℝ) (j k : ℕ) :
    S m x (j + k) = S m x j + ∑ i ∈ range k, x ((j + i) % m) := by
  unfold S; rw [sum_range_add]

theorem S_period (m : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    S m x (n + m) = S m x n + ∑ i ∈ range m, x i := by
  induction n with
  | zero =>
    rw [Nat.zero_add]
    unfold S
    rw [sum_range_zero, zero_add]
    exact sum_congr rfl (fun i hi => by rw [Nat.mod_eq_of_lt (mem_range.mp hi)])
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega, S_succ, ih, S_succ, Nat.add_mod_right]
    ring

theorem range_succ_nonempty (m : ℕ) : (range (m + 1)).Nonempty :=
  ⟨0, mem_range.mpr (Nat.succ_pos m)⟩

/-- Windowed future minimum. -/
noncomputable def G (m : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  (range (m + 1)).inf' (range_succ_nonempty m) (fun k => S m x (j + k))

theorem G_le {m : ℕ} {x : ℕ → ℝ} {j k : ℕ} (hk : k ≤ m) : G m x j ≤ S m x (j + k) :=
  inf'_le (fun k => S m x (j + k)) (mem_range.mpr (by omega))

theorem G_attained (m : ℕ) (x : ℕ → ℝ) (j : ℕ) : ∃ k, k ≤ m ∧ G m x j = S m x (j + k) := by
  obtain ⟨k, hk, e⟩ := exists_mem_eq_inf' (range_succ_nonempty m) (fun k => S m x (j + k))
  exact ⟨k, by have := mem_range.mp hk; omega, e⟩

theorem le_G {m : ℕ} {x : ℕ → ℝ} {j : ℕ} {c : ℝ} (h : ∀ k, k ≤ m → c ≤ S m x (j + k)) :
    c ≤ G m x j :=
  le_inf' (range_succ_nonempty m) _ (fun k hk => h k (by have := mem_range.mp hk; omega))

theorem G_period (m : ℕ) (x : ℕ → ℝ) (j : ℕ) :
    G m x (j + m) = G m x j + ∑ i ∈ range m, x i := by
  apply le_antisymm
  · obtain ⟨k, hk, e⟩ := G_attained m x j
    rw [e, ← S_period]
    have := G_le (x := x) (j := j + m) hk
    rwa [show j + m + k = j + k + m by omega] at this
  · apply le_G
    intro k hk
    rw [show j + m + k = j + k + m by omega, S_period]
    linarith [G_le (x := x) (j := j) hk]

/-- The starting position `j` is good: every nonempty partial sum up to the period is
strictly positive. -/
def Good (m : ℕ) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  ∀ k ∈ Icc 1 m, 0 < ∑ i ∈ range k, x ((j + i) % m)

theorem increment_good {m : ℕ} {x : ℕ → ℝ} (hm : 0 < m) (hx : ∀ i, i < m → x i ≤ 1)
    {j : ℕ} (g : Good m x j) : G m x (j + 1) - G m x j ≤ 1 := by
  have hGj : G m x j = S m x j := by
    apply le_antisymm
    · have := G_le (x := x) (j := j) (Nat.zero_le m)
      rwa [Nat.add_zero] at this
    · apply le_G
      intro k hk
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0, Nat.add_zero]
      · have := g k (mem_Icc.mpr ⟨hpos, hk⟩)
        rw [S_add]
        linarith
  have h1 : G m x (j + 1) ≤ S m x (j + 1) := by
    have := G_le (x := x) (j := j + 1) (Nat.zero_le m)
    rwa [Nat.add_zero] at this
  rw [S_succ] at h1
  have := hx (j % m) (Nat.mod_lt j hm)
  linarith

theorem increment_bad {m : ℕ} {x : ℕ → ℝ} {j : ℕ} (g : ¬ Good m x j) :
    G m x (j + 1) - G m x j ≤ 0 := by
  unfold Good at g
  push_neg at g
  obtain ⟨k, hk, hle⟩ := g
  obtain ⟨hk1, hkm⟩ := mem_Icc.mp hk
  have hSk : S m x (j + k) ≤ S m x j := by rw [S_add]; linarith
  obtain ⟨k0, hk0, e⟩ := G_attained m x j
  have key : G m x (j + 1) ≤ G m x j := by
    rcases Nat.eq_zero_or_pos k0 with h0 | hpos
    · have e' : G m x j = S m x j := by rw [e, h0, Nat.add_zero]
      have := G_le (x := x) (j := j + 1) (show k - 1 ≤ m by omega)
      rw [show j + 1 + (k - 1) = j + k by omega] at this
      linarith
    · rw [e]
      have := G_le (x := x) (j := j + 1) (show k0 - 1 ≤ m by omega)
      rwa [show j + 1 + (k0 - 1) = j + k0 by omega] at this
  linarith

open Classical in
/-- **Cycle lemma.**  A cyclic real word of length `m` with letters `≤ 1` has at least as many
good starting positions as its sum. -/
theorem rotation_lower (m : ℕ) (x : ℕ → ℝ) (hx : ∀ i, i < m → x i ≤ 1) :
    ∑ i ∈ range m, x i ≤ (((range m).filter (fun j => Good m x j)).card : ℝ) := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp
  have tele : ∑ i ∈ range m, x i = ∑ j ∈ range m, (G m x (j + 1) - G m x j) := by
    have hp := G_period m x 0
    rw [Nat.zero_add] at hp
    rw [sum_range_sub (G m x), hp]
    ring
  rw [tele, card_filter]
  push_cast
  apply sum_le_sum
  intro j _
  split_ifs with g
  · exact increment_good hm hx g
  · exact increment_bad g

/-! ## Averaging over rotations: counting good words with a fixed number of ones

Letters are weighted by `c : Bool → ℝ` with `c true ≤ 1` and `c false ≤ 1`.  Among the words
`w : Fin (n+1) → Bool` with exactly `k` ones, the fraction whose nonempty partial weights are
all strictly positive is at least `D / (n+1)`, where `D = k * c true + (n+1-k) * c false` is the
common total weight (`rotation_count`).  Proof: every such word has at least `D` good
rotations (`rotation_lower`), and each rotation permutes the words with `k` ones. -/

/-- A natural number read modulo `n+1` as a position. -/
def idx (n i : ℕ) : Fin (n + 1) := ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

theorem idx_val {n : ℕ} (i : Fin (n + 1)) : idx n i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- Number of `true` letters of a word. -/
def ones {n : ℕ} (w : Fin (n + 1) → Bool) : ℕ := (univ.filter (fun i => w i = true)).card

/-- Every nonempty prefix (up to the full length) has strictly positive weight. -/
def PosWord (c : Bool → ℝ) {n : ℕ} (w : Fin (n + 1) → Bool) : Prop :=
  ∀ k ∈ Icc 1 (n + 1), 0 < ∑ i ∈ range k, c (w (idx n i))

/-- Cyclic rotation of a word. -/
def rot {n : ℕ} (j : Fin (n + 1)) (w : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  fun i => w (j + i)

theorem rot_rot_neg {n : ℕ} (j : Fin (n + 1)) (w : Fin (n + 1) → Bool) :
    rot (-j) (rot j w) = w := by
  funext i; simp only [rot]; rw [← add_assoc, add_neg_cancel, zero_add]

theorem rot_neg_rot {n : ℕ} (j : Fin (n + 1)) (w : Fin (n + 1) → Bool) :
    rot j (rot (-j) w) = w := by
  funext i; simp only [rot]; rw [← add_assoc, neg_add_cancel, zero_add]

theorem ones_rot {n : ℕ} (j : Fin (n + 1)) (w : Fin (n + 1) → Bool) : ones (rot j w) = ones w := by
  unfold ones rot
  apply card_bij' (fun i _ => j + i) (fun i _ => -j + i)
  · intro i hi; simpa using hi
  · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
    rw [← add_assoc, add_neg_cancel, zero_add]; exact hi
  · intro i _; rw [← add_assoc, neg_add_cancel, zero_add]
  · intro i _; rw [← add_assoc, add_neg_cancel, zero_add]

theorem word_weight (c : Bool → ℝ) {n : ℕ} (w : Fin (n + 1) → Bool) :
    ∑ i ∈ range (n + 1), c (w (idx n i)) =
      (ones w : ℝ) * c true + ((n + 1 - ones w : ℕ) : ℝ) * c false := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => c (w (idx n i))) (n + 1)]
  simp only [idx_val]
  have hc : ∀ i, c (w i) = if w i = true then c true else c false := by
    intro i; cases w i <;> simp
  rw [sum_congr rfl (fun i _ => hc i), sum_ite, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul]
  have hcard : (univ.filter (fun i => w i = true)).card +
      (univ.filter (fun i => ¬ w i = true)).card = n + 1 := by
    rw [card_filter, card_filter, ← sum_add_distrib]
    have h1 : ∀ i : Fin (n + 1),
        ((if w i = true then 1 else 0) + (if ¬ w i = true then 1 else 0) : ℕ) = 1 := by
      intro i; cases w i <;> simp
    rw [sum_congr rfl (fun i _ => h1 i), sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hneg : (univ.filter (fun i => ¬ w i = true)).card =
      n + 1 - (univ.filter (fun i => w i = true)).card := by omega
  unfold ones
  rw [hneg]

theorem natCast_mod_eq {n : ℕ} (j : Fin (n + 1)) (i : ℕ) :
    idx n ((j.val + i) % (n + 1)) = j + idx n i := by
  apply Fin.ext
  rw [Fin.val_add]
  show (j.val + i) % (n + 1) % (n + 1) = (j.val + i % (n + 1)) % (n + 1)
  rw [Nat.mod_mod, Nat.add_mod_mod]

theorem good_iff {c : Bool → ℝ} {n : ℕ} (w : Fin (n + 1) → Bool) (j : Fin (n + 1)) :
    Good (n + 1) (fun i => c (w (idx n i))) j.val ↔ PosWord c (rot j w) := by
  unfold Good PosWord rot
  refine forall₂_congr (fun k _ => ?_)
  refine Iff.of_eq (congrArg _ (sum_congr rfl (fun i _ => ?_)))
  exact congrArg (fun t => c (w t)) (natCast_mod_eq j i)

open Classical in
theorem good_card {c : Bool → ℝ} {n : ℕ} (w : Fin (n + 1) → Bool) :
    ((range (n + 1)).filter (fun j => Good (n + 1) (fun i => c (w (idx n i))) j)).card =
      (univ.filter (fun j : Fin (n + 1) => PosWord c (rot j w))).card := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨hj, g⟩
    exact ⟨⟨j, hj⟩, (good_iff w ⟨j, hj⟩).mp g, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, (good_iff w i).mpr hi⟩

open Classical in
theorem rotated_card {c : Bool → ℝ} {n k : ℕ} (j : Fin (n + 1)) :
    (univ.filter (fun w : Fin (n + 1) → Bool => ones w = k ∧ PosWord c (rot j w))).card =
      (univ.filter (fun w : Fin (n + 1) → Bool => ones w = k ∧ PosWord c w)).card := by
  apply card_bij' (fun w _ => rot j w) (fun w _ => rot (-j) w)
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact ⟨(ones_rot j w).trans hw.1, hw.2⟩
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    rw [rot_neg_rot]
    exact ⟨(ones_rot (-j) w).trans hw.1, hw.2⟩
  · intro w _; exact rot_rot_neg j w
  · intro w _; exact rot_neg_rot j w

open Classical in
/-- **Rotation count.**  With letter weights at most one, the words of length `n+1` with `k`
ones and all nonempty prefix weights strictly positive number at least `D / (n+1)` times all
words with `k` ones, `D = k * c true + (n+1-k) * c false`. -/
theorem rotation_count (n k : ℕ) (c : Bool → ℝ) (h1 : c true ≤ 1) (h0 : c false ≤ 1) :
    ((k : ℝ) * c true + ((n + 1 - k : ℕ) : ℝ) * c false) *
        ((univ.filter (fun w : Fin (n + 1) → Bool => ones w = k)).card : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) *
        ((univ.filter (fun w : Fin (n + 1) → Bool => ones w = k ∧ PosWord c w)).card : ℝ) := by
  set W := univ.filter (fun w : Fin (n + 1) → Bool => ones w = k) with hW
  have step1 : ∀ w ∈ W, ((k : ℝ) * c true + ((n + 1 - k : ℕ) : ℝ) * c false) ≤
      ((univ.filter (fun j : Fin (n + 1) => PosWord c (rot j w))).card : ℝ) := by
    intro w hw
    have hk : ones w = k := (mem_filter.mp hw).2
    have hx : ∀ i, i < n + 1 → (fun i => c (w (idx n i))) i ≤ 1 := by
      intro i _
      show c (w (idx n i)) ≤ 1
      cases w (idx n i)
      · exact h0
      · exact h1
    have := rotation_lower (n + 1) (fun i => c (w (idx n i))) hx
    beta_reduce at this
    rw [word_weight, hk, good_card] at this
    exact this
  have step2 : ∑ w ∈ W, (univ.filter (fun j : Fin (n + 1) => PosWord c (rot j w))).card =
      (n + 1) * (univ.filter (fun w : Fin (n + 1) → Bool => ones w = k ∧ PosWord c w)).card := by
    have e1 : ∀ w : Fin (n + 1) → Bool,
        (univ.filter (fun j : Fin (n + 1) => PosWord c (rot j w))).card =
          ∑ j, if PosWord c (rot j w) then 1 else 0 := fun w => card_filter _ _
    rw [sum_congr rfl (fun w _ => e1 w), sum_comm]
    have : ∀ j : Fin (n + 1), (∑ w ∈ W, if PosWord c (rot j w) then 1 else 0) =
        (univ.filter (fun w : Fin (n + 1) → Bool => ones w = k ∧ PosWord c w)).card := by
      intro j
      rw [← rotated_card j, hW, sum_filter, card_filter]
      apply sum_congr rfl
      intro w _
      by_cases a : ones w = k <;> by_cases b : PosWord c (rot j w) <;> simp [a, b]
    rw [sum_congr rfl (fun j _ => this j), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  calc ((k : ℝ) * c true + ((n + 1 - k : ℕ) : ℝ) * c false) * (W.card : ℝ)
      = ∑ _w ∈ W, ((k : ℝ) * c true + ((n + 1 - k : ℕ) : ℝ) * c false) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ w ∈ W, ((univ.filter (fun j : Fin (n + 1) => PosWord c (rot j w))).card : ℝ) :=
        sum_le_sum step1
    _ = ((n + 1 : ℕ) : ℝ) *
        ((univ.filter (fun w : Fin (n + 1) → Bool => ones w = k ∧ PosWord c w)).card : ℝ) := by
        rw [← Nat.cast_sum, step2]; push_cast; ring

end CollatzConjecture.RowZeroCycleRotation
