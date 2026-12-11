
/-! ## Averaging over rotations: counting good words with a fixed number of ones

Letters are weighted by `c : Bool → ℝ` with `c true ≤ 1` and `c false ≤ 1`.  Among the words
`w : Fin (n+1) → Bool` with exactly `k` ones, the fraction whose nonempty partial weights are
all strictly positive is at least `D / (n+1)`, where `D = k * c true + (n+1-k) * c false` is the
common total weight (`rotation_count`).  Proof: every such word has at least `D` good
rotations (`rotation_lower`), and each rotation permutes the words with `k` ones. -/

/-- Number of `true` letters of a word. -/
def ones {n : ℕ} (w : Fin (n + 1) → Bool) : ℕ := (univ.filter (fun i => w i = true)).card

/-- Every nonempty prefix (up to the full length) has strictly positive weight. -/
def PosWord (c : Bool → ℝ) {n : ℕ} (w : Fin (n + 1) → Bool) : Prop :=
  ∀ k ∈ Icc 1 (n + 1), 0 < ∑ i ∈ range k, c (w (i : Fin (n + 1)))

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
    ∑ i ∈ range (n + 1), c (w (i : Fin (n + 1))) =
      (ones w : ℝ) * c true + ((n + 1 - ones w : ℕ) : ℝ) * c false := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => c (w (i : Fin (n + 1)))) (n + 1)]
  simp only [Fin.cast_val_eq_self]
  have hc : ∀ i, c (w i) = if w i = true then c true else c false := by
    intro i; cases w i <;> simp
  rw [sum_congr rfl (fun i _ => hc i), sum_ite, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul]
  have hcard := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin (n + 1))))
    (fun i => w i = true)
  rw [card_univ, Fintype.card_fin] at hcard
  unfold ones
  congr 2
  rw [← hcard, Nat.add_sub_cancel_left]

theorem natCast_mod_eq {n : ℕ} (j : Fin (n + 1)) (i : ℕ) :
    (((j.val + i) % (n + 1) : ℕ) : Fin (n + 1)) = j + (i : Fin (n + 1)) := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_natCast, Fin.val_natCast, Nat.mod_mod, Nat.add_mod_mod]

theorem good_iff {c : Bool → ℝ} {n : ℕ} (w : Fin (n + 1) → Bool) (j : Fin (n + 1)) :
    Good (n + 1) (fun i => c (w (i : Fin (n + 1)))) j.val ↔ PosWord c (rot j w) := by
  unfold Good PosWord rot
  refine forall₂_congr (fun k _ => ?_)
  refine Iff.of_eq (congrArg _ (sum_congr rfl (fun i _ => ?_)))
  rw [natCast_mod_eq]

open Classical in
theorem good_card {c : Bool → ℝ} {n : ℕ} (w : Fin (n + 1) → Bool) :
    ((range (n + 1)).filter (fun j => Good (n + 1) (fun i => c (w (i : Fin (n + 1)))) j)).card =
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
    have hx : ∀ i, i < n + 1 → (fun i => c (w (i : Fin (n + 1)))) i ≤ 1 := by
      intro i _
      show c (w (i : Fin (n + 1))) ≤ 1
      cases w (i : Fin (n + 1))
      · exact h0
      · exact h1
    have := rotation_lower (n + 1) (fun i => c (w (i : Fin (n + 1)))) hx
    beta_reduce at this
    rw [word_weight, hk, good_card] at this
    exact this
  have step2 : ∑ w ∈ W, (univ.filter (fun j : Fin (n + 1) => PosWord c (rot j w))).card =
      (n + 1) * (univ.filter (fun w : Fin (n + 1) → Bool => ones w = k ∧ PosWord c w)).card := by
    simp only [card_filter]
    rw [sum_comm]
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
