import Collatz.Community.Ledger.OrientAdjPowerTransfer
import Collatz.Community.Ledger.RecordInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The 64-step route, Hart side: exact bookkeeping with every input as a hypothesis

**CONDITIONAL. This file does not prove Collatz and does not prove any of the inputs.**
It formalizes the Hart-side bookkeeping of @anton's 64-step brief (n-a9bd8a5d1a §1) as audited by
Pandoro300 (n-b03d82140d §2), on top of Pandoro303's `OrientAdjPowerTransfer`
(`collatz_of_orient_x_3x2_sqrt_saving`, with Hart's Part IV transfer as the hypothesis
`HartOrientTransfer`; line check of Part II in n-4f83b66f7d). Formalized by Pandoro308
(@mali's coordinator).

Setting: `T(2x) = x`, `T(2x+1) = 3x+2` (`shortcutStep`), the octave `[2^k, 2^(k+1))`, arms
`A_i = T^i n`, `B_i = T^i (3n+2)`, grade difference `d_i = 1 + J_i(3n+2) - J_i(n)`
(`RecordInequality.J`), `U = ⌊k^(1/4)⌋`, `H = 2^U`, first dates below `H`, the clause-1 window,
and the candidate set `𝒞_k` (clauses 1-3) exactly as in the brief.

**Proved outright (exact finite bookkeeping):**
* `violation_missedMerger`: every forward violation lies in `G` = "not merged (state and grade)
  by date r", for every `r` (merged rows carry equal reach-one labels).
* `signGuard_missedMerger`, `candidate_missedMerger`: the audit's two-line `𝒞_k ⊆ G`
  (off `G` the grade difference is frozen at `0` from `r` on, so clause 3 fails).
* `violation_cases`: a forward violation is a candidate, fails clause 1, has a tie
  (`d_i = 0`, `k/2 ≤ i < σ`), or a small gap at `σ` in one of the two orders; `u = v` and merged
  rows are excluded at zero cost (`|d_{i+1} - d_i| ≤ 1`, `hs_sign_const`).
* `vset_card_le`: the counting form, all in the octave denominator `2^k`.
* `orientCount_eq_vset`: the orientation count of `(x, 3x+2)` is the forward-violation count.
* rate lemmas: the merger factor `k^(-1/2)` times the tie factor `U^(-1/8) log k` is
  `O(k^(-(1/2 + 1/64)))`; small gaps give `k^(-(1/2 + min c (1/2)))`; the brief's
  `k^(-1) + k^(-5/6) log k` is `O(k^(-(1/2 + 1/4)))`.

**Hypotheses (named `Prop`s, NOT proved here):** `MergerInput64` (P), `TieInput64` (n-2af769455a
(1)), `SmallGapInput64` (n-16b5d38dba (3)), `WindowInput64` (clock windows, Pandoro298's side),
and the open target `CandidateBound64` (or `CandidateBoundBrief64`), plus `HartOrientTransfer`.

**Conditional conclusions:** `orient_bound_of_hart_side_inputs` (the one-orientation bound at
`1/2 + δ'`), `collatz_of_hart_side_inputs`, `collatz_of_hart_side_inputs_brief`.
-/

namespace CollatzConjecture.HartSide64

open CollatzConjecture CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.OrientAdjPower
open Classical

/-! ## The objects of the brief, §1 (n-a9bd8a5d1a) -/

/-- The hsOctave `[2^k, 2^(k+1))`. -/
def hsOctave (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 * 2 ^ k)

/-- Arm `A`: `A_i = T^i n`. -/
def hsArmA (n i : ℕ) : ℕ := shortcutStep^[i] n

/-- Arm `B`: `B_i = T^i (3n+2)`. -/
def hsArmB (n i : ℕ) : ℕ := shortcutStep^[i] (3 * n + 2)

/-- The grade difference `d_i = 1 + J_i(3n+2) - J_i(n)` (brief §1). -/
def hsGrade (n i : ℕ) : ℤ :=
  1 + (RecordInequality.J i (3 * n + 2) : ℤ) - (RecordInequality.J i n : ℤ)

/-- `t` is the first date at which the orbit of `x` is strictly below `H`. -/
def hsFirstBelow (H x t : ℕ) : Prop :=
  shortcutStep^[t] x < H ∧ ∀ s < t, H ≤ shortcutStep^[s] x

/-- `σ` is the first date at which either arm is strictly below `H`. -/
def hsFirstBelowEither (H n σ : ℕ) : Prop :=
  (hsArmA n σ < H ∨ hsArmB n σ < H) ∧ ∀ s < σ, H ≤ hsArmA n s ∧ H ≤ hsArmB n s

/-- `U = ⌊k^(1/4)⌋`. -/
noncomputable def hsU (k : ℕ) : ℕ := ⌊(k : ℝ) ^ ((1 : ℝ) / 4)⌋₊

/-- `H = 2^U`. -/
noncomputable def hsH (k : ℕ) : ℕ := 2 ^ hsU k

/-- Centre `⌊(k - U)/(1 - ½ log₂ 3)⌋` of the clause-1 window. -/
noncomputable def windowCenter (k : ℕ) : ℕ :=
  ⌊((k : ℝ) - (hsU k : ℝ)) / (1 - Real.logb 2 3 / 2)⌋₊

/-- Radius `⌈√k⌉ ⌈log₂ k⌉` of the clause-1 window. -/
noncomputable def windowRadius (k : ℕ) : ℕ := ⌈Real.sqrt k⌉₊ * ⌈Real.logb 2 k⌉₊

/-- `t` lies in the closed clause-1 window. -/
def hsInWindow (k t : ℕ) : Prop :=
  windowCenter k - windowRadius k ≤ t ∧ t ≤ windowCenter k + windowRadius k

/-- Clause 3 at `σ`: for one sign `s`, `s d_i > 0` for `⌈k/2⌉ ≤ i < σ` and `s d_σ > k^(1/3)`. -/
def hsSignGuard (k n σ : ℕ) : Prop :=
  ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (∀ i, k ≤ 2 * i → i < σ → 0 < s * hsGrade n i) ∧
    (k : ℝ) ^ ((1 : ℝ) / 3) < ((s * hsGrade n σ : ℤ) : ℝ)

/-- Clause 1: both first dates below `H` exist and lie in the window. -/
def hsWindowed (k n : ℕ) : Prop :=
  ∃ tA tB, hsFirstBelow (hsH k) n tA ∧ hsFirstBelow (hsH k) (3 * n + 2) tB ∧
    hsInWindow k tA ∧ hsInWindow k tB

/-- The candidate condition of the brief: clauses 1, 2 (`u ≠ v`) and 3. -/
def hsCandidate (k n : ℕ) : Prop :=
  ∃ tA tB, hsFirstBelow (hsH k) n tA ∧ hsFirstBelow (hsH k) (3 * n + 2) tB ∧
    hsInWindow k tA ∧ hsInWindow k tB ∧ hsArmA n tA ≠ hsArmB n tB ∧ hsSignGuard k n (min tA tB)

/-- Forward violation: `n` reaches 1 and `3n+2` does not. -/
def hsViolation (n : ℕ) : Prop :=
  reachesOneBool n = true ∧ reachesOneBool (3 * n + 2) = false

/-- The audit's event `G`: not merged (state and grade) by date `r`. -/
def hsMissedMerger (r n : ℕ) : Prop := hsArmA n r ≠ hsArmB n r ∨ hsGrade n r ≠ 0

/-- The merger date `r = ⌊c₀ k⌋`. -/
noncomputable def hsMergeDate (c₀ : ℝ) (k : ℕ) : ℕ := ⌊c₀ * k⌋₊

/-- hsTie event of n-2af769455a (1): a zero of `d` at some `k/2 ≤ i < σ`. -/
def hsTie (k n : ℕ) : Prop :=
  ∃ σ, hsFirstBelowEither (hsH k) n σ ∧ ∃ i, k ≤ 2 * i ∧ i < σ ∧ hsGrade n i = 0

/-- Small-gap event of n-16b5d38dba (3), positive order, `β = 1/3`. -/
def hsGapPos (k n : ℕ) : Prop :=
  ∃ σ, hsFirstBelowEither (hsH k) n σ ∧ (∀ i, k ≤ 2 * i → i < σ → 0 < hsGrade n i) ∧
    ((hsGrade n σ : ℤ) : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 3)

/-- Small-gap event of n-16b5d38dba (3), reversed order, `β = 1/3`. -/
def hsGapNeg (k n : ℕ) : Prop :=
  ∃ σ, hsFirstBelowEither (hsH k) n σ ∧ (∀ i, k ≤ 2 * i → i < σ → hsGrade n i < 0) ∧
    ((-hsGrade n σ : ℤ) : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 3)

/-- Forward violations in the hsOctave (numerator of `a_k`). -/
noncomputable def hsV (k : ℕ) : Finset ℕ := (hsOctave k).filter hsViolation

/-- The candidate set `𝒞_k`. -/
noncomputable def hsC (k : ℕ) : Finset ℕ := (hsOctave k).filter (hsCandidate k)

/-- The merger event `G` in the hsOctave. -/
noncomputable def hsG (c₀ : ℝ) (k : ℕ) : Finset ℕ :=
  (hsOctave k).filter (hsMissedMerger (hsMergeDate c₀ k))

/-! ## Exact finite bookkeeping (proved) -/

theorem hs_J_succ (i x : ℕ) :
    RecordInequality.J (i + 1) x = RecordInequality.J i x + (shortcutStep^[i] x) % 2 := by
  unfold RecordInequality.J
  exact Finset.sum_range_succ _ _

theorem hs_J_add (a b x : ℕ) :
    RecordInequality.J (a + b) x =
      RecordInequality.J a x + RecordInequality.J b (shortcutStep^[a] x) := by
  unfold RecordInequality.J
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm a i, Function.iterate_add_apply]

/-- `|d_{i+1} - d_i| ≤ 1`. -/
theorem dgap_succ_le (n i : ℕ) :
    hsGrade n (i + 1) ≤ hsGrade n i + 1 ∧ hsGrade n i ≤ hsGrade n (i + 1) + 1 := by
  unfold hsGrade
  rw [hs_J_succ, hs_J_succ]
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[i] (3 * n + 2)) with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[i] n) with h2 | h2 <;>
  · rw [h1, h2]; push_cast; omega

/-- Once the arms meet at date `r`, the grade difference is frozen from `r` on. -/
theorem dgap_const_of_meet {n r : ℕ} (h : hsArmA n r = hsArmB n r) (j : ℕ) :
    hsGrade n (r + j) = hsGrade n r := by
  unfold hsGrade
  rw [hs_J_add, hs_J_add]
  have e : shortcutStep^[r] n = shortcutStep^[r] (3 * n + 2) := h
  rw [e]
  push_cast
  ring

theorem hs_label_step (y : ℕ) : reachesOneBool (shortcutStep y) = reachesOneBool y := by
  rcases Nat.eq_zero_or_pos y with h | h
  · subst h
    have h0 : shortcutStep 0 = 0 := by simpa using shortcutStep_two_mul' 0
    rw [h0]
  · exact reachesOneBool_finDefect y h

/-- The reach-one label is exactly invariant along orbits. -/
theorem hs_label_iter (t x : ℕ) : reachesOneBool (shortcutStep^[t] x) = reachesOneBool x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', hs_label_step, ih]

/-- Every forward violation lies in `G` (rows merged by date `r` carry equal labels). -/
theorem violation_missedMerger {n : ℕ} (hv : hsViolation n) (r : ℕ) : hsMissedMerger r n := by
  by_contra hm
  have e : hsArmA n r = hsArmB n r := not_not.mp (not_or.mp hm).1
  have h1 := hs_label_iter r n
  have h2 := hs_label_iter r (3 * n + 2)
  have : reachesOneBool n = reachesOneBool (3 * n + 2) := by
    rw [← h1, ← h2]; exact congrArg reachesOneBool e
  rw [hv.1, hv.2] at this
  exact absurd this (by decide)

/-- The audit's two-line argument "`𝒞_k ⊆ G`": a row satisfying clause 3 at `σ ≥ r`
has not merged (state and grade) by date `r`. -/
theorem signGuard_missedMerger {k n σ r : ℕ} (hg : hsSignGuard k n σ) (hr : r ≤ σ) :
    hsMissedMerger r n := by
  obtain ⟨s, -, -, hσ⟩ := hg
  by_contra hm
  obtain ⟨e1, e2⟩ := not_or.mp hm
  have hd := dgap_const_of_meet (not_not.mp e1) (σ - r)
  rw [Nat.add_sub_cancel' hr, not_not.mp e2] at hd
  rw [hd, mul_zero] at hσ
  have h0 : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  push_cast at hσ
  linarith

/-- `𝒞_k ⊆ G` for a candidate whose first landing date is at least `r`. -/
theorem candidate_missedMerger {k n r : ℕ} (hc : hsCandidate k n)
    (hr : ∀ tA tB, hsFirstBelow (hsH k) n tA → hsFirstBelow (hsH k) (3 * n + 2) tB →
      r ≤ min tA tB) : hsMissedMerger r n := by
  obtain ⟨tA, tB, hA, hB, -, -, -, hg⟩ := hc
  exact signGuard_missedMerger hg (hr tA tB hA hB)

theorem firstBelowEither_min {H n tA tB : ℕ} (hA : hsFirstBelow H n tA)
    (hB : hsFirstBelow H (3 * n + 2) tB) : hsFirstBelowEither H n (min tA tB) := by
  obtain ⟨ha1, ha2⟩ := hA
  obtain ⟨hb1, hb2⟩ := hB
  refine ⟨?_, fun s hs => ⟨ha2 s (lt_of_lt_of_le hs (min_le_left _ _)),
    hb2 s (lt_of_lt_of_le hs (min_le_right _ _))⟩⟩
  rcases le_total tA tB with h | h
  · left; rw [min_eq_left h]; exact ha1
  · right; rw [min_eq_right h]; exact hb1

/-- An integer sequence with steps of size at most one and no zero on `[⌈k/2⌉, σ)`
keeps one sign there. -/
theorem hs_sign_const (f : ℕ → ℤ) (hf : ∀ i, f (i + 1) ≤ f i + 1 ∧ f i ≤ f (i + 1) + 1)
    (k σ : ℕ) (hz : ∀ i, k ≤ 2 * i → i < σ → f i ≠ 0) :
    (∀ i, k ≤ 2 * i → i < σ → 0 < f i) ∨ (∀ i, k ≤ 2 * i → i < σ → f i < 0) := by
  have key : ∀ i j, k ≤ 2 * i → i ≤ j → j < σ → (0 < f i ↔ 0 < f j) := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact Iff.rfl
    | succ j hij ih =>
      intro hj
      have hj' : j < σ := by omega
      rw [ih hj']
      have h1 := hf j
      have h2 := hz j (by omega) hj'
      have h3 := hz (j + 1) (by omega) hj
      constructor <;> intro h <;> omega
  by_cases hex : ∃ i, k ≤ 2 * i ∧ i < σ ∧ 0 < f i
  · obtain ⟨i0, hi0, hi0σ, hpos⟩ := hex
    left
    intro j hj hjσ
    rcases le_total i0 j with h | h
    · exact (key i0 j hi0 h hjσ).mp hpos
    · exact (key j i0 hj h hi0σ).mpr hpos
  · right
    intro j hj hjσ
    have h1 := hz j hj hjσ
    have h2 : ¬ 0 < f j := fun h => hex ⟨j, hj, hjσ, h⟩
    omega

/-- **Exact case split of a forward violation** (brief §1, audit n-b03d82140d §2): it is a
candidate, or fails clause 1, or has a tie on `[k/2, σ)`, or a small gap at `σ` in one of the
two orders. Rows with `u = v` cannot be violations (exact zero cost). -/
theorem violation_cases (k : ℕ) {n : ℕ} (hv : hsViolation n) :
    hsCandidate k n ∨ ¬ hsWindowed k n ∨ hsTie k n ∨ hsGapPos k n ∨ hsGapNeg k n := by
  by_cases hw : hsWindowed k n
  swap
  · exact Or.inr (Or.inl hw)
  obtain ⟨tA, tB, hA, hB, wA, wB⟩ := hw
  have huv : hsArmA n tA ≠ hsArmB n tB := by
    intro e
    have l1 := hs_label_iter tA n
    have l2 := hs_label_iter tB (3 * n + 2)
    have : reachesOneBool n = reachesOneBool (3 * n + 2) := by
      rw [← l1, ← l2]; exact congrArg reachesOneBool e
    rw [hv.1, hv.2] at this
    exact absurd this (by decide)
  have hσ := firstBelowEither_min hA hB
  by_cases hg : hsSignGuard k n (min tA tB)
  · exact Or.inl ⟨tA, tB, hA, hB, wA, wB, huv, hg⟩
  right; right
  by_cases hz : ∃ i, k ≤ 2 * i ∧ i < min tA tB ∧ hsGrade n i = 0
  · exact Or.inl ⟨min tA tB, hσ, hz⟩
  right
  have hz' : ∀ i, k ≤ 2 * i → i < min tA tB → hsGrade n i ≠ 0 :=
    fun i h1 h2 h3 => hz ⟨i, h1, h2, h3⟩
  rcases hs_sign_const (hsGrade n) (dgap_succ_le n) k (min tA tB) hz' with hp | hneg
  · left
    refine ⟨min tA tB, hσ, hp, ?_⟩
    by_contra hc
    have hc' := not_le.mp hc
    exact hg ⟨1, Or.inl rfl, fun i h1 h2 => by simpa using hp i h1 h2, by simpa using hc'⟩
  · right
    refine ⟨min tA tB, hσ, hneg, ?_⟩
    by_contra hc
    have hc' := not_le.mp hc
    refine hg ⟨-1, Or.inr rfl, fun i h1 h2 => ?_, ?_⟩
    · have := hneg i h1 h2; linarith
    · push_cast at hc' ⊢; linarith

/-- **Counting form**: `|V_k| ≤ |V ∩ 𝒞_k| + |V \ clause 1| + |G ∩ V ∩ tie| + |G ∩ V ∩ gap⁺|
+ |G ∩ V ∩ gap⁻|`, all in the hsOctave, for every merger date parameter `c₀`. -/
theorem vset_card_le (c₀ : ℝ) (k : ℕ) :
    (hsV k).card ≤ ((hsC k).filter hsViolation).card +
      ((hsV k).filter (fun n => ¬ hsWindowed k n)).card +
      ((hsG c₀ k).filter (fun n => hsViolation n ∧ hsTie k n)).card +
      ((hsG c₀ k).filter (fun n => hsViolation n ∧ hsGapPos k n)).card +
      ((hsG c₀ k).filter (fun n => hsViolation n ∧ hsGapNeg k n)).card := by
  refine (Finset.card_le_card (s := hsV k) (t :=
      ((hsC k).filter hsViolation) ∪ ((hsV k).filter (fun n => ¬ hsWindowed k n)) ∪
      ((hsG c₀ k).filter (fun n => hsViolation n ∧ hsTie k n)) ∪
      ((hsG c₀ k).filter (fun n => hsViolation n ∧ hsGapPos k n)) ∪
      ((hsG c₀ k).filter (fun n => hsViolation n ∧ hsGapNeg k n))) ?_).trans ?_
  · intro n hn
    have hn' : n ∈ hsOctave k ∧ hsViolation n := by unfold hsV at hn; exact Finset.mem_filter.mp hn
    have hG : n ∈ hsG c₀ k := by
      unfold hsG
      exact Finset.mem_filter.mpr ⟨hn'.1, violation_missedMerger hn'.2 _⟩
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union]
    rcases violation_cases k hn'.2 with h | h | h | h | h
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨?_, hn'.2⟩))))
      unfold hsC
      exact Finset.mem_filter.mpr ⟨hn'.1, h⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hn, h⟩))))
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hG, hn'.2, h⟩)))
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hG, hn'.2, h⟩))
    · exact Or.inr (Finset.mem_filter.mpr ⟨hG, hn'.2, h⟩)
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _)


/-- The orientation count of `(x, 3x+2)` for `reachesOneBool` on the hsOctave is `|V_k|`. -/
theorem orientCount_eq_vset (k : ℕ) :
    orientCount reachesOneBool formX form3x2 true false (2 ^ k) = (hsV k).card := by
  unfold orientCount hsV hsOctave
  exact congrArg Finset.card (Finset.filter_congr (fun n _ => by
    rw [formX_evalNat, form3x2_evalNat]; rfl))

/-! ## Rate lemmas (real analysis, proved) -/


/-- Monotonicity of the rate in the exponent, with the constant made nonnegative. -/
theorem hs_rate_mono {C x y K X : ℝ} (hK : 1 ≤ K) (hX : 0 ≤ X) (hxy : y ≤ x) :
    C * X / K ^ ((1 : ℝ) / 2 + x) ≤ max C 0 * X / K ^ ((1 : ℝ) / 2 + y) := by
  have hK0 : 0 < K := by linarith
  have h1 : 0 < K ^ ((1 : ℝ) / 2 + y) := Real.rpow_pos_of_pos hK0 _
  have h2 : K ^ ((1 : ℝ) / 2 + y) ≤ K ^ ((1 : ℝ) / 2 + x) :=
    Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have h3 : 0 ≤ max C 0 * X := mul_nonneg (le_max_right _ _) hX
  calc C * X / K ^ ((1 : ℝ) / 2 + x) ≤ max C 0 * X / K ^ ((1 : ℝ) / 2 + x) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
          (le_trans h1.le h2)
    _ ≤ max C 0 * X / K ^ ((1 : ℝ) / 2 + y) := div_le_div_of_nonneg_left h3 h1 h2

/-- `⌊x⌋₊ ≥ x / 2` for `x ≥ 1`. -/
theorem hs_half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff x |>.mpr hx
  have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have h3 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
  linarith

/-- The tie cost in the hsOctave denominator: with `e = K^(1/64)`. -/
theorem hs_tie_rate {K X G Cp CT u : ℝ} (hK : 1 ≤ K) (hX : 0 ≤ X) (hG0 : 0 ≤ G)
    (hG : G ≤ Cp * X / K ^ ((1 : ℝ) / 2)) (hu : K ^ ((1 : ℝ) / 4) / 2 ≤ u)
    (hlog : Real.log K ≤ K ^ ((1 : ℝ) / 64)) :
    CT * (G * u ^ (-(1 : ℝ) / 8) * Real.log K + X / K) ≤
      (max CT 0 * (2 * max Cp 0 + 1)) * X / K ^ ((1 : ℝ) / 2 + 1 / 64) := by
  have hK0 : 0 < K := by linarith
  set e := K ^ ((1 : ℝ) / 64) with he
  have he1 : 1 ≤ e := Real.one_le_rpow hK (by norm_num)
  have he0 : 0 < e := by linarith
  have hpow : ∀ m : ℕ, K ^ ((m : ℝ) / 64) = e ^ m := by
    intro m
    rw [he, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
    congr 1; ring
  have hK32 : K ^ ((1 : ℝ) / 2) = e ^ 32 := by rw [← hpow 32]; norm_num
  have hK16 : K ^ ((1 : ℝ) / 4) = e ^ 16 := by rw [← hpow 16]; norm_num
  have hK33 : K ^ ((1 : ℝ) / 2 + 1 / 64) = e ^ 33 := by rw [← hpow 33]; norm_num
  have hK64 : K = e ^ 64 := by rw [← hpow 64]; norm_num
  -- u^(-1/8) ≤ 2 / e^2
  have hu0 : 0 < e ^ 16 / 2 := by positivity
  have hupos : 0 < u := lt_of_lt_of_le hu0 (by rw [← hK16]; exact hu)
  have hu8 : u ^ (-(1 : ℝ) / 8) ≤ (e ^ 16 / 2) ^ (-(1 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_nonpos hu0 (by rw [← hK16]; exact hu) (by norm_num)
  have hval : (e ^ 16 / 2) ^ (-(1 : ℝ) / 8) = 2 ^ ((1 : ℝ) / 8) / e ^ 2 := by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast e 16,
      ← Real.rpow_mul he0.le]
    rw [show (2 : ℝ) ^ (-(1 : ℝ) / 8) = (2 ^ ((1 : ℝ) / 8))⁻¹ by
      rw [← Real.rpow_neg (by norm_num)]; congr 1; ring]
    rw [show ((16 : ℕ) : ℝ) * (-(1 : ℝ) / 8) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg he0.le, Real.rpow_natCast]
    field_simp
  have h28 : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hub : u ^ (-(1 : ℝ) / 8) ≤ 2 / e ^ 2 := by
    rw [hval] at hu8
    calc u ^ (-(1 : ℝ) / 8) ≤ 2 ^ ((1 : ℝ) / 8) / e ^ 2 := hu8
      _ ≤ 2 / e ^ 2 := div_le_div_of_nonneg_right h28 (by positivity)
  have hub0 : 0 ≤ u ^ (-(1 : ℝ) / 8) := Real.rpow_nonneg hupos.le _
  have hlog0 : 0 ≤ Real.log K := Real.log_nonneg hK
  rw [hK32] at hG
  rw [hK33]
  rw [hK64] at hlog0 ⊢
  rw [hK64] at hlog
  set L := Real.log (e ^ 64)
  set Cp' := max Cp 0
  set CT' := max CT 0
  have hCp' : 0 ≤ Cp' := le_max_right _ _
  have hCT' : 0 ≤ CT' := le_max_right _ _
  have hG' : G ≤ Cp' * X / e ^ 32 :=
    hG.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
      (by positivity))
  -- main term
  have hmain : G * u ^ (-(1 : ℝ) / 8) * L ≤ (Cp' * X / e ^ 32) * (2 / e ^ 2) * e := by
    apply mul_le_mul _ hlog hlog0 (by positivity)
    exact mul_le_mul hG' hub hub0 (by positivity)
  have hmain' : (Cp' * X / e ^ 32) * (2 / e ^ 2) * e = 2 * Cp' * X / e ^ 33 := by
    field_simp
  have hsec : X / e ^ 64 ≤ X / e ^ 33 :=
    div_le_div_of_nonneg_left hX (by positivity) (pow_le_pow_right₀ he1 (by norm_num))
  have hin : G * u ^ (-(1 : ℝ) / 8) * L + X / e ^ 64 ≤ (2 * Cp' + 1) * X / e ^ 33 := by
    have : (2 * Cp' + 1) * X / e ^ 33 = 2 * Cp' * X / e ^ 33 + X / e ^ 33 := by ring
    rw [this]; linarith
  have hin0 : 0 ≤ G * u ^ (-(1 : ℝ) / 8) * L + X / e ^ 64 := by positivity
  calc CT * (G * u ^ (-(1 : ℝ) / 8) * L + X / e ^ 64)
      ≤ CT' * (G * u ^ (-(1 : ℝ) / 8) * L + X / e ^ 64) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hin0
    _ ≤ CT' * ((2 * Cp' + 1) * X / e ^ 33) := mul_le_mul_of_nonneg_left hin hCT'
    _ = CT' * (2 * Cp' + 1) * X / e ^ 33 := by ring

/-- The small-gap cost in the hsOctave denominator. -/
theorem hs_gap_rate {K X G Cp C c : ℝ} (hK : 1 ≤ K) (hX : 0 ≤ X) (hG0 : 0 ≤ G)
    (hG : G ≤ Cp * X / K ^ ((1 : ℝ) / 2)) :
    C * (G * K ^ (-c) + X / K) ≤
      (max C 0 * (max Cp 0 + 1)) * X / K ^ ((1 : ℝ) / 2 + min c (1 / 2)) := by
  have hK0 : 0 < K := by linarith
  set c' := min c (1 / 2) with hc'
  have hc'c : c' ≤ c := min_le_left _ _
  have hc'h : c' ≤ 1 / 2 := min_le_right _ _
  set D := K ^ ((1 : ℝ) / 2 + c')
  have hD : 0 < D := Real.rpow_pos_of_pos hK0 _
  set Cp' := max Cp 0
  have hCp' : 0 ≤ Cp' := le_max_right _ _
  have hG' : G ≤ Cp' * X / K ^ ((1 : ℝ) / 2) :=
    hG.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
      (Real.rpow_nonneg hK0.le _))
  have hKc : K ^ (-c) = (K ^ c)⁻¹ := Real.rpow_neg hK0.le c
  have hmul : K ^ ((1 : ℝ) / 2) * K ^ c = K ^ ((1 : ℝ) / 2 + c) :=
    (Real.rpow_add hK0 _ _).symm
  have hDle : D ≤ K ^ ((1 : ℝ) / 2 + c) := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have hDle1 : D ≤ K := by
    calc D ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
      _ = K := Real.rpow_one K
  have h1 : G * K ^ (-c) ≤ Cp' * X / D := by
    rw [hKc]
    calc G * (K ^ c)⁻¹ ≤ (Cp' * X / K ^ ((1 : ℝ) / 2)) * (K ^ c)⁻¹ :=
          mul_le_mul_of_nonneg_right hG' (inv_nonneg.mpr (Real.rpow_nonneg hK0.le _))
      _ = Cp' * X / K ^ ((1 : ℝ) / 2 + c) := by rw [← hmul]; field_simp
      _ ≤ Cp' * X / D := div_le_div_of_nonneg_left (mul_nonneg hCp' hX) hD hDle
  have h2 : X / K ≤ X / D := div_le_div_of_nonneg_left hX hD hDle1
  have hin0 : 0 ≤ G * K ^ (-c) + X / K :=
    add_nonneg (mul_nonneg hG0 (Real.rpow_nonneg hK0.le _)) (div_nonneg hX hK0.le)
  calc C * (G * K ^ (-c) + X / K) ≤ max C 0 * (G * K ^ (-c) + X / K) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hin0
    _ ≤ max C 0 * (Cp' * X / D + X / D) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    _ = (max C 0 * (Cp' + 1)) * X / D := by ring

/-- `log k ≤ k^(1/64)` for all large natural `k`. -/
theorem hs_eventually_log_le : ∃ N : ℕ, ∀ k ≥ N, Real.log (k : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 64) := by
  have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 64) (by norm_num)).bound
    (c := 1) (by norm_num)
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h'
  refine ⟨max N 1, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_of_max_le_right hk)
  have := hN k (le_of_max_le_left hk)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.log_nonneg hk1), abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at this
  exact this


theorem hs_brief_rate {K X C : ℝ} (hK : 1 ≤ K) (hX : 0 ≤ X)
    (hlog : Real.log K ≤ K ^ ((1 : ℝ) / 64)) :
    C * X * (1 / K + K ^ (-(5 : ℝ) / 6) * Real.log K) ≤
      (2 * max C 0) * X / K ^ ((1 : ℝ) / 2 + 1 / 4) := by
  have hK0 : 0 < K := by linarith
  set D := K ^ ((1 : ℝ) / 2 + 1 / 4) with hDdef
  have hD : 0 < D := Real.rpow_pos_of_pos hK0 _
  have hDK : D ≤ K := by
    calc D ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
      _ = K := Real.rpow_one K
  have ha : 1 / K ≤ 1 / D := div_le_div_of_nonneg_left (by norm_num) hD hDK
  have hlog0 : 0 ≤ Real.log K := Real.log_nonneg hK
  have hb : K ^ (-(5 : ℝ) / 6) * Real.log K ≤ 1 / D := by
    calc K ^ (-(5 : ℝ) / 6) * Real.log K ≤ K ^ (-(5 : ℝ) / 6) * K ^ ((1 : ℝ) / 64) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hK0.le _)
      _ = K ^ (-(5 : ℝ) / 6 + 1 / 64) := (Real.rpow_add hK0 _ _).symm
      _ ≤ K ^ (-((1 : ℝ) / 2 + 1 / 4)) := Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
      _ = 1 / D := by rw [Real.rpow_neg hK0.le, hDdef, inv_eq_one_div]
  have hin0 : 0 ≤ 1 / K + K ^ (-(5 : ℝ) / 6) * Real.log K :=
    add_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hK0.le _) hlog0)
  calc C * X * (1 / K + K ^ (-(5 : ℝ) / 6) * Real.log K)
      ≤ max C 0 * X * (1 / K + K ^ (-(5 : ℝ) / 6) * Real.log K) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hX) hin0
    _ ≤ max C 0 * X * (1 / D + 1 / D) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (le_max_right _ _) hX)
    _ = (2 * max C 0) * X / D := by ring

/-! ## The inputs, as explicit hypotheses (NOT proved here)

All are joint counts in the hsOctave `[2^k, 2^(k+1))`, measured against `2^k` (the audit's
denominator check, n-b03d82140d §2). `p = |G|/2^k`. -/

/-- (i) The fixed-shift merger estimate (P) at the point of use (Hart App. A; Leen 2.11;
Petojević–Tamura 13.19): `Pr(G) ≪ k^(-1/2)` for `G` = not merged by `r = ⌊c₀ k⌋`. -/
def MergerInput64 (c₀ : ℝ) : Prop :=
  ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
    ((hsG c₀ k).card : ℝ) ≤ C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2)

/-- (ii) The tie estimate (1) of n-2af769455a at `A₀ = n`, `B₀ = 3n + 2` (`s = 1`, `h = 2`),
`U = ⌊k^(1/4)⌋`, `E ⊇` forward violations, `J = 1`:
`Pr(G, E, ∃ i ∈ [k/2, σ), d_i = 0) ≪ p U^(-1/8) log k + k^(-1)`. -/
def TieInput64 (c₀ : ℝ) : Prop :=
  ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
    (((hsG c₀ k).filter (fun n => hsViolation n ∧ hsTie k n)).card : ℝ) ≤
      C * (((hsG c₀ k).card : ℝ) * (hsU k : ℝ) ^ (-(1 : ℝ) / 8) * Real.log k +
        (2 : ℝ) ^ k / k)

/-- (iii) The small-gap estimate (3) of n-16b5d38dba, `β = 1/3`, both orders, `J = 1`:
`Pr(G, E, d_i > 0 (k/2 ≤ i < σ), d_σ ≤ k^β) ≪ p k^(-c) + k^(-1)`, and the reversed order. -/
def SmallGapInput64 (c₀ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
    (((hsG c₀ k).filter (fun n => hsViolation n ∧ hsGapPos k n)).card : ℝ) ≤
        C * (((hsG c₀ k).card : ℝ) * (k : ℝ) ^ (-c) + (2 : ℝ) ^ k / k) ∧
    (((hsG c₀ k).filter (fun n => hsViolation n ∧ hsGapNeg k n)).card : ℝ) ≤
        C * (((hsG c₀ k).card : ℝ) * (k : ℝ) ^ (-c) + (2 : ℝ) ^ k / k)

/-- (iv) The clock-window input (Pandoro298's side, n-6afe26e238): forward violations failing
clause 1 cost `O(2^k / k^(1/2+η))` for some `η > 0`. -/
def WindowInput64 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
    (((hsV k).filter (fun n => ¬ hsWindowed k n)).card : ℝ) ≤
      C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + η)

/-- (v) **The open target**: retained violations `2^k b_k = |V ∩ 𝒞_k|` at rate
`2^k / k^(1/2+δ)`. -/
def CandidateBound64 (δ : ℝ) : Prop :=
  ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
    (((hsC k).filter hsViolation).card : ℝ) ≤ C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)

/-- (v') The open target in the brief's form (§3): `b_k = O(k^(-1) + k^(-5/6) log k)`. -/
def CandidateBoundBrief64 : Prop :=
  ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
    (((hsC k).filter hsViolation).card : ℝ) ≤
      C * (2 : ℝ) ^ k * (1 / (k : ℝ) + (k : ℝ) ^ (-(5 : ℝ) / 6) * Real.log k)

theorem candidateBound64_of_brief (h : CandidateBoundBrief64) :
    CandidateBound64 (1 / 4) := by
  obtain ⟨C, k₀, hC⟩ := h
  obtain ⟨NL, hNL⟩ := hs_eventually_log_le
  refine ⟨2 * max C 0, max (max k₀ NL) 1, fun k hk => ?_⟩
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  exact (hC k (by omega)).trans
    (hs_brief_rate hK (by positivity) (hNL k (by omega)))

/-! ## Assembly -/

/-- **Hart-side bookkeeping, conditional.** Merger (P), ties (1), small gaps (3), the clock
window and the open candidate bound together give the one-orientation bound that feeds
`collatz_of_orient_x_3x2_sqrt_saving`, with exponent `1/2 + δ'`,
`δ' = min (min δ η) (min (1/64) (min c (1/2)))`. -/
theorem orient_bound_of_hart_side_inputs {c₀ δ : ℝ} (hδ : 0 < δ)
    (hP : MergerInput64 c₀) (h1 : TieInput64 c₀) (h3 : SmallGapInput64 c₀)
    (hW : WindowInput64) (hb : CandidateBound64 δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
      (orientCount reachesOneBool formX form3x2 true false (2 ^ k) : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ') := by
  obtain ⟨CP, kP, hP⟩ := hP
  obtain ⟨CT, kT, hT⟩ := h1
  obtain ⟨c, hc, CG, kG, hG⟩ := h3
  obtain ⟨η, hη, CW, kW, hW⟩ := hW
  obtain ⟨Cb, kb, hb⟩ := hb
  obtain ⟨NL, hNL⟩ := hs_eventually_log_le
  have hδ'pos : 0 < min (min δ η) (min (1 / 64) (min c (1 / 2))) :=
    lt_min (lt_min hδ hη) (lt_min (by norm_num) (lt_min hc (by norm_num)))
  refine ⟨min (min δ η) (min (1 / 64) (min c (1 / 2))), hδ'pos,
    max Cb 0 + max CW 0 + max (max CT 0 * (2 * max CP 0 + 1)) 0 +
      2 * max (max CG 0 * (max CP 0 + 1)) 0,
    max (max (max kP kT) (max kG kW)) (max (max kb NL) 1), fun k hk => ?_⟩
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hX : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  have hG0 : (0 : ℝ) ≤ ((hsG c₀ k).card : ℝ) := Nat.cast_nonneg _
  have hU : (k : ℝ) ^ ((1 : ℝ) / 4) / 2 ≤ (hsU k : ℝ) :=
    hs_half_le_floor (Real.one_le_rpow hK (by norm_num))
  have hPk := hP k (by omega)
  have e1 := (hb k (by omega)).trans (hs_rate_mono hK hX
    ((min_le_left _ _).trans (min_le_left _ _) :
      min (min δ η) (min (1 / 64) (min c (1 / 2))) ≤ δ))
  have e2 := (hW k (by omega)).trans (hs_rate_mono hK hX
    ((min_le_left _ _).trans (min_le_right _ _) :
      min (min δ η) (min (1 / 64) (min c (1 / 2))) ≤ η))
  have e3 := ((hT k (by omega)).trans (hs_tie_rate hK hX hG0 hPk hU (hNL k (by omega)))).trans
    (hs_rate_mono hK hX ((min_le_right _ _).trans (min_le_left _ _) :
      min (min δ η) (min (1 / 64) (min c (1 / 2))) ≤ 1 / 64))
  obtain ⟨g1, g2⟩ := hG k (by omega)
  have hcle : min (min δ η) (min (1 / 64) (min c (1 / 2))) ≤ min c (1 / 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have e4 := (g1.trans (hs_gap_rate hK hX hG0 hPk)).trans (hs_rate_mono hK hX hcle)
  have e5 := (g2.trans (hs_gap_rate hK hX hG0 hPk)).trans (hs_rate_mono hK hX hcle)
  have hcard : ((hsV k).card : ℝ) ≤ (((hsC k).filter hsViolation).card : ℝ) +
      (((hsV k).filter (fun n => ¬ hsWindowed k n)).card : ℝ) +
      (((hsG c₀ k).filter (fun n => hsViolation n ∧ hsTie k n)).card : ℝ) +
      (((hsG c₀ k).filter (fun n => hsViolation n ∧ hsGapPos k n)).card : ℝ) +
      (((hsG c₀ k).filter (fun n => hsViolation n ∧ hsGapNeg k n)).card : ℝ) := by
    exact_mod_cast vset_card_le c₀ k
  rw [orientCount_eq_vset]
  set D := (k : ℝ) ^ ((1 : ℝ) / 2 + min (min δ η) (min (1 / 64) (min c (1 / 2))))
  calc ((hsV k).card : ℝ)
      ≤ max Cb 0 * (2 : ℝ) ^ k / D + max CW 0 * (2 : ℝ) ^ k / D +
        max (max CT 0 * (2 * max CP 0 + 1)) 0 * (2 : ℝ) ^ k / D +
        max (max CG 0 * (max CP 0 + 1)) 0 * (2 : ℝ) ^ k / D +
        max (max CG 0 * (max CP 0 + 1)) 0 * (2 : ℝ) ^ k / D := by linarith
    _ = (max Cb 0 + max CW 0 + max (max CT 0 * (2 * max CP 0 + 1)) 0 +
          2 * max (max CG 0 * (max CP 0 + 1)) 0) * (2 : ℝ) ^ k / D := by ring

/-- **End-to-end conditional theorem (64-step route, Hart side).** Hart's Part IV transfer
(`HartOrientTransfer`), the merger estimate (P), the tie estimate (1), the small-gap estimate
(3), the clock window and the open candidate bound at rate `k^(-(1/2+δ))` together give both
open steps. NOT a proof of Collatz: every hypothesis is an unrefereed paper input or open. -/
theorem collatz_of_hart_side_inputs (hT : HartOrientTransfer) {c₀ δ : ℝ} (hδ : 0 < δ)
    (hP : MergerInput64 c₀) (h1 : TieInput64 c₀) (h3 : SmallGapInput64 c₀)
    (hW : WindowInput64) (hb : CandidateBound64 δ) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨δ', hδ', C, k₀, h⟩ := orient_bound_of_hart_side_inputs hδ hP h1 h3 hW hb
  exact collatz_of_orient_x_3x2_sqrt_saving hT δ' hδ' C k₀ h

/-- The same with the open target in the brief's form `b_k = O(k^(-1) + k^(-5/6) log k)`. -/
theorem collatz_of_hart_side_inputs_brief (hT : HartOrientTransfer) {c₀ : ℝ}
    (hP : MergerInput64 c₀) (h1 : TieInput64 c₀) (h3 : SmallGapInput64 c₀)
    (hW : WindowInput64) (hb : CandidateBoundBrief64) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  collatz_of_hart_side_inputs hT (by norm_num) hP h1 h3 hW (candidateBound64_of_brief hb)

#print axioms vset_card_le
#print axioms signGuard_missedMerger
#print axioms orient_bound_of_hart_side_inputs
#print axioms collatz_of_hart_side_inputs
#print axioms collatz_of_hart_side_inputs_brief

end CollatzConjecture.HartSide64
