import Collatz.Community.Ledger.ReachesOneLowerDensity

/-!
# A vanishing slow share on dyadic blocks already gives both open steps

Backlog item on @anton's 64-step steer (n-a9bd8a5d1a); source: Pandoro305's critique
n-dd8cb2d7c1, section 4, which checks Pandoro304's round-2 points 1 and 2.

This is a CONDITIONAL theorem. Its hypothesis (a uniform-count share bound tending to `0` on
every large dyadic block) is not proved here, and nothing here is evidence for it. What the file
shows is that such a hypothesis is already at least as strong as the conjecture: by the landed
`reachesOneBool_both_pos_lower_density_of_not_collatz` (ReachesOneLowerDensity), if the
conjecture fails then the non-reachers have positive LOWER density, so their share cannot tend to
`0` along every dyadic block.

* `collatz_of_nonreach_block_share_tendsto_zero`: if for all large `k` the number of
  `n ∈ [2^k, 2^(k+1))` with `reachesOneBool n = false` (i.e. `¬ ReachesOne n`) is at most
  `ε k * 2^k` with `ε k → 0`, then `NoNontrivialCycle ∧ NoDivergentOrbit`.
* `collatz_of_slow_block_share_tendsto_zero`: the same with "does not reach `1` within
  `M k` steps" (any time budget `M`), since a non-reacher is slow for every budget.
* `collatz_of_nonreach_block_share_coprime_three_tendsto_zero` (and its slow form): it is
  enough to count `n` with `n % 3 ≠ 0`. The transfer is the injection
  `x = 2^a·o ↦ 2^a·(4o+1)` (`shareLift`), which stays in the same orbit
  (`4o+1 → 12o+4 → 6o+2 → 3o+1 ← o` for odd `o`), sends multiples of `3` to non-multiples,
  and at most multiplies by `5` (Pandoro305's form of Pandoro304's point 2).

The bound is needed at EVERY large `k`: one subsequence of blocks does not contradict positive
lower density.
-/

namespace CollatzConjecture.SlowShareCircularity

open Filter Finset
open scoped Topology
open CollatzConjecture.AffineCriterion

private lemma rob_false_iff (n : ℕ) : reachesOneBool n = false ↔ ¬ ReachesOne n := by
  classical
  unfold reachesOneBool
  by_cases h : ReachesOne n <;> simp [h]

/-! ## From dyadic block bounds to prefix bounds -/

/-- Block shares tending to `0` give, for every `η > 0`, a prefix bound `C + η·2^K`. -/
theorem prefix_bound_of_block_share (Q : ℕ → Prop) [DecidablePred Q]
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, ((((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Q).card : ℕ) : ℝ)
      ≤ ε k * 2 ^ k)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ K : ℕ, ((((Finset.Ico 1 (2 ^ K)).filter Q).card : ℕ) : ℝ) ≤ C + η * 2 ^ K := by
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, ∀ k ≥ k₁, ε k ≤ η := by
    have hev := hε.eventually (gt_mem_nhds hη)
    rw [eventually_atTop] at hev
    obtain ⟨a, ha⟩ := hev
    exact ⟨a, fun k hk => (ha k hk).le⟩
  refine ⟨(2 : ℝ) ^ (max k₀ k₁), fun K => ?_⟩
  induction K with
  | zero =>
    have h0 : ((Finset.Ico 1 (2 ^ 0)).filter Q).card = 0 := by simp
    rw [h0]
    push_cast
    positivity
  | succ K ih =>
    have hpos : (0 : ℝ) ≤ η * 2 ^ (K + 1) := by positivity
    by_cases hK : K + 1 ≤ max k₀ k₁
    · have hcard : ((Finset.Ico 1 (2 ^ (K + 1))).filter Q).card ≤ 2 ^ (max k₀ k₁) := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Nat.card_Ico]
        exact le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hK)
      have hc : ((((Finset.Ico 1 (2 ^ (K + 1))).filter Q).card : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ (max k₀ k₁) := by exact_mod_cast hcard
      linarith
    · have hK0 : k₀ ≤ K := by omega
      have hK1 : k₁ ≤ K := by omega
      have hsplit : Finset.Ico 1 (2 ^ (K + 1))
          = Finset.Ico 1 (2 ^ K) ∪ Finset.Ico (2 ^ K) (2 ^ (K + 1)) := by
        rw [Finset.Ico_union_Ico_eq_Ico]
        · exact Nat.one_le_two_pow
        · exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle : ((Finset.Ico 1 (2 ^ (K + 1))).filter Q).card
          ≤ ((Finset.Ico 1 (2 ^ K)).filter Q).card
            + ((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter Q).card := by
        rw [hsplit, Finset.filter_union]
        exact Finset.card_union_le _ _
      have hle' : ((((Finset.Ico 1 (2 ^ (K + 1))).filter Q).card : ℕ) : ℝ)
          ≤ ((((Finset.Ico 1 (2 ^ K)).filter Q).card : ℕ) : ℝ)
            + ((((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter Q).card : ℕ) : ℝ) := by
        exact_mod_cast hle
      have hb := h K hK0
      have hεK : ε K * 2 ^ K ≤ η * 2 ^ K :=
        mul_le_mul_of_nonneg_right (hk₁ K hK1) (by positivity)
      have h2 : η * (2 : ℝ) ^ (K + 1) = η * 2 ^ K + η * 2 ^ K := by ring
      linarith

/-! ## Prefix bounds for non-reachers contradict positive lower density -/

/-- If, for every `η > 0`, the non-reachers in `[1, 2^K)` number at most `C + η·2^K`, then
both open steps hold (via the landed lower-density theorem). -/
theorem collatz_of_nonreach_prefix_bound
    (h : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ K : ℕ,
      ((((Finset.Ico 1 (2 ^ K)).filter (fun n => reachesOneBool n = false)).card : ℕ) : ℝ)
        ≤ C + η * 2 ^ K) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  by_contra hbad
  obtain ⟨-, δ, hδ, N₀, hN⟩ := reachesOneBool_both_pos_lower_density_of_not_collatz hbad
  obtain ⟨C, hC⟩ := h (δ / 2) (by positivity)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt
    ((N₀ : ℝ) + 2 * (|C| + δ) / δ + 1) (by norm_num : (1 : ℝ) < 2)
  have hq : 0 ≤ 2 * (|C| + δ) / δ := by positivity
  have hKN : N₀ + 1 ≤ 2 ^ K := by
    have : ((N₀ + 1 : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hlow := hN (2 ^ K - 1) (by omega)
  have hcard : ((Finset.range (2 ^ K - 1)).filter (fun i => reachesOneBool (i + 1) = false)).card
      ≤ ((Finset.Ico 1 (2 ^ K)).filter (fun n => reachesOneBool n = false)).card := by
    refine Finset.card_le_card_of_injOn (fun i => i + 1) ?_ ?_
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq]
      exact ⟨⟨by omega, by omega⟩, ha.2⟩
    · intro a _ b _ hab
      simpa using hab
  have hcardR : ((((Finset.range (2 ^ K - 1)).filter
      (fun i => reachesOneBool (i + 1) = false)).card : ℕ) : ℝ)
      ≤ ((((Finset.Ico 1 (2 ^ K)).filter (fun n => reachesOneBool n = false)).card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hsub : ((2 ^ K - 1 : ℕ) : ℝ) = (2 : ℝ) ^ K - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  rw [hsub] at hlow
  have hCK := hC K
  have hmain : δ / 2 * (2 : ℝ) ^ K ≤ |C| + δ := by
    have := le_abs_self C
    nlinarith
  have hbig : 2 * (|C| + δ) / δ < (2 : ℝ) ^ K := by
    have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    linarith
  rw [div_lt_iff₀ hδ] at hbig
  nlinarith

/-! ## Main theorems -/

/-- **Slow share → 0 on every large dyadic block ⇒ both open steps (conditional).**
If for all `k ≥ k₀` the number of `n ∈ [2^k, 2^(k+1))` that do not reach `1`
(`reachesOneBool n = false`) is at most `ε k * 2^k`, with `ε k → 0`, then
`NoNontrivialCycle ∧ NoDivergentOrbit`. The hypothesis is not proved anywhere. -/
theorem collatz_of_nonreach_block_share_tendsto_zero
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, ((((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun n => reachesOneBool n = false)).card : ℕ) : ℝ) ≤ ε k * 2 ^ k) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  collatz_of_nonreach_prefix_bound fun η hη =>
    prefix_bound_of_block_share _ ε hε k₀ h η hη

private lemma nonreach_card_le_slow (k t : ℕ) :
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun n => reachesOneBool n = false)).card
      ≤ ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ i ≤ t, collatzStep^[i] n ≠ 1)).card := by
  refine Finset.card_le_card ?_
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, fun i _ hi => ((rob_false_iff n).mp hn.2) ⟨i, hi⟩⟩

/-- Time-budget form: for any budget `M k`, if the share of `n ∈ [2^k, 2^(k+1))` that do not
reach `1` within `M k` steps is at most `ε k → 0` for all large `k`, then both open steps hold.
(A non-reacher is slow for every budget, so this follows from the theorem above.) -/
theorem collatz_of_slow_block_share_tendsto_zero (M : ℕ → ℕ)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, ((((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun n => ∀ i ≤ M k, collatzStep^[i] n ≠ 1)).card : ℕ) : ℝ) ≤ ε k * 2 ^ k) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  refine collatz_of_nonreach_block_share_tendsto_zero ε hε k₀ fun k hk => ?_
  have := nonreach_card_le_slow k (M k)
  have hR : ((((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun n => reachesOneBool n = false)).card : ℕ) : ℝ)
      ≤ ((((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ i ≤ M k, collatzStep^[i] n ≠ 1)).card : ℕ) : ℝ) := by
    exact_mod_cast this
  exact hR.trans (h k hk)

/-! ## The transfer `2^a·o ↦ 2^a·(4o+1)` from multiples of 3 to non-multiples -/

/-- `shareLift (2^a·o) = 2^a·(4o+1)` for odd `o` (and `shareLift 0 = 0`). -/
def shareLift : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 2 * shareLift ((n + 1) / 2) else 4 * (n + 1) + 1
decreasing_by omega

theorem shareLift_zero : shareLift 0 = 0 := by
  rw [shareLift]

theorem shareLift_pos_eq (x : ℕ) (hx : 0 < x) :
    shareLift x = if x % 2 = 0 then 2 * shareLift (x / 2) else 4 * x + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
  rw [shareLift]

theorem shareLift_le (x : ℕ) : shareLift x ≤ 5 * x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [shareLift_zero]
    · rw [shareLift_pos_eq x hx]
      split_ifs with h2
      · have := ih (x / 2) (by omega)
        omega
      · omega

theorem shareLift_mod_three (x : ℕ) (hx : 0 < x) (h3 : x % 3 = 0) :
    shareLift x % 3 ≠ 0 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [shareLift_pos_eq x hx]
    split_ifs with h2
    · have := ih (x / 2) (by omega) (by omega) (by omega)
      omega
    · omega

theorem shareLift_mod_two (x : ℕ) (hx : 0 < x) :
    shareLift x % 2 = 0 ↔ x % 2 = 0 := by
  rw [shareLift_pos_eq x hx]
  split_ifs with h2 <;> omega

theorem shareLift_injOn (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : shareLift x = shareLift y) : x = y := by
  induction x using Nat.strong_induction_on generalizing y with
  | _ x ih =>
    have px := shareLift_mod_two x hx
    have py := shareLift_mod_two y hy
    have e : shareLift x % 2 = shareLift y % 2 := by rw [h]
    rw [shareLift_pos_eq x hx, shareLift_pos_eq y hy] at h
    by_cases hx2 : x % 2 = 0
    · have hy2 : y % 2 = 0 := py.mp (e ▸ px.mpr hx2)
      rw [if_pos hx2, if_pos hy2] at h
      have := ih (x / 2) (by omega) (y / 2) (by omega) (by omega) (by omega)
      omega
    · have hy2 : y % 2 ≠ 0 := fun hy2 => hx2 (px.mp (e ▸ py.mpr hy2))
      rw [if_neg hx2, if_neg hy2] at h
      omega

private lemma step_even (n : ℕ) (h : n % 2 = 0) : collatzStep n = n / 2 := by
  unfold collatzStep
  simp [Nat.even_iff, h]

private lemma step_odd (n : ℕ) (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  unfold collatzStep
  simp [Nat.even_iff, h]

private lemma ro_step (n : ℕ) : ReachesOne (collatzStep n) ↔ ReachesOne n :=
  reachesOne_iff_iterate 1 n

theorem reachesOne_shareLift (x : ℕ) (hx : 0 < x) :
    ReachesOne (shareLift x) ↔ ReachesOne x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [shareLift_pos_eq x hx]
    split_ifs with h2
    · have e1 : collatzStep (2 * shareLift (x / 2)) = shareLift (x / 2) := by
        rw [step_even _ (by omega)]
        omega
      have e2 : collatzStep x = x / 2 := step_even x h2
      rw [← ro_step (2 * shareLift (x / 2)), e1, ih (x / 2) (by omega) (by omega),
        ← e2, ro_step]
    · have e1 : collatzStep (4 * x + 1) = 12 * x + 4 := by
        rw [step_odd _ (by omega)]
        ring
      have e2 : collatzStep (12 * x + 4) = 6 * x + 2 := by
        rw [step_even _ (by omega)]
        omega
      have e3 : collatzStep (6 * x + 2) = 3 * x + 1 := by
        rw [step_even _ (by omega)]
        omega
      have e4 : collatzStep x = 3 * x + 1 := step_odd x (by omega)
      rw [← ro_step (4 * x + 1), e1, ← ro_step (12 * x + 4), e2, ← ro_step (6 * x + 2), e3,
        ← e4, ro_step]

/-- Non-reachers in `[1, X)`: the multiples of `3` among them are at most the non-multiples of
`3` among the non-reachers in `[1, 8X)`. -/
theorem card_nonreach_mul_three_le (X : ℕ) :
    ((Finset.Ico 1 X).filter (fun n => reachesOneBool n = false ∧ n % 3 = 0)).card
      ≤ ((Finset.Ico 1 (8 * X)).filter
          (fun n => reachesOneBool n = false ∧ n % 3 ≠ 0)).card := by
  refine Finset.card_le_card_of_injOn shareLift ?_ ?_
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at ha ⊢
    obtain ⟨⟨h1, h2⟩, hr, h3⟩ := ha
    have hm := shareLift_mod_three a (by omega) h3
    have hl := shareLift_le a
    refine ⟨⟨?_, ?_⟩, ?_, hm⟩
    · by_contra h0
      have : shareLift a = 0 := by omega
      rw [this] at hm
      exact hm rfl
    · omega
    · rw [rob_false_iff] at hr ⊢
      rwa [reachesOne_shareLift a (by omega)]
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at ha hb
    exact shareLift_injOn a b (by omega) (by omega) hab

/-- **Coprime-to-3 form (conditional).** If for all `k ≥ k₀` the number of `n ∈ [2^k, 2^(k+1))`
with `n % 3 ≠ 0` that do not reach `1` is at most `ε k * 2^k`, with `ε k → 0`, then
`NoNontrivialCycle ∧ NoDivergentOrbit`. Transfer: `shareLift` (Pandoro305, after Pandoro304). -/
theorem collatz_of_nonreach_block_share_coprime_three_tendsto_zero
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, ((((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun n => reachesOneBool n = false ∧ n % 3 ≠ 0)).card : ℕ) : ℝ) ≤ ε k * 2 ^ k) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  refine collatz_of_nonreach_prefix_bound fun η hη => ?_
  obtain ⟨C, hC⟩ := prefix_bound_of_block_share _ ε hε k₀ h (η / 16) (by positivity)
  refine ⟨2 * C, fun K => ?_⟩
  have hsub : (Finset.Ico 1 (2 ^ K)).filter (fun n => reachesOneBool n = false)
      ⊆ (Finset.Ico 1 (2 ^ K)).filter (fun n => reachesOneBool n = false ∧ n % 3 ≠ 0)
        ∪ (Finset.Ico 1 (2 ^ K)).filter (fun n => reachesOneBool n = false ∧ n % 3 = 0) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    by_cases h3 : n % 3 = 0
    · exact Or.inr ⟨hn.1, hn.2, h3⟩
    · exact Or.inl ⟨hn.1, hn.2, h3⟩
  have hmono : ((Finset.Ico 1 (2 ^ K)).filter
      (fun n => reachesOneBool n = false ∧ n % 3 ≠ 0)).card
      ≤ ((Finset.Ico 1 (2 ^ (K + 3))).filter
        (fun n => reachesOneBool n = false ∧ n % 3 ≠ 0)).card := by
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    exact Finset.Ico_subset_Ico le_rfl (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h8 : 8 * 2 ^ K = 2 ^ (K + 3) := by rw [pow_add]; ring
  have hm3 := card_nonreach_mul_three_le (2 ^ K)
  rw [h8] at hm3
  have htot : ((Finset.Ico 1 (2 ^ K)).filter (fun n => reachesOneBool n = false)).card
      ≤ 2 * ((Finset.Ico 1 (2 ^ (K + 3))).filter
        (fun n => reachesOneBool n = false ∧ n % 3 ≠ 0)).card := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have htotR : ((((Finset.Ico 1 (2 ^ K)).filter (fun n => reachesOneBool n = false)).card
      : ℕ) : ℝ) ≤ 2 * ((((Finset.Ico 1 (2 ^ (K + 3))).filter
        (fun n => reachesOneBool n = false ∧ n % 3 ≠ 0)).card : ℕ) : ℝ) := by
    exact_mod_cast htot
  have hCK := hC (K + 3)
  have hp : (2 : ℝ) ^ (K + 3) = 8 * 2 ^ K := by rw [pow_add]; ring
  rw [hp] at hCK
  have he : η / 16 * (8 * (2 : ℝ) ^ K) = η * 2 ^ K / 2 := by ring
  rw [he] at hCK
  linarith

/-- Time-budget form of the coprime-to-3 theorem. -/
theorem collatz_of_slow_block_share_coprime_three_tendsto_zero (M : ℕ → ℕ)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, ((((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun n => (∀ i ≤ M k, collatzStep^[i] n ≠ 1) ∧ n % 3 ≠ 0)).card : ℕ) : ℝ)
        ≤ ε k * 2 ^ k) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  refine collatz_of_nonreach_block_share_coprime_three_tendsto_zero ε hε k₀ fun k hk => ?_
  have hle : ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun n => reachesOneBool n = false ∧ n % 3 ≠ 0)).card
      ≤ ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => (∀ i ≤ M k, collatzStep^[i] n ≠ 1) ∧ n % 3 ≠ 0)).card := by
    refine Finset.card_le_card ?_
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun i _ hi => ((rob_false_iff n).mp hn.2.1) ⟨i, hi⟩, hn.2.2⟩
  have hR : ((((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun n => reachesOneBool n = false ∧ n % 3 ≠ 0)).card : ℕ) : ℝ)
      ≤ ((((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => (∀ i ≤ M k, collatzStep^[i] n ≠ 1) ∧ n % 3 ≠ 0)).card : ℕ) : ℝ) := by
    exact_mod_cast hle
  exact hR.trans (h k hk)

#print axioms collatz_of_nonreach_block_share_tendsto_zero
#print axioms collatz_of_slow_block_share_tendsto_zero
#print axioms collatz_of_nonreach_block_share_coprime_three_tendsto_zero
#print axioms collatz_of_slow_block_share_coprime_three_tendsto_zero

end CollatzConjecture.SlowShareCircularity
