import Mathlib

/-! # Finite Chernoff / Azuma bounds on binary words, by exp-moment induction

Leaf of the upper-arm equidistribution proof (n-da854fcc76) and of the barrier
(Chernoff) step of the row-zero budget, on the way to the 1/1000 share of
`StepOn Residual4` and `noDivergentOrbit`. Everything is finite counting over
`w : Fin n → Bool` (uniform measure); no measure theory.

An increment process is `X : Fin n → (Fin n → Bool) → ℝ` where `X j w` depends only on
the prefix `w 0, …, w j` (hypothesis `hadapt`). "Conditional" statements are about the
two one-letter extensions `Function.update w j false`, `Function.update w j true`.

* `sum_exp_le`: the exp-moment induction. If `exp (Y j w₀) + exp (Y j w₁) ≤ 2 a j` for the
  two extensions at every step, then `∑_w exp (∑_j Y j w) ≤ 2^n ∏_j a j`.
* `azuma_count`: `|X j| ≤ c j` and conditional mean `≤ 0` give
  `#{w : t ≤ ∑_j X j w} ≤ 2^n · exp (-t²/(2 ∑_j c_j²))` for `t ≥ 0`.
* `chernoff_endpoint`: exp-moment condition with factors `a j` gives
  `#{w : t ≤ ∑_j X j w} ≤ 2^n · ∏_j a j · exp (-θ t)`.
* `chernoff_maximal`: supermartingale condition `E[exp (θ X_j) | past] ≤ 1` gives
  `#{w : ∃ m ≤ n, level ≤ S_m w} ≤ 2^n · exp (-θ · level)` (walk ever crosses `level`).
* `chernoff_iid`: letter-wise steps `f (w j)`:
  `#{w : t ≤ ∑_j f (w j)} ≤ 2^n · ((exp (θ f false) + exp (θ f true))/2)^n · exp (-θ t)`. -/

namespace CollatzConjecture.FiniteWordChernoff

open Finset Function

/-- Pairing a word with its flip at `J`. -/
theorem two_mul_sum_eq {n : ℕ} (J : Fin n) (F : (Fin n → Bool) → ℝ) :
    2 * ∑ w, F w = ∑ w, (F (update w J false) + F (update w J true)) := by
  have hinv : Involutive (fun w : Fin n → Bool => update w J (!w J)) := by
    intro w
    ext i
    by_cases h : i = J
    · subst h; simp
    · simp [update_of_ne h]
  have h1 : ∑ w, F (update w J (!w J)) = ∑ w, F w :=
    Equiv.sum_comp (hinv.toPerm _) F
  rw [two_mul]
  nth_rewrite 2 [← h1]
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun w _ => ?_)
  have hw : update w J (w J) = w := update_eq_self J w
  cases hb : w J
  · rw [hb] at hw; rw [← hw]; simp
  · rw [hb] at hw; rw [← hw]; simp [add_comm]

/-- Exp-moment induction over the prefix tree. -/
theorem sum_exp_le (n : ℕ) (Y : Fin n → (Fin n → Bool) → ℝ) (a : Fin n → ℝ)
    (hadapt : ∀ j w w', (∀ i, i ≤ j → w i = w' i) → Y j w = Y j w')
    (hstep : ∀ j w, Real.exp (Y j (update w j false)) + Real.exp (Y j (update w j true))
      ≤ 2 * a j) :
    ∑ w, Real.exp (∑ j, Y j w) ≤ 2 ^ n * ∏ j, a j := by
  have ha : ∀ j, 0 ≤ a j := by
    intro j
    have := hstep j (fun _ => false)
    have := Real.exp_pos (Y j (update (fun _ => false) j false))
    have := Real.exp_pos (Y j (update (fun _ => false) j true))
    linarith
  have key : ∀ m, m ≤ n →
      ∑ w, Real.exp (∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m), Y j w)
        ≤ 2 ^ n * ∏ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m), a j := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      set J : Fin n := ⟨m, by omega⟩ with hJ
      have hfil : univ.filter (fun j : Fin n => (j : ℕ) < m + 1) =
          insert J (univ.filter (fun j : Fin n => (j : ℕ) < m)) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, hJ, Fin.ext_iff]
        omega
      have hJn : J ∉ univ.filter (fun j : Fin n => (j : ℕ) < m) := by simp [hJ]
      rw [hfil, prod_insert hJn]
      set P : (Fin n → Bool) → ℝ :=
        fun w => ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m), Y j w with hP
      have hPupd : ∀ w b, P (update w J b) = P w := by
        intro w b
        refine sum_congr rfl (fun j hj => ?_)
        apply hadapt
        intro i hi
        have hj' : (j : ℕ) < m := by simpa using hj
        have hi' : (i : ℕ) ≤ j := hi
        have hJv : (J : ℕ) = m := rfl
        exact update_of_ne (Fin.ne_of_val_ne (by omega)) _ _
      have hsplit : ∀ w, Real.exp (∑ j ∈ insert J (univ.filter (fun j : Fin n => (j : ℕ) < m)),
          Y j w) = Real.exp (P w) * Real.exp (Y J w) := by
        intro w
        rw [sum_insert hJn, Real.exp_add, mul_comm]
      simp_rw [hsplit]
      have h2 : 2 * ∑ w, Real.exp (P w) * Real.exp (Y J w)
          ≤ 2 * (a J * ∑ w, Real.exp (P w)) := by
        rw [two_mul_sum_eq J, mul_sum, mul_sum]
        refine sum_le_sum (fun w _ => ?_)
        rw [hPupd, hPupd]
        have := mul_le_mul_of_nonneg_left (hstep J w) (Real.exp_pos (P w)).le
        calc _ = Real.exp (P w) * (Real.exp (Y J (update w J false))
              + Real.exp (Y J (update w J true))) := by ring
          _ ≤ Real.exp (P w) * (2 * a J) := this
          _ = _ := by ring
      have h3 := ih (by omega)
      calc ∑ w, Real.exp (P w) * Real.exp (Y J w) ≤ a J * ∑ w, Real.exp (P w) := by linarith
        _ ≤ a J * (2 ^ n * ∏ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m), a j) :=
          mul_le_mul_of_nonneg_left h3 (ha J)
        _ = _ := by ring
  have h := key n le_rfl
  have hall : univ.filter (fun j : Fin n => (j : ℕ) < n) = univ := by
    ext j; simp
  rwa [hall] at h

/-- Markov step: count of `{t ≤ Z}` times `exp (θ t)` is at most `∑ exp (θ Z)`. -/
theorem card_mul_exp_le {n : ℕ} (Z : (Fin n → Bool) → ℝ) (θ t : ℝ) (hθ : 0 ≤ θ) :
    ((univ.filter (fun w => t ≤ Z w)).card : ℝ) * Real.exp (θ * t)
      ≤ ∑ w, Real.exp (θ * Z w) := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
  calc ∑ w ∈ univ.filter (fun w => t ≤ Z w), ((1 : ℕ) : ℝ) * Real.exp (θ * t)
      ≤ ∑ w ∈ univ.filter (fun w => t ≤ Z w), Real.exp (θ * Z w) := by
        refine sum_le_sum (fun w hw => ?_)
        simp only [mem_filter, mem_univ, true_and] at hw
        rw [Nat.cast_one, one_mul]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hθ)
    _ ≤ ∑ w, Real.exp (θ * Z w) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => (Real.exp_pos _).le)

/-- One-sided Chernoff at the endpoint, from an exp-moment condition with factors `a j`. -/
theorem chernoff_endpoint (n : ℕ) (X : Fin n → (Fin n → Bool) → ℝ) (a : Fin n → ℝ)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hadapt : ∀ j w w', (∀ i, i ≤ j → w i = w' i) → X j w = X j w')
    (hstep : ∀ j w, Real.exp (θ * X j (update w j false)) +
      Real.exp (θ * X j (update w j true)) ≤ 2 * a j)
    (t : ℝ) :
    ((univ.filter (fun w => t ≤ ∑ j, X j w)).card : ℝ)
      ≤ 2 ^ n * (∏ j, a j) * Real.exp (-(θ * t)) := by
  have hY := sum_exp_le n (fun j w => θ * X j w) a
    (fun j w w' h => by simp only [hadapt j w w' h]) hstep
  have hM := card_mul_exp_le (fun w => ∑ j, X j w) θ t hθ
  simp only [mul_sum] at hM hY
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hM.trans hY

/-- Two-point Hoeffding: `p + q ≤ 0`, `|p|, |q| ≤ c`, `λ ≥ 0` give
`exp (λ p) + exp (λ q) ≤ 2 exp (λ² c² / 2)`. -/
theorem two_point_hoeffding (p q c l : ℝ) (hl : 0 ≤ l) (hpq : p + q ≤ 0)
    (_hp : |p| ≤ c) (hq : |q| ≤ c) :
    Real.exp (l * p) + Real.exp (l * q) ≤ 2 * Real.exp (l ^ 2 * c ^ 2 / 2) := by
  have h1 : Real.exp (l * p) ≤ Real.exp (-(l * q)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (l * q) + Real.exp (-(l * q)) = 2 * Real.cosh (l * q) := by
    rw [Real.cosh_eq]; ring
  have h3 := Real.cosh_le_exp_half_sq (l * q)
  have h4 : (l * q) ^ 2 / 2 ≤ l ^ 2 * c ^ 2 / 2 := by
    have : q ^ 2 ≤ c ^ 2 := by
      have hc : 0 ≤ c := (abs_nonneg q).trans hq
      rw [← sq_abs q]
      exact pow_le_pow_left₀ (abs_nonneg q) hq 2
    nlinarith [sq_nonneg l]
  have h5 := Real.exp_le_exp.mpr h4
  linarith

/-- Finite Azuma–Hoeffding on binary words (uniform counting). -/
theorem azuma_count (n : ℕ) (X : Fin n → (Fin n → Bool) → ℝ) (c : Fin n → ℝ)
    (hadapt : ∀ j w w', (∀ i, i ≤ j → w i = w' i) → X j w = X j w')
    (hbound : ∀ j w, |X j w| ≤ c j)
    (hmean : ∀ j w, X j (update w j false) + X j (update w j true) ≤ 0)
    (t : ℝ) (ht : 0 ≤ t) :
    ((univ.filter (fun w => t ≤ ∑ j, X j w)).card : ℝ)
      ≤ 2 ^ n * Real.exp (-t ^ 2 / (2 * ∑ j, c j ^ 2)) := by
  set C := ∑ j, c j ^ 2 with hC
  have hC0 : 0 ≤ C := sum_nonneg (fun j _ => sq_nonneg _)
  rcases hC0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, div_zero, Real.exp_zero, mul_one]
    have := card_filter_le (univ : Finset (Fin n → Bool)) (fun w => t ≤ ∑ j, X j w)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  · set l := t / C with hl
    have hl0 : 0 ≤ l := div_nonneg ht hpos.le
    have h := chernoff_endpoint n X (fun j => Real.exp (l ^ 2 * c j ^ 2 / 2)) l hl0 hadapt
      (fun j w => two_point_hoeffding _ _ _ l hl0 (hmean j w) (hbound j _) (hbound j _)) t
    rw [← Real.exp_sum, mul_assoc, ← Real.exp_add] at h
    convert h using 3
    rw [← sum_div, ← mul_sum, ← hC, hl]
    field_simp
    ring

/-- Maximal one-sided Chernoff (Ville on a finite tree): if `E[exp (θ X_j) | past] ≤ 1`,
then the walk `S_m = ∑_{j<m} X_j` ever reaches `level` on at most `2^n exp(-θ level)` words. -/
theorem chernoff_maximal (n : ℕ) (X : Fin n → (Fin n → Bool) → ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hadapt : ∀ j w w', (∀ i, i ≤ j → w i = w' i) → X j w = X j w')
    (hstep : ∀ j w, Real.exp (θ * X j (update w j false)) +
      Real.exp (θ * X j (update w j true)) ≤ 2)
    (level : ℝ) :
    ((univ.filter (fun w => ∃ m ≤ n,
        level ≤ ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m), X j w)).card : ℝ)
      ≤ 2 ^ n * Real.exp (-(θ * level)) := by
  classical
  set S : ℕ → (Fin n → Bool) → ℝ :=
    fun m w => ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m), X j w with hS
  -- `S k` depends only on letters `< k`
  have hSdep : ∀ k w w', (∀ i : Fin n, (i : ℕ) < k → w i = w' i) → S k w = S k w' := by
    intro k w w' h
    refine sum_congr rfl (fun j hj => ?_)
    simp only [mem_filter, mem_univ, true_and] at hj
    exact hadapt j w w' (fun i hi => h i (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hi) hj))
  let alive : Fin n → (Fin n → Bool) → Prop := fun j w => ∀ k ≤ (j : ℕ), S k w < level
  have halive : ∀ (j : Fin n) w w', (∀ i : Fin n, (i : ℕ) < j → w i = w' i) → (alive j w ↔ alive j w') := by
    intro j w w' h
    have : ∀ k ≤ (j : ℕ), S k w = S k w' := fun k hk =>
      hSdep k w w' (fun i hi => h i (by omega))
    simp only [alive]
    constructor
    · intro hw k hk; rw [← this k hk]; exact hw k hk
    · intro hw k hk; rw [this k hk]; exact hw k hk
  let Y : Fin n → (Fin n → Bool) → ℝ := fun j w => if alive j w then θ * X j w else 0
  have hYadapt : ∀ j w w', (∀ i, i ≤ j → w i = w' i) → Y j w = Y j w' := by
    intro j w w' h
    have h1 := halive j w w' (fun i hi => h i (Fin.le_iff_val_le_val.mpr hi.le))
    have h2 := hadapt j w w' h
    simp only [Y]
    by_cases ha : alive j w
    · rw [if_pos ha, if_pos (h1.mp ha), h2]
    · rw [if_neg ha, if_neg (fun h' => ha (h1.mpr h'))]
  have hYstep : ∀ j w, Real.exp (Y j (update w j false)) + Real.exp (Y j (update w j true))
      ≤ 2 * (fun _ => (1 : ℝ)) j := by
    intro j w
    have hb : ∀ b, (alive j (update w j b) ↔ alive j w) := fun b =>
      halive j (update w j b) w (fun i hi => update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hi)) b w)
    simp only [Y, mul_one]
    by_cases hw : alive j w
    · rw [if_pos ((hb false).mpr hw), if_pos ((hb true).mpr hw)]
      exact hstep j w
    · rw [if_neg (fun h => hw ((hb false).mp h)), if_neg (fun h => hw ((hb true).mp h))]
      norm_num
  have hsum := sum_exp_le n Y (fun _ => 1) hYadapt hYstep
  simp only [prod_const_one, mul_one] at hsum
  -- on the event, `∑_j Y j w = θ S_{m₀} w ≥ θ level`
  have hev : ∀ w, (∃ m ≤ n, level ≤ S m w) → θ * level ≤ ∑ j, Y j w := by
    intro w hw
    have hex : ∃ m, m ≤ n ∧ level ≤ S m w := by
      obtain ⟨m, hm, h⟩ := hw; exact ⟨m, hm, h⟩
    set m0 := Nat.find hex with hm0
    have hspec := Nat.find_spec hex
    have hal : ∀ j : Fin n, alive j w ↔ (j : ℕ) < m0 := by
      intro j
      constructor
      · intro ha
        by_contra hlt
        push_neg at hlt
        have := ha m0 hlt
        linarith [hspec.2]
      · intro hlt k hk
        have hmin := Nat.find_min hex (show k < m0 by omega)
        push_neg at hmin
        exact hmin (by have := j.2; omega)
    have : ∑ j, Y j w = θ * S m0 w := by
      simp only [Y, hS, mul_sum, sum_filter]
      refine sum_congr rfl (fun j _ => ?_)
      by_cases h : (j : ℕ) < m0
      · rw [if_pos ((hal j).mpr h), if_pos h]
      · rw [if_neg (fun h' => h ((hal j).mp h')), if_neg h, mul_zero]
    rw [this]
    exact mul_le_mul_of_nonneg_left hspec.2 hθ
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
  calc ∑ w ∈ univ.filter (fun w => ∃ m ≤ n, level ≤ S m w), ((1 : ℕ) : ℝ) * Real.exp (θ * level)
      ≤ ∑ w ∈ univ.filter (fun w => ∃ m ≤ n, level ≤ S m w), Real.exp (∑ j, Y j w) := by
        refine sum_le_sum (fun w hw => ?_)
        simp only [mem_filter, mem_univ, true_and] at hw
        rw [Nat.cast_one, one_mul]
        exact Real.exp_le_exp.mpr (hev w hw)
    _ ≤ ∑ w, Real.exp (∑ j, Y j w) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => (Real.exp_pos _).le)
    _ ≤ 2 ^ n := hsum

/-- I.i.d. letter steps: `#{w : t ≤ ∑_j f (w j)} ≤ 2^n ρ^n exp(-θ t)` with
`ρ = (exp (θ f false) + exp (θ f true))/2`. -/
theorem chernoff_iid (n : ℕ) (f : Bool → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (t : ℝ) :
    ((univ.filter (fun w : Fin n → Bool => t ≤ ∑ j, f (w j))).card : ℝ)
      ≤ 2 ^ n * ((Real.exp (θ * f false) + Real.exp (θ * f true)) / 2) ^ n
          * Real.exp (-(θ * t)) := by
  have h := chernoff_endpoint n (fun j w => f (w j))
    (fun _ => (Real.exp (θ * f false) + Real.exp (θ * f true)) / 2) θ hθ
    (fun j w w' h => by simp only [h j le_rfl])
    (fun j w => by simp <;> linarith) t
  simpa [prod_const, card_univ, Fintype.card_fin, div_pow] using h

#print axioms sum_exp_le
#print axioms azuma_count
#print axioms chernoff_endpoint
#print axioms chernoff_maximal
#print axioms chernoff_iid

end CollatzConjecture.FiniteWordChernoff
