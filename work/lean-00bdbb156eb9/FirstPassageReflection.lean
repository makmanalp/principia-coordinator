import Mathlib

/-!
# Reflection asymptotic for first-passage survival of the simple walk

For `i : ℤ` and `j : ℕ`, `surv i j` counts the `±1` paths `w : Fin j → Bool` started at `i`
whose partial sums stay positive at every time `t ≤ j`. We prove, for every `i : ℕ`,

  `(∑_{j<M} surv i j / 2^j) / √M → 2 · i · √(2/π)`,

which for `i = 4` and `i = 1` are the hypotheses `hf` and `hg` of
`TriplingPostCenterConvolution.embedded_constant_of_reflection` (Lean part lean-00bdbb156eb9).

Route (no uniform Stirling estimate and no Cesàro lemma needed):
* `surv_succ`: `surv i (j+1) = surv (i+1) j + surv (i-1) j` for `0 < i` (first step).
* `surv_eq_Hb`: the reflection formula `surv i j = ∑_k [−i < 2k − j ≤ i] C(j,k)` for `0 ≤ i`,
  by induction on `j` (Pascal plus an interval-indicator identity).
* For `i = 1`: `A 1 (2N) = (4N+1) u_N − 1` and `A 1 (2N+1) = (4N+2) u_N − 1`, where
  `u_N = C(2N,N)/4^N`, and `u_N √N = s(2N)/s(N)² → 1/√π` (Mathlib's Stirling).
* All other `i` by induction from `A (i+1) M = 2 A i (M+1) − 2 − A (i−1) M`.
-/

namespace CollatzConjecture.FirstPassageReflection

open Filter Topology Finset

/-- The step `±1` of a Boolean letter. -/
def stepZ (b : Bool) : ℤ := if b then 1 else -1

/-- Sum of the first `t` steps of `w`. -/
def partialSum {j : ℕ} (w : Fin j → Bool) (t : ℕ) : ℤ :=
  ∑ u : Fin j, if (u : ℕ) < t then stepZ (w u) else 0

/-- Paths of length `j` from `i` that stay positive at all times `t ≤ j`. -/
def survivors (i : ℤ) (j : ℕ) : Finset (Fin j → Bool) :=
  univ.filter (fun w => ∀ t ≤ j, 0 < i + partialSum w t)

/-- `N_i(j)`. -/
def surv (i : ℤ) (j : ℕ) : ℕ := (survivors i j).card

theorem partialSum_zero {j : ℕ} (w : Fin j → Bool) : partialSum w 0 = 0 := by
  simp [partialSum]

theorem partialSum_cons {j : ℕ} (b : Bool) (w : Fin j → Bool) (t : ℕ) :
    partialSum (Fin.cons b w : Fin (j + 1) → Bool) (t + 1) = stepZ b + partialSum w t := by
  unfold partialSum
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ, Fin.val_succ]

theorem cond_cons {j : ℕ} (i : ℤ) (b : Bool) (w : Fin j → Bool) :
    (∀ t ≤ j + 1, 0 < i + partialSum (Fin.cons b w : Fin (j + 1) → Bool) t) ↔
      (0 < i ∧ ∀ t ≤ j, 0 < (i + stepZ b) + partialSum w t) := by
  constructor
  · intro h
    refine ⟨by simpa [partialSum_zero] using h 0 (Nat.zero_le _), fun t ht => ?_⟩
    have := h (t + 1) (by omega)
    rw [partialSum_cons] at this
    linarith
  · rintro ⟨h0, h⟩ t ht
    rcases t with _ | t
    · simpa [partialSum_zero] using h0
    · rw [partialSum_cons]
      have := h t (by omega)
      linarith

theorem surv_nonpos (i : ℤ) (hi : i ≤ 0) (j : ℕ) : surv i j = 0 := by
  unfold surv survivors
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ h
  have := h 0 (Nat.zero_le _)
  rw [partialSum_zero] at this
  omega

theorem surv_zero (i : ℤ) (hi : 0 < i) : surv i 0 = 1 := by
  unfold surv survivors
  rw [Finset.filter_true_of_mem]
  · simp
  · intro w _ t ht
    have : t = 0 := by omega
    subst this
    rw [partialSum_zero]
    omega

theorem surv_succ (i : ℤ) (hi : 0 < i) (j : ℕ) :
    surv i (j + 1) = surv (i + 1) j + surv (i - 1) j := by
  unfold surv
  rw [← Finset.card_filter_add_card_filter_not
    (s := survivors i (j + 1)) (fun w : Fin (j + 1) → Bool => w 0 = true)]
  congr 1
  · have hset : (survivors i (j + 1)).filter (fun w => w 0 = true) =
        (survivors (i + 1) j).map ⟨(Fin.cons (α := fun _ : Fin (j + 1) => Bool) true : (Fin j → Bool) → Fin (j + 1) → Bool),
          Fin.cons_right_injective (α := fun _ : Fin (j + 1) => Bool) true⟩ := by
      ext w
      simp only [survivors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h, h0⟩
        have e : (Fin.cons true (Fin.tail w) : Fin (j + 1) → Bool) = w := by
          rw [← h0, Fin.cons_self_tail]
        refine ⟨Fin.tail w, ?_, e⟩
        have h' := (cond_cons i true (Fin.tail w)).1 (by rw [e]; exact h)
        simpa [stepZ] using h'.2
      · rintro ⟨a, ha, rfl⟩
        exact ⟨(cond_cons i true a).2 ⟨hi, by simpa [stepZ] using ha⟩, rfl⟩
    rw [hset, Finset.card_map]
  · have hset : (survivors i (j + 1)).filter (fun w => ¬ w 0 = true) =
        (survivors (i - 1) j).map ⟨(Fin.cons (α := fun _ : Fin (j + 1) => Bool) false : (Fin j → Bool) → Fin (j + 1) → Bool),
          Fin.cons_right_injective (α := fun _ : Fin (j + 1) => Bool) false⟩ := by
      ext w
      simp only [survivors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h, h0⟩
        have h0' : w 0 = false := by simpa using h0
        have e : (Fin.cons false (Fin.tail w) : Fin (j + 1) → Bool) = w := by
          rw [← h0', Fin.cons_self_tail]
        refine ⟨Fin.tail w, ?_, e⟩
        have h' := (cond_cons i false (Fin.tail w)).1 (by rw [e]; exact h)
        simpa [stepZ, sub_eq_add_neg] using h'.2
      · rintro ⟨a, ha, rfl⟩
        refine ⟨(cond_cons i false a).2 ⟨hi, by simpa [stepZ, sub_eq_add_neg] using ha⟩, ?_⟩
        simp
    rw [hset, Finset.card_map]

/-! ### The reflection formula -/

/-- `S φ j = ∑_k φ(2k − j) C(j,k)`: a weighted count of unconstrained paths by endpoint. -/
def S (φ : ℤ → ℕ) (j : ℕ) : ℕ := ∑ k ∈ range (j + 1), φ (2 * (k : ℤ) - j) * j.choose k

theorem S_succ (φ : ℤ → ℕ) (j : ℕ) :
    S φ (j + 1) = S (fun e => φ (e + 1)) j + S (fun e => φ (e - 1)) j := by
  simp only [S]
  have e1 : ∀ k : ℕ, φ (2 * ((k + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) * (j + 1).choose (k + 1) =
      φ (2 * (k : ℤ) - j + 1) * j.choose k +
        φ (2 * ((k + 1 : ℕ) : ℤ) - j - 1) * j.choose (k + 1) := by
    intro k
    rw [Nat.choose_succ_succ, mul_add]
    congr 3 <;> push_cast <;> ring
  have e4 : φ (2 * ((0 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) =
      φ (2 * ((0 : ℕ) : ℤ) - j - 1) := by
    congr 1; push_cast; ring
  rw [Finset.sum_range_succ', Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_add_distrib,
    e4]
  have e2 := Finset.sum_range_succ' (fun k : ℕ => φ (2 * (k : ℤ) - j - 1) * j.choose k) (j + 1)
  have e3 := Finset.sum_range_succ (fun k : ℕ => φ (2 * (k : ℤ) - j - 1) * j.choose k) (j + 1)
  simp only [Nat.choose_succ_self, mul_zero, add_zero, Nat.choose_zero_right] at e2 e3 ⊢
  omega

/-- Indicator of the interval `(a, b]`. -/
def ind (a b : ℤ) (e : ℤ) : ℕ := if a < e ∧ e ≤ b then 1 else 0

/-- Number of unconstrained paths of length `j` from `0` with endpoint in `(a, b]`. -/
def Hb (a b : ℤ) (j : ℕ) : ℕ := S (ind a b) j

theorem Hb_succ (a b : ℤ) (j : ℕ) : Hb a b (j + 1) = Hb (a - 1) (b - 1) j + Hb (a + 1) (b + 1) j := by
  unfold Hb
  rw [S_succ]
  have h1 : (fun e => ind a b (e + 1)) = ind (a - 1) (b - 1) := by
    funext e; unfold ind; split_ifs <;> omega
  have h2 : (fun e => ind a b (e - 1)) = ind (a + 1) (b + 1) := by
    funext e; unfold ind; split_ifs <;> omega
  rw [h1, h2]

theorem S_add_congr {φ₁ φ₂ ψ₁ ψ₂ : ℤ → ℕ} (h : ∀ e, φ₁ e + φ₂ e = ψ₁ e + ψ₂ e) (j : ℕ) :
    S φ₁ j + S φ₂ j = S ψ₁ j + S ψ₂ j := by
  unfold S
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← add_mul, ← add_mul, h]

theorem Hb_self (a : ℤ) (j : ℕ) : Hb a a j = 0 := by
  unfold Hb S
  apply Finset.sum_eq_zero
  intro k _
  unfold ind
  rw [if_neg (by omega), zero_mul]

/-- **Reflection formula.** -/
theorem surv_eq_Hb (j : ℕ) : ∀ i : ℤ, 0 ≤ i → surv i j = Hb (-i) i j := by
  induction j with
  | zero =>
    intro i hi
    rcases hi.lt_or_eq with hi | rfl
    · rw [surv_zero i hi]
      simp [Hb, S, ind]
      omega
    · rw [surv_nonpos 0 le_rfl, neg_zero, Hb_self]
  | succ j ih =>
    intro i hi
    rcases hi.lt_or_eq with hi | rfl
    · rw [surv_succ i hi, ih (i + 1) (by omega), ih (i - 1) (by omega), Hb_succ]
      unfold Hb
      apply S_add_congr
      intro e
      unfold ind
      split_ifs <;> omega
    · rw [surv_nonpos 0 le_rfl, neg_zero, Hb_self]

theorem surv_one_even (n : ℕ) : surv 1 (2 * n) = Nat.centralBinom n := by
  rw [surv_eq_Hb _ 1 zero_le_one, Nat.centralBinom_eq_two_mul_choose]
  unfold Hb S
  rw [Finset.sum_eq_single n]
  · unfold ind
    rw [if_pos (by push_cast; omega), one_mul]
  · intro k _ hk
    unfold ind
    rw [if_neg (by push_cast; omega), zero_mul]
  · intro h
    simp at h
    omega

theorem surv_one_odd (n : ℕ) : surv 1 (2 * n + 1) = (2 * n + 1).choose (n + 1) := by
  rw [surv_eq_Hb _ 1 zero_le_one]
  unfold Hb S
  rw [Finset.sum_eq_single (n + 1)]
  · unfold ind
    rw [if_pos (by push_cast; omega), one_mul]
  · intro k _ hk
    unfold ind
    rw [if_neg (by push_cast; omega), zero_mul]
  · intro h
    simp at h
    omega

/-! ### Survival probabilities and their partial sums -/

/-- `N_i(j) / 2^j`. -/
noncomputable def a (i : ℤ) (j : ℕ) : ℝ := (surv i j : ℝ) / 2 ^ j

/-- `∑_{j<M} N_i(j) / 2^j`. -/
noncomputable def A (i : ℤ) (M : ℕ) : ℝ := ∑ j ∈ range M, a i j

theorem A_succ (i : ℤ) (hi : 0 < i) (M : ℕ) :
    A i (M + 1) = 1 + (A (i + 1) M + A (i - 1) M) / 2 := by
  have h : ∀ j, a i (j + 1) = (a (i + 1) j + a (i - 1) j) / 2 := by
    intro j
    simp only [a]
    rw [surv_succ i hi j, pow_succ]
    push_cast
    field_simp
  have h0 : a i 0 = 1 := by simp [a, surv_zero i hi]
  unfold A
  rw [Finset.sum_range_succ']
  simp only [h, h0]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  ring

/-- `u n = C(2n,n) / 4^n`. -/
noncomputable def u (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4 ^ n

theorem u_zero : u 0 = 1 := by simp [u]

theorem u_succ (n : ℕ) : 2 * ((n : ℝ) + 1) * u (n + 1) = (2 * n + 1) * u n := by
  have hc : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold u
  calc 2 * ((n : ℝ) + 1) * ((Nat.centralBinom (n + 1) : ℝ) / 4 ^ (n + 1))
        = (((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ)) * (2 / 4 ^ (n + 1)) := by ring
    _ = (2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ)) * (2 / 4 ^ (n + 1)) := by rw [hc]
    _ = (2 * n + 1) * ((Nat.centralBinom n : ℝ) / 4 ^ n) := by
        rw [pow_succ]; field_simp; ring

theorem a_one_even (n : ℕ) : a 1 (2 * n) = u n := by
  unfold a u
  rw [surv_one_even, pow_mul]
  norm_num

theorem a_one_odd (n : ℕ) : a 1 (2 * n + 1) = u (n + 1) := by
  unfold a u
  have h2 : (2 * n + 1 + 1).choose (n + 1) = 2 * (2 * n + 1).choose (n + 1) := by
    rw [Nat.choose_succ_succ, Nat.choose_symm_half]
    ring
  rw [surv_one_odd, Nat.centralBinom_eq_two_mul_choose,
    show 2 * (n + 1) = 2 * n + 1 + 1 by ring, h2]
  push_cast
  rw [show (4 : ℝ) ^ (n + 1) = 2 * 2 ^ (2 * n + 1) by
    rw [pow_succ, pow_succ, pow_mul]; norm_num; ring]
  field_simp

theorem A_one_even (N : ℕ) : A 1 (2 * N) = (4 * N + 1) * u N - 1 := by
  induction N with
  | zero => simp [A, u_zero]
  | succ N ih =>
    have hs : A 1 (2 * (N + 1)) = A 1 (2 * N) + a 1 (2 * N) + a 1 (2 * N + 1) := by
      unfold A
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
    rw [hs, ih, a_one_even, a_one_odd]
    have := u_succ N
    push_cast
    linear_combination (-2 : ℝ) * this

theorem A_one_odd (N : ℕ) : A 1 (2 * N + 1) = (4 * N + 2) * u N - 1 := by
  have hs : A 1 (2 * N + 1) = A 1 (2 * N) + a 1 (2 * N) := by
    unfold A; rw [Finset.sum_range_succ]
  rw [hs, A_one_even, a_one_even]
  ring

/-! ### The central binomial asymptotic from Stirling -/

theorem u_mul_sqrt_eq (n : ℕ) (hn : n ≠ 0) :
    u n * √(n : ℝ) = Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h4 : (4 : ℝ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have hs : √(2 * ((2 * n : ℕ) : ℝ)) = 2 * √(n : ℝ) := by
    push_cast
    rw [show (2 : ℝ) * (2 * n) = 2 ^ 2 * n by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hE : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
      4 ^ n * (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
    push_cast; rw [h4]; ring
  have hf : (((2 * n).factorial : ℕ) : ℝ) =
      (Nat.centralBinom n : ℝ) * ((n.factorial : ℕ) : ℝ) ^ 2 := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    rw [Nat.centralBinom_eq_two_mul_choose, sq, ← mul_assoc]
    exact_mod_cast this.symm
  have hX : √(2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have hs2n : Stirling.stirlingSeq (2 * n) =
      (Nat.centralBinom n : ℝ) * ((n.factorial : ℕ) : ℝ) ^ 2 /
        (2 * √(n : ℝ) * (4 ^ n * (((n : ℝ) / Real.exp 1) ^ n) ^ 2)) := by
    unfold Stirling.stirlingSeq
    rw [hs, hE, hf]
  have hsn : Stirling.stirlingSeq n =
      ((n.factorial : ℕ) : ℝ) / (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := rfl
  have key : ∀ (c F Q r X m : ℝ), X ^ 2 = 2 * m → F ≠ 0 → Q ≠ 0 → r ≠ 0 → m ≠ 0 →
      c * F ^ 2 / (2 * r * (4 ^ n * Q ^ 2)) / (F / (X * Q)) ^ 2 = c / 4 ^ n * (m / r) := by
    intro c F Q r X m hXm hF hQ hr hm
    rw [div_pow, mul_pow, hXm]
    field_simp
  rw [hs2n, hsn, key _ _ _ _ _ _ hX (by positivity)
    (pow_ne_zero _ (div_ne_zero hn'.ne' (Real.exp_pos 1).ne'))
    (Real.sqrt_pos.2 hn').ne' hn'.ne', Real.div_sqrt]
  try rfl

theorem tendsto_u_mul_sqrt :
    Tendsto (fun n : ℕ => u n * √(n : ℝ)) atTop (𝓝 (1 / √Real.pi)) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun n : ℕ => Stirling.stirlingSeq (2 * n)) atTop (𝓝 √Real.pi) :=
    hs.comp (tendsto_id.const_mul_atTop' two_pos)
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hlim := h2.div (hs.pow 2) (pow_ne_zero 2 hpi)
  have hv : √Real.pi / √Real.pi ^ 2 = 1 / √Real.pi := by field_simp
  rw [hv] at hlim
  refine hlim.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  exact (u_mul_sqrt_eq n (by omega)).symm

/-! ### The case `i = 1` -/

theorem tendsto_of_even_odd {f : ℕ → ℝ} {L : ℝ}
    (he : Tendsto (fun N => f (2 * N)) atTop (𝓝 L))
    (ho : Tendsto (fun N => f (2 * N + 1)) atTop (𝓝 L)) : Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at *
  intro ε hε
  obtain ⟨N1, h1⟩ := he ε hε
  obtain ⟨N2, h2⟩ := ho ε hε
  refine ⟨2 * (N1 + N2) + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact h1 k (by omega)
  · exact h2 k (by omega)

theorem tendsto_sqrt_nat : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem four_div_sqrt_two : 4 / √(2 : ℝ) = 2 * √2 := by
  have ht : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : √(2 : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff h0]
  linear_combination (-2 : ℝ) * ht

theorem limit_value : 1 / √Real.pi * ((4 + 0) / √2) - 1 / √2 * 0 =
    2 * 1 * √(2 / Real.pi) := by
  rw [Real.sqrt_div (by norm_num), add_zero, four_div_sqrt_two]
  ring

theorem tendsto_A_one :
    Tendsto (fun M : ℕ => A 1 M / √(M : ℝ)) atTop (𝓝 (2 * 1 * √(2 / Real.pi))) := by
  apply tendsto_of_even_odd
  · -- even times
    have key : ∀ (v r s m : ℝ), r ^ 2 = m → r ≠ 0 → s ≠ 0 →
        ((4 * m + 1) * v - 1) / (s * r) = (v * r) * ((4 + 1 / m) / s) - 1 / s * r⁻¹ := by
      intro v r s m hm hr hs
      subst hm
      field_simp
    have hlim : Tendsto (fun N : ℕ => (u N * √(N : ℝ)) * ((4 + 1 / (N : ℝ)) / √2)
        - 1 / √2 * (√(N : ℝ))⁻¹) atTop (𝓝 (2 * 1 * √(2 / Real.pi))) := by
      rw [← limit_value]
      exact (tendsto_u_mul_sqrt.mul
        ((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).div_const _)).sub
        ((tendsto_inv_atTop_zero.comp tendsto_sqrt_nat).const_mul _)
    refine hlim.congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    dsimp only
    rw [A_one_even]
    have hsq : √(((2 * N : ℕ) : ℝ)) = √2 * √(N : ℝ) := by
      push_cast; exact Real.sqrt_mul (by norm_num) _
    rw [hsq, key _ _ _ _ (Real.sq_sqrt hN'.le) (Real.sqrt_pos.2 hN').ne' (by positivity)]
  · -- odd times
    have key : ∀ (v r q m : ℝ), q ^ 2 = 2 * m + 1 → r ≠ 0 → q ≠ 0 →
        ((4 * m + 2) * v - 1) / q = (v * r) * (2 * (q / r)) - q⁻¹ := by
      intro v r q m hm hr hq
      have hm' : m = (q ^ 2 - 1) / 2 := by linarith
      subst hm'
      field_simp
      ring
    have hodd : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
      tendsto_atTop_mono (fun N => show id N ≤ 2 * N + 1 by simp only [id]; omega) tendsto_id
    have hroot : Tendsto (fun N : ℕ => √(2 + 1 / (N : ℝ))) atTop (𝓝 √2) := by
      have h1 : Tendsto (fun N : ℕ => (2 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 (2 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at h1
      exact (Real.continuous_sqrt.tendsto 2).comp h1
    have hlim : Tendsto (fun N : ℕ => (u N * √(N : ℝ)) * (2 * √(2 + 1 / (N : ℝ)))
        - (√(((2 * N + 1 : ℕ) : ℝ)))⁻¹) atTop (𝓝 (2 * 1 * √(2 / Real.pi))) := by
      have hv : 1 / √Real.pi * (2 * √2) - 0 = 2 * 1 * √(2 / Real.pi) := by
        rw [Real.sqrt_div (by norm_num)]; ring
      rw [← hv]
      exact (tendsto_u_mul_sqrt.mul (hroot.const_mul 2)).sub
        (tendsto_inv_atTop_zero.comp (tendsto_sqrt_nat.comp hodd))
    refine hlim.congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hq : √(((2 * N + 1 : ℕ) : ℝ)) ^ 2 = 2 * N + 1 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have hratio : √(2 + 1 / (N : ℝ)) = √(((2 * N + 1 : ℕ) : ℝ)) / √(N : ℝ) := by
      rw [← Real.sqrt_div' _ hN'.le]
      congr 1
      push_cast
      field_simp
    dsimp only
    rw [A_one_odd, hratio, key _ (√(N : ℝ)) _ _ hq (Real.sqrt_pos.2 hN').ne' (by positivity)]

/-! ### All starting heights -/

theorem A_zero_start (M : ℕ) : A 0 M = 0 := by
  unfold A a
  simp [surv_nonpos 0 le_rfl]

theorem tendsto_step {i : ℕ}
    (h0 : Tendsto (fun M : ℕ => A i M / √(M : ℝ)) atTop
      (𝓝 (2 * (i : ℝ) * √(2 / Real.pi))))
    (h1 : Tendsto (fun M : ℕ => A ((i + 1 : ℕ) : ℤ) M / √(M : ℝ)) atTop
      (𝓝 (2 * ((i + 1 : ℕ) : ℝ) * √(2 / Real.pi)))) :
    Tendsto (fun M : ℕ => A ((i + 2 : ℕ) : ℤ) M / √(M : ℝ)) atTop
      (𝓝 (2 * ((i + 2 : ℕ) : ℝ) * √(2 / Real.pi))) := by
  have hrec : ∀ M, A ((i + 2 : ℕ) : ℤ) M = 2 * A ((i + 1 : ℕ) : ℤ) (M + 1) - 2 - A i M := by
    intro M
    have := A_succ ((i + 1 : ℕ) : ℤ) (by omega) M
    rw [show ((i + 1 : ℕ) : ℤ) + 1 = ((i + 2 : ℕ) : ℤ) by push_cast; ring,
      show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) by push_cast; ring] at this
    linarith
  have key : ∀ (X Z r q : ℝ), r ≠ 0 → q ≠ 0 →
      (2 * X - 2 - Z) / r = 2 * (X / q) * (q / r) - 2 * r⁻¹ - Z / r := by
    intro X Z r q hr hq
    field_simp
  have hshift : Tendsto (fun M : ℕ => A ((i + 1 : ℕ) : ℤ) (M + 1) / √(((M + 1 : ℕ) : ℝ)))
      atTop (𝓝 (2 * ((i + 1 : ℕ) : ℝ) * √(2 / Real.pi))) :=
    h1.comp (tendsto_add_atTop_nat 1)
  have hroot : Tendsto (fun M : ℕ => √(1 + 1 / (M : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun M : ℕ => (1 : ℝ) + 1 / (M : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h1
    have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
    rw [Real.sqrt_one] at h2
    exact h2
  have hlim : Tendsto (fun M : ℕ =>
      2 * (A ((i + 1 : ℕ) : ℤ) (M + 1) / √(((M + 1 : ℕ) : ℝ))) * √(1 + 1 / (M : ℝ))
        - 2 * (√(M : ℝ))⁻¹ - A i M / √(M : ℝ)) atTop
      (𝓝 (2 * ((i + 2 : ℕ) : ℝ) * √(2 / Real.pi))) := by
    have hv : 2 * (2 * ((i + 1 : ℕ) : ℝ) * √(2 / Real.pi)) * 1 - 2 * 0 -
        2 * (i : ℝ) * √(2 / Real.pi) = 2 * ((i + 2 : ℕ) : ℝ) * √(2 / Real.pi) := by
      push_cast; ring
    rw [← hv]
    exact (((hshift.const_mul 2).mul hroot).sub
      ((tendsto_inv_atTop_zero.comp tendsto_sqrt_nat).const_mul 2)).sub h0
  refine hlim.congr' (eventually_atTop.2 ⟨1, fun M hM => ?_⟩)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hratio : √(1 + 1 / (M : ℝ)) = √(((M + 1 : ℕ) : ℝ)) / √(M : ℝ) := by
    rw [← Real.sqrt_div' _ hM'.le]
    congr 1
    push_cast
    field_simp
  dsimp only
  rw [hrec, hratio, key _ _ _ (√(((M + 1 : ℕ) : ℝ))) (Real.sqrt_pos.2 hM').ne' (by positivity)]

theorem tendsto_A (i : ℕ) :
    Tendsto (fun M : ℕ => A i M / √(M : ℝ)) atTop (𝓝 (2 * (i : ℝ) * √(2 / Real.pi))) := by
  have h : ∀ i : ℕ,
      Tendsto (fun M : ℕ => A i M / √(M : ℝ)) atTop (𝓝 (2 * (i : ℝ) * √(2 / Real.pi))) ∧
      Tendsto (fun M : ℕ => A ((i + 1 : ℕ) : ℤ) M / √(M : ℝ)) atTop
        (𝓝 (2 * ((i + 1 : ℕ) : ℝ) * √(2 / Real.pi))) := by
    intro i
    induction i with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp only [Nat.cast_zero, A_zero_start, zero_div, mul_zero, zero_mul]
        exact tendsto_const_nhds
      · simpa using tendsto_A_one
    | succ i ih => exact ⟨ih.2, tendsto_step ih.1 ih.2⟩
  exact (h i).1

/-! ### Main statements -/

/-- **Reflection asymptotic** (Lean part lean-00bdbb156eb9), with `N_i(j)` written out:
`(∑_{j<M} N_i(j)/2^j)/√M → 2 i √(2/π)` for every `i : ℕ`. -/
theorem reflection_asymptotic (i : ℕ) :
    Tendsto (fun M : ℕ => (∑ j ∈ range M,
      ((univ.filter (fun w : Fin j → Bool => ∀ t ≤ j,
          (i : ℤ) + ∑ u : Fin j, (if (u : ℕ) < t then (if w u then 1 else -1) else 0) > 0)).card
        : ℝ) / 2 ^ j) / √(M : ℝ)) atTop (𝓝 (2 * i * √(2 / Real.pi))) :=
  tendsto_A i

/-- Hypothesis `hf` of `TriplingPostCenterConvolution.embedded_constant_of_reflection`:
first-passage survival from height 4. -/
theorem hf_from_four :
    Tendsto (fun M : ℕ => (∑ j ∈ range M, (surv 4 j : ℝ) / 2 ^ j) / √(M : ℝ)) atTop
      (𝓝 (2 * 4 * √(2 / Real.pi))) := by
  have := tendsto_A 4
  simpa [A, a] using this

/-- Hypothesis `hg` of `TriplingPostCenterConvolution.embedded_constant_of_reflection`:
survival of one positive excursion (first passage from height 1). -/
theorem hg_from_one :
    Tendsto (fun L : ℕ => (∑ i ∈ range L, (surv 1 i : ℝ) / 2 ^ i) / √(L : ℝ)) atTop
      (𝓝 (2 * √(2 / Real.pi))) := by
  have := tendsto_A 1
  simpa [A, a] using this

end CollatzConjecture.FirstPassageReflection
