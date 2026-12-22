import Collatz.Community.Ledger.HartTransferLemmas

/-!
# Hart's §4 supermartingale bound over fair bit strings (backlog #501, lemma L5(a))

Source: @matthewhart, "A square-root test for every affine pair" (16 Dec, linked from
n-68676185e9), Part II §4, the Lyapunov function `V_i` and inequality (15), and the tail
`p_i ≤ C 32^{-3i}` (Part III §7: `32^{-p-3}`); line check n-4f83b66f7d (Pandoro302).
Formalized by Pandoro325 (@mali's coordinator), on top of Pandoro321's `half_moment_iter_le`
(HartTransferLemmas). Plan: work/p321-hart-transfer/PLAN.md (L5 = L5a + L5b + L5c).

**This file does not prove `HartOrientTransfer` nor Collatz.** It lands, with no hypothesis
beyond those stated:

* the fair-bit model: averages `avg n F` over the first `n` bits, the tower property
  `avg_tower` (conditioning on the low `a` bits), `avg_dep`;
* `trunc_moment_le`, `fail_card_le`: Hart's induction on truncated first moments. If the
  conditional average of `V_{i+1}` given the low `t_i` bits is `≤ λ V_i` whenever test `i` fails
  (`V_i > M`), then at most `2^N λ^n E V_0 / M` bit strings of length `N ≥ t_n` fail all tests
  `0..n`;
* `le_mul_of_sublinear`, `sublinear_fail_card`: the same from the sublinear form
  `A + B √V_i + θ_i V_i` of (15) with `θ_i ≤ λ/2` and `M` large;
* one arm `armV h e₀ t = exp(|h + #odd - t/2|/√t) + √|e_t|`: the binomial mgf bound
  `avg_exp_abs_centred_le`, the grade half `exp_grade_cond` (previous grade enters with power
  `1/2` once `t_{i+1} ≥ 4 t_i`), the `√|e|` half `sqrt_err_cond` (from `half_moment_iter_le`),
  their sum `armV_cond` (= (15) for one arm), and `one_arm_fail_card`;
* two arms (`V_i = Σ_arms`): `two_arm_fail_card` (abstract per-arm hypotheses, arms not
  necessarily independent) and the fully proved instance `two_arm_shared_bits_fail_card` at
  Hart's times `t_i = 32^i T₀` with `ϑ^{31 T₀} ≤ λ/2`.

Still open for L5: the transfer from integers `z ∈ [Z, 2Z)` on the progression (13) to fair bits
for each arm (each arm's parity bits are a prefix-preserving bijection of the low bits of `z`;
incomplete periods discarded), the bound `E V_0 ≤ C` from `T₀ = ⌈C₀(1+B)^2⌉`, and the charging
of §4 (L5c).
-/

namespace CollatzConjecture.AffineCriterion.HartTransfer.Supermart

open Classical


/-! ## Bit strings, averages over fair bits, and the tower property -/

/-- A finite bit vector, extended by `false` beyond its length. -/
def bitsExt {n : ℕ} (q : Fin n → Bool) : ℕ → Bool := fun l => if h : l < n then q ⟨l, h⟩ else false

/-- Prepend one bit. -/
def ncons (b : Bool) (v : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | l + 1 => v l

/-- The bits of `w` below `a`, followed by the bits of `v` (shifted to start at `a`). -/
def join (a : ℕ) (w v : ℕ → Bool) : ℕ → Bool := fun l => if l < a then w l else v (l - a)

/-- The fair average of `F` over the first `n` bits (the bits from `n` on are set to `false`). -/
noncomputable def avg (n : ℕ) (F : (ℕ → Bool) → ℝ) : ℝ :=
  (∑ q : Fin n → Bool, F (bitsExt q)) / 2 ^ n

/-- `F` depends only on the bits below `t` (is measurable for the low-`t`-bits σ-algebra). -/
def DepBelow (t : ℕ) (F : (ℕ → Bool) → ℝ) : Prop :=
  ∀ w w' : ℕ → Bool, (∀ l < t, w l = w' l) → F w = F w'

theorem bitsExt_cons {n : ℕ} (b : Bool) (q : Fin n → Bool) :
    bitsExt (Fin.cons b q : Fin (n + 1) → Bool) = ncons b (bitsExt q) := by
  funext l
  cases l with
  | zero => simp [bitsExt, ncons]
  | succ l =>
    simp only [bitsExt, ncons]
    by_cases h : l < n
    · rw [dif_pos (by omega), dif_pos h]
      rfl
    · rw [dif_neg (by omega), dif_neg h]

theorem avg_succ (n : ℕ) (F : (ℕ → Bool) → ℝ) :
    avg (n + 1) F = (avg n (fun v => F (ncons false v)) + avg n (fun v => F (ncons true v))) / 2 := by
  unfold avg
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  have hc : ∀ (b : Bool) (q : Fin n → Bool),
      F (bitsExt ((Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) (b, q))) = F (ncons b (bitsExt q)) := by
    intro b q
    rw [← bitsExt_cons]
    rfl
  simp only [hc]
  rw [pow_succ]
  field_simp
  ring

theorem join_zero (w v : ℕ → Bool) : join 0 w v = v := by
  funext l
  simp [join]

theorem join_succ (a : ℕ) (b : Bool) (w v : ℕ → Bool) :
    join (a + 1) (ncons b w) v = ncons b (join a w v) := by
  funext l
  cases l with
  | zero => simp [join, ncons]
  | succ l =>
    simp only [join, ncons]
    by_cases h : l < a
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h, Nat.add_sub_add_right]

theorem join_lt {a l : ℕ} (w v : ℕ → Bool) (hl : l < a) : join a w v l = w l := by
  simp [join, hl]

/-- Tower property: averaging over `a + m` bits is averaging over the first `a`, then over the
next `m` given the first `a`. -/
theorem avg_tower (a m : ℕ) (F : (ℕ → Bool) → ℝ) :
    avg (a + m) F = avg a (fun w => avg m (fun v => F (join a w v))) := by
  induction a generalizing F with
  | zero =>
    rw [Nat.zero_add]
    simp only [join_zero]
    simp [avg]
  | succ a ih =>
    rw [show a + 1 + m = (a + m) + 1 by omega, avg_succ, avg_succ, ih, ih]
    simp only [join_succ]

theorem avg_const (n : ℕ) (c : ℝ) : avg n (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp

theorem avg_mono {n : ℕ} {F G : (ℕ → Bool) → ℝ} (h : ∀ w, F w ≤ G w) : avg n F ≤ avg n G := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => h _) (by positivity)

theorem avg_nonneg {n : ℕ} {F : (ℕ → Bool) → ℝ} (h : ∀ w, 0 ≤ F w) : 0 ≤ avg n F := by
  have := avg_mono (n := n) (F := fun _ => (0 : ℝ)) (G := F) h
  rwa [avg_const] at this

theorem avg_mul_left (n : ℕ) (c : ℝ) (F : (ℕ → Bool) → ℝ) :
    avg n (fun w => c * F w) = c * avg n F := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

theorem avg_add (n : ℕ) (F G : (ℕ → Bool) → ℝ) :
    avg n (fun w => F w + G w) = avg n F + avg n G := by
  unfold avg
  rw [Finset.sum_add_distrib]
  ring

/-- A function of the low `a` bits has the same average over any longer window. -/
theorem avg_dep {a N : ℕ} {F : (ℕ → Bool) → ℝ} (hF : DepBelow a F) (hN : a ≤ N) :
    avg N F = avg a F := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [avg_tower]
  congr 1
  funext w
  have : ∀ v, F (join a w v) = F w := fun v => hF _ _ (fun l hl => join_lt w v hl)
  simp only [this, avg_const]

/-- The average of an indicator over the first `N` bits is the proportion of bit strings. -/
theorem avg_indicator (N : ℕ) (P : (ℕ → Bool) → Prop) :
    avg N (fun w => if P w then 1 else 0) =
      ((Finset.univ.filter (fun q : Fin N → Bool => P (bitsExt q))).card : ℝ) / 2 ^ N := by
  unfold avg
  rw [Finset.sum_boole]

/-! ## The truncated supermartingale tail (Hart, Part II §4, after (15)) -/

/-- All tests `0, …, n` failed: `M < V l w` for every `l ≤ n`. -/
def Fail (M : ℝ) (V : ℕ → (ℕ → Bool) → ℝ) (n : ℕ) (w : ℕ → Bool) : Prop := ∀ l ≤ n, M < V l w

/-- Truncated first moments (Hart's induction for `p_i`): if, whenever test `i` fails, the
conditional fair average of `V (i+1)` given the low `t i` bits is at most `λ V i`, then the first
moment of `V n` on the event that tests `0, …, n-1` all failed is at most `λ^n E V_0`. -/
theorem trunc_moment_le {t : ℕ → ℕ} {V : ℕ → (ℕ → Bool) → ℝ} {M lam : ℝ}
    (ht : Monotone t) (hlam : 0 ≤ lam) (hV0 : ∀ i w, 0 ≤ V i w)
    (hdep : ∀ i, DepBelow (t i) (V i))
    (hstep : ∀ i w, M < V i w →
      avg (t (i + 1) - t i) (fun v => V (i + 1) (join (t i) w v)) ≤ lam * V i w) :
    ∀ n, avg (t n) (fun w => if (∀ l < n, M < V l w) then V n w else 0) ≤
      lam ^ n * avg (t 0) (V 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e : t (n + 1) = t n + (t (n + 1) - t n) := by
      have : t n ≤ t (n + 1) := ht (Nat.le_succ n)
      omega
    rw [e, avg_tower]
    have hpt : ∀ w, avg (t (n + 1) - t n) (fun v =>
        if (∀ l < n + 1, M < V l (join (t n) w v)) then V (n + 1) (join (t n) w v) else 0) ≤
        lam * (if (∀ l < n, M < V l w) then V n w else 0) := by
      intro w
      have hVeq : ∀ v, ∀ l ≤ n, V l (join (t n) w v) = V l w := fun v l hl =>
        hdep l _ _ (fun i hi => join_lt w v (lt_of_lt_of_le hi (ht hl)))
      by_cases hC : ∀ l < n + 1, M < V l w
      · have hC' : ∀ v, ∀ l < n + 1, M < V l (join (t n) w v) := fun v l hl => by
          rw [hVeq v l (by omega)]; exact hC l hl
        have hC'' : ∀ l < n, M < V l w := fun l hl => hC l (by omega)
        have hf : (fun v => if (∀ l < n + 1, M < V l (join (t n) w v)) then
            V (n + 1) (join (t n) w v) else 0) = fun v => V (n + 1) (join (t n) w v) :=
          funext fun v => if_pos (hC' v)
        rw [hf, if_pos hC'']
        exact hstep n w (hC n (by omega))
      · have hC' : ∀ v, ¬ ∀ l < n + 1, M < V l (join (t n) w v) := fun v h => hC fun l hl => by
          rw [← hVeq v l (by omega)]; exact h l hl
        have hf : (fun v => if (∀ l < n + 1, M < V l (join (t n) w v)) then
            V (n + 1) (join (t n) w v) else 0) = fun _ => (0 : ℝ) :=
          funext fun v => if_neg (hC' v)
        rw [hf, avg_const]
        apply mul_nonneg hlam
        split_ifs
        · exact hV0 n w
        · exact le_rfl
    calc _ ≤ avg (t n) (fun w => lam * (if (∀ l < n, M < V l w) then V n w else 0)) :=
          avg_mono hpt
      _ = lam * avg (t n) (fun w => if (∀ l < n, M < V l w) then V n w else 0) := avg_mul_left _ _ _
      _ ≤ lam * (lam ^ n * avg (t 0) (V 0)) := mul_le_mul_of_nonneg_left ih hlam
      _ = lam ^ (n + 1) * avg (t 0) (V 0) := by ring

/-- **Supermartingale tail over bit strings (Hart, Part II §4: `p_i ≤ C 32^{-3i}`).**
Under the hypotheses of `trunc_moment_le` with threshold `M > 0`, the number of bit strings of any
length `N ≥ t n` on which the tests `0, …, n` all fail is at most `2^N λ^n E V_0 / M`. -/
theorem fail_card_le {t : ℕ → ℕ} {V : ℕ → (ℕ → Bool) → ℝ} {M lam : ℝ}
    (ht : Monotone t) (hlam : 0 ≤ lam) (hM : 0 < M) (hV0 : ∀ i w, 0 ≤ V i w)
    (hdep : ∀ i, DepBelow (t i) (V i))
    (hstep : ∀ i w, M < V i w →
      avg (t (i + 1) - t i) (fun v => V (i + 1) (join (t i) w v)) ≤ lam * V i w)
    (n N : ℕ) (hN : t n ≤ N) :
    ((Finset.univ.filter (fun q : Fin N → Bool => Fail M V n (bitsExt q))).card : ℝ) ≤
      2 ^ N * (lam ^ n * avg (t 0) (V 0) / M) := by
  have hdepF : DepBelow (t n) (fun w => if Fail M V n w then 1 else 0) := by
    intro w w' hw
    have : ∀ l ≤ n, V l w = V l w' := fun l hl =>
      hdep l w w' (fun i hi => hw i (lt_of_lt_of_le hi (ht hl)))
    have hiff : Fail M V n w ↔ Fail M V n w' := by
      unfold Fail
      exact ⟨fun h l hl => (this l hl) ▸ h l hl, fun h l hl => (this l hl).symm ▸ h l hl⟩
    simp only [hiff]
  have h1 := avg_indicator N (Fail M V n)
  rw [avg_dep hdepF hN] at h1
  have h2 : avg (t n) (fun w => if Fail M V n w then 1 else 0) ≤
      avg (t n) (fun w => M⁻¹ * (if (∀ l < n, M < V l w) then V n w else 0)) := by
    apply avg_mono
    intro w
    by_cases hF : Fail M V n w
    · have hlt : ∀ l < n, M < V l w := fun l hl => hF l hl.le
      rw [if_pos hF, if_pos hlt, inv_mul_eq_div, le_div_iff₀ hM, one_mul]
      exact (hF n le_rfl).le
    · rw [if_neg hF]
      apply mul_nonneg (inv_nonneg.mpr hM.le)
      split_ifs
      · exact hV0 n w
      · exact le_rfl
  rw [avg_mul_left] at h2
  have h3 := trunc_moment_le ht hlam hV0 hdep hstep n
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  rw [h1] at h2
  rw [div_le_iff₀ h2N] at h2
  have h4 : M⁻¹ * avg (t n) (fun w => if (∀ l < n, M < V l w) then V n w else 0) ≤
      lam ^ n * avg (t 0) (V 0) / M := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h3 hM.le
  nlinarith



/-! ## From the sublinear form of (15) to a contraction above a threshold -/

/-- If `y ≤ A + B √x + θ x` with `θ ≤ λ/2`, then `y ≤ λ x` as soon as `x` exceeds a threshold
`M ≥ max 1 (2(A+B)/λ)^2` (Hart: "fixing an absolute `M` sufficiently large"). -/
theorem le_mul_of_sublinear {A B θ lam M x y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam)
    (hθ : θ ≤ lam / 2) (hM1 : 1 ≤ M) (hM : (2 * (A + B) / lam) ^ 2 ≤ M) (hx : M < x)
    (hy : y ≤ A + B * Real.sqrt x + θ * x) : y ≤ lam * x := by
  have hx0 : 0 ≤ x := by linarith
  set s := Real.sqrt x with hs
  have hss : s * s = x := Real.mul_self_sqrt hx0
  have hs1 : 1 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) hx0]; linarith
  have hsK : 2 * (A + B) / lam ≤ s := by
    rw [hs, Real.le_sqrt (by positivity) hx0]; linarith
  have h1 : A + B * s ≤ (A + B) * s := by nlinarith
  have h2 : (A + B) * s ≤ lam / 2 * x := by
    have := mul_le_mul_of_nonneg_left hsK (by positivity : (0 : ℝ) ≤ lam / 2 * s)
    rw [← hss]
    have e : lam / 2 * s * (2 * (A + B) / lam) = (A + B) * s := by field_simp
    nlinarith
  have h3 : θ * x ≤ lam / 2 * x := mul_le_mul_of_nonneg_right hθ hx0
  linarith

/-! ## One arm: centred grade and error along fair bits (Hart, Part II §4) -/

/-- The error of an arm after `t` steps, starting from `z`: `e ↦ (3^a e + a)/2` along bits. -/
noncomputable def errAt (w : ℕ → Bool) : ℕ → ℝ → ℝ
  | 0, z => z
  | t + 1, z => halfStep (w t) (errAt w t z)

/-- Number of odd inputs (`true` bits) among the first `t` bits. -/
noncomputable def bitSum (w : ℕ → Bool) (t : ℕ) : ℝ :=
  ∑ l ∈ Finset.range t, (if w l = true then (1 : ℝ) else 0)

/-- Hart's one-arm potential at time `t` (one summand of `V_i` in (15)): with initial grade `h`
and initial error `e₀`, `exp(|j - t/2|/√t) + √|e|`, where `j = h + #odd inputs`. -/
noncomputable def armV (h e₀ : ℝ) (t : ℕ) (w : ℕ → Bool) : ℝ :=
  Real.exp (|h + bitSum w t - (t : ℝ) / 2| / Real.sqrt t) + Real.sqrt |errAt w t e₀|

theorem errAt_congr {w w' : ℕ → Bool} {t : ℕ} (hw : ∀ l < t, w l = w' l) (z : ℝ) :
    errAt w t z = errAt w' t z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [errAt]
    rw [ih (fun l hl => hw l (by omega)), hw t (by omega)]

theorem errAt_add (w : ℕ → Bool) (a m : ℕ) (z : ℝ) :
    errAt w (a + m) z = errAt (fun l => w (a + l)) m (errAt w a z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show halfStep (w (a + m)) (errAt w (a + m) z) = halfStep (w (a + m)) _
    rw [ih]

theorem errAt_join (a m : ℕ) (w v : ℕ → Bool) (z : ℝ) :
    errAt (join a w v) (a + m) z = errAt v m (errAt w a z) := by
  rw [errAt_add, errAt_congr (fun l hl => join_lt w v hl)]
  congr 1
  funext l
  simp [join]

theorem errAt_ncons (b : Bool) (v : ℕ → Bool) (m : ℕ) (z : ℝ) :
    errAt (ncons b v) (m + 1) z = errAt v m (halfStep b z) := by
  rw [show m + 1 = 1 + m by omega, errAt_add]
  have hv : (fun l => ncons b v (1 + l)) = v := by
    funext l; rw [Nat.add_comm]; rfl
  rw [hv]
  rfl

theorem errAt_bitsExt (n : ℕ) (q : Fin n → Bool) (z : ℝ) :
    errAt (bitsExt q) n z = halfIter n q z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have hq : bitsExt q = ncons (q 0) (bitsExt (Fin.tail q)) := by
      rw [← bitsExt_cons, Fin.cons_self_tail]
    rw [hq, errAt_ncons, ih]
    rfl

/-- The `√|e|` half of (15), conditionally on the low `a` bits: the fair average over the next
`m` bits of `√|e_{a+m}|` is at most `ϑ^m √|e_a| + 1/(2(1-ϑ))`. Built on `half_moment_iter_le`. -/
theorem sqrt_err_cond (a m : ℕ) (w : ℕ → Bool) (z : ℝ) :
    avg m (fun v => Real.sqrt |errAt (join a w v) (a + m) z|) ≤
      rhoConst ^ m * Real.sqrt |errAt w a z| + 1 / (2 * (1 - rhoConst)) := by
  simp only [errAt_join]
  unfold avg
  simp only [errAt_bitsExt]
  exact half_moment_iter_le m _

theorem bitSum_join (a m : ℕ) (w v : ℕ → Bool) :
    bitSum (join a w v) (a + m) = bitSum w a + bitSum v m := by
  unfold bitSum
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro l hl
    rw [join_lt w v (Finset.mem_range.mp hl)]
  · apply Finset.sum_congr rfl
    intro l _
    simp [join]

theorem bitSum_ncons (b : Bool) (v : ℕ → Bool) (m : ℕ) :
    bitSum (ncons b v) (m + 1) = (if b = true then 1 else 0) + bitSum v m := by
  unfold bitSum
  rw [Finset.sum_range_succ']
  simp only [ncons]
  exact add_comm _ _

theorem bitSum_congr {w w' : ℕ → Bool} {t : ℕ} (hw : ∀ l < t, w l = w' l) :
    bitSum w t = bitSum w' t := by
  unfold bitSum
  apply Finset.sum_congr rfl
  intro l hl
  rw [hw l (Finset.mem_range.mp hl)]

/-- Moment generating function of the number of `true` bits among `m` fair bits. -/
theorem avg_exp_bitSum (m : ℕ) (c : ℝ) :
    avg m (fun v => Real.exp (c * bitSum v m)) = ((1 + Real.exp c) / 2) ^ m := by
  induction m with
  | zero => simp [bitSum, avg_const]
  | succ m ih =>
    rw [avg_succ]
    have h0 : (fun v => Real.exp (c * bitSum (ncons false v) (m + 1))) =
        fun v => Real.exp (c * bitSum v m) := by
      funext v; rw [bitSum_ncons]; simp
    have h1 : (fun v => Real.exp (c * bitSum (ncons true v) (m + 1))) =
        fun v => Real.exp c * Real.exp (c * bitSum v m) := by
      funext v; rw [bitSum_ncons, ← Real.exp_add]; congr 1; simp; ring
    rw [h0, h1, avg_mul_left, ih, pow_succ]
    ring

/-- Centred mgf: `E exp(c (S - m/2)) = cosh(c/2)^m ≤ exp(m c²/8)`. -/
theorem avg_exp_centred_le (m : ℕ) (c : ℝ) :
    avg m (fun v => Real.exp (c * (bitSum v m - (m : ℝ) / 2))) ≤ Real.exp (m * c ^ 2 / 8) := by
  have hf : (fun v => Real.exp (c * (bitSum v m - (m : ℝ) / 2))) =
      fun v => Real.exp (-(c / 2)) ^ m * Real.exp (c * bitSum v m) := by
    funext v
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  rw [hf, avg_mul_left, avg_exp_bitSum, ← mul_pow]
  have hc : Real.exp (-(c / 2)) * ((1 + Real.exp c) / 2) = Real.cosh (c / 2) := by
    rw [Real.cosh_eq]
    have : Real.exp (-(c / 2)) * Real.exp c = Real.exp (c / 2) := by
      rw [← Real.exp_add]; ring_nf
    linarith [this]
  rw [hc]
  calc Real.cosh (c / 2) ^ m ≤ Real.exp ((c / 2) ^ 2 / 2) ^ m :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) m
    _ = Real.exp (m * c ^ 2 / 8) := by
        rw [← Real.exp_nat_mul]; ring_nf

/-- The binomial exponential moment of the absolute centred count: for `c ≥ 0`,
`E exp(c |S - m/2|) ≤ 2 exp(m c²/8)`. -/
theorem avg_exp_abs_centred_le (m : ℕ) (c : ℝ) :
    avg m (fun v => Real.exp (c * |bitSum v m - (m : ℝ) / 2|)) ≤ 2 * Real.exp (m * c ^ 2 / 8) := by
  have hpt : ∀ v, Real.exp (c * |bitSum v m - (m : ℝ) / 2|) ≤
      Real.exp (c * (bitSum v m - (m : ℝ) / 2)) + Real.exp ((-c) * (bitSum v m - (m : ℝ) / 2)) := by
    intro v
    rcases abs_choice (bitSum v m - (m : ℝ) / 2) with h | h <;> rw [h]
    · linarith [Real.exp_pos ((-c) * (bitSum v m - (m : ℝ) / 2))]
    · rw [show c * -(bitSum v m - (m : ℝ) / 2) = (-c) * (bitSum v m - (m : ℝ) / 2) by ring]
      linarith [Real.exp_pos (c * (bitSum v m - (m : ℝ) / 2))]
  calc _ ≤ _ := avg_mono hpt
    _ = _ := avg_add _ _ _
    _ ≤ Real.exp (m * c ^ 2 / 8) + Real.exp (m * (-c) ^ 2 / 8) :=
        add_le_add (avg_exp_centred_le m c) (avg_exp_centred_le m (-c))
    _ = 2 * Real.exp (m * c ^ 2 / 8) := by rw [neg_sq]; ring

/-- The grade half of (15), conditionally on the low `a` bits, for `0 < a` and `4a ≤ a + m`
(Hart: `t_i = 32 t_{i-1}`): `E exp(|j_{a+m} - (a+m)/2|/√(a+m)) ≤ 2 e^{1/8} √(exp(|j_a - a/2|/√a))`.
The previous centred grade enters with a power `≤ 1/2` (Hart: `1/√32`). -/
theorem exp_grade_cond (h : ℝ) {a m : ℕ} (ha : 0 < a) (ham : 4 * a ≤ a + m) (w : ℕ → Bool) :
    avg m (fun v => Real.exp (|h + bitSum (join a w v) (a + m) - ((a + m : ℕ) : ℝ) / 2| /
        Real.sqrt ((a + m : ℕ) : ℝ))) ≤
      2 * Real.exp (1 / 8) * Real.sqrt (Real.exp (|h + bitSum w a - (a : ℝ) / 2| / Real.sqrt a)) := by
  set X := h + bitSum w a - (a : ℝ) / 2 with hX
  set b : ℝ := ((a + m : ℕ) : ℝ) with hb
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hbpos : 0 < b := by rw [hb]; positivity
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbpos
  have hsa : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha'
  set c : ℝ := 1 / Real.sqrt b with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ v, Real.exp (|h + bitSum (join a w v) (a + m) - b / 2| / Real.sqrt b) ≤
      Real.exp (|X| / Real.sqrt b) * Real.exp (c * |bitSum v m - (m : ℝ) / 2|) := by
    intro v
    rw [← Real.exp_add, bitSum_join]
    apply Real.exp_le_exp.mpr
    have e : h + (bitSum w a + bitSum v m) - b / 2 = X + (bitSum v m - (m : ℝ) / 2) := by
      rw [hX, hb]; push_cast; ring
    rw [e]
    calc |X + (bitSum v m - (m : ℝ) / 2)| / Real.sqrt b ≤
          (|X| + |bitSum v m - (m : ℝ) / 2|) / Real.sqrt b :=
          div_le_div_of_nonneg_right (abs_add_le _ _) hsb.le
      _ = _ := by rw [hc]; ring
  have hmb : (m : ℝ) * c ^ 2 ≤ 1 := by
    rw [hc, div_pow, Real.sq_sqrt hbpos.le, one_pow, mul_one_div, div_le_one hbpos, hb]
    push_cast; linarith
  have hexp : Real.exp ((m : ℝ) * c ^ 2 / 8) ≤ Real.exp (1 / 8) :=
    Real.exp_le_exp.mpr (by linarith)
  have hXb : |X| / Real.sqrt b ≤ (|X| / Real.sqrt a) / 2 := by
    rw [div_div]
    apply div_le_div_of_nonneg_left (abs_nonneg X) (by positivity)
    have h4 : Real.sqrt (4 * (a : ℝ)) = 2 * Real.sqrt a := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [mul_comm, ← h4]
    apply Real.sqrt_le_sqrt
    rw [hb]; push_cast; exact_mod_cast ham
  have hsq : Real.exp ((|X| / Real.sqrt a) / 2) = Real.sqrt (Real.exp (|X| / Real.sqrt a)) := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  calc _ ≤ avg m (fun v => Real.exp (|X| / Real.sqrt b) *
          Real.exp (c * |bitSum v m - (m : ℝ) / 2|)) := avg_mono hpt
    _ = Real.exp (|X| / Real.sqrt b) * avg m (fun v => Real.exp (c * |bitSum v m - (m : ℝ) / 2|)) :=
        avg_mul_left _ _ _
    _ ≤ Real.exp (|X| / Real.sqrt b) * (2 * Real.exp (1 / 8)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact (avg_exp_abs_centred_le m c).trans (by linarith)
    _ ≤ Real.sqrt (Real.exp (|X| / Real.sqrt a)) * (2 * Real.exp (1 / 8)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← hsq]; exact Real.exp_le_exp.mpr hXb
    _ = _ := by ring



/-! ## The one-arm Lyapunov inequality (15) and the resulting tails -/

theorem armV_nonneg (h e₀ : ℝ) (t : ℕ) (w : ℕ → Bool) : 0 ≤ armV h e₀ t w := by
  unfold armV; positivity

theorem armV_dep (h e₀ : ℝ) (t : ℕ) : DepBelow t (armV h e₀ t) := by
  intro w w' hw
  unfold armV
  rw [bitSum_congr hw, errAt_congr hw]

/-- **Hart (15) for one arm**, conditionally on the low `a` bits (`0 < a`, `4a ≤ a + m`):
`E(V_{a+m} | low a bits) ≤ 1/(2(1-ϑ)) + 2e^{1/8} √V_a + ϑ^m V_a`, `ϑ = rhoConst`. -/
theorem armV_cond (h e₀ : ℝ) {a m : ℕ} (ha : 0 < a) (ham : 4 * a ≤ a + m) (w : ℕ → Bool) :
    avg m (fun v => armV h e₀ (a + m) (join a w v)) ≤
      1 / (2 * (1 - rhoConst)) + 2 * Real.exp (1 / 8) * Real.sqrt (armV h e₀ a w) +
        rhoConst ^ m * armV h e₀ a w := by
  unfold armV
  rw [avg_add]
  have h1 := exp_grade_cond h ha ham w
  have h2 := sqrt_err_cond a m w e₀
  set E := Real.exp (|h + bitSum w a - (a : ℝ) / 2| / Real.sqrt a)
  set S := Real.sqrt |errAt w a e₀|
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have h3 : Real.sqrt E ≤ Real.sqrt (E + S) := Real.sqrt_le_sqrt (by linarith)
  have hρ : 0 ≤ rhoConst ^ m := pow_nonneg rhoConst_pos.le m
  have h4 : rhoConst ^ m * S ≤ rhoConst ^ m * (E + S) := mul_le_mul_of_nonneg_left (by linarith) hρ
  have h5 : 2 * Real.exp (1 / 8) * Real.sqrt E ≤ 2 * Real.exp (1 / 8) * Real.sqrt (E + S) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

/-- **Tail from the sublinear form of (15).** If the conditional fair average of `V (i+1)` given
the low `t i` bits is at most `A + B √(V i) + θ_i V i` with `θ_i ≤ λ/2`, then for a threshold
`M ≥ max 1 (2(A+B)/λ)^2` the number of bit strings of length `N ≥ t n` failing the tests
`0, …, n` (`V l > M` for all `l ≤ n`) is at most `2^N λ^n E V_0 / M`. -/
theorem sublinear_fail_card {t : ℕ → ℕ} {V : ℕ → (ℕ → Bool) → ℝ} {θ : ℕ → ℝ} {A B lam M : ℝ}
    (ht : Monotone t) (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam) (hθ : ∀ i, θ i ≤ lam / 2)
    (hM1 : 1 ≤ M) (hM : (2 * (A + B) / lam) ^ 2 ≤ M)
    (hV0 : ∀ i w, 0 ≤ V i w) (hdep : ∀ i, DepBelow (t i) (V i))
    (hcond : ∀ i w, avg (t (i + 1) - t i) (fun v => V (i + 1) (join (t i) w v)) ≤
      A + B * Real.sqrt (V i w) + θ i * V i w)
    (n N : ℕ) (hN : t n ≤ N) :
    ((Finset.univ.filter (fun q : Fin N → Bool => Fail M V n (bitsExt q))).card : ℝ) ≤
      2 ^ N * (lam ^ n * avg (t 0) (V 0) / M) :=
  fail_card_le ht hlam.le (by linarith) hV0 hdep
    (fun i w hw => le_mul_of_sublinear hA hB hlam (hθ i) hM1 hM hw (hcond i w)) n N hN

/-- **One arm, Hart's tail `p_n ≤ C λ^n`.** Times `t` with `0 < t 0`, `4 t_i ≤ t_{i+1}` and
`ϑ^{t_{i+1} - t_i} ≤ λ/2`; potential `V_i = armV h e₀ (t i)`; threshold `M` as in
`sublinear_fail_card` with `A = 1/(2(1-ϑ))`, `B = 2e^{1/8}`. -/
theorem one_arm_fail_card (h e₀ : ℝ) {t : ℕ → ℕ} {lam M : ℝ} (ht0 : 0 < t 0)
    (ht : ∀ i, 4 * t i ≤ t (i + 1)) (hlam : 0 < lam)
    (hθ : ∀ i, rhoConst ^ (t (i + 1) - t i) ≤ lam / 2) (hM1 : 1 ≤ M)
    (hM : (2 * (1 / (2 * (1 - rhoConst)) + 2 * Real.exp (1 / 8)) / lam) ^ 2 ≤ M)
    (n N : ℕ) (hN : t n ≤ N) :
    ((Finset.univ.filter (fun q : Fin N → Bool =>
        Fail M (fun i => armV h e₀ (t i)) n (bitsExt q))).card : ℝ) ≤
      2 ^ N * (lam ^ n * avg (t 0) (armV h e₀ (t 0)) / M) := by
  have hmono : Monotone t := monotone_nat_of_le_succ fun i => by have := ht i; omega
  have hpos : ∀ i, 0 < t i := fun i => lt_of_lt_of_le ht0 (hmono (Nat.zero_le i))
  have hA : 0 ≤ 1 / (2 * (1 - rhoConst)) := by
    have := rhoConst_lt_one; apply div_nonneg zero_le_one; linarith
  refine sublinear_fail_card (θ := fun i => rhoConst ^ (t (i + 1) - t i)) hmono hA
    (by positivity) hlam hθ hM1 hM (fun i w => armV_nonneg _ _ _ _) (fun i => armV_dep _ _ _)
    ?_ n N hN
  intro i w
  have e : t i + (t (i + 1) - t i) = t (i + 1) := by have := ht i; omega
  have hc := armV_cond h e₀ (hpos i) (by rw [e]; exact ht i) w
  rw [e] at hc
  exact hc

/-- **Two arms (Hart's `V_i = Σ_arms`).** If each arm's potential satisfies the sublinear
conditional bound with constants `A, B, θ_i`, so does the sum with `2A, 2B, θ_i`, and the tail
bound follows. The arms need not be independent. -/
theorem two_arm_fail_card {t : ℕ → ℕ} {V₁ V₂ : ℕ → (ℕ → Bool) → ℝ} {θ : ℕ → ℝ} {A B lam M : ℝ}
    (ht : Monotone t) (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam) (hθ : ∀ i, θ i ≤ lam / 2)
    (hM1 : 1 ≤ M) (hM : (2 * (2 * A + 2 * B) / lam) ^ 2 ≤ M)
    (hV₁ : ∀ i w, 0 ≤ V₁ i w) (hV₂ : ∀ i w, 0 ≤ V₂ i w)
    (hdep₁ : ∀ i, DepBelow (t i) (V₁ i)) (hdep₂ : ∀ i, DepBelow (t i) (V₂ i))
    (hcond₁ : ∀ i w, avg (t (i + 1) - t i) (fun v => V₁ (i + 1) (join (t i) w v)) ≤
      A + B * Real.sqrt (V₁ i w) + θ i * V₁ i w)
    (hcond₂ : ∀ i w, avg (t (i + 1) - t i) (fun v => V₂ (i + 1) (join (t i) w v)) ≤
      A + B * Real.sqrt (V₂ i w) + θ i * V₂ i w)
    (n N : ℕ) (hN : t n ≤ N) :
    ((Finset.univ.filter (fun q : Fin N → Bool =>
        Fail M (fun i w => V₁ i w + V₂ i w) n (bitsExt q))).card : ℝ) ≤
      2 ^ N * (lam ^ n * avg (t 0) (fun w => V₁ 0 w + V₂ 0 w) / M) := by
  refine sublinear_fail_card ht (by linarith) (by linarith) hlam hθ hM1 hM
    (fun i w => add_nonneg (hV₁ i w) (hV₂ i w))
    (fun i w w' hw => by simp only [hdep₁ i w w' hw, hdep₂ i w w' hw]) ?_ n N hN
  intro i w
  rw [avg_add]
  have h1 := hcond₁ i w
  have h2 := hcond₂ i w
  have s1 : Real.sqrt (V₁ i w) ≤ Real.sqrt (V₁ i w + V₂ i w) :=
    Real.sqrt_le_sqrt (by linarith [hV₂ i w])
  have s2 : Real.sqrt (V₂ i w) ≤ Real.sqrt (V₁ i w + V₂ i w) :=
    Real.sqrt_le_sqrt (by linarith [hV₁ i w])
  have m1 := mul_le_mul_of_nonneg_left s1 hB
  have m2 := mul_le_mul_of_nonneg_left s2 hB
  nlinarith

/-- Two arms driven by the same fair bits (each with its own initial grade and error), at
Hart's times `t_i = 32^i T₀` with `ϑ^{31 T₀} ≤ λ/2` (n-4f83b66f7d: `ϑ^{31T₀} ≤ 32^{-3}/2`).
Fully proved instance of `two_arm_fail_card`. -/
theorem two_arm_shared_bits_fail_card (h₁ e₁ h₂ e₂ : ℝ) {T₀ : ℕ} {lam M : ℝ} (hT₀ : 0 < T₀)
    (hlam : 0 < lam) (hθ : rhoConst ^ (31 * T₀) ≤ lam / 2) (hM1 : 1 ≤ M)
    (hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / lam) ^ 2 ≤ M)
    (n N : ℕ) (hN : 32 ^ n * T₀ ≤ N) :
    ((Finset.univ.filter (fun q : Fin N → Bool =>
        Fail M (fun i w => armV h₁ e₁ (32 ^ i * T₀) w + armV h₂ e₂ (32 ^ i * T₀) w) n
          (bitsExt q))).card : ℝ) ≤
      2 ^ N * (lam ^ n * avg T₀ (fun w => armV h₁ e₁ T₀ w + armV h₂ e₂ T₀ w) / M) := by
  set t : ℕ → ℕ := fun i => 32 ^ i * T₀ with htdef
  have ht4 : ∀ i, 4 * t i ≤ t (i + 1) := fun i => by
    simp only [htdef, pow_succ]; nlinarith [Nat.zero_le (32 ^ i * T₀)]
  have hmono : Monotone t := monotone_nat_of_le_succ fun i => by have := ht4 i; omega
  have hpos : ∀ i, 0 < t i := fun i => by simp only [htdef]; positivity
  have hdiff : ∀ i, 31 * T₀ ≤ t (i + 1) - t i := fun i => by
    have h1 : 1 ≤ 32 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have e : t (i + 1) = t i + 31 * (32 ^ i * T₀) := by simp only [htdef, pow_succ]; ring
    have h2 : 31 * T₀ ≤ 31 * (32 ^ i * T₀) := by nlinarith
    omega
  have hθi : ∀ i, rhoConst ^ (t (i + 1) - t i) ≤ lam / 2 := fun i =>
    (pow_le_pow_of_le_one rhoConst_pos.le rhoConst_lt_one.le (hdiff i)).trans hθ
  have hA : 0 ≤ 1 / (2 * (1 - rhoConst)) := by
    have := rhoConst_lt_one; apply div_nonneg zero_le_one; linarith
  have hcond : ∀ (hh ee : ℝ) i w, avg (t (i + 1) - t i)
      (fun v => armV hh ee (t (i + 1)) (join (t i) w v)) ≤
      1 / (2 * (1 - rhoConst)) + 2 * Real.exp (1 / 8) * Real.sqrt (armV hh ee (t i) w) +
        rhoConst ^ (t (i + 1) - t i) * armV hh ee (t i) w := by
    intro hh ee i w
    have e : t i + (t (i + 1) - t i) = t (i + 1) := by have := ht4 i; omega
    have hc := armV_cond hh ee (hpos i) (by rw [e]; exact ht4 i) w
    rw [e] at hc
    exact hc
  have := two_arm_fail_card (V₁ := fun i => armV h₁ e₁ (t i)) (V₂ := fun i => armV h₂ e₂ (t i))
    (θ := fun i => rhoConst ^ (t (i + 1) - t i)) hmono hA (by positivity) hlam hθi hM1 hM
    (fun i w => armV_nonneg _ _ _ _) (fun i w => armV_nonneg _ _ _ _)
    (fun i => armV_dep _ _ _) (fun i => armV_dep _ _ _)
    (hcond h₁ e₁) (hcond h₂ e₂) n N hN
  simpa [htdef] using this

end CollatzConjecture.AffineCriterion.HartTransfer.Supermart

#print axioms CollatzConjecture.AffineCriterion.HartTransfer.Supermart.fail_card_le
#print axioms CollatzConjecture.AffineCriterion.HartTransfer.Supermart.one_arm_fail_card
#print axioms CollatzConjecture.AffineCriterion.HartTransfer.Supermart.two_arm_shared_bits_fail_card
