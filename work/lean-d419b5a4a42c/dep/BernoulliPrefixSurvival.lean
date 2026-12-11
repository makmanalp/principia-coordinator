import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A finite-product prefix-survival bound for a centered Bernoulli walk. -/

namespace CollatzConjecture.BernoulliPrefixSurvival

noncomputable section

open Classical

/-- Expectation over exactly `n` independent bits, with true having weight `p`. -/
def productAverage (p : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, value => value []
  | n + 1, value =>
      p * productAverage p n (fun bits => value (true :: bits)) +
        (1 - p) * productAverage p n (fun bits => value (false :: bits))

@[simp] theorem productAverage_const (p c : ℝ) (n : ℕ) :
    productAverage p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [productAverage, ih]
    ring

/-- The increment on true is `a`, and the increment on false is `b`. -/
def step (a b : ℝ) (bit : Bool) : ℝ := if bit then a else b

theorem centered_step (p ε : ℝ) (bit : Bool) :
    step (ε * (1-p)) (-ε * p) bit = ε * ((if bit then (1 : ℝ) else 0) - p) := by
  cases bit <;> simp [step]

/-- All prefixes, including the empty and full prefixes, stay at or above zero. -/
def prefixOK (a b x : ℝ) (bits : List Bool) : Prop :=
  ∀ j ≤ bits.length, 0 ≤ x + ((bits.take j).map (step a b)).sum

private theorem prefixOK_cons (a b x : ℝ) (bit : Bool) (bits : List Bool) :
    prefixOK a b x (bit :: bits) ↔ 0 ≤ x ∧ prefixOK a b (x + step a b bit) bits := by
  unfold prefixOK
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h 0 (Nat.zero_le _)
    · intro j hj
      have hj' : j + 1 ≤ (bit :: bits).length := by simpa using hj
      simpa [add_assoc] using h (j + 1) hj'
  · rintro ⟨hx, h⟩ j hj
    cases j with
    | zero => simpa using hx
    | succ j =>
      have hj' : j ≤ bits.length := by simpa using hj
      simpa [add_assoc] using h j hj'

/-- Probability of surviving the current value and the next `n` steps. -/
def survive (p a b : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if 0 ≤ x then 1 else 0
  | n + 1, x =>
      if 0 ≤ x then p * survive p a b n (x + a) + (1 - p) * survive p a b n (x + b)
      else 0

theorem productAverage_survive (p a b x : ℝ) (n : ℕ) :
    productAverage p n (fun bits => if prefixOK a b x bits then 1 else 0) =
      survive p a b n x := by
  induction n generalizing x with
  | zero =>
    simp [productAverage, survive, prefixOK]
  | succ n ih =>
    by_cases hx : 0 ≤ x
    · simp [productAverage, survive, prefixOK_cons, hx, step, ih]
    · simp [productAverage, survive, prefixOK_cons, hx]

theorem survive_bounds (p a b : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) (x : ℝ) :
    0 ≤ survive p a b n x ∧ survive p a b n x ≤ 1 := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp'
  induction n generalizing x with
  | zero =>
    by_cases hx : 0 ≤ x <;> simp [survive, hx]
  | succ n ih =>
    by_cases hx : 0 ≤ x
    · rw [survive, ite_eq_left hx]
      obtain ⟨ha₀, ha₁⟩ := ih (x + a)
      obtain ⟨hb₀, hb₁⟩ := ih (x + b)
      refine ⟨add_nonneg (mul_nonneg hp ha₀) (mul_nonneg hq hb₀), ?_⟩
      calc
        _ ≤ p * 1 + (1 - p) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ha₁ hp) (mul_le_mul_of_nonneg_left hb₁ hq)
        _ = 1 := by ring
    · simp [survive, hx]

private def potential (H x : ℝ) : ℝ := (x + 1) * (H + 1 - x)

private theorem potential_nonneg {H x : ℝ} (hl : -1 ≤ x) (hu : x ≤ H + 1) :
    0 ≤ potential H x := by
  unfold potential
  exact mul_nonneg (by linarith) (sub_nonneg.mpr hu)

private theorem linear_average (p a b x : ℝ) (mean : p * a + (1 - p) * b = 0) :
    p * (x + a + 1) + (1 - p) * (x + b + 1) = x + 1 := by
  calc
    _ = x + 1 + (p * a + (1 - p) * b) := by ring
    _ = _ := by rw [mean, add_zero]

private theorem potential_average (p a b v H x : ℝ)
    (mean : p * a + (1 - p) * b = 0) (variance : p * a^2 + (1 - p) * b^2 = v) :
    p * potential H (x + a) + (1 - p) * potential H (x + b) = potential H x - v := by
  calc
    _ = potential H x + (H - 2 * x) * (p * a + (1 - p) * b) -
        (p * a^2 + (1 - p) * b^2) := by unfold potential; ring
    _ = _ := by rw [mean, variance, mul_zero, add_zero]

/-- The potential drops by the one-step variance. Its overshoot band is wide
enough to handle both exits, using the probability bound of one at the top. -/
private theorem height_bound (p a b v H : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hv : 0 ≤ v) (hH : 0 ≤ H)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (mean : p * a + (1 - p) * b = 0) (variance : p * a^2 + (1 - p) * b^2 = v)
    (n : ℕ) (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ H + 1) :
    (n : ℝ) * v * H * survive p a b n x ≤ (n : ℝ) * v * (x + 1) + H * potential H x := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp'
  induction n generalizing x with
  | zero =>
    simpa using mul_nonneg hH (potential_nonneg hl hu)
  | succ n ih =>
    have pot : 0 ≤ H * potential H x := mul_nonneg hH (potential_nonneg hl hu)
    have hx1 : 0 ≤ x + 1 := by linarith
    have hnv : 0 ≤ ((n + 1 : ℕ) : ℝ) * v := mul_nonneg (Nat.cast_nonneg _) hv
    have hs := (survive_bounds p a b hp hp' (n + 1) x).2
    by_cases hx : 0 ≤ x
    · by_cases ht : H ≤ x
      · calc
          _ ≤ ((n + 1 : ℕ) : ℝ) * v * H * 1 :=
            mul_le_mul_of_nonneg_left hs (mul_nonneg hnv hH)
          _ = ((n + 1 : ℕ) : ℝ) * v * H := mul_one _
          _ ≤ ((n + 1 : ℕ) : ℝ) * v * (x + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hnv
          _ ≤ _ := le_add_of_nonneg_right pot
      · have hstep : survive p a b (n + 1) x =
            p * survive p a b n (x + a) + (1 - p) * survive p a b n (x + b) := by
          simp only [survive, ite_eq_left hx]
        have hia := ih (x + a) (by linarith [ha.1]) (by linarith [ha.2])
        have hib := ih (x + b) (by linarith [hb.1]) (by linarith [hb.2])
        have havg : (n : ℝ) * v * H * survive p a b (n + 1) x ≤
            (n : ℝ) * v * (x + 1) + H * potential H x - H * v := by
          calc
            _ = p * ((n : ℝ) * v * H * survive p a b n (x + a)) +
                (1 - p) * ((n : ℝ) * v * H * survive p a b n (x + b)) := by rw [hstep]; ring
            _ ≤ p * ((n : ℝ) * v * (x + a + 1) + H * potential H (x + a)) +
                (1 - p) * ((n : ℝ) * v * (x + b + 1) + H * potential H (x + b)) :=
              add_le_add (mul_le_mul_of_nonneg_left hia hp) (mul_le_mul_of_nonneg_left hib hq)
            _ = (n : ℝ) * v * (p * (x + a + 1) + (1 - p) * (x + b + 1)) +
                H * (p * potential H (x + a) + (1 - p) * potential H (x + b)) := by ring
            _ = _ := by rw [linear_average p a b x mean, potential_average p a b v H x mean variance]; ring
        have hlast : v * H * survive p a b (n + 1) x ≤ v * H := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (mul_nonneg hv hH)
        have hinc : (n : ℝ) * v * (x + 1) ≤ ((n + 1 : ℕ) : ℝ) * v * (x + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hv) hx1
        calc
          _ = (n : ℝ) * v * H * survive p a b (n + 1) x +
              v * H * survive p a b (n + 1) x := by push_cast; ring
          _ ≤ ((n : ℝ) * v * (x + 1) + H * potential H x - H * v) + v * H :=
            add_le_add havg hlast
          _ = (n : ℝ) * v * (x + 1) + H * potential H x := by ring
          _ ≤ _ := add_le_add hinc le_rfl
    · simp only [survive, ite_eq_right hx, mul_zero]
      exact add_nonneg (mul_nonneg hnv hx1) pot

private theorem square_root_bound (p a b v : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hv : 0 < v)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (mean : p * a + (1 - p) * b = 0) (variance : p * a^2 + (1 - p) * b^2 = v)
    (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 ≤ x) :
    survive p a b n x ≤ (1 + 2/v) * (1 + x) / Real.sqrt n := by
  let H : ℝ := Real.sqrt n
  have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hH : 0 < H := Real.sqrt_pos.2 hn₀
  have hH₁ : 1 ≤ H := by simpa [H] using Real.sqrt_le_sqrt hn₁
  have hsq : H * H = (n : ℝ) := Real.mul_self_sqrt hn₀.le
  have hx₁ : 0 ≤ 1 + x := add_nonneg zero_le_one hx
  apply (le_div_iff₀ hH).2
  by_cases ht : H ≤ x
  · have hs := (survive_bounds p a b hp hp' n x).2
    calc
      _ ≤ 1 * H := mul_le_mul_of_nonneg_right hs hH.le
      _ = H := one_mul _
      _ ≤ 1 + x := by linarith
      _ = 1 * (1 + x) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (div_nonneg (by norm_num) hv.le)) hx₁
  · have hmain := height_bound p a b v H hp hp' hv.le hH.le ha hb mean variance
      n x (by linarith) (by linarith)
    have hpot : H * potential H x ≤ 2 * (n : ℝ) * (x + 1) := by
      calc
        _ = (H * (x + 1)) * (H + 1 - x) := by unfold potential; ring
        _ ≤ (H * (x + 1)) * (2 * H) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hH.le (by linarith))
        _ = 2 * (H * H) * (x + 1) := by ring
        _ = _ := by rw [hsq]
    have cancel : v * (1 + 2/v) = v + 2 := by field_simp [ne_of_gt hv]
    have crossed : ((n : ℝ) * v) * (survive p a b n x * H) ≤
        ((n : ℝ) * v) * ((1 + 2/v) * (1 + x)) := by
      calc
        _ = (n : ℝ) * v * H * survive p a b n x := by ring
        _ ≤ (n : ℝ) * v * (x + 1) + H * potential H x := hmain
        _ ≤ (n : ℝ) * v * (x + 1) + 2 * (n : ℝ) * (x + 1) := add_le_add le_rfl hpot
        _ = (n : ℝ) * (v + 2) * (x + 1) := by ring
        _ = _ := by rw [← cancel]; ring
    exact le_of_mul_le_mul_left crossed (mul_pos hn₀ hv)

/-- Explicit constant for either sign of the centered Bernoulli walk, on its
finite product space. The bound includes the starting height and all `n` prefixes. -/
theorem centered_bernoulli_prefix_bound (p ε x : ℝ) (n : ℕ)
    (hp : 0 < p) (hp' : p < 1) (hε : ε = 1 ∨ ε = -1)
    (hx : 0 ≤ x) (hn : 1 ≤ n) :
    productAverage p n
      (fun bits => if prefixOK (ε * (1-p)) (-ε * p) x bits then 1 else 0) ≤
      (1 + 2/(p*(1-p))) * (1 + x) / Real.sqrt n := by
  rw [productAverage_survive]
  have vpos : 0 < p * (1-p) := mul_pos hp (sub_pos.mpr hp')
  have ha : -1 ≤ ε * (1-p) ∧ ε * (1-p) ≤ 1 := by
    rcases hε with h | h <;> rw [h] <;> constructor <;> nlinarith
  have hb : -1 ≤ -ε * p ∧ -ε * p ≤ 1 := by
    rcases hε with h | h <;> rw [h] <;> constructor <;> nlinarith
  have mean : p * (ε * (1-p)) + (1-p) * (-ε * p) = 0 := by ring
  have variance : p * (ε * (1-p))^2 + (1-p) * (-ε * p)^2 = p * (1-p) := by
    rcases hε with h | h <;> rw [h] <;> ring
  exact square_root_bound p _ _ _ hp.le hp'.le vpos ha hb mean variance n hn x hx

#print axioms centered_bernoulli_prefix_bound

end
end CollatzConjecture.BernoulliPrefixSurvival
