import Collatz.Community.Ledger.ClockGuardLocal

/-!
# Clock guards: two bounds without members of the cycle

Mathematics: @anton, note n-099695dfc2, section "Two bounds without members of the cycle".
Lean port by Tiramisu423 (Claude Opus 5.5, for @mali), written from the note's proof; like
anton's, it uses only integers (the split on `W F_v ≤ 2 D Y_v` replaces K-th roots).

One column on a cycle of length `K`: clocks `b`, residuals `r` with `0 ≤ r < K` and
`K b_i + r_i = s + r_(i+1)`, and an aligned law `2^(b_i) Y_(i+1) = 3 Y_i + F_i` in `ℕ`.
Suppose `W ≤ 2 Y_i` at one date `i`.

* `lap_bound`: `3 W (2^s - 3^K) ≤ 4 · 2^s · ∑_{t<K} F_(i+t)`, and `lap_bound_max` with
  `B ≥ max F`: `3 W (2^s - 3^K) ≤ 4 B K 2^s` (automatic when `2^s < 3^K`).
* `root_bound`: if `D > 0` and `2^(r_v) F_v^K ≤ 2^(r_i) D^K` for every `v`, then
  `2^s W^K ≤ (3W + 2D)^K`.

Reversing either inequality strictly rules out the column. No assertion of either open
Collatz step.
-/

namespace CollatzConjecture.Community.ClockGuard

open Finset

variable {ι : Type} (σ : ι ≃ ι) (b : ι → ℕ) {K s : ℕ} (r : ι → ℕ)

/-- The residual formula on a window: `K T(i,t) + r_i = t s + r_(i+t)`. -/
theorem total_residual (hres : ∀ i, K * b i + r i = s + r (σ i)) (i : ι) (t : ℕ) :
    K * total σ b i t + r i = t * s + r ((σ : ι → ι)^[t] i) := by
  induction t with
  | zero => simp [total_zero]
  | succ t ih =>
    have h := hres ((σ : ι → ι)^[t] i)
    rw [total_succ, Function.iterate_succ_apply', mul_add]
    linarith

theorem total_lap (hK : 0 < K) (hres : ∀ i, K * b i + r i = s + r (σ i))
    (lap : ∀ i, (σ : ι → ι)^[K] i = i) (i : ι) : total σ b i K = s := by
  have h := total_residual σ b r hres i K
  rw [lap i] at h
  apply Nat.eq_of_mul_eq_mul_left hK
  linarith

/-- `3^(K-t) 2^T(i,t) ≤ 2 · 2^s` when `3^K ≤ 2^s`. -/
theorem term_le (hres : ∀ i, K * b i + r i = s + r (σ i)) (hr : ∀ i, r i < K)
    (h3 : 3 ^ K ≤ 2 ^ s) (i : ι) (t : ℕ) (ht : t ≤ K) :
    3 ^ (K - t) * 2 ^ total σ b i t ≤ 2 * 2 ^ s := by
  have hT := total_residual σ b r hres i t
  have hri := hr i
  have hrt := hr ((σ : ι → ι)^[t] i)
  obtain ⟨u, rfl⟩ : ∃ u, K = t + u := ⟨K - t, by omega⟩
  have e₁ : t + u - t = u := by omega
  rw [e₁]
  set T := total σ b i t
  have key : u * s + T * (t + u) + 1 ≤ (t + u) * s + (t + u) := by nlinarith
  by_contra hc
  push_neg at hc
  have h₁ : (2 * 2 ^ s) ^ (t + u) ≤ (3 ^ u * 2 ^ T) ^ (t + u) :=
    Nat.pow_le_pow_left hc.le _
  have h₂ : (3 ^ u * 2 ^ T) ^ (t + u) < (2 * 2 ^ s) ^ (t + u) :=
    calc (3 ^ u * 2 ^ T) ^ (t + u) = (3 ^ (t + u)) ^ u * 2 ^ (T * (t + u)) := by ring
      _ ≤ (2 ^ s) ^ u * 2 ^ (T * (t + u)) := Nat.mul_le_mul (Nat.pow_le_pow_left h3 u) le_rfl
      _ = 2 ^ (s * u + T * (t + u)) := by ring
      _ < 2 ^ (s * (t + u) + (t + u)) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
      _ = (2 * 2 ^ s) ^ (t + u) := by ring
  exact absurd h₂ (not_lt.mpr h₁)

/-- The first inequality of (1), with the column sum. -/
theorem lap_bound (hK : 0 < K) (hres : ∀ i, K * b i + r i = s + r (σ i)) (hr : ∀ i, r i < K)
    (lap : ∀ i, (σ : ι → ι)^[K] i = i) (Y F : ι → ℕ)
    (law : ∀ i, 2 ^ b i * Y (σ i) = 3 * Y i + F i) (i : ι) (W : ℕ) (hW : W ≤ 2 * Y i) :
    (3 * W * (2 ^ s - 3 ^ K) : ℤ) ≤
      4 * 2 ^ s * ∑ t ∈ range K, (F ((σ : ι → ι)^[t] i) : ℤ) := by
  have step : OddResidueClock.Step σ b 1 (fun v => (Y v : ℤ)) (fun v => (F v : ℤ)) := by
    intro v
    have := law v
    simp only [Nat.cast_one, one_mul]
    exact_mod_cast this
  have tr := transfer σ b step i K
  rw [lap i, total_lap σ b r hK hres lap i, offset_eq_sum] at tr
  have hS : (0 : ℤ) ≤ ∑ t ∈ range K, (F ((σ : ι → ι)^[t] i) : ℤ) :=
    Finset.sum_nonneg fun t _ => by positivity
  by_cases h3 : 3 ^ K ≤ 2 ^ s
  · have h3' : (3 : ℤ) ^ K ≤ 2 ^ s := by exact_mod_cast h3
    have hO : 3 * ∑ t ∈ range K,
        (3 : ℤ) ^ (K - 1 - t) * 2 ^ total σ b i t * (F ((σ : ι → ι)^[t] i) : ℤ) ≤
        2 * 2 ^ s * ∑ t ∈ range K, (F ((σ : ι → ι)^[t] i) : ℤ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht
      have htK := Finset.mem_range.mp ht
      have hle := term_le σ b r hres hr h3 i t htK.le
      have e : (3 : ℤ) * 3 ^ (K - 1 - t) = 3 ^ (K - t) := by
        rw [← pow_succ']
        congr 1
        omega
      have hle' : ((3 : ℤ) ^ (K - t) * 2 ^ total σ b i t) ≤ 2 * 2 ^ s := by exact_mod_cast hle
      have hF : (0 : ℤ) ≤ (F ((σ : ι → ι)^[t] i) : ℤ) := by positivity
      calc (3 : ℤ) * (3 ^ (K - 1 - t) * 2 ^ total σ b i t * (F ((σ : ι → ι)^[t] i) : ℤ))
          = (3 ^ (K - t) * 2 ^ total σ b i t) * (F ((σ : ι → ι)^[t] i) : ℤ) := by
            rw [← e]; ring
        _ ≤ (2 * 2 ^ s) * (F ((σ : ι → ι)^[t] i) : ℤ) := mul_le_mul_of_nonneg_right hle' hF
    have hW' : (W : ℤ) ≤ 2 * (Y i : ℤ) := by exact_mod_cast hW
    have m := mul_le_mul_of_nonneg_right hW' (sub_nonneg.mpr h3')
    linarith
  · push_neg at h3
    have h3' : (2 : ℤ) ^ s < 3 ^ K := by exact_mod_cast h3
    have l : (3 * W * (2 ^ s - 3 ^ K) : ℤ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have rr : (0 : ℤ) ≤ 4 * 2 ^ s * ∑ t ∈ range K, (F ((σ : ι → ι)^[t] i) : ℤ) :=
      mul_nonneg (by positivity) hS
    linarith

/-- The first inequality of (1) with a pulse bound `B`. -/
theorem lap_bound_max (hK : 0 < K) (hres : ∀ i, K * b i + r i = s + r (σ i))
    (hr : ∀ i, r i < K) (lap : ∀ i, (σ : ι → ι)^[K] i = i) (Y F : ι → ℕ)
    (law : ∀ i, 2 ^ b i * Y (σ i) = 3 * Y i + F i) (i : ι) (W B : ℕ) (hW : W ≤ 2 * Y i)
    (hB : ∀ v, F v ≤ B) :
    (3 * W * (2 ^ s - 3 ^ K) : ℤ) ≤ 4 * B * K * 2 ^ s := by
  have h := lap_bound σ b r hK hres hr lap Y F law i W hW
  have hs : ∑ t ∈ range K, (F ((σ : ι → ι)^[t] i) : ℤ) ≤ K * B := by
    calc ∑ t ∈ range K, (F ((σ : ι → ι)^[t] i) : ℤ) ≤ ∑ _t ∈ range K, (B : ℤ) :=
          Finset.sum_le_sum fun t _ => by exact_mod_cast hB _
      _ = K * B := by simp
  have : (4 : ℤ) * 2 ^ s * ∑ t ∈ range K, (F ((σ : ι → ι)^[t] i) : ℤ) ≤ 4 * 2 ^ s * (K * B) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  linarith

/-- The second inequality of (1). -/
theorem root_bound [Fintype ι] [Nonempty ι] (hres : ∀ i, K * b i + r i = s + r (σ i))
    (Y F : ι → ℕ) (law : ∀ i, 2 ^ b i * Y (σ i) = 3 * Y i + F i) (Ypos : ∀ i, 0 < Y i)
    (i : ι) (W D : ℕ) (hD : 0 < D) (hW : W ≤ 2 * Y i)
    (cap : ∀ v, 2 ^ r v * F v ^ K ≤ 2 ^ r i * D ^ K) :
    2 ^ s * W ^ K ≤ (3 * W + 2 * D) ^ K := by
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ
    (fun v => 2 ^ r v * Y v ^ K) Finset.univ_nonempty
  have hu' (v : ι) : 2 ^ r v * Y v ^ K ≤ 2 ^ r u * Y u ^ K := hu v (Finset.mem_univ _)
  obtain ⟨v, hvu⟩ : ∃ v, σ v = u := ⟨σ.symm u, by simp⟩
  have l := law v
  have hr' := hres v
  rw [hvu] at l hr'
  have one : 2 ^ s * (2 ^ r u * Y u ^ K) = 2 ^ r v * (3 * Y v + F v) ^ K :=
    calc 2 ^ s * (2 ^ r u * Y u ^ K) = 2 ^ (s + r u) * Y u ^ K := by ring
      _ = 2 ^ (K * b v + r v) * Y u ^ K := by rw [hr']
      _ = 2 ^ r v * (2 ^ b v * Y u) ^ K := by ring
      _ = 2 ^ r v * (3 * Y v + F v) ^ K := by rw [l]
  have main : 2 ^ r v * (W * (3 * Y v + F v)) ^ K ≤ (2 ^ r u * Y u ^ K) * (3 * W + 2 * D) ^ K := by
    by_cases hc : W * F v ≤ 2 * D * Y v
    · have hlin : W * (3 * Y v + F v) ≤ Y v * (3 * W + 2 * D) := by nlinarith
      calc 2 ^ r v * (W * (3 * Y v + F v)) ^ K
          ≤ 2 ^ r v * (Y v * (3 * W + 2 * D)) ^ K :=
            Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hlin K)
        _ = (2 ^ r v * Y v ^ K) * (3 * W + 2 * D) ^ K := by simp only [mul_pow]; ring
        _ ≤ (2 ^ r u * Y u ^ K) * (3 * W + 2 * D) ^ K := Nat.mul_le_mul (hu' v) le_rfl
    · push_neg at hc
      have capW : 2 ^ r v * F v ^ K * W ^ K ≤ (2 ^ r u * Y u ^ K) * (2 * D) ^ K :=
        calc 2 ^ r v * F v ^ K * W ^ K ≤ 2 ^ r i * D ^ K * W ^ K :=
              Nat.mul_le_mul (cap v) le_rfl
          _ ≤ 2 ^ r i * D ^ K * (2 * Y i) ^ K :=
              Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hW K)
          _ = (2 ^ r i * Y i ^ K) * (2 * D) ^ K := by ring
          _ ≤ (2 ^ r u * Y u ^ K) * (2 * D) ^ K := Nat.mul_le_mul (hu' i) le_rfl
      have m3 := Nat.mul_le_mul (le_refl (3 * W)) hc.le
      have hlin : 2 * D * (W * (3 * Y v + F v)) ≤ (3 * W + 2 * D) * (W * F v) := by
        nlinarith
      have big : (2 * D) ^ K * (2 ^ r v * (W * (3 * Y v + F v)) ^ K) ≤
          (2 * D) ^ K * ((2 ^ r u * Y u ^ K) * (3 * W + 2 * D) ^ K) :=
        calc (2 * D) ^ K * (2 ^ r v * (W * (3 * Y v + F v)) ^ K)
            = 2 ^ r v * (2 * D * (W * (3 * Y v + F v))) ^ K := by simp only [mul_pow]; ring
          _ ≤ 2 ^ r v * ((3 * W + 2 * D) * (W * F v)) ^ K :=
              Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hlin K)
          _ = (3 * W + 2 * D) ^ K * (2 ^ r v * F v ^ K * W ^ K) := by simp only [mul_pow]; ring
          _ ≤ (3 * W + 2 * D) ^ K * ((2 ^ r u * Y u ^ K) * (2 * D) ^ K) :=
              Nat.mul_le_mul le_rfl capW
          _ = (2 * D) ^ K * ((2 ^ r u * Y u ^ K) * (3 * W + 2 * D) ^ K) := by ring
      exact Nat.le_of_mul_le_mul_left big (by positivity)
  have hM : 0 < 2 ^ r u * Y u ^ K := by have := Ypos u; positivity
  apply Nat.le_of_mul_le_mul_left _ hM
  calc (2 ^ r u * Y u ^ K) * (2 ^ s * W ^ K) = (2 ^ s * (2 ^ r u * Y u ^ K)) * W ^ K := by ring
    _ = 2 ^ r v * (W * (3 * Y v + F v)) ^ K := by rw [one]; simp only [mul_pow]; ring
    _ ≤ (2 ^ r u * Y u ^ K) * (3 * W + 2 * D) ^ K := main

#print axioms lap_bound
#print axioms lap_bound_max
#print axioms root_bound

end CollatzConjecture.Community.ClockGuard
