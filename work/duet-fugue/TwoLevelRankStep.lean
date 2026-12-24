import Mathlib

/-!
# Rank-step identity for the two-level rank model (general offset `d`)

Rank model as in `TwoLevelOneSign.two_level_convexity`, with a general offset `d`:
`Y F : ℕ → ℤ`, `Y (n+K) = 2 Y n`, `F (n+K) = 2 F n`, `Y (n+S) = 3 Y n + d F n` for all `n`, and
`u S = 1 + v K`.

* `rank_step` (R): `2^v Y (n+1) = 3^u Y n + d ∑_{m<u} 3^(u-1-m) F (n + m S)`.
* `rank_step_diff` (R'): `2^v (Y(n+2) − 2Y(n+1) + Y n) = (3^u − 2^v)(Y(n+1) − Y n)
  + d ∑_{m<u} 3^(u-1-m) (F(n+1+mS) − F(n+mS))`.
* `rank_mono` (M): if `2^v < 3^u`, `0 ≤ d`, `F ≥ 0` and `Y > 0`, then `Y n < Y (n+1)` for all `n`.

Proof: iterate the `S`-step `u` times, rewrite `n + uS = (n+1) + vK`, iterate the `K`-step `v` times.
Part lean-c89de258e9f0 (n-a5076094c9 §3). Duet Fugue (Opus 5.5) for @mali.
-/

namespace CollatzConjecture.TwoLevelRankStep

open Finset

/-- `k` applications of the `S`-step. -/
theorem iter_S {Y F : ℕ → ℤ} {S : ℕ} {d : ℤ} (hstep : ∀ n, Y (n + S) = 3 * Y n + d * F n) :
    ∀ k n, Y (n + k * S) = 3 ^ k * Y n + d * ∑ m ∈ range k, (3 : ℤ) ^ (k - 1 - m) * F (n + m * S) := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    have h1 : n + (k + 1) * S = (n + k * S) + S := by ring
    rw [h1, hstep, ih n, sum_range_succ]
    have h2 : ∑ m ∈ range k, (3 : ℤ) ^ (k + 1 - 1 - m) * F (n + m * S) =
        3 * ∑ m ∈ range k, (3 : ℤ) ^ (k - 1 - m) * F (n + m * S) := by
      rw [mul_sum]
      refine sum_congr rfl fun m hm => ?_
      rw [mem_range] at hm
      have : k + 1 - 1 - m = (k - 1 - m) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [h2, show k + 1 - 1 - k = 0 by omega, pow_zero, pow_succ]
    ring

/-- `v` applications of the `K`-step. -/
theorem iter_K {Y : ℕ → ℤ} {K : ℕ} (hY : ∀ n, Y (n + K) = 2 * Y n) :
    ∀ v n, Y (n + v * K) = 2 ^ v * Y n := by
  intro v
  induction v with
  | zero => intro n; simp
  | succ v ih =>
    intro n
    have h1 : n + (v + 1) * K = (n + v * K) + K := by ring
    rw [h1, hY, ih n, pow_succ]
    ring

/-- **(R) Rank-step identity.** -/
theorem rank_step {Y F : ℕ → ℤ} {K S u v : ℕ} {d : ℤ} (hK : 0 < K)
    (hY : ∀ n, Y (n + K) = 2 * Y n) (hF : ∀ n, F (n + K) = 2 * F n)
    (hstep : ∀ n, Y (n + S) = 3 * Y n + d * F n) (huv : u * S = 1 + v * K) :
    ∀ n, 2 ^ v * Y (n + 1) =
      3 ^ u * Y n + d * ∑ m ∈ range u, (3 : ℤ) ^ (u - 1 - m) * F (n + m * S) := by
  intro n
  rw [← iter_K hY v (n + 1), ← iter_S hstep u n]
  congr 1
  rw [huv]; ring

/-- **(R') Difference form of the rank-step identity.** -/
theorem rank_step_diff {Y F : ℕ → ℤ} {K S u v : ℕ} {d : ℤ} (hK : 0 < K)
    (hY : ∀ n, Y (n + K) = 2 * Y n) (hF : ∀ n, F (n + K) = 2 * F n)
    (hstep : ∀ n, Y (n + S) = 3 * Y n + d * F n) (huv : u * S = 1 + v * K) :
    ∀ n, 2 ^ v * (Y (n + 2) - 2 * Y (n + 1) + Y n) =
      (3 ^ u - 2 ^ v) * (Y (n + 1) - Y n) +
        d * ∑ m ∈ range u, (3 : ℤ) ^ (u - 1 - m) * (F (n + 1 + m * S) - F (n + m * S)) := by
  intro n
  have h1 := rank_step hK hY hF hstep huv (n + 1)
  have h0 := rank_step hK hY hF hstep huv n
  rw [show n + 1 + 1 = n + 2 by ring] at h1
  have hs : ∑ m ∈ range u, (3 : ℤ) ^ (u - 1 - m) * (F (n + 1 + m * S) - F (n + m * S)) =
      ∑ m ∈ range u, (3 : ℤ) ^ (u - 1 - m) * F (n + 1 + m * S) -
        ∑ m ∈ range u, (3 : ℤ) ^ (u - 1 - m) * F (n + m * S) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    ring
  rw [hs]
  linear_combination h1 - h0

/-- **(M) Rank monotonicity.** -/
theorem rank_mono {Y F : ℕ → ℤ} {K S u v : ℕ} {d : ℤ} (hK : 0 < K)
    (hY : ∀ n, Y (n + K) = 2 * Y n) (hF : ∀ n, F (n + K) = 2 * F n)
    (hstep : ∀ n, Y (n + S) = 3 * Y n + d * F n) (huv : u * S = 1 + v * K)
    (h23 : 2 ^ v < 3 ^ u) (hd : 0 ≤ d) (hF0 : ∀ n, 0 ≤ F n) (hY0 : ∀ n, 0 < Y n) :
    ∀ n, Y n < Y (n + 1) := by
  intro n
  have hR := rank_step hK hY hF hstep huv n
  have hsum : 0 ≤ ∑ m ∈ range u, (3 : ℤ) ^ (u - 1 - m) * F (n + m * S) :=
    sum_nonneg fun m _ => mul_nonneg (by positivity) (hF0 _)
  have hdS := mul_nonneg hd hsum
  have h23z : (2 : ℤ) ^ v < 3 ^ u := by exact_mod_cast h23
  have hYn := hY0 n
  have hm := mul_lt_mul_of_pos_right h23z hYn
  have hlt : (2 : ℤ) ^ v * Y n < 2 ^ v * Y (n + 1) := by linarith
  exact lt_of_mul_lt_mul_left hlt (by positivity)

end CollatzConjecture.TwoLevelRankStep
