import Mathlib

namespace CollatzConjecture

def shortcutStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

namespace LevelTemplateDistance

open Finset

def oddCount (x : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, if x i % 2 = 1 then 1 else 0

def tcount (K S : ℕ) (b : ℤ) (n : ℕ) : ℤ := ((n : ℤ) * K + b) / S - b / S

structure MinCycle (x : ℕ → ℕ) (S : ℕ) : Prop where
  S_pos : 0 < S
  step : ∀ i, x (i + 1) = shortcutStep (x i)
  per : x S = x 0
  pos : 0 < x 0
  dist : ∀ i j, i < j → j < S → x i ≠ x j
  min : ∀ i, i < S → x 0 ≤ x i

def early (x : ℕ → ℕ) (S : ℕ) (b a : ℤ) : ℕ :=
  ((range S).filter (fun n => x n % 2 = 1 ∧
    (oddCount x (n + 1) : ℤ) = tcount (oddCount x S) S b (n + 1) + a + 1)).card

def late (x : ℕ → ℕ) (S : ℕ) (b a : ℤ) : ℕ :=
  ((range S).filter (fun n => x n % 2 = 1 ∧
    (oddCount x (n + 1) : ℤ) = tcount (oddCount x S) S b (n + 1) + a)).card

theorem two_level_sparse {x : ℕ → ℕ} {S : ℕ} (hc : MinCycle x S) (b a : ℤ)
    (hlo : ∀ n, tcount (oddCount x S) S b n + a ≤ oddCount x n)
    (hhi : ∀ n, (oddCount x n : ℤ) ≤ tcount (oddCount x S) S b (n + 1) + a)
    {c μ : ℝ} (hc0 : 0 < c)
    (hΛ : c * (oddCount x S : ℝ) ^ (-μ) ≤ S * Real.log 2 - oddCount x S * Real.log 3) :
    Real.logb 2 3 * oddCount x S - 2 <
      (2 * ((min (late x S b a) (early x S b a) : ℕ) : ℝ) + 1) *
        ((μ + 7 / 6) * Real.logb 2 (oddCount x S) +
          (2 * Real.logb 2 3 + 1 + 1 / (3 * Real.log 2) + Real.logb 2 5 / 6 -
            Real.logb 2 (3 * c))) := by
  sorry

end LevelTemplateDistance
end CollatzConjecture
