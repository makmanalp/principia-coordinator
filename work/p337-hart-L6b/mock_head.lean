import Mathlib
namespace CollatzConjecture.AffineCriterion.HartTransfer.Charge
noncomputable def vfl (r : ℝ) (j : ℕ) : ℕ := ⌊(3 : ℝ) ^ j * r⌋₊
noncomputable def band (H T₀ : ℕ) (M : ℝ) (i : ℕ) : Finset ℕ :=
  (Finset.range (H + 32 ^ i * T₀ + 1)).filter
    (fun j => |(j : ℝ) - ((32 ^ i * T₀ : ℕ) : ℝ) / 2| ≤
      Real.sqrt ((32 ^ i * T₀ : ℕ) : ℝ) * Real.log M)
end CollatzConjecture.AffineCriterion.HartTransfer.Charge
