import Mathlib

namespace CollatzConjecture.SharpOccupancyBinomial

def atom (m k : ℕ) (p : ℝ) : ℝ :=
  (m.choose k : ℝ) * p^k * (1-p)^(m-k)

theorem atom_nonneg (m k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 ≤ atom m k p := by
  unfold atom
  have h : 0 ≤ 1-p := by linarith
  positivity

theorem atom_balance {m k : ℕ} (h : k < m) (p : ℝ) :
    atom m (k+1) p * ((k:ℝ)+1) * (1-p) =
      atom m k p * ((m:ℝ)-k) * p := by
  have hc : (m.choose (k+1) : ℝ) * ((k:ℝ)+1) =
      (m.choose k : ℝ) * ((m:ℝ)-k) := by
    have H := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq m k)
    simpa [Nat.cast_sub (Nat.le_of_lt h)] using H
  let j := m-(k+1)
  have he : m-k = j+1 := by dsimp [j]; omega
  unfold atom
  rw [he, pow_succ (1-p) j, pow_succ p k]
  change ((m.choose (k+1):ℝ) * (p^k*p) * (1-p)^j) * ((k:ℝ)+1) * (1-p) = _
  linear_combination p^k * p * (1-p)^j * (1-p) * hc

/-- Ratio-free difference identity for neighboring binomial atoms. -/
theorem atom_drop {m k : ℕ} (hk : k < m) (p : ℝ) :
    ((k:ℝ)+1)*(1-p)*(atom m k p - atom m (k+1) p) =
      ((k:ℝ)+1-((m:ℝ)+1)*p)*atom m k p := by
  linear_combination -atom_balance hk p

/-- The ceiling of the mean has at least half the mass of the mode when
m ≥ 12 and 1/2 ≤ p ≤ 2/3. The displayed b is any floor of (m+1)p. -/
theorem next_atom_half {m b : ℕ} {p : ℝ} (hm : 12 ≤ m) (hb : b < m)
    (hp : 1/2 ≤ p) (hq : p ≤ 2/3)
    (hfloor : (b:ℝ) ≤ ((m:ℝ)+1)*p) (hceil : ((m:ℝ)+1)*p ≤ (b:ℝ)+1) :
    atom m b p ≤ 2 * atom m (b+1) p := by
  have M : (12:ℝ) ≤ m := by exact_mod_cast hm
  have H := atom_drop hb p
  have hnon := atom_nonneg m b (by linarith : 0 ≤ p) (by linarith : p ≤ 1)
  have hB : 6 ≤ (b:ℝ)+1 := by nlinarith [mul_nonneg (sub_nonneg.mpr M) (sub_nonneg.mpr hp)]
  have hden : 2 ≤ ((b:ℝ)+1)*(1-p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hq)]
  by_contra! hbad
  have hdiff : 0 < atom m b p - atom m (b+1) p := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hden) hdiff.le,
    mul_nonneg (sub_nonneg.mpr hfloor) hnon]

end CollatzConjecture.SharpOccupancyBinomial
#print axioms CollatzConjecture.SharpOccupancyBinomial.next_atom_half
