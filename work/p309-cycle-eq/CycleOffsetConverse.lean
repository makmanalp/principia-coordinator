import Mathlib
import Collatz.Community.Ledger.CycleOffsetEquation

/-! # Periodic-word rigidity: the Böhm–Sontacchi cycle equation as an equivalence

`CycleOffsetEquation.cycle_eq` gives the forward cycle equation
`(2^k - slope) · n = offset` on the class `r = n mod 2^k`.  Here we add the pieces used as
input I1 in Pandoro307's critique n-a789459910 (64-step / 3x+1091 discussion):

* `pow_mul_iterate`: the affine form `2^k T^k(n) = 3^K n + N(w)` with `3^K = shortcutSlope k r`
  and `N(w) = offset k r`, both depending only on the parity word `w` of `n`, i.e. on `r`;
* `periodic_iff_of_mod`: for `n ≡ r (mod 2^k)`,
  `T^k n = n ↔ (2^k - 3^K) · n = N(w)` (over `ℤ`, no truncated subtraction);
* `cycle_eq_three_pow`: the same with `K` the number of odd steps written out;
* `not_periodic_of_not_dvd`: if `(2^k - 3^K) ∤ N(w)`, no start with word `w` has period `k`;
* `periodic_unique_in_class`: for `k ≥ 1` at most one start in each class mod `2^k` has
  period `k`, namely `N(w)/(2^k - 3^K)` (and then `2^k > 3^K`, `n ≤ N(w)` by
  `le_offset_of_cycle`);
* `periodic_of_candidate`: conversely the candidate `N(w)/(2^k - 3^K)`, if it is a natural
  number lying in the class `r`, is periodic. -/

namespace CollatzConjecture.CycleOffsetConverse

open CollatzConjecture AffineSyncSlope SlopeGrowthBound ParityVectorBijection CycleOffsetEquation

/-- Affine form of `T^k` on a class: `2^k T^k(n) = slope(r) · n + offset(r)`, `r = n mod 2^k`. -/
theorem pow_mul_iterate (k n : ℕ) :
    2 ^ k * shortcutStep^[k] n = shortcutSlope k (n % 2 ^ k) * n + offset k (n % 2 ^ k) := by
  rw [← offset_mod, ← slope_congr (Nat.mod_mod n (2 ^ k)).symm]
  have h := slope_mul_le_pow k n
  unfold offset
  omega

/-- **Periodic-word rigidity.** For `n ≡ r (mod 2^k)`: `T^k n = n` iff
`(2^k - slope(r)) · n = offset(r)` in `ℤ`. -/
theorem periodic_iff_of_mod {k n r : ℕ} (hr : n % 2 ^ k = r) :
    shortcutStep^[k] n = n ↔
      ((2 : ℤ) ^ k - shortcutSlope k r) * n = offset k r := by
  have h := pow_mul_iterate k n
  rw [hr] at h
  have hz : (2 : ℤ) ^ k * (shortcutStep^[k] n : ℤ) =
      (shortcutSlope k r : ℤ) * n + (offset k r : ℤ) := by exact_mod_cast h
  have hpos : (0 : ℤ) < 2 ^ k := by positivity
  constructor
  · intro hp
    rw [hp] at hz
    linarith
  · intro he
    have h2 : (2 : ℤ) ^ k * (shortcutStep^[k] n : ℤ) = 2 ^ k * (n : ℤ) := by linarith
    have h3 : (shortcutStep^[k] n : ℤ) = n := mul_left_cancel₀ hpos.ne' h2
    exact_mod_cast h3

/-- The cycle equation with the slope written as `3^K`, `K` the number of odd steps. -/
theorem cycle_eq_three_pow {k n : ℕ} (h : shortcutStep^[k] n = n) :
    ((2 : ℤ) ^ k - 3 ^ (∑ i ∈ Finset.range k, shortcutStep^[i] n % 2)) * n =
      offset k (n % 2 ^ k) := by
  have e := (periodic_iff_of_mod (k := k) (n := n) rfl).1 h
  rw [slope_congr (Nat.mod_mod n (2 ^ k)), slope_eq_three_pow_sum] at e
  exact_mod_cast e

/-- If `2^k - slope(r)` does not divide `offset(r)`, no start in the class `r` has period `k`. -/
theorem not_periodic_of_not_dvd {k r : ℕ}
    (hnd : ¬ ((2 : ℤ) ^ k - shortcutSlope k r) ∣ (offset k r : ℤ)) :
    ∀ n : ℕ, n % 2 ^ k = r → shortcutStep^[k] n ≠ n := by
  intro n hr hp
  exact hnd ⟨n, by rw [← (periodic_iff_of_mod hr).1 hp]; ring⟩

/-- For `k ≥ 1`, a periodic start of period `k` has `slope(r) < 2^k`. -/
theorem slope_lt_of_mod {k n r : ℕ} (hk : 0 < k) (hr : n % 2 ^ k = r)
    (h : shortcutStep^[k] n = n) : shortcutSlope k r < 2 ^ k := by
  have := slope_lt_of_cycle hk h
  rwa [slope_congr (k := k) (n := n) (m := r) (by rw [← hr, Nat.mod_mod])] at this

/-- For `k ≥ 1`, at most one start in each class mod `2^k` has period `k`. -/
theorem periodic_unique_in_class {k n m r : ℕ} (hk : 0 < k)
    (hn : n % 2 ^ k = r) (hm : m % 2 ^ k = r)
    (hpn : shortcutStep^[k] n = n) (hpm : shortcutStep^[k] m = m) : n = m := by
  have en := (periodic_iff_of_mod hn).1 hpn
  have em := (periodic_iff_of_mod hm).1 hpm
  have hlt : (shortcutSlope k r : ℤ) < 2 ^ k := by exact_mod_cast slope_lt_of_mod hk hn hpn
  have hD : ((2 : ℤ) ^ k - shortcutSlope k r) ≠ 0 := by linarith
  have : (n : ℤ) = m := mul_left_cancel₀ hD (en.trans em.symm)
  exact_mod_cast this

/-- The periodic start in a class is the quotient `offset(r) / (2^k - slope(r))`. -/
theorem eq_div_of_periodic {k n r : ℕ} (hk : 0 < k) (hr : n % 2 ^ k = r)
    (h : shortcutStep^[k] n = n) :
    (n : ℤ) = (offset k r : ℤ) / ((2 : ℤ) ^ k - shortcutSlope k r) := by
  have e := (periodic_iff_of_mod hr).1 h
  have hlt : (shortcutSlope k r : ℤ) < 2 ^ k := by exact_mod_cast slope_lt_of_mod hk hr h
  have hD : ((2 : ℤ) ^ k - shortcutSlope k r) ≠ 0 := by linarith
  rw [← e, Int.mul_ediv_cancel_left _ hD]

/-- Converse: a natural-number solution of the class's cycle equation lying in the class
is periodic. -/
theorem periodic_of_candidate {k n r : ℕ} (hr : n % 2 ^ k = r)
    (he : ((2 : ℤ) ^ k - shortcutSlope k r) * n = offset k r) :
    shortcutStep^[k] n = n :=
  (periodic_iff_of_mod hr).2 he

end CollatzConjecture.CycleOffsetConverse
