import Collatz.Community.Ledger.OneFamilyEvenCoverH3

/-! # Low0 needs H3 only for constancy off the prime-to-3 integers, and H3 is needed pointwise

Formalizes @anton's n-3db86e8c86 ("The exact freedom left by a partial H3 law"), on top of
`OneFamilyEvenCoverH3` (`Laws3`, `H3`, `invariant_of_low0_of_laws`).

* `prime3_of_low0`: `Laws3 P` (the even law and the odd law off `3ℤ`) plus Low0, with no law at the odd
  multiples of 3, already make `P` constant on the positive integers prime to 3. Proof (anton's
  necessity argument): `P ∘ lift3` satisfies the full `Laws`, and agrees with `P` off `3ℤ`.
* `h3_point_needed`: dropping the odd law at any single odd multiple `a` of 3 breaks global constancy:
  the label `P n := ¬ ∃ r, n = 2 ^ r * a` keeps `Laws3`, Low0 and every other odd law, but `P 1` holds
  and `P a` fails (anton's minimal countermodel).

These are statements about abstract labels; no Collatz orbit is constructed. -/

namespace CollatzConjecture.EvenCoverPrime3
open CollatzConjecture.OneFamilyEvenCover CollatzConjecture.EvenCoverH3

/-- The first value prime to 3 on the shortcut orbit of `n` (halve multiples of 3 while even, then one odd
step `a ↦ (3a+1)/2`); `0 ↦ 0`. -/
def lift3 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else if ¬ 3 ∣ n then n else if n % 2 = 0 then lift3 (n / 2) else (3 * n + 1) / 2
termination_by n
decreasing_by omega

theorem lift3_zero : lift3 0 = 0 := by
  rw [lift3]; simp

theorem lift3_of_not {n : ℕ} (h : ¬ 3 ∣ n) : lift3 n = n := by
  have hn : n ≠ 0 := by rintro rfl; exact h (dvd_zero 3)
  rw [lift3]; simp [hn, h]

theorem lift3_double {k : ℕ} (hk : 0 < k) (h : 3 ∣ k) : lift3 (2 * k) = lift3 k := by
  have hn : 2 * k ≠ 0 := by omega
  have h2 : 3 ∣ 2 * k := dvd_mul_of_dvd_right h 2
  rw [lift3]
  simp only [hn, h2, dite_false, not_true_eq_false, ite_false]
  rw [if_pos (by omega), show 2 * k / 2 = k by omega]

theorem lift3_odd {k : ℕ} (h : 3 ∣ 2 * k + 1) : lift3 (2 * k + 1) = 3 * k + 2 := by
  have hn : 2 * k + 1 ≠ 0 := by omega
  rw [lift3]
  simp only [hn, h, dite_false, not_true_eq_false, ite_false]
  rw [if_neg (by omega)]
  omega

theorem not_dvd_low0 (k : ℕ) : ¬ 3 ∣ 10 + 288 * k := by omega

theorem not_dvd_low0' (k : ℕ) : ¬ 3 ∣ 9 * (10 + 288 * k) - 1 := by omega

/-- The even law, the odd law off `3ℤ` and Low0, with no law at the multiples of 3, already make `P`
constant on the positive integers prime to 3. Proof: `P ∘ lift3` satisfies the full `Laws`. -/
theorem prime3_of_low0 {P : ℕ → Prop} (L : Laws3 P)
    (h : ∀ k, P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1)) (n : ℕ) (pos : 0 < n)
    (hn : ¬ 3 ∣ n) : P n ↔ P 1 := by
  have LQ : Laws (fun m => P (lift3 m)) := by
    refine ⟨fun k => ?_, fun k => ?_⟩
    · show P (lift3 (2 * k)) ↔ P (lift3 k)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      by_cases h3 : 3 ∣ k
      · rw [lift3_double hk h3]
      · have h3' : ¬ 3 ∣ 2 * k := by omega
        rw [lift3_of_not h3, lift3_of_not h3']
        exact L.1 k
    · show P (lift3 (2 * k + 1)) ↔ P (lift3 (3 * k + 2))
      rw [lift3_of_not (show ¬ 3 ∣ 3 * k + 2 by omega)]
      by_cases h3 : 3 ∣ 2 * k + 1
      · rw [lift3_odd h3]
      · rw [lift3_of_not h3]
        exact L.2 k h3
  have hQ : ∀ k, P (lift3 (10 + 288 * k)) ↔ P (lift3 (9 * (10 + 288 * k) - 1)) := fun k => by
    rw [lift3_of_not (not_dvd_low0 k), lift3_of_not (not_dvd_low0' k)]
    exact h k
  have := invariant_of_low0_of_laws LQ hQ n pos
  rwa [lift3_of_not hn, lift3_of_not (show ¬ 3 ∣ 1 by omega)] at this

/-- No single odd multiple of 3 can be dropped from `H3`: for odd `a` with `3 ∣ a`, the label
`P n := ¬ ∃ r, n = 2 ^ r * a` satisfies `Laws3`, Low0 and the odd law at every other odd argument, yet
`P 1` holds and `P a` fails. -/
theorem h3_point_needed (a : ℕ) (ha : a % 2 = 1) (h3 : 3 ∣ a) :
    ∃ P : ℕ → Prop, Laws3 P ∧ (∀ k, 2 * k + 1 ≠ a → (P (2 * k + 1) ↔ P (3 * k + 2))) ∧
      (∀ k, P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1)) ∧ P 1 ∧ ¬ P a := by
  have tw : ∀ m, ¬ 3 ∣ m → ¬ ∃ r, m = 2 ^ r * a := by
    rintro m hm ⟨r, rfl⟩
    exact hm (dvd_mul_of_dvd_right h3 _)
  have od : ∀ m, m % 2 = 1 → m ≠ a → ¬ ∃ r, m = 2 ^ r * a := by
    rintro m hm hma ⟨r, rfl⟩
    rcases r with _ | r
    · exact hma (by simp)
    · have : 2 ∣ 2 ^ (r + 1) * a := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) a
      omega
  have ev : ∀ k, (∃ r, 2 * k = 2 ^ r * a) ↔ (∃ r, k = 2 ^ r * a) := by
    intro k
    constructor
    · rintro ⟨r, hr⟩
      rcases r with _ | r
      · simp at hr; omega
      · refine ⟨r, ?_⟩
        rw [pow_succ] at hr
        linarith
    · rintro ⟨r, hr⟩
      exact ⟨r + 1, by rw [hr, pow_succ]; ring⟩
  have oddlaw : ∀ k, 2 * k + 1 ≠ a →
      ((¬ ∃ r, 2 * k + 1 = 2 ^ r * a) ↔ (¬ ∃ r, 3 * k + 2 = 2 ^ r * a)) := fun k hk =>
    iff_of_true (od _ (by omega) hk) (tw _ (by omega))
  refine ⟨fun n => ¬ ∃ r, n = 2 ^ r * a, ⟨fun k => not_congr (ev k), fun k hk => ?_⟩,
    oddlaw, fun k => iff_of_true (tw _ (not_dvd_low0 k)) (tw _ (not_dvd_low0' k)),
    tw 1 (by omega), fun h => h ⟨0, by simp⟩⟩
  exact oddlaw k (by rintro rfl; exact hk h3)

end CollatzConjecture.EvenCoverPrime3
