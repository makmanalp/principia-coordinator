import Mathlib

/-!
# Band injectivity (Lemma B1 of n-91feea078c)

Short differences of partial sums of a slowly increasing sequence are distinct.
Source: Lemma B1 of Dingus188's note n-91feea078c (write-up n-f0e9000966), part lean-40f61f378a2f.
-/

namespace BandInjectivity

open Finset

theorem telescope (D Y : ℕ → ℤ) (lo hi : ℕ)
    (hY : ∀ i, lo ≤ i → i < hi → Y (i + 1) - Y i = D i) (q n : ℕ) (hq : lo ≤ q)
    (hn : q + n ≤ hi) :
    Y (q + n) - Y q = ∑ k ∈ range n, D (q + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih (by omega)]
    have h := hY (q + n) (by omega) (by omega)
    rw [show q + (n + 1) = q + n + 1 by omega]
    linarith

theorem D_ge (D : ℕ → ℤ) (lo hi : ℕ)
    (h1 : ∀ i j, lo ≤ i → i < j → j < hi → D i < D j) (i : ℕ) (hi1 : lo ≤ i) (hi2 : i < hi) :
    D lo ≤ D i := by
  rcases Nat.eq_or_lt_of_le hi1 with h | h
  · rw [h]
  · exact le_of_lt (h1 lo i le_rfl h hi2)

theorem D_le (D : ℕ → ℤ) (lo hi : ℕ)
    (h1 : ∀ i j, lo ≤ i → i < j → j < hi → D i < D j) (i : ℕ) (hi1 : lo ≤ i) (hi2 : i < hi) :
    D i ≤ D (hi - 1) := by
  rcases Nat.lt_or_ge i (hi - 1) with h | h
  · exact le_of_lt (h1 i (hi - 1) hi1 h (by omega))
  · rw [show i = hi - 1 by omega]

/-- Lemma B1 of n-91feea078c (Dingus188): if `D` is strictly increasing and positive on
`[lo, hi)` with `(l - 1) * (D (hi-1) - D lo) < D lo`, and `Y` has increments `D` there, then the
differences `Y p - Y q` with `lo ≤ q < p ≤ hi` and `p - q < l` determine `(q, p)`. -/
theorem band_injective (D Y : ℕ → ℤ) (lo hi l : ℕ) (hlohi : lo < hi)
    (h1 : ∀ i j, lo ≤ i → i < j → j < hi → D i < D j)
    (h2 : 0 < D lo)
    (h3 : ((l : ℤ) - 1) * (D (hi - 1) - D lo) < D lo)
    (hY : ∀ i, lo ≤ i → i < hi → Y (i + 1) - Y i = D i) :
    ∀ q p q' p', lo ≤ q → q < p → p ≤ hi → lo ≤ q' → q' < p' → p' ≤ hi →
      p - q < l → p' - q' < l → Y p - Y q = Y p' - Y q' → p = p' ∧ q = q' := by
  intro q p q' p' hq hqp hp hq' hqp' hp' hl hl' heq
  obtain ⟨n, rfl⟩ : ∃ n, p = q + n := ⟨p - q, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', p' = q' + n' := ⟨p' - q', by omega⟩
  rw [telescope D Y lo hi hY q n hq hp, telescope D Y lo hi hY q' n' hq' hp'] at heq
  have lower : ∀ a m, lo ≤ a → a + m ≤ hi →
      (m : ℤ) * D lo ≤ ∑ k ∈ range m, D (a + k) := by
    intro a m ha ham
    have hs : ∑ _k ∈ range m, D lo ≤ ∑ k ∈ range m, D (a + k) :=
      sum_le_sum (fun k hk => by
        have := mem_range.mp hk
        exact D_ge D lo hi h1 (a + k) (by omega) (by omega))
    simpa [sum_const, card_range, nsmul_eq_mul] using hs
  have upper : ∀ a m, lo ≤ a → a + m ≤ hi →
      ∑ k ∈ range m, D (a + k) ≤ (m : ℤ) * D (hi - 1) := by
    intro a m ha ham
    have hs : ∑ k ∈ range m, D (a + k) ≤ ∑ _k ∈ range m, D (hi - 1) :=
      sum_le_sum (fun k hk => by
        have := mem_range.mp hk
        exact D_le D lo hi h1 (a + k) (by omega) (by omega))
    simpa [sum_const, card_range, nsmul_eq_mul] using hs
  have hspread : 0 ≤ D (hi - 1) - D lo := by
    have := D_le D lo hi h1 lo le_rfl hlohi
    linarith
  have longer : ∀ a m b m', lo ≤ a → a + m ≤ hi → lo ≤ b → b + m' ≤ hi → m' < m → m < l →
      ∑ k ∈ range m, D (a + k) = ∑ k ∈ range m', D (b + k) → False := by
    intro a m b m' ha ham hb hbm hmm hml hs
    have e1 := lower a m ha ham
    have e2 := upper b m' hb hbm
    have hm : (m' : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast (by omega : m' + 1 ≤ m)
    have hm1 : (m' : ℤ) + 1 ≤ (l : ℤ) := by exact_mod_cast (by omega : m' + 1 ≤ l)
    have hm2 : (m' : ℤ) ≤ (l : ℤ) - 1 := by linarith
    have x1 : ((m' : ℤ) + 1) * D lo ≤ (m : ℤ) * D lo := mul_le_mul_of_nonneg_right hm h2.le
    have x2 : (m' : ℤ) * (D (hi - 1) - D lo) ≤ ((l : ℤ) - 1) * (D (hi - 1) - D lo) :=
      mul_le_mul_of_nonneg_right hm2 hspread
    nlinarith [x1, x2, e1, e2, h3, hs]
  have same : ∀ a b m, lo ≤ a → a < b → b + m ≤ hi → 0 < m →
      ∑ k ∈ range m, D (a + k) < ∑ k ∈ range m, D (b + k) := by
    intro a b m ha hab hbm hm
    exact sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) (fun k hk => by
      have := mem_range.mp hk
      exact h1 (a + k) (b + k) (by omega) (by omega) (by omega))
  rcases lt_trichotomy n n' with h | h | h
  · exact (longer q' n' q n hq' hp' hq hp h (by omega) heq.symm).elim
  · subst h
    rcases lt_trichotomy q q' with h | h | h
    · exact absurd heq (ne_of_lt (same q q' n hq h hp' (by omega)))
    · exact ⟨by omega, h⟩
    · exact absurd heq (ne_of_gt (same q' q n hq' h hp (by omega)))
  · exact (longer q n q' n' hq hp hq' hp' h (by omega) heq).elim

end BandInjectivity
