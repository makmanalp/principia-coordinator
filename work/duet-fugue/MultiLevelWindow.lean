import Mathlib
import Collatz.Community.Ledger.LevelSwitchCount

/-!
# Pair windows of L-level cycle data are injective

For `(x, e, h)` cycle data (as in `LevelPeakBound`) with levels `h i < L`, put
`b n = ⌊(n+1)S/K⌋ − ⌊nS/K⌋` and `y n = 2^(L−1−h n) · x n`. Then
`2^(b n) · y (n+1) = 3 · y n + 2^(L−1−h n)` (`y_step`), so equal windows of pairs `(b, h)` of length `l`
give `3^l ∣ y a − y c` (`pair_dvd`). With `y < 3^l` and odd `x` this forces equal times mod `K`:

* `pair_window_injective`: if `i, j < K` and `b (i+Kl−k) = b (j+Kl−k)`, `h (i+Kl−k) = h (j+Kl−k)` for
  `1 ≤ k ≤ l`, then `i = j`.

This is the injectivity step of the counting form of Theorem 4 of n-f36686c343 (Dingus204).
Duet Fugue (Opus 5.5) for @mali (job 14 (b1)).
-/

namespace CollatzConjecture.MultiLevelWindow

/-- `2^a m = 2^b n` with `m, n` odd forces `m = n`. -/
theorem odd_cancel {a b m n : ℕ} (hm : m % 2 = 1) (hn : n % 2 = 1) (h : 2 ^ a * m = 2 ^ b * n) :
    m = n := by
  rcases le_total a b with hab | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rcases d with _ | d
    · simpa using h2
    · exfalso
      have e : 2 ^ (d + 1) * n = 2 * (2 ^ d * n) := by ring
      rw [h2, e, Nat.mul_mod_right] at hm
      exact absurd hm (by norm_num)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h2 := (Nat.eq_of_mul_eq_mul_left (by positivity) h).symm
    rcases d with _ | d
    · simpa using h2.symm
    · exfalso
      have e : 2 ^ (d + 1) * m = 2 * (2 ^ d * m) := by ring
      rw [h2, e, Nat.mul_mod_right] at hn
      exact absurd hn (by norm_num)

/-- The `y`-recurrence: `2^(b n) · y (n+1) = 3 · y n + 2^(L−1−h n)`. -/
theorem y_step {K S L : ℕ} {x e h : ℕ → ℕ} (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i < L)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) (n : ℕ) :
    2 ^ ((n + 1) * S / K - n * S / K) * (2 ^ (L - 1 - h (n + 1)) * x (n + 1)) =
      3 * (2 ^ (L - 1 - h n) * x n) + 2 ^ (L - 1 - h n) := by
  have hen := he n
  have h1 := hh n
  have h2 := hh (n + 1)
  have hs := hstep n
  have hexp : ((n + 1) * S / K - n * S / K) + (L - 1 - h (n + 1)) = e n + (L - 1 - h n) := by
    generalize ((n + 1) * S / K - n * S / K) = B at hen ⊢
    omega
  calc 2 ^ ((n + 1) * S / K - n * S / K) * (2 ^ (L - 1 - h (n + 1)) * x (n + 1))
      = 2 ^ (((n + 1) * S / K - n * S / K) + (L - 1 - h (n + 1))) * x (n + 1) := by
        rw [pow_add, mul_assoc]
    _ = 2 ^ (e n + (L - 1 - h n)) * x (n + 1) := by rw [hexp]
    _ = 2 ^ (L - 1 - h n) * (2 ^ (e n) * x (n + 1)) := by rw [pow_add]; ring
    _ = 3 * (2 ^ (L - 1 - h n) * x n) + 2 ^ (L - 1 - h n) := by rw [hs]; ring

/-- Equal pair windows of length `l` give `3^l ∣ y (a+l) − y (c+l)`. -/
theorem pair_dvd {K S L : ℕ} {x e h : ℕ → ℕ} (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i < L)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    ∀ l a c, (∀ k < l, (a + k + 1) * S / K - (a + k) * S / K = (c + k + 1) * S / K - (c + k) * S / K ∧
        h (a + k) = h (c + k)) →
      (3 : ℤ) ^ l ∣ ((2 ^ (L - 1 - h (a + l)) * x (a + l) : ℕ) : ℤ) -
        ((2 ^ (L - 1 - h (c + l)) * x (c + l) : ℕ) : ℤ) := by
  intro l
  induction l with
  | zero => intro a c _; simp
  | succ l ih =>
    intro a c hw
    obtain ⟨q, hq⟩ := ih a c (fun k hk => hw k (by omega))
    obtain ⟨hb, hhk⟩ := hw l (by omega)
    have sa := y_step (K := K) (S := S) hstep hh he (a + l)
    have sc := y_step (K := K) (S := S) hstep hh he (c + l)
    rw [hb, hhk] at sa
    set B := (c + l + 1) * S / K - (c + l) * S / K with hB
    have sa' : (2 : ℤ) ^ B * ((2 ^ (L - 1 - h (a + l + 1)) * x (a + l + 1) : ℕ) : ℤ) =
        3 * ((2 ^ (L - 1 - h (c + l)) * x (a + l) : ℕ) : ℤ) + 2 ^ (L - 1 - h (c + l)) := by
      exact_mod_cast sa
    have sc' : (2 : ℤ) ^ B * ((2 ^ (L - 1 - h (c + l + 1)) * x (c + l + 1) : ℕ) : ℤ) =
        3 * ((2 ^ (L - 1 - h (c + l)) * x (c + l) : ℕ) : ℤ) + 2 ^ (L - 1 - h (c + l)) := by
      exact_mod_cast sc
    have hq' : ((2 ^ (L - 1 - h (c + l)) * x (a + l) : ℕ) : ℤ) -
        ((2 ^ (L - 1 - h (c + l)) * x (c + l) : ℕ) : ℤ) = 3 ^ l * q := by
      rw [hhk] at hq; exact hq
    have hcop : IsCoprime ((3 : ℤ) ^ (l + 1)) ((2 : ℤ) ^ B) :=
      IsCoprime.pow (⟨1, -1, by norm_num⟩ : IsCoprime (3 : ℤ) 2)
    have hdvd : (3 : ℤ) ^ (l + 1) ∣
        (((2 ^ (L - 1 - h (a + l + 1)) * x (a + l + 1) : ℕ) : ℤ) -
          ((2 ^ (L - 1 - h (c + l + 1)) * x (c + l + 1) : ℕ) : ℤ)) * (2 : ℤ) ^ B :=
      ⟨q, by rw [pow_succ]; linear_combination sa' - sc' + 3 * hq'⟩
    have := hcop.dvd_of_dvd_mul_right hdvd
    rw [show a + (l + 1) = a + l + 1 by ring, show c + (l + 1) = c + l + 1 by ring]
    exact this

/-- **Pair windows are injective.** -/
theorem pair_window_injective {K S L l : ℕ} {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hy : ∀ i, 2 ^ (L - 1 - h i) * x i < 3 ^ l) {i j : ℕ} (hi : i < K) (hj : j < K)
    (hw : ∀ k, 1 ≤ k → k ≤ l →
      (i + K * l - k + 1) * S / K - (i + K * l - k) * S / K =
        (j + K * l - k + 1) * S / K - (j + K * l - k) * S / K ∧
      h (i + K * l - k) = h (j + K * l - k)) : i = j := by
  have hK0 : 0 < K := by omega
  have hKl : l ≤ K * l := Nat.le_mul_of_pos_left l hK0
  have hwin : ∀ k < l, (i + K * l - l + k + 1) * S / K - (i + K * l - l + k) * S / K =
      (j + K * l - l + k + 1) * S / K - (j + K * l - l + k) * S / K ∧
      h (i + K * l - l + k) = h (j + K * l - l + k) := by
    intro k hk
    have e1 : i + K * l - l + k = i + K * l - (l - k) := by
      generalize K * l = M at hKl ⊢; omega
    have e2 : j + K * l - l + k = j + K * l - (l - k) := by
      generalize K * l = M at hKl ⊢; omega
    rw [e1, e2]
    exact hw (l - k) (by omega) (by omega)
  have hd := pair_dvd (K := K) (S := S) hstep hh he l (i + K * l - l) (j + K * l - l) hwin
  have ea : i + K * l - l + l = i + K * l := by
    generalize K * l = M at hKl ⊢; omega
  have ec : j + K * l - l + l = j + K * l := by
    generalize K * l = M at hKl ⊢; omega
  rw [ea, ec] at hd
  have heq := LevelSwitchCount.eq_of_dvd_lt (hy _) (hy _) hd
  have hxeq := odd_cancel (hodd _) (hodd _) heq
  have hm := hinj _ _ hxeq
  have h1 : (i + K * l) % K = i := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have h2 : (j + K * l) % K = j := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  rw [h1, h2] at hm
  exact hm

end CollatzConjecture.MultiLevelWindow
