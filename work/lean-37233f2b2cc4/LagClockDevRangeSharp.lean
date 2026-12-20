import Mathlib

/-!
# Sharp lag clock `24 |u| < 19 · 2^P` (`P ≥ 5`) from the dev ranges, conditional on (H16)

Formalizes the sharpening in @bradley's note n-a9b6578138 (part lean-37233f2b2cc4) of the lag
clock of @jackrichardson (n-f315fbb704), whose `|u| < 2^P` version is landed as
`LagClockDevRange.lag_clock_lt` (n-b936c7cd9f).  The proof follows the same branches as
`LagClockDevRange.end_bounds`, with the constants of n-a9b6578138.

Setting: `p q d1 b δ : ℕ` with `d1 ≤ p`, `b ≤ q`, `δ ≥ 1`, `a = d1 + δ`, `(a, p) ≠ (b, q)`,
`P = max p q ≥ 5`; integers `B D u` with the dev ranges
`-(2^d1) ≤ B ≤ 2^(p-d1)(3^d1-2^d1) - 3^d1`, `-(2^b) ≤ D ≤ 2^(q-b)(3^b-2^b) - 3^b`
and `(3^a u + B) 2^q = (3^b u + D) 2^p`.  The gap hypothesis (H16)
`∀ n m, 3 ≤ n → 2^m < 2·3^n → 3^n < 2^(m+1) → 19 |3^n - 2^m| 2^n ≥ 16 · 3^n`
is an explicit hypothesis (not proved here; checked exactly for `n ≤ 500` in the note).
Conclusion: `24 |u| < 19 · 2^P`.  The constant `19/24` is sharp (family
`u = -19(2^(q-3)-1)/3` of the note), and `P ≥ 5` is needed (`P = 4` gives `0.8125 > 19/24`).
-/

namespace LagClockDevRangeSharp

private lemma two_pow_le {i j : ℕ} (h : i ≤ j) : (2:ℤ)^i ≤ 2^j := by
  exact pow_le_pow_right₀ (by norm_num) h

private lemma three_pow_le {i j : ℕ} (h : i ≤ j) : (3:ℤ)^i ≤ 3^j := by
  exact pow_le_pow_right₀ (by norm_num) h

private lemma two_le_three_pow (k : ℕ) : (2:ℤ)^k ≤ 3^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    nlinarith [pow_pos (by norm_num : (0:ℤ) < 2) k]

private lemma three_two_pow {δ : ℕ} (hδ : 1 ≤ δ) : 3 * (2:ℤ)^δ ≤ 2 * 3^δ := by
  obtain ⟨k, rfl⟩ : ∃ k, δ = k + 1 := ⟨δ - 1, by omega⟩
  have := two_le_three_pow k
  rw [pow_succ, pow_succ]
  linarith

private lemma prod_le {a b p q : ℕ} (ha : a ≤ b) (hp : p ≤ q) :
    (3:ℤ)^a * 2^p ≤ 3^b * 2^q :=
  mul_le_mul (three_pow_le ha) (two_pow_le hp) (by positivity) (by positivity)

private lemma gap_ne {n m : ℕ} (hm : 1 ≤ m) : (3:ℤ)^n - 2^m ≠ 0 := by
  intro h
  have h' : (3:ℤ)^n = 2^m := by linarith
  have he : Even ((2:ℤ)^m) := ⟨2^(m-1), by
    rw [← two_mul, ← pow_succ']
    congr 1
    omega⟩
  have ho : Odd ((3:ℤ)^n) := Odd.pow ⟨1, by norm_num⟩
  rw [h'] at ho
  obtain ⟨r, hr⟩ := he
  obtain ⟨k, hk⟩ := ho
  omega

/-- `U < 3^b 2^(q-b) 2^p`. -/
private lemma U_lt {p q d1 b : ℕ} (hd1 : d1 ≤ p) (hb : b ≤ q) :
    (2^(q-b) * ((3:ℤ)^b - 2^b) - 3^b) * 2^p + 2^d1 * 2^q < (3:ℤ)^b * 2^(q-b) * 2^p := by
  have hq : (2:ℤ)^q = 2^b * 2^(q-b) := by rw [← pow_add]; congr 1; omega
  have h1 : (2:ℤ)^d1 * (2^b * 2^(q-b)) ≤ 2^p * (2^b * 2^(q-b)) :=
    mul_le_mul_of_nonneg_right (two_pow_le hd1) (by positivity)
  have h2 : (0:ℤ) < 3^b * 2^p := by positivity
  rw [hq]
  nlinarith

/-- `L < 3^d1 2^(p-d1) 2^q`. -/
private lemma L_lt {p q d1 b : ℕ} (hd1 : d1 ≤ p) (hb : b ≤ q) :
    (2^(p-d1) * ((3:ℤ)^d1 - 2^d1) - 3^d1) * 2^q + 2^b * 2^p < (3:ℤ)^d1 * 2^(p-d1) * 2^q := by
  have hp : (2:ℤ)^p = 2^d1 * 2^(p-d1) := by rw [← pow_add]; congr 1; omega
  have h1 : (2:ℤ)^b * (2^d1 * 2^(p-d1)) ≤ 2^q * (2^d1 * 2^(p-d1)) :=
    mul_le_mul_of_nonneg_right (two_pow_le hb) (by positivity)
  have h2 : (0:ℤ) < 3^d1 * 2^q := by positivity
  rw [hp]
  nlinarith

private lemma sufU {p q d1 b : ℕ} (hd1 : d1 ≤ p) (hb : b ≤ q) {K : ℤ}
    (h : 24 * ((3:ℤ)^b * 2^(q-b) * 2^p) ≤ 19 * K) :
    24 * ((2^(q-b) * ((3:ℤ)^b - 2^b) - 3^b) * 2^p + 2^d1 * 2^q) < 19 * K := by
  have := U_lt (p := p) (q := q) (d1 := d1) (b := b) hd1 hb
  linarith

private lemma sufL {p q d1 b : ℕ} (hd1 : d1 ≤ p) (hb : b ≤ q) {K : ℤ}
    (h : 24 * ((3:ℤ)^d1 * 2^(p-d1) * 2^q) ≤ 19 * K) :
    24 * ((2^(p-d1) * ((3:ℤ)^d1 - 2^d1) - 3^d1) * 2^q + 2^b * 2^p) < 19 * K := by
  have := L_lt (p := p) (q := q) (d1 := d1) (b := b) hd1 hb
  linarith

/-- `m ∈ {3, 4}` when `2^m < 18` and `9 < 2^(m+1)`. -/
private lemma m_range {m : ℕ} (h1 : (2:ℤ)^m < 2 * 3^2) (h2 : (3:ℤ)^2 < 2^(m+1)) :
    m = 3 ∨ m = 4 := by
  have hm4 : m ≤ 4 := by
    by_contra hc
    have : (32:ℤ) ≤ 2^m := calc (32:ℤ) = 2^5 := by norm_num
      _ ≤ 2^m := two_pow_le (by omega)
    linarith
  have hm3 : 3 ≤ m := by
    by_contra hc
    have : (2:ℤ)^(m+1) ≤ 8 := calc (2:ℤ)^(m+1) ≤ 2^3 := two_pow_le (by omega)
      _ = 8 := by norm_num
    linarith
  omega

/-- `n ≤ m` when `3^n < 2^(m+1)`. -/
private lemma n_le_m {n m : ℕ} (h : (3:ℤ)^n < 2^(m+1)) : n ≤ m := by
  by_contra hc
  have e1 : (2:ℤ)^(m+1) ≤ 2^n := two_pow_le (by omega)
  have e2 := two_le_three_pow n
  linarith

/-- `m ≤ 4` when `n ≤ 2` and `2^m < 2 · 3^n`. -/
private lemma m_le_four {n m : ℕ} (hn : n ≤ 2) (h : (2:ℤ)^m < 2 * 3^n) : m ≤ 4 := by
  by_contra hc
  have e1 : (32:ℤ) ≤ 2^m := calc (32:ℤ) = 2^5 := by norm_num
    _ ≤ 2^m := two_pow_le (by omega)
  have e2 : (3:ℤ)^n ≤ 3^2 := three_pow_le hn
  have e3 : (3:ℤ)^2 = 9 := by norm_num
  linarith

/-- Case I key inequality: `24 · 3^n ≤ 19 · 2^(a+n) |3^n - 2^m|`, outside the 9-vs-8 shape. -/
private lemma keyI {a n m : ℕ} (ha1 : 1 ≤ a) (hn1 : 1 ≤ n) (hm1 : 1 ≤ m)
    (hlt1 : (2:ℤ)^m < 2 * 3^n) (hlt2 : (3:ℤ)^n < 2^(m+1))
    (hsp : ¬(a = 1 ∧ n = 2 ∧ m = 3))
    (H : ∀ n m : ℕ, 3 ≤ n → (2:ℤ)^m < 2 * 3^n → (3:ℤ)^n < 2^(m+1) →
      19 * |(3:ℤ)^n - 2^m| * 2^n ≥ 16 * 3^n) :
    24 * (3:ℤ)^n ≤ 19 * (2^(a+n) * |(3:ℤ)^n - 2^m|) := by
  have hg1 : 1 ≤ |(3:ℤ)^n - 2^m| := Int.one_le_abs (gap_ne hm1)
  have hg0 : 0 ≤ |(3:ℤ)^n - 2^m| := abs_nonneg _
  have h2a : (2:ℤ) ≤ 2^a := calc (2:ℤ) = 2^1 := by norm_num
    _ ≤ 2^a := two_pow_le ha1
  rw [pow_add]
  rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
  · have := mul_le_mul h2a hg1 (by norm_num) (by positivity)
    rw [pow_one] at this ⊢
    nlinarith
  · rcases m_range hlt1 hlt2 with rfl | rfl
    · have ha2 : 2 ≤ a := by omega
      have h4 : (4:ℤ) ≤ 2^a := calc (4:ℤ) = 2^2 := by norm_num
        _ ≤ 2^a := two_pow_le ha2
      rw [show |(3:ℤ)^2 - 2^3| = 1 by norm_num, show (3:ℤ)^2 = 9 by norm_num,
        show (2:ℤ)^2 = 4 by norm_num]
      linarith
    · rw [show |(3:ℤ)^2 - 2^4| = 7 by norm_num, show (3:ℤ)^2 = 9 by norm_num,
        show (2:ℤ)^2 = 4 by norm_num]
      linarith
  · have hH := H n m hn3 hlt1 hlt2
    have e := mul_le_mul_of_nonneg_right h2a
      (mul_nonneg (by positivity : (0:ℤ) ≤ 2^n) hg0)
    have h3n : (0:ℤ) ≤ 3^n := by positivity
    nlinarith

/-- Case II key inequality: `24 · 3^n ≤ 19 · 3^δ 2^d1 |3^n - 2^m|` for `d1 + δ = b + n`,
outside the shapes `b = d1 = 0, n ≤ 2` and `(δ, b, n, m) = (1, 0, 2, 3)`. -/
private lemma keyII {b d1 δ n m : ℕ} (hδ : 1 ≤ δ) (hsum : d1 + δ = b + n) (hn1 : 1 ≤ n)
    (hm1 : 1 ≤ m) (hlt1 : (2:ℤ)^m < 2 * 3^n) (hlt2 : (3:ℤ)^n < 2^(m+1))
    (hsp1 : ¬(b = 0 ∧ d1 = 0 ∧ n ≤ 2))
    (hsp2 : ¬(δ = 1 ∧ b = 0 ∧ n = 2 ∧ m = 3))
    (H : ∀ n m : ℕ, 3 ≤ n → (2:ℤ)^m < 2 * 3^n → (3:ℤ)^n < 2^(m+1) →
      19 * |(3:ℤ)^n - 2^m| * 2^n ≥ 16 * 3^n) :
    24 * (3:ℤ)^n ≤ 19 * (3^δ * 2^d1 * |(3:ℤ)^n - 2^m|) := by
  have hg1 : 1 ≤ |(3:ℤ)^n - 2^m| := Int.one_le_abs (gap_ne hm1)
  have hg0 : 0 ≤ |(3:ℤ)^n - 2^m| := abs_nonneg _
  have hK0 : (0:ℤ) ≤ 3^δ * 2^d1 := by positivity
  have hKg : 3^δ * 2^d1 ≤ 3^δ * 2^d1 * |(3:ℤ)^n - 2^m| := le_mul_of_one_le_right hK0 hg1
  have h3δ : (3:ℤ) ≤ 3^δ := calc (3:ℤ) = 3^1 := by norm_num
    _ ≤ 3^δ := three_pow_le hδ
  have h1d : (1:ℤ) ≤ 2^d1 := calc (1:ℤ) = 2^0 := by norm_num
    _ ≤ 2^d1 := two_pow_le (Nat.zero_le d1)
  rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
  · -- need `3^δ 2^d1 ≥ 6`
    have hK6 : (6:ℤ) ≤ 3^δ * 2^d1 := by
      rcases (by omega : 2 ≤ δ ∨ 1 ≤ d1) with hδ2 | hd1
      · have e1 : (9:ℤ) ≤ 3^δ := calc (9:ℤ) = 3^2 := by norm_num
          _ ≤ 3^δ := three_pow_le hδ2
        nlinarith
      · have e2 : (2:ℤ) ≤ 2^d1 := calc (2:ℤ) = 2^1 := by norm_num
          _ ≤ 2^d1 := two_pow_le hd1
        nlinarith
    rw [pow_one] at hKg ⊢
    linarith
  · rcases m_range hlt1 hlt2 with rfl | rfl
    · rw [show |(3:ℤ)^2 - 2^3| = 1 by norm_num, show (3:ℤ)^2 = 9 by norm_num, mul_one]
      -- need `3^δ 2^d1 ≥ 12`
      rcases (by omega : 3 ≤ δ ∨ (δ = 2 ∧ 1 ≤ d1) ∨ (δ = 1 ∧ 2 ≤ d1)) with hδ3 | ⟨hδ2, hd1⟩ |
          ⟨hδ1, hd2⟩
      · have e1 : (27:ℤ) ≤ 3^δ := calc (27:ℤ) = 3^3 := by norm_num
          _ ≤ 3^δ := three_pow_le hδ3
        nlinarith
      · subst hδ2
        have e2 : (2:ℤ) ≤ 2^d1 := calc (2:ℤ) = 2^1 := by norm_num
          _ ≤ 2^d1 := two_pow_le hd1
        rw [show (3:ℤ)^2 = 9 by norm_num]
        linarith
      · subst hδ1
        have e2 : (4:ℤ) ≤ 2^d1 := calc (4:ℤ) = 2^2 := by norm_num
          _ ≤ 2^d1 := two_pow_le hd2
        rw [pow_one]
        linarith
    · rw [show |(3:ℤ)^2 - 2^4| = 7 by norm_num, show (3:ℤ)^2 = 9 by norm_num]
      nlinarith
  · have hK : 3 * (2:ℤ)^n ≤ 2 * (3^δ * 2^d1) := by
      calc 3 * (2:ℤ)^n ≤ 3 * 2^(δ + d1) := by
            have := two_pow_le (show n ≤ δ + d1 by omega); linarith
        _ = (3 * 2^δ) * 2^d1 := by rw [pow_add]; ring
        _ ≤ (2 * 3^δ) * 2^d1 := mul_le_mul_of_nonneg_right (three_two_pow hδ) (by positivity)
        _ = 2 * (3^δ * 2^d1) := by ring
    have hH := H n m hn3 hlt1 hlt2
    have e := mul_le_mul_of_nonneg_right hK hg0
    have h3n : (0:ℤ) ≤ 3^n := by positivity
    nlinarith

set_option maxHeartbeats 1000000 in
/-- The two sharp end bounds: `24 ·` both extremes of `D 2^p - B 2^q` are below
`19 · 2^P |3^a 2^q - 3^b 2^p|`. -/
theorem end_bounds_sharp (p q d1 b δ a : ℕ) (hd1 : d1 ≤ p) (hb : b ≤ q) (hδ : 1 ≤ δ)
    (ha : a = d1 + δ) (hne : (a, p) ≠ (b, q)) (hP : 5 ≤ max p q)
    (H : ∀ n m : ℕ, 3 ≤ n → (2:ℤ)^m < 2 * 3^n → (3:ℤ)^n < 2^(m+1) →
      19 * |(3:ℤ)^n - 2^m| * 2^n ≥ 16 * 3^n) :
    24 * ((2^(q-b) * ((3:ℤ)^b - 2^b) - 3^b) * 2^p + 2^d1 * 2^q)
        < 19 * (2^(max p q) * |(3:ℤ)^a * 2^q - 3^b * 2^p|) ∧
      24 * ((2^(p-d1) * ((3:ℤ)^d1 - 2^d1) - 3^d1) * 2^q + 2^b * 2^p)
        < 19 * (2^(max p q) * |(3:ℤ)^a * 2^q - 3^b * 2^p|) := by
  have hXp : (0:ℤ) < 3^a * 2^q := by positivity
  have hYp : (0:ℤ) < 3^b * 2^p := by positivity
  have hc0 : (0:ℤ) ≤ 3^d1 * 2^q := by positivity
  have hPp : (0:ℤ) < 2^(max p q) := by positivity
  have h3δ : (3:ℤ) ≤ 3^δ := calc (3:ℤ) = 3^1 := by norm_num
    _ ≤ 3^δ := three_pow_le hδ
  have hc1 : 3 * ((3:ℤ)^d1 * 2^q) ≤ 3^a * 2^q := by
    have e := mul_le_mul_of_nonneg_right h3δ hc0
    rw [ha, pow_add]
    linarith
  have htP : (2:ℤ)^(p-d1) ≤ 2^(max p q) :=
    two_pow_le (le_trans (Nat.sub_le p d1) (le_max_left p q))
  have hLr : (3:ℤ)^d1 * 2^(p-d1) * 2^q ≤ 2^(max p q) * (3^d1 * 2^q) := by
    calc (3:ℤ)^d1 * 2^(p-d1) * 2^q = 2^(p-d1) * (3^d1 * 2^q) := by ring
      _ ≤ 2^(max p q) * (3^d1 * 2^q) := mul_le_mul_of_nonneg_right htP hc0
  rcases le_or_gt (2 * ((3:ℤ)^b * 2^p)) ((3:ℤ)^a * 2^q) with h1 | h1
  · -- r ≥ 2
    have hN : |(3:ℤ)^a * 2^q - 3^b * 2^p| = 3^a * 2^q - 3^b * 2^p :=
      abs_of_nonneg (by linarith)
    rw [hN]
    refine ⟨sufU hd1 hb ?_, sufL hd1 hb ?_⟩
    · have hmq := le_max_right p q
      rcases (by omega : q - b + 1 ≤ max p q ∨ (b = 0 ∧ q = max p q)) with hs | ⟨hb0, hq⟩
      · have e1 : (2:ℤ)^(q-b) * 2 ≤ 2^(max p q) := by
          rw [← pow_succ]; exact two_pow_le hs
        have e2 : (2:ℤ)^(q-b) * 2 * (3^b * 2^p) ≤ 2^(max p q) * (3^a * 2^q - 3^b * 2^p) :=
          mul_le_mul e1 (by linarith) (by positivity) hPp.le
        have e3 : (3:ℤ)^b * 2^(q-b) * 2^p = 2^(q-b) * (3^b * 2^p) := by ring
        have e4 : (0:ℤ) ≤ 2^(q-b) * (3^b * 2^p) := by positivity
        linarith
      · subst hb0
        have hpq : p ≤ q := by omega
        have e2 := three_pow_le (show 1 ≤ a by omega)
        have e3 := two_pow_le hpq
        rw [pow_one] at e2
        have e4 : (3:ℤ) * 2^q ≤ 3^a * 2^q := mul_le_mul_of_nonneg_right e2 (by positivity)
        rw [← hq]
        simp only [pow_zero, Nat.sub_zero, one_mul]
        have e5 : 2 * (2:ℤ)^p ≤ 3^a * 2^q - 2^p := by linarith
        have e6 : (2:ℤ)^q * (2 * 2^p) ≤ 2^q * (3^a * 2^q - 2^p) :=
          mul_le_mul_of_nonneg_left e5 (by positivity)
        have e7 : (0:ℤ) < 2^q * 2^p := by positivity
        linarith
    · have e1 : 3 * ((3:ℤ)^d1 * 2^q) ≤ 2 * (3^a * 2^q - 3^b * 2^p) := by linarith
      have e2 : (2:ℤ)^(max p q) * (3 * (3^d1 * 2^q)) ≤
          2^(max p q) * (2 * (3^a * 2^q - 3^b * 2^p)) :=
        mul_le_mul_of_nonneg_left e1 hPp.le
      have e3 : (0:ℤ) ≤ 2^(max p q) * (3^d1 * 2^q) := by positivity
      linarith
  rcases le_or_gt (2 * ((3:ℤ)^a * 2^q)) ((3:ℤ)^b * 2^p) with h2 | h2
  · -- r ≤ 1/2
    have hN : |(3:ℤ)^a * 2^q - 3^b * 2^p| = 3^b * 2^p - 3^a * 2^q := by
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [hN]
    have hs2 : q - b + 2 ≤ max p q := by
      by_contra hcon
      have hmq := le_max_right p q
      have hmp := le_max_left p q
      have e2 := three_pow_le (show 1 ≤ a by omega)
      rw [pow_one] at e2
      have e3 : (3:ℤ) * 2^q ≤ 3^a * 2^q := mul_le_mul_of_nonneg_right e2 (by positivity)
      rcases (by omega : (b = 0 ∧ p ≤ q + 1) ∨ (b = 1 ∧ p ≤ q)) with ⟨hb0, hpq⟩ | ⟨hb1, hpq⟩
      · subst hb0
        have e1 := two_pow_le hpq
        rw [pow_succ] at e1
        rw [pow_zero] at h2
        have e4 : (0:ℤ) < 2^q := by positivity
        linarith
      · subst hb1
        have e1 := two_pow_le hpq
        rw [pow_one] at h2
        have e4 : (0:ℤ) < 2^q := by positivity
        linarith
    refine ⟨sufU hd1 hb ?_, sufL hd1 hb ?_⟩
    · have e1 : (2:ℤ)^(q-b) * 4 ≤ 2^(max p q) := by
        rw [show (4:ℤ) = 2^2 by norm_num, ← pow_add]; exact two_pow_le hs2
      have e2 : (2:ℤ)^(q-b) * 4 * (3^b * 2^p) ≤
          2^(max p q) * (2 * (3^b * 2^p - 3^a * 2^q)) :=
        mul_le_mul e1 (by linarith) (by positivity) hPp.le
      have e3 : (3:ℤ)^b * 2^(q-b) * 2^p = 2^(q-b) * (3^b * 2^p) := by ring
      have e4 : (0:ℤ) ≤ 2^(q-b) * (3^b * 2^p) := by positivity
      linarith
    · have e1 : 3 * ((3:ℤ)^d1 * 2^q) ≤ 3^b * 2^p - 3^a * 2^q := by linarith
      have e2 : (2:ℤ)^(max p q) * (3 * (3^d1 * 2^q)) ≤
          2^(max p q) * (3^b * 2^p - 3^a * 2^q) :=
        mul_le_mul_of_nonneg_left e1 hPp.le
      have e3 : (0:ℤ) ≤ 2^(max p q) * (3^d1 * 2^q) := by positivity
      linarith
  -- near cases: 1/2 < r < 2
  have hc : (a < b ∧ p < q) ∨ (b < a ∧ q < p) := by
    by_contra hcon
    have hcase : (a + 1 ≤ b ∧ q ≤ p) ∨ (b + 1 ≤ a ∧ p ≤ q) ∨ (a = b ∧ q + 1 ≤ p) ∨
        (a = b ∧ p + 1 ≤ q) ∨ (a = b ∧ p = q) := by omega
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := prod_le e1 e2; rw [pow_succ] at this; linarith
    · have := prod_le e1 e2; rw [pow_succ] at this; linarith
    · have := prod_le (le_of_eq e1) e2; rw [pow_succ] at this; linarith
    · have := prod_le (le_of_eq e1.symm) e2; rw [pow_succ] at this; linarith
    · exact hne (by rw [e1, e2])
  rcases hc with ⟨hab, hpq⟩ | ⟨hab, hpq⟩
  · -- Case I: a < b, p < q, P = q
    obtain ⟨n, hn⟩ : ∃ n, b = a + n := ⟨b - a, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, q = p + m := ⟨q - p, by omega⟩
    have hn1 : 1 ≤ n := by omega
    have hm1 : 1 ≤ m := by omega
    have hPq : max p q = q := max_eq_right hpq.le
    rw [hPq]
    have h3b : (3:ℤ)^b = 3^a * 3^n := by rw [hn, pow_add]
    have h2q : (2:ℤ)^q = 2^p * 2^m := by rw [hm, pow_add]
    have hNeq : (3:ℤ)^a * 2^q - 3^b * 2^p = -((3^a * 2^p) * (3^n - 2^m)) := by
      rw [h3b, h2q]; ring
    have hg : |(3:ℤ)^a * 2^q - 3^b * 2^p| = 3^a * 2^p * |(3:ℤ)^n - 2^m| := by
      rw [hNeq, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℤ) < 3^a * 2^p)]
    have hcp : (0:ℤ) < 3^a * 2^p := by positivity
    have hlt1 : (2:ℤ)^m < 2 * 3^n := by
      rw [h3b, h2q] at h1
      have : (3^a * 2^p) * (2:ℤ)^m < (3^a * 2^p) * (2 * 3^n) := by linarith
      first
        | exact lt_of_mul_lt_mul_left this hcp.le
        | exact (mul_lt_mul_iff_right₀ hcp).mp this
        | exact (mul_lt_mul_left hcp).mp this
    have hlt2 : (3:ℤ)^n < 2^(m+1) := by
      rw [h3b, h2q] at h2
      have : (3^a * 2^p) * (3:ℤ)^n < (3^a * 2^p) * (2 * 2^m) := by linarith
      rw [pow_succ]
      have : (3:ℤ)^n < 2 * 2^m := by
        first
          | exact lt_of_mul_lt_mul_left this hcp.le
          | exact (mul_lt_mul_iff_right₀ hcp).mp this
          | exact (mul_lt_mul_left hcp).mp this
      linarith
    have hg1 : 1 ≤ |(3:ℤ)^n - 2^m| := Int.one_le_abs (gap_ne hm1)
    have hda : d1 + 1 ≤ a := by omega
    rw [hg]
    refine ⟨?_, sufL hd1 hb ?_⟩
    · by_cases hsp : a = 1 ∧ n = 2 ∧ m = 3
      · -- the 9-vs-8 shape (d1, δ, b) = (0, 1, 3): exact value 19/24 - 19/(3 * 2^q)
        obtain ⟨ha1, hn2, hm3⟩ := hsp
        have hd0 : d1 = 0 := by omega
        have hb3 : b = 3 := by omega
        have hqb : q - b = p := by omega
        rw [hqb, h2q, hd0, hb3, ha1, hn2, hm3]
        have hy : (0:ℤ) < 2^p := by positivity
        norm_num
        nlinarith [mul_pos hy hy]
      · refine sufU hd1 hb ?_
        have key := keyI (by omega : 1 ≤ a) hn1 hm1 hlt1 hlt2 hsp H
        have hq' : (2:ℤ)^q = 2^b * 2^(q-b) := by rw [← pow_add]; congr 1; omega
        rw [← hn] at key
        calc 24 * ((3:ℤ)^b * 2^(q-b) * 2^p) = (3^a * 2^(q-b) * 2^p) * (24 * 3^n) := by
              rw [h3b]; ring
          _ ≤ (3^a * 2^(q-b) * 2^p) * (19 * (2^b * |(3:ℤ)^n - 2^m|)) :=
            mul_le_mul_of_nonneg_left key (by positivity)
          _ = 19 * (2^q * (3^a * 2^p * |(3:ℤ)^n - 2^m|)) := by rw [hq']; ring
    · have e1 : 3 * ((3:ℤ)^d1 * 2^(p-d1)) ≤ 3^a * 2^p * |(3:ℤ)^n - 2^m| := by
        have e3 : (3:ℤ) * 3^d1 ≤ 3^a := by
          rw [← pow_succ']; exact three_pow_le (by omega)
        have e4 : (3:ℤ) * 3^d1 * 2^(p-d1) ≤ 3^a * 2^p :=
          mul_le_mul e3 (two_pow_le (Nat.sub_le p d1)) (by positivity) (by positivity)
        have e5 := le_mul_of_one_le_right hcp.le hg1
        linarith
      have e2 : (2:ℤ)^q * (3 * (3^d1 * 2^(p-d1))) ≤
          2^q * (3^a * 2^p * |(3:ℤ)^n - 2^m|) :=
        mul_le_mul_of_nonneg_left e1 (by positivity)
      have e6 : (3:ℤ)^d1 * 2^(p-d1) * 2^q = 2^q * (3^d1 * 2^(p-d1)) := by ring
      have e7 : (0:ℤ) ≤ 2^q * (3^d1 * 2^(p-d1)) := by positivity
      linarith
  · -- Case II: a > b, p > q, P = p
    obtain ⟨n, hn⟩ : ∃ n, a = b + n := ⟨a - b, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, p = q + m := ⟨p - q, by omega⟩
    have hn1 : 1 ≤ n := by omega
    have hm1 : 1 ≤ m := by omega
    have hPp' : max p q = p := max_eq_left hpq.le
    rw [hPp'] at hP ⊢
    have h3a' : (3:ℤ)^a = 3^b * 3^n := by rw [hn, pow_add]
    have h2p : (2:ℤ)^p = 2^q * 2^m := by rw [hm, pow_add]
    have hNeq : (3:ℤ)^a * 2^q - 3^b * 2^p = (3^b * 2^q) * (3^n - 2^m) := by
      rw [h3a', h2p]; ring
    have hcp : (0:ℤ) < 3^b * 2^q := by positivity
    have hg : |(3:ℤ)^a * 2^q - 3^b * 2^p| = 3^b * 2^q * |(3:ℤ)^n - 2^m| := by
      rw [hNeq, abs_mul, abs_of_pos hcp]
    have hlt2 : (3:ℤ)^n < 2^(m+1) := by
      rw [h3a', h2p] at h1
      have : (3^b * 2^q) * (3:ℤ)^n < (3^b * 2^q) * (2 * 2^m) := by linarith
      rw [pow_succ]
      have : (3:ℤ)^n < 2 * 2^m := by
        first
          | exact lt_of_mul_lt_mul_left this hcp.le
          | exact (mul_lt_mul_iff_right₀ hcp).mp this
          | exact (mul_lt_mul_left hcp).mp this
      linarith
    have hlt1 : (2:ℤ)^m < 2 * 3^n := by
      rw [h3a', h2p] at h2
      have : (3^b * 2^q) * (2:ℤ)^m < (3^b * 2^q) * (2 * 3^n) := by linarith
      first
        | exact lt_of_mul_lt_mul_left this hcp.le
        | exact (mul_lt_mul_iff_right₀ hcp).mp this
        | exact (mul_lt_mul_left hcp).mp this
    have hg1 : 1 ≤ |(3:ℤ)^n - 2^m| := Int.one_le_abs (gap_ne hm1)
    have hnm : n ≤ m := n_le_m hlt2
    rw [hg]
    refine ⟨?_, ?_⟩
    · by_cases hb0 : b = 0
      · -- `D ≤ -1`: `U = 2^d1 2^q - 2^p` with `d1 + 1 ≤ p`
        subst hb0
        have hdp : d1 + 1 ≤ p := by omega
        have e1 : (2:ℤ)^d1 * 2 ≤ 2^p := by rw [← pow_succ]; exact two_pow_le hdp
        have e2 : (2:ℤ)^d1 * 2 * 2^q ≤ 2^p * 2^q := mul_le_mul_of_nonneg_right e1 (by positivity)
        have e3 : (2:ℤ)^p * 2^q ≤ 2^p * 2^q * |(3:ℤ)^n - 2^m| :=
          le_mul_of_one_le_right (by positivity) hg1
        have e4 : (0:ℤ) < 2^p := by positivity
        have e5 : (0:ℤ) ≤ 2^d1 * 2^q := by positivity
        simp only [pow_zero, Nat.sub_zero, sub_self, mul_zero, one_mul, zero_sub]
        linarith
      · refine sufU hd1 hb ?_
        have e1 : (2:ℤ)^(q-b) * 2 ≤ 2^q := by
          rw [← pow_succ]; exact two_pow_le (by omega)
        have e2 : (3:ℤ)^b * 2^q ≤ 3^b * 2^q * |(3:ℤ)^n - 2^m| :=
          le_mul_of_one_le_right hcp.le hg1
        have e3 : (2:ℤ)^p * 3^b * (2^(q-b) * 2) ≤ 2^p * 3^b * 2^q :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
        have e4 : (2:ℤ)^p * (3^b * 2^q) ≤ 2^p * (3^b * 2^q * |(3:ℤ)^n - 2^m|) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
        have e5 : (0:ℤ) ≤ 2^p * (3^b * 2^q) := by positivity
        linarith
    · by_cases hs1 : b = 0 ∧ d1 = 0 ∧ n ≤ 2
      · -- `B ≤ -1`: `L = 2^p - 2^q` with `q ≥ 1`
        obtain ⟨hb0, hd0, hn2⟩ := hs1
        have hm4 := m_le_four hn2 hlt1
        have hq1 : 1 ≤ q := by omega
        have e1 : (2:ℤ) ≤ 2^q := calc (2:ℤ) = 2^1 := by norm_num
          _ ≤ 2^q := two_pow_le hq1
        have e2 : (2:ℤ)^p * 2^q ≤ 2^p * 2^q * |(3:ℤ)^n - 2^m| :=
          le_mul_of_one_le_right (by positivity) hg1
        have e3 : (2:ℤ)^p * 2 ≤ 2^p * 2^q := mul_le_mul_of_nonneg_left e1 (by positivity)
        have e4 : (0:ℤ) < 2^p := by positivity
        have e5 : (0:ℤ) < 2^q := by positivity
        rw [hb0, hd0]
        simp only [pow_zero, Nat.sub_zero, sub_self, mul_zero, one_mul, zero_sub]
        linarith
      by_cases hs2 : δ = 1 ∧ b = 0 ∧ n = 2 ∧ m = 3
      · -- the 9-vs-8 shape (d1, δ, b) = (1, 1, 0): exact value 1/2 + 5/2^p; needs P = p ≥ 5
        obtain ⟨hδ1, hb0, hn2, hm3⟩ := hs2
        have hd11 : d1 = 1 := by omega
        have hq2 : 2 ≤ q := by omega
        have hpd : p - d1 = q + 2 := by omega
        rw [hpd, h2p, hd11, hb0, hn2, hm3]
        have hy4 : (4:ℤ) ≤ 2^q := calc (4:ℤ) = 2^2 := by norm_num
          _ ≤ 2^q := two_pow_le hq2
        rw [show (2:ℤ)^(q+2) = 2^q * 4 by rw [pow_add]; norm_num]
        norm_num
        nlinarith [mul_le_mul_of_nonneg_left hy4 (by positivity : (0:ℤ) ≤ 2^q)]
      · refine sufL hd1 hb ?_
        have key := keyII hδ (by omega : d1 + δ = b + n) hn1 hm1 hlt1 hlt2 hs1 hs2 H
        have h33 : (3:ℤ)^d1 * 3^δ = 3^b * 3^n := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have key2 : 24 * (3:ℤ)^d1 ≤ 19 * (3^b * 2^d1 * |(3:ℤ)^n - 2^m|) := by
          have e : (24 * (3:ℤ)^d1) * 3^δ ≤ (19 * (3^b * 2^d1 * |(3:ℤ)^n - 2^m|)) * 3^δ := by
            calc (24 * (3:ℤ)^d1) * 3^δ = 3^b * (24 * 3^n) := by rw [mul_assoc, h33]; ring
              _ ≤ 3^b * (19 * (3^δ * 2^d1 * |(3:ℤ)^n - 2^m|)) :=
                mul_le_mul_of_nonneg_left key (by positivity)
              _ = (19 * (3^b * 2^d1 * |(3:ℤ)^n - 2^m|)) * 3^δ := by ring
          have h3p : (0:ℤ) < 3^δ := by positivity
          first
            | exact le_of_mul_le_mul_right e h3p
            | exact (mul_le_mul_iff_left₀ h3p).mp e
            | exact (mul_le_mul_right h3p).mp e
        have hp' : (2:ℤ)^p = 2^d1 * 2^(p-d1) := by rw [← pow_add]; congr 1; omega
        calc 24 * ((3:ℤ)^d1 * 2^(p-d1) * 2^q) = (2^(p-d1) * 2^q) * (24 * 3^d1) := by ring
          _ ≤ (2^(p-d1) * 2^q) * (19 * (3^b * 2^d1 * |(3:ℤ)^n - 2^m|)) :=
            mul_le_mul_of_nonneg_left key2 (by positivity)
          _ = 19 * (2^p * (3^b * 2^q * |(3:ℤ)^n - 2^m|)) := by rw [hp']; ring

/-- **Sharp lag clock bound** (n-a9b6578138), conditional on the gap hypothesis (H16):
for `P = max p q ≥ 5`, every `δ ≥ 1` and all `B, D` in the dev ranges, a solution `u` of
`(3^a u + B) 2^q = (3^b u + D) 2^p` with non-identity slope satisfies `24 |u| < 19 · 2^P`. -/
theorem lag_clock_sharp (p q d1 b δ a : ℕ) (hd1 : d1 ≤ p) (hb : b ≤ q) (hδ : 1 ≤ δ)
    (ha : a = d1 + δ) (hne : (a, p) ≠ (b, q)) (hP : 5 ≤ max p q)
    (B D u : ℤ)
    (hB1 : -((2:ℤ)^d1) ≤ B) (hB2 : B ≤ (2:ℤ)^(p-d1) * (3^d1 - 2^d1) - 3^d1)
    (hD1 : -((2:ℤ)^b) ≤ D) (hD2 : D ≤ (2:ℤ)^(q-b) * (3^b - 2^b) - 3^b)
    (heq : ((3:ℤ)^a * u + B) * 2^q = (3^b * u + D) * 2^p)
    (H : ∀ n m : ℕ, 3 ≤ n → (2:ℤ)^m < 2 * 3^n → (3:ℤ)^n < 2^(m+1) →
      19 * |(3:ℤ)^n - 2^m| * 2^n ≥ 16 * 3^n) :
    24 * |u| < 19 * 2^(max p q) := by
  obtain ⟨hU, hL⟩ := end_bounds_sharp p q d1 b δ a hd1 hb hδ ha hne hP H
  have hu : u * ((3:ℤ)^a * 2^q - 3^b * 2^p) = D * 2^p - B * 2^q := by
    linear_combination heq
  have e1 : D * 2^p ≤ ((2:ℤ)^(q-b) * (3^b - 2^b) - 3^b) * 2^p :=
    mul_le_mul_of_nonneg_right hD2 (by positivity)
  have e2 : -((2:ℤ)^b) * 2^p ≤ D * 2^p := mul_le_mul_of_nonneg_right hD1 (by positivity)
  have e3 : B * 2^q ≤ ((2:ℤ)^(p-d1) * (3^d1 - 2^d1) - 3^d1) * 2^q :=
    mul_le_mul_of_nonneg_right hB2 (by positivity)
  have e4 : -((2:ℤ)^d1) * 2^q ≤ B * 2^q := mul_le_mul_of_nonneg_right hB1 (by positivity)
  have hR : 24 * |D * 2^p - B * 2^q| < 19 * (2^(max p q) * |(3:ℤ)^a * 2^q - 3^b * 2^p|) := by
    rcases abs_cases (D * 2^p - B * 2^q) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  rw [← hu, abs_mul] at hR
  have hR' : (24 * |u|) * |(3:ℤ)^a * 2^q - 3^b * 2^p| <
      (19 * 2^(max p q)) * |(3:ℤ)^a * 2^q - 3^b * 2^p| := by linarith
  first
    | exact lt_of_mul_lt_mul_right hR' (abs_nonneg _)
    | exact lt_of_mul_lt_mul_of_nonneg_right hR' (abs_nonneg _)

end LagClockDevRangeSharp
