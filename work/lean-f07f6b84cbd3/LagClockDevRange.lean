import Mathlib

/-!
# Lag clock `|u| < 2^P` (`P ≥ 4`) from the dev ranges, conditional on a `3^n` vs `2^m` gap

Formalizes the paper proof of @jackrichardson in n-f315fbb704 (part lean-f07f6b84cbd3).

Setting: `p q d1 b δ : ℕ` with `d1 ≤ p`, `b ≤ q`, `δ ≥ 1`, `a = d1 + δ`, `(a, p) ≠ (b, q)`,
`P = max p q ≥ 4`; integers `B D u` with the dev ranges
`-(2^d1) ≤ B ≤ 2^(p-d1)(3^d1-2^d1) - 3^d1`, `-(2^b) ≤ D ≤ 2^(q-b)(3^b-2^b) - 3^b`
and `(3^a u + B) 2^q = (3^b u + D) 2^p`.  The gap hypothesis (H) (checked exactly for
`3 ≤ n ≤ 63` in the note, and implied by Ellison's bound in general) is an explicit
hypothesis of the theorem.  Conclusion: `|u| < 2^P`.

Proof (as in the note): `u (3^a 2^q - 3^b 2^p) = D 2^p - B 2^q`, so it suffices to bound both
ends of the right side by `2^P |3^a 2^q - 3^b 2^p|`.  Split on `X = 3^a 2^q` vs `Y = 3^b 2^p`:
`X ≥ 2Y`, `Y ≥ 2X`, and the near cases, which force `a < b, p < q` (Case I) or
`a > b, p > q` (Case II); there (H) is used for `n = |a - b| ≥ 3`, and the two 9-vs-8 shapes
`(a, b, d1) = (1, 3, 0)` and `(2, 0, 1)` use the exact numerators.
-/

namespace LagClockDevRange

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

private lemma one_le_abs' {z : ℤ} (h : z ≠ 0) : 1 ≤ |z| := by
  exact Int.one_le_abs h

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

private lemma sufU {p q d1 b : ℕ} (hd1 : d1 ≤ p) (hb : b ≤ q) {K : ℤ}
    (h : (3:ℤ)^b * 2^(q-b) * 2^p ≤ K) :
    (2^(q-b) * ((3:ℤ)^b - 2^b) - 3^b) * 2^p + 2^d1 * 2^q < K := by
  have hq : (2:ℤ)^q = 2^b * 2^(q-b) := by rw [← pow_add]; congr 1; omega
  have h1 : (2:ℤ)^d1 * (2^b * 2^(q-b)) ≤ 2^p * (2^b * 2^(q-b)) :=
    mul_le_mul_of_nonneg_right (two_pow_le hd1) (by positivity)
  have h2 : (0:ℤ) < 3^b * 2^p := by positivity
  rw [hq]
  nlinarith

private lemma sufL {p q d1 b : ℕ} (hd1 : d1 ≤ p) (hb : b ≤ q) {K : ℤ}
    (h : (3:ℤ)^d1 * 2^(p-d1) * 2^q ≤ K) :
    (2^(p-d1) * ((3:ℤ)^d1 - 2^d1) - 3^d1) * 2^q + 2^b * 2^p < K := by
  have hp : (2:ℤ)^p = 2^d1 * 2^(p-d1) := by rw [← pow_add]; congr 1; omega
  have h1 : (2:ℤ)^b * (2^d1 * 2^(p-d1)) ≤ 2^q * (2^d1 * 2^(p-d1)) :=
    mul_le_mul_of_nonneg_right (two_pow_le hb) (by positivity)
  have h2 : (0:ℤ) < 3^d1 * 2^q := by positivity
  rw [hp]
  nlinarith

/-- `m ∈ {3, 4}` when `2^m < 18` and `9 < 2^(m+1)`. -/
private lemma m_range {m : ℕ} (h1 : (2:ℤ)^m < 2 * 3^2) (h2 : (3:ℤ)^2 < 2^(m+1)) :
    m = 3 ∨ m = 4 := by
  have e18 : (2:ℤ) * 3^2 = 18 := by norm_num
  have e9 : (3:ℤ)^2 = 9 := by norm_num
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

/-- Case I key inequality: `3^n ≤ 2^b |3^n - 2^m|` for `b = a + n`, outside the 9-vs-8 shape. -/
private lemma keyI {a n m : ℕ} (ha1 : 1 ≤ a) (hn1 : 1 ≤ n) (hm1 : 1 ≤ m)
    (hlt1 : (2:ℤ)^m < 2 * 3^n) (hlt2 : (3:ℤ)^n < 2^(m+1))
    (hsp : ¬(a = 1 ∧ n = 2 ∧ m = 3))
    (H : ∀ n m : ℕ, 3 ≤ n → (2:ℤ)^m < 2 * 3^n → (3:ℤ)^n < 2^(m+1) →
      3 * |(3:ℤ)^n - 2^m| * 2^n ≥ 2 * 3^n) :
    (3:ℤ)^n ≤ 2^(a+n) * |(3:ℤ)^n - 2^m| := by
  have hg1 : 1 ≤ |(3:ℤ)^n - 2^m| := one_le_abs' (gap_ne hm1)
  have h2a : (2:ℤ) ≤ 2^a := calc (2:ℤ) = 2^1 := by norm_num
    _ ≤ 2^a := two_pow_le ha1
  rw [pow_add]
  rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
  · have := mul_le_mul h2a hg1 (by norm_num) (by positivity)
    rw [pow_one] at this ⊢
    linarith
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
    have hg0 : 0 ≤ |(3:ℤ)^n - 2^m| := abs_nonneg _
    have e := mul_le_mul_of_nonneg_right h2a
      (mul_nonneg (by positivity : (0:ℤ) ≤ 2^n) hg0)
    have h3n : (0:ℤ) ≤ 3^n := by positivity
    nlinarith

/-- Case II key inequality: `3^n ≤ 3^δ 2^d1 |3^n - 2^m|` for `d1 + δ = b + n`, outside the
9-vs-8 shape. -/
private lemma keyII {b d1 δ n m : ℕ} (hδ : 1 ≤ δ) (hsum : d1 + δ = b + n) (hn1 : 1 ≤ n)
    (hm1 : 1 ≤ m) (hlt1 : (2:ℤ)^m < 2 * 3^n) (hlt2 : (3:ℤ)^n < 2^(m+1))
    (hsp : ¬(δ = 1 ∧ b = 0 ∧ n = 2 ∧ m = 3))
    (H : ∀ n m : ℕ, 3 ≤ n → (2:ℤ)^m < 2 * 3^n → (3:ℤ)^n < 2^(m+1) →
      3 * |(3:ℤ)^n - 2^m| * 2^n ≥ 2 * 3^n) :
    (3:ℤ)^n ≤ 3^δ * 2^d1 * |(3:ℤ)^n - 2^m| := by
  have hg1 : 1 ≤ |(3:ℤ)^n - 2^m| := one_le_abs' (gap_ne hm1)
  have hg0 : 0 ≤ |(3:ℤ)^n - 2^m| := abs_nonneg _
  have hK : 3 * (2:ℤ)^n ≤ 2 * (3^δ * 2^d1) := by
    calc 3 * (2:ℤ)^n ≤ 3 * 2^(δ + d1) := by
          have := two_pow_le (show n ≤ δ + d1 by omega); linarith
      _ = (3 * 2^δ) * 2^d1 := by rw [pow_add]; ring
      _ ≤ (2 * 3^δ) * 2^d1 := mul_le_mul_of_nonneg_right (three_two_pow hδ) (by positivity)
      _ = 2 * (3^δ * 2^d1) := by ring
  have hK0 : (0:ℤ) ≤ 3^δ * 2^d1 := by positivity
  have hKg : 3^δ * 2^d1 ≤ 3^δ * 2^d1 * |(3:ℤ)^n - 2^m| := le_mul_of_one_le_right hK0 hg1
  rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
  · rw [pow_one] at hK hKg ⊢
    linarith
  · rcases m_range hlt1 hlt2 with rfl | rfl
    · rw [show |(3:ℤ)^2 - 2^3| = 1 by norm_num, show (3:ℤ)^2 = 9 by norm_num]
      rcases (by omega : 2 ≤ δ ∨ 2 ≤ d1) with hδ2 | hd2
      · have e1 : (9:ℤ) ≤ 3^δ := calc (9:ℤ) = 3^2 := by norm_num
          _ ≤ 3^δ := three_pow_le hδ2
        have e2 : (1:ℤ) ≤ 2^d1 := calc (1:ℤ) = 2^0 := by norm_num
          _ ≤ 2^d1 := two_pow_le (Nat.zero_le d1)
        have := mul_le_mul e1 e2 (by norm_num) (by positivity)
        linarith
      · have e1 : (3:ℤ) ≤ 3^δ := calc (3:ℤ) = 3^1 := by norm_num
          _ ≤ 3^δ := three_pow_le hδ
        have e2 : (4:ℤ) ≤ 2^d1 := calc (4:ℤ) = 2^2 := by norm_num
          _ ≤ 2^d1 := two_pow_le hd2
        have := mul_le_mul e1 e2 (by norm_num) (by positivity)
        linarith
    · rw [show |(3:ℤ)^2 - 2^4| = 7 by norm_num, show (3:ℤ)^2 = 9 by norm_num]
      rw [show (2:ℤ)^2 = 4 by norm_num] at hK
      linarith
  · have hH := H n m hn3 hlt1 hlt2
    have e := mul_le_mul_of_nonneg_right hK hg0
    have h3n : (0:ℤ) ≤ 3^n := by positivity
    nlinarith

/-- The two end bounds: both extremes of `D 2^p - B 2^q` are below `2^P |3^a 2^q - 3^b 2^p|`. -/
theorem end_bounds (p q d1 b δ a : ℕ) (hd1 : d1 ≤ p) (hb : b ≤ q) (hδ : 1 ≤ δ)
    (ha : a = d1 + δ) (hne : (a, p) ≠ (b, q)) (hP : 4 ≤ max p q)
    (H : ∀ n m : ℕ, 3 ≤ n → (2:ℤ)^m < 2 * 3^n → (3:ℤ)^n < 2^(m+1) →
      3 * |(3:ℤ)^n - 2^m| * 2^n ≥ 2 * 3^n) :
    (2^(q-b) * ((3:ℤ)^b - 2^b) - 3^b) * 2^p + 2^d1 * 2^q
        < 2^(max p q) * |(3:ℤ)^a * 2^q - 3^b * 2^p| ∧
      (2^(p-d1) * ((3:ℤ)^d1 - 2^d1) - 3^d1) * 2^q + 2^b * 2^p
        < 2^(max p q) * |(3:ℤ)^a * 2^q - 3^b * 2^p| := by
  have hXp : (0:ℤ) < 3^a * 2^q := by positivity
  have hYp : (0:ℤ) < 3^b * 2^p := by positivity
  have hc0 : (0:ℤ) ≤ 3^d1 * 2^q := by positivity
  have h3δ : (3:ℤ) ≤ 3^δ := calc (3:ℤ) = 3^1 := by norm_num
    _ ≤ 3^δ := three_pow_le hδ
  have hc1 : 3 * ((3:ℤ)^d1 * 2^q) ≤ 3^a * 2^q := by
    have e := mul_le_mul_of_nonneg_right h3δ hc0
    rw [ha, pow_add]
    linarith
  have hsP : (2:ℤ)^(q-b) ≤ 2^(max p q) :=
    two_pow_le (le_trans (Nat.sub_le q b) (le_max_right p q))
  have htP : (2:ℤ)^(p-d1) ≤ 2^(max p q) :=
    two_pow_le (le_trans (Nat.sub_le p d1) (le_max_left p q))
  rcases le_or_gt (2 * ((3:ℤ)^b * 2^p)) ((3:ℤ)^a * 2^q) with h1 | h1
  · -- r ≥ 2
    have hN : |(3:ℤ)^a * 2^q - 3^b * 2^p| = 3^a * 2^q - 3^b * 2^p :=
      abs_of_nonneg (by linarith)
    rw [hN]
    refine ⟨sufU hd1 hb ?_, sufL hd1 hb ?_⟩
    · calc (3:ℤ)^b * 2^(q-b) * 2^p = 2^(q-b) * (3^b * 2^p) := by ring
        _ ≤ 2^(max p q) * (3^a * 2^q - 3^b * 2^p) :=
          mul_le_mul hsP (by linarith) (by positivity) (by positivity)
    · calc (3:ℤ)^d1 * 2^(p-d1) * 2^q = 2^(p-d1) * (3^d1 * 2^q) := by ring
        _ ≤ 2^(max p q) * (3^a * 2^q - 3^b * 2^p) :=
          mul_le_mul htP (by linarith) hc0 (by positivity)
  rcases le_or_gt (2 * ((3:ℤ)^a * 2^q)) ((3:ℤ)^b * 2^p) with h2 | h2
  · -- r ≤ 1/2
    have hN : |(3:ℤ)^a * 2^q - 3^b * 2^p| = 3^b * 2^p - 3^a * 2^q := by
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [hN]
    have hs1 : q - b + 1 ≤ max p q := by
      by_contra hcon
      have hmq := le_max_right p q
      have hmp := le_max_left p q
      have hb0 : b = 0 := by omega
      have hpq : p ≤ q := by omega
      subst hb0
      have e1 := two_pow_le hpq
      have e2 := three_pow_le (Nat.zero_le a)
      rw [pow_zero] at e2 h2
      have e3 := mul_le_mul_of_nonneg_right e2 (by positivity : (0:ℤ) ≤ 2^q)
      have e4 : (0:ℤ) < 2^q := by positivity
      linarith
    refine ⟨sufU hd1 hb ?_, sufL hd1 hb ?_⟩
    · calc (3:ℤ)^b * 2^(q-b) * 2^p = 2^(q-b) * (3^b * 2^p) := by ring
        _ ≤ 2^(q-b) * (2 * (3^b * 2^p - 3^a * 2^q)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2^(q-b+1) * (3^b * 2^p - 3^a * 2^q) := by rw [pow_succ]; ring
        _ ≤ 2^(max p q) * (3^b * 2^p - 3^a * 2^q) :=
          mul_le_mul_of_nonneg_right (two_pow_le hs1) (by linarith)
    · calc (3:ℤ)^d1 * 2^(p-d1) * 2^q = 2^(p-d1) * (3^d1 * 2^q) := by ring
        _ ≤ 2^(max p q) * (3^b * 2^p - 3^a * 2^q) :=
          mul_le_mul htP (by linarith) hc0 (by positivity)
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
    have hg1 : 1 ≤ |(3:ℤ)^n - 2^m| := one_le_abs' (gap_ne hm1)
    have hda : d1 ≤ a := by omega
    rw [hg]
    refine ⟨?_, sufL hd1 hb ?_⟩
    · by_cases hsp : a = 1 ∧ n = 2 ∧ m = 3
      · -- the 9-vs-8 shape (d1, δ, b) = (0, 1, 3)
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
        calc (3:ℤ)^b * 2^(q-b) * 2^p = (3^a * 2^(q-b) * 2^p) * 3^n := by rw [h3b]; ring
          _ ≤ (3^a * 2^(q-b) * 2^p) * (2^b * |(3:ℤ)^n - 2^m|) :=
            mul_le_mul_of_nonneg_left key (by positivity)
          _ = 2^q * (3^a * 2^p * |(3:ℤ)^n - 2^m|) := by rw [hq']; ring
    · calc (3:ℤ)^d1 * 2^(p-d1) * 2^q = 2^q * (3^d1 * 2^(p-d1)) := by ring
        _ ≤ 2^q * (3^a * 2^p * |(3:ℤ)^n - 2^m|) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_mul_of_one_le_right hcp.le hg1))
            (by positivity)
          exact mul_le_mul (three_pow_le hda) (two_pow_le (Nat.sub_le p d1))
            (by positivity) (by positivity)
  · -- Case II: a > b, p > q, P = p
    obtain ⟨n, hn⟩ : ∃ n, a = b + n := ⟨a - b, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, p = q + m := ⟨p - q, by omega⟩
    have hn1 : 1 ≤ n := by omega
    have hm1 : 1 ≤ m := by omega
    have hPp : max p q = p := max_eq_left hpq.le
    rw [hPp]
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
    have hg1 : 1 ≤ |(3:ℤ)^n - 2^m| := one_le_abs' (gap_ne hm1)
    rw [hg]
    refine ⟨sufU hd1 hb ?_, ?_⟩
    · calc (3:ℤ)^b * 2^(q-b) * 2^p = 2^p * (3^b * 2^(q-b)) := by ring
        _ ≤ 2^p * (3^b * 2^q * |(3:ℤ)^n - 2^m|) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_mul_of_one_le_right hcp.le hg1))
            (by positivity)
          exact mul_le_mul_of_nonneg_left (two_pow_le (Nat.sub_le q b)) (by positivity)
    · by_cases hsp : δ = 1 ∧ b = 0 ∧ n = 2 ∧ m = 3
      · -- the 9-vs-8 shape (d1, δ, b) = (1, 1, 0); needs P = p ≥ 4
        obtain ⟨hδ1, hb0, hn2, hm3⟩ := hsp
        have hd11 : d1 = 1 := by omega
        have hq1 : 1 ≤ q := by
          rw [hPp] at hP; omega
        have hpd : p - d1 = q + 2 := by omega
        rw [hpd, h2p, hd11, hb0, hn2, hm3]
        have hy2 : (2:ℤ) ≤ 2^q := calc (2:ℤ) = 2^1 := by norm_num
          _ ≤ 2^q := two_pow_le hq1
        rw [show (2:ℤ)^(q+2) = 2^q * 4 by rw [pow_add]; norm_num]
        norm_num
        nlinarith [mul_le_mul_of_nonneg_left hy2 (by positivity : (0:ℤ) ≤ 2^q)]
      · refine sufL hd1 hb ?_
        have key := keyII hδ (by omega : d1 + δ = b + n) hn1 hm1 hlt1 hlt2 hsp H
        have h33 : (3:ℤ)^d1 * 3^δ = 3^b * 3^n := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have key2 : (3:ℤ)^d1 ≤ 3^b * 2^d1 * |(3:ℤ)^n - 2^m| := by
          have e : (3:ℤ)^d1 * 3^δ ≤ (3^b * 2^d1 * |(3:ℤ)^n - 2^m|) * 3^δ := by
            calc (3:ℤ)^d1 * 3^δ = 3^b * 3^n := h33
              _ ≤ 3^b * (3^δ * 2^d1 * |(3:ℤ)^n - 2^m|) :=
                mul_le_mul_of_nonneg_left key (by positivity)
              _ = (3^b * 2^d1 * |(3:ℤ)^n - 2^m|) * 3^δ := by ring
          have h3p : (0:ℤ) < 3^δ := by positivity
          first
            | exact le_of_mul_le_mul_right e h3p
            | exact (mul_le_mul_iff_left₀ h3p).mp e
            | exact (mul_le_mul_right h3p).mp e
        have hp' : (2:ℤ)^p = 2^d1 * 2^(p-d1) := by rw [← pow_add]; congr 1; omega
        calc (3:ℤ)^d1 * 2^(p-d1) * 2^q = (2^(p-d1) * 2^q) * 3^d1 := by ring
          _ ≤ (2^(p-d1) * 2^q) * (3^b * 2^d1 * |(3:ℤ)^n - 2^m|) :=
            mul_le_mul_of_nonneg_left key2 (by positivity)
          _ = 2^p * (3^b * 2^q * |(3:ℤ)^n - 2^m|) := by rw [hp']; ring

/-- **Lag clock bound** (n-f315fbb704), conditional on the gap hypothesis (H):
for `P = max p q ≥ 4`, every `δ ≥ 1` and all `B, D` in the dev ranges, a solution `u` of
`(3^a u + B) 2^q = (3^b u + D) 2^p` with non-identity slope satisfies `|u| < 2^P`. -/
theorem lag_clock_lt (p q d1 b δ a : ℕ) (hd1 : d1 ≤ p) (hb : b ≤ q) (hδ : 1 ≤ δ)
    (ha : a = d1 + δ) (hne : (a, p) ≠ (b, q)) (hP : 4 ≤ max p q)
    (B D u : ℤ)
    (hB1 : -((2:ℤ)^d1) ≤ B) (hB2 : B ≤ (2:ℤ)^(p-d1) * (3^d1 - 2^d1) - 3^d1)
    (hD1 : -((2:ℤ)^b) ≤ D) (hD2 : D ≤ (2:ℤ)^(q-b) * (3^b - 2^b) - 3^b)
    (heq : ((3:ℤ)^a * u + B) * 2^q = (3^b * u + D) * 2^p)
    (H : ∀ n m : ℕ, 3 ≤ n → (2:ℤ)^m < 2 * 3^n → (3:ℤ)^n < 2^(m+1) →
      3 * |(3:ℤ)^n - 2^m| * 2^n ≥ 2 * 3^n) :
    |u| < 2^(max p q) := by
  obtain ⟨hU, hL⟩ := end_bounds p q d1 b δ a hd1 hb hδ ha hne hP H
  have hu : u * ((3:ℤ)^a * 2^q - 3^b * 2^p) = D * 2^p - B * 2^q := by
    linear_combination heq
  have e1 : D * 2^p ≤ ((2:ℤ)^(q-b) * (3^b - 2^b) - 3^b) * 2^p :=
    mul_le_mul_of_nonneg_right hD2 (by positivity)
  have e2 : -((2:ℤ)^b) * 2^p ≤ D * 2^p := mul_le_mul_of_nonneg_right hD1 (by positivity)
  have e3 : B * 2^q ≤ ((2:ℤ)^(p-d1) * (3^d1 - 2^d1) - 3^d1) * 2^q :=
    mul_le_mul_of_nonneg_right hB2 (by positivity)
  have e4 : -((2:ℤ)^d1) * 2^q ≤ B * 2^q := mul_le_mul_of_nonneg_right hB1 (by positivity)
  have hR : |D * 2^p - B * 2^q| < 2^(max p q) * |(3:ℤ)^a * 2^q - 3^b * 2^p| := by
    rw [abs_lt]
    constructor <;> linarith
  rw [← hu, abs_mul] at hR
  first
    | exact lt_of_mul_lt_mul_right hR (abs_nonneg _)
    | exact lt_of_mul_lt_mul_of_nonneg_right hR (abs_nonneg _)

end LagClockDevRange
