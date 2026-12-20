import Mathlib
import Collatz.Community.Ledger.SiblingSharpClockFive
import Collatz.Community.Ledger.SiblingClockSix

/-!
# Sibling e=0 abstract clock constants for `P ≥ 6`: `13 w ≤ 3^(P-1)`, `11 |w| ≤ 3^(P-1)`

Part lean-78a317ded26c (Pandoro234; asked for by @bradley, paper n-f1549f913d / n-23249eac3b).  Same abstract
hypotheses as `SiblingSharpClockFive.sibling_sharp_clock_five` and `SiblingClockSix.sibling_clock_P6`:
naturals `h m d p q`, `d ≤ p`, `a = h + 2 + d`, integers `B w` with `-(2^d) ≤ B`,
`B + 2^p ≤ 3^d (2^(p-d) - 1)`, `(3^a w + B) 2^q = (2^m w - 1) 2^p`, `3^a 2^q ≠ 2^(p+m)`.
No actual-intercept hypothesis, no Step / S-membership claim.

* `sibling_clock_constants`: with `P = max p q ≥ 6`,
  `0 < w → 13 w ≤ 3^(P-1)` and `w < 0 → 11 (-w) ≤ 3^(P-1)`.

Brute force (h < 40, m < 80): the actual ranges are `P = 6: -7..14`, `7: -12..31`, `8: -22..64`,
`9: -40..111`.

Proof (general form of the `P = 6` proof of lean-68d58963d53a, by Pandoro232): with
`X = 3^a 2^q - 2^(p+m)`, `w X = 2^p (2^q - 1) - 2^q (B + 2^p)`, so `-2^q N ≤ w X < 2^q 2^p`,
`N = 3^d (2^(p-d) - 1) ≤ M := 3^(P-1)` (from `3 (2^k - 1) ≤ 3^k`), and `13 · 2^P ≤ 5 M`.
* `a = 2`: exact, `-7 ≤ w` and (`w ≤ 9` or `7 w ≤ 2^p`).
* `a ≥ 3`, `q > p + m`: `26 |w| ≤ M`.
* `a ≥ 3`, `q ≤ p + m`, `D = 3^a - 2^(p+m-q)`: `-N ≤ w D < 2^p`.  `|D| ≥ 13` gives `13 |w| ≤ M`;
  else `D ∈ {1, -5, -7, 11}` (`gap_classify13`); `1`, `-7` impossible; `11` gives the constant `11`
  for `w < 0`; `-5` forces `a = 3`, `d ≤ 1`, where `13 N ≤ 5 M` (at `P = 6`: `1209 ≤ 1215`).
-/

namespace SiblingClockConstants

open SiblingSharpClockFive SiblingClockSix

private lemma two_three_ind (n : ℕ) (hn : 5 ≤ n) : (13:ℤ) * 2^(n+1) ≤ 5 * 3^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have e1 : (2:ℤ)^(k+1+1) = 2^(k+1) * 2 := pow_succ _ _
    have e2 : (3:ℤ)^(k+1) = 3^k * 3 := pow_succ _ _
    have h0 : (0:ℤ) ≤ 2^(k+1) := by positivity
    rw [e1, e2]
    linarith

private lemma two_three_ind39 (n : ℕ) (hn : 5 ≤ n) : (39:ℤ) * 2^n ≤ 5 * 3^n + 39 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have e1 : (2:ℤ)^(k+1) = 2^k * 2 := pow_succ _ _
    have e2 : (3:ℤ)^(k+1) = 3^k * 3 := pow_succ _ _
    have h1 : (9:ℤ) ≤ 3^k := by
      calc (9:ℤ) = 3^2 := by norm_num
        _ ≤ 3^k := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [e1, e2]
    linarith

private lemma three_mul_le (k : ℕ) : (3:ℤ) * (2^k - 1) ≤ 3^k := by
  induction k with
  | zero => norm_num
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · have e1 : (2:ℤ)^(j+1) = 2^j * 2 := pow_succ _ _
      have e2 : (3:ℤ)^(j+1) = 3^j * 3 := pow_succ _ _
      have h3 : (3:ℤ) ≤ 3^j := by
        calc (3:ℤ) = 3^1 := by norm_num
          _ ≤ 3^j := pow_le_pow_right₀ (by norm_num) hj
      rw [e1, e2]
      linarith

/-- `N = 3^d (2^(p-d) - 1) ≤ 3^n` when `p ≤ n + 1`. -/
private lemma N_le (d p n : ℕ) (hdp : d ≤ p) (hp : p ≤ n + 1) :
    (3:ℤ)^d * (2^(p-d) - 1) ≤ 3^n := by
  have h1 := three_mul_le (p - d)
  have h3d : (0:ℤ) ≤ 3^d := by positivity
  have h2 : (3:ℤ)^d * (3 * (2^(p-d) - 1)) ≤ 3^d * 3^(p-d) := mul_le_mul_of_nonneg_left h1 h3d
  have e : (3:ℤ)^d * 3^(p-d) = 3^p := by rw [← pow_add]; congr 1; omega
  have h4 : (3:ℤ)^p ≤ 3^(n+1) := pow_le_pow_right₀ (by norm_num) hp
  have e2 : (3:ℤ)^(n+1) = 3^n * 3 := pow_succ _ _
  nlinarith

/-- `13 · 2^p ≤ 5 · 3^n` when `p ≤ n + 1`, `n ≥ 5`. -/
private lemma T_le (p n : ℕ) (hn : 5 ≤ n) (hp : p ≤ n + 1) : (13:ℤ) * 2^p ≤ 5 * 3^n := by
  have h1 : (2:ℤ)^p ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) hp
  have := two_three_ind n hn
  linarith

/-- `d ≤ 1`: `13 N ≤ 5 · 3^n`. -/
private lemma N_le5 (d p n : ℕ) (hd : d ≤ 1) (hdp : d ≤ p) (hn : 5 ≤ n) (hp : p ≤ n + 1) :
    (13:ℤ) * (3^d * (2^(p-d) - 1)) ≤ 5 * 3^n := by
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · have := T_le p n hn hp
    simp only [pow_zero, Nat.sub_zero, one_mul]
    linarith
  · have h1 : (2:ℤ)^(p-1) ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
    have := two_three_ind39 n hn
    simp only [pow_one]
    linarith

/-- The `a = 2` case (`h = d = 0`, `B = -1`), exactly. -/
private lemma case_two (m p q : ℕ) (w : ℤ)
    (hid : w * (9 * 2^q - 2^(p+m)) = 2^q - 2^p) (hne : (9:ℤ) * 2^q ≠ 2^(p+m)) :
    -7 ≤ w ∧ (w ≤ 9 ∨ 7 * w ≤ 2^p) := by
  have h2p : (0:ℤ) < 2^p := by positivity
  rcases le_or_gt q (p+m) with hle | hlt
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
    have e : (2:ℤ)^(p+m) = 2^q * 2^t := by rw [ht]; ring
    rw [e] at hid hne
    have hc : (9:ℤ) - 2^t ≠ 0 := by
      intro hc
      apply hne
      have : (2:ℤ)^t = 9 := by linarith
      rw [this]; ring
    rcases le_or_gt p q with hpq | hqp
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hpq
      have e2 : (2:ℤ)^q = 2^p * 2^j := by rw [hj]; ring
      rw [e2] at hid
      have h2j : (0:ℤ) ≤ 2^j := by positivity
      have h2j1 : (1:ℤ) ≤ 2^j := one_le_pow₀ (by norm_num)
      have hu : (w * (9 - 2^t)) * 2^j = 2^j - 1 := by
        have : 2^p * ((w * (9 - 2^t)) * 2^j) = 2^p * (2^j - 1) := by linear_combination hid
        exact mul_left_cancel₀ h2p.ne' this
      have hu0 : w * (9 - 2^t) = 0 := by
        rcases lt_trichotomy (w * (9 - 2^t)) 0 with hn | hz | hpos
        · have h1 : w * (9 - 2^t) ≤ -1 := by omega
          have := mul_le_mul_of_nonneg_right h1 h2j
          linarith
        · exact hz
        · have h1 : 1 ≤ w * (9 - 2^t) := by omega
          have := mul_le_mul_of_nonneg_right h1 h2j
          linarith
      rcases mul_eq_zero.mp hu0 with hw | hw
      · rw [hw]; norm_num
      · exact absurd hw hc
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hqp
      have e2 : (2:ℤ)^p = 2^q * 2^(k+1) := by rw [hk]; ring
      have h2q : (0:ℤ) < 2^q := by positivity
      rw [e2] at hid
      have hwc : w * (9 - 2^t) = 1 - 2^(k+1) := by
        have : 2^q * (w * (9 - 2^t)) = 2^q * (1 - 2^(k+1)) := by linear_combination hid
        exact mul_left_cancel₀ h2q.ne' this
      have htk : t = k + 1 + m := by omega
      rcases le_or_gt 4 t with ht4 | ht4
      · have h16 : (16:ℤ) ≤ 2^t := by
          calc (16:ℤ) = 2^4 := by norm_num
            _ ≤ 2^t := pow_le_pow_right₀ (by norm_num) ht4
        have hk1 : (1:ℤ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
        have hwpos : 0 ≤ w := by
          by_contra hneg
          have := mul_pos (neg_pos.mpr (not_le.mp hneg)) (show (0:ℤ) < 2^t - 9 by linarith)
          linarith
        have h7 := mul_le_mul_of_nonneg_left (show (7:ℤ) ≤ 2^t - 9 by linarith) hwpos
        have h7w : 7 * w ≤ 2^(k+1) - 1 := by linarith
        have hkb : (2:ℤ)^(k+1) ≤ 2^p := pow_le_pow_right₀ (by norm_num) (by omega)
        exact ⟨by omega, Or.inr (by linarith)⟩
      · have hk2 : k ≤ 2 := by omega
        have hr : -7 ≤ w ∧ w ≤ 9 := by
          constructor <;>
            (interval_cases t <;> interval_cases k <;> norm_num at hwc <;> omega)
        exact ⟨hr.1, Or.inl hr.2⟩
  · exfalso
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hlt
    have e : (2:ℤ)^q = 2^(p+m) * 2^(s+1) := by rw [hs]; ring
    have hR : (2:ℤ)^p ≤ 2^(p+m) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hS : (2:ℤ) ≤ 2^(s+1) := by
      calc (2:ℤ) = 2^1 := by norm_num
        _ ≤ 2^(s+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [e] at hid
    generalize (2:ℤ)^(p+m) = R at hid hR
    generalize (2:ℤ)^(s+1) = S at hid hS
    have hR0 : 0 ≤ R := le_trans h2p.le hR
    have hRS : 2 * R ≤ R * S := by nlinarith [mul_nonneg (sub_nonneg.mpr hS) hR0]
    have hc : 0 ≤ 9 * (R * S) - R := by linarith
    rcases le_or_gt w 0 with hw | hw
    · have := mul_nonneg (neg_nonneg.mpr hw) hc
      nlinarith
    · have hw1 : 1 ≤ w := by omega
      have := mul_nonneg (sub_nonneg.mpr hw1) hc
      nlinarith

/-- `a ≥ 3`, `q > p + m`. -/
private lemma far (a p m q : ℕ) (w K : ℤ) (hlt : p + m < q) (ha : (27:ℤ) ≤ 3^a)
    (hb : |w| * |(3:ℤ)^a * 2^q - 2^(p+m)| < 2^q * K) : 26 * |w| < K := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hlt
  have e : (2:ℤ)^q = 2^(p+m) * 2^(s+1) := by rw [hs]; ring
  have hS : (1:ℤ) ≤ 2^(s+1) := one_le_pow₀ (by norm_num)
  have hR : (0:ℤ) < 2^(p+m) := by positivity
  rw [e] at hb
  generalize (2:ℤ)^(p+m) = R at hb hR
  generalize (2:ℤ)^(s+1) = S at hb hS
  generalize (3:ℤ)^a = A at hb ha
  have hRS0 : 0 ≤ R * S := mul_nonneg hR.le (by linarith)
  have h1 : 0 ≤ (A - 1) * (R * S) := mul_nonneg (by linarith) hRS0
  have h2 : 0 ≤ (S - 1) * R := mul_nonneg (by linarith) hR.le
  have hpos : 0 ≤ A * (R * S) - R := by nlinarith
  rw [abs_of_nonneg hpos] at hb
  have hw0 := abs_nonneg w
  have h3 : R * (|w| * (A * S - 1)) < R * (S * K) := by linarith
  have h4 : |w| * (A * S - 1) < S * K := lt_of_mul_lt_mul_left h3 hR.le
  have h5 : |w| * (26 * S) ≤ |w| * (A * S - 1) :=
    mul_le_mul_of_nonneg_left
      (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show (0:ℤ) ≤ S by linarith)]) hw0
  have h6 : S * (26 * |w|) < S * K := by linarith
  exact lt_of_mul_lt_mul_left h6 (by linarith)

/-- `a ≥ 3`, `q ≤ p + m`, with `t = p + m - q`; `T` stands for `2^p`, `M` for `3^(P-1)`. -/
private lemma near (a t : ℕ) (w N T M : ℤ) (ha : 3 ≤ a) (hT : 0 < T) (hNM : N ≤ M)
    (hTM : 13 * T ≤ 5 * M) (h5 : a = 3 → 13 * N ≤ 5 * M) (hc : (3:ℤ)^a - 2^t ≠ 0)
    (hlo : -N ≤ w * ((3:ℤ)^a - 2^t)) (hhi : w * ((3:ℤ)^a - 2^t) < T) :
    (0 < w → 13 * w ≤ M) ∧ (w < 0 → 11 * (-w) ≤ M) := by
  have h27 : (27:ℤ) ≤ 3^a := by
    calc (27:ℤ) = 3^3 := by norm_num
      _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha
  have hw0 := abs_nonneg w
  by_cases h13 : 13 ≤ |(3:ℤ)^a - 2^t|
  · have habs : |w * ((3:ℤ)^a - 2^t)| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul] at habs
    have h1 := mul_le_mul_of_nonneg_left h13 hw0
    have h2 : 13 * |w| ≤ M := by linarith
    have h3 := le_abs_self w
    have h4 := neg_abs_le w
    constructor <;> intro _ <;> linarith
  · obtain ⟨hl, hu⟩ := abs_lt.mp (not_le.mp h13)
    rcases le_or_gt 3 t with ht3 | ht3
    · rcases gap_classify13 a t (by omega) ht3 hl hu hc with h1 | h1 | h1 | h1
      · exact absurd (by linarith : (3:ℤ)^a = 2^t + 1) (three_pow_ne_two_pow_add_one a t ha)
      · have ha3 : a = 3 := by
          by_contra hne3
          exact two_pow_ne_three_pow_add_five a t (by omega) (by linarith)
        have hN5 := h5 ha3
        rw [h1] at hlo hhi
        constructor <;> intro _ <;> omega
      · exact absurd (by linarith : (2:ℤ)^t = 3^a + 7) (two_pow_ne_three_pow_add_seven a t ha)
      · rw [h1] at hlo hhi
        constructor <;> intro _ <;> omega
    · exfalso
      have h4 : (2:ℤ)^t ≤ 4 := by
        calc (2:ℤ)^t ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 4 := by norm_num
      linarith

/-- **Sibling clock constants, `P = max p q ≥ 6`:** `0 < w → 13 w ≤ 3^(P-1)` and
`w < 0 → 11 (-w) ≤ 3^(P-1)`. -/
theorem sibling_clock_constants (h m d p q : ℕ) (B w : ℤ) (hdp : d ≤ p) (hP : 6 ≤ max p q)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 2^p ≤ 3^d * (2^(p-d) - 1))
    (heq : (3^(h+2+d) * w + B) * 2^q = (2^m * w - 1) * 2^p)
    (hne : (3:ℤ)^(h+2+d) * 2^q ≠ 2^(p+m)) :
    (0 < w → 13 * w ≤ 3^(max p q - 1)) ∧ (w < 0 → 11 * (-w) ≤ 3^(max p q - 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, max p q = n + 1 := ⟨max p q - 1, by omega⟩
  have hn5 : 5 ≤ n := by omega
  have hpn : p ≤ n + 1 := hn ▸ le_max_left p q
  rw [hn, Nat.add_sub_cancel]
  have h2p : (0:ℤ) < 2^p := by positivity
  have h2q : (0:ℤ) < 2^q := by positivity
  have h1q : (1:ℤ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hTM := T_le p n hn5 hpn
  have hM243 : (243:ℤ) ≤ 3^n := by
    calc (243:ℤ) = 3^5 := by norm_num
      _ ≤ 3^n := pow_le_pow_right₀ (by norm_num) hn5
  have hX0 : 0 ≤ B + 2^p := by
    have : (2:ℤ)^d ≤ 2^p := pow_le_pow_right₀ (by norm_num) hdp
    linarith
  have hid : w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) = 2^p * (2^q - 1) - 2^q * (B + 2^p) := by
    rw [pow_add (2:ℤ) p m]; linear_combination heq
  rcases (show (h = 0 ∧ d = 0) ∨ 3 ≤ h + 2 + d by omega) with ⟨rfl, rfl⟩ | ha3
  · have h9 : (3:ℤ)^(0+2+0) = 9 := by norm_num
    have hB : B = -1 := by
      have e1 : -(2:ℤ)^0 = -1 := by norm_num
      have e2 : (3:ℤ)^0 * (2^(p-0) - 1) = 2^p - 1 := by simp
      rw [e1] at hB1
      rw [e2] at hB2
      linarith
    rw [h9, hB] at hid
    rw [h9] at hne
    obtain ⟨r1, r2⟩ := case_two m p q w (by linear_combination hid) hne
    generalize (3:ℤ)^n = M at hTM hM243 ⊢
    generalize (2:ℤ)^p = T at r2 hTM h2p
    constructor <;> intro _ <;> rcases r2 with r2 | r2 <;> omega
  · have h27 : (27:ℤ) ≤ 3^(h+2+d) := by
      calc (27:ℤ) = 3^3 := by norm_num
        _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) ha3
    have hNM := N_le d p n hdp hpn
    have hN5 : h + 2 + d = 3 → (13:ℤ) * (3^d * (2^(p-d) - 1)) ≤ 5 * 3^n :=
      fun h3 => N_le5 d p n (by omega) hdp hn5 hpn
    have hZ : (2:ℤ)^q * (B + 2^p) ≤ 2^q * ((3:ℤ)^d * (2^(p-d) - 1)) :=
      mul_le_mul_of_nonneg_left hB2 h2q.le
    have hZ0 : 0 ≤ (2:ℤ)^q * (B + 2^p) := mul_nonneg h2q.le hX0
    have hY0 : 0 ≤ (2:ℤ)^p * (2^q - 1) := mul_nonneg h2p.le (by linarith)
    have hY1 : (2:ℤ)^p * (2^q - 1) < 2^q * 2^p := by nlinarith
    generalize hN : (3:ℤ)^d * (2^(p-d) - 1) = N at hZ hNM hN5
    generalize hM : (3:ℤ)^n = M at hNM hN5 hTM hM243 ⊢
    have hlo : -(2^q * N) ≤ w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) := by rw [hid]; linarith
    have hhi : w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) < 2^q * 2^p := by rw [hid]; linarith
    rcases le_or_gt q (p+m) with hle | hlt
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      have e : (2:ℤ)^(p+m) = 2^q * 2^t := by rw [ht]; ring
      rw [e] at hlo hhi hne
      have ef : w * ((3:ℤ)^(h+2+d) * 2^q - 2^q * 2^t) = 2^q * (w * (3^(h+2+d) - 2^t)) := by
        ring
      rw [ef] at hlo hhi
      have hlo' : -N ≤ w * ((3:ℤ)^(h+2+d) - 2^t) := by
        have h5 : 2^q * (-N) ≤ 2^q * (w * ((3:ℤ)^(h+2+d) - 2^t)) := by linarith
        exact le_of_mul_le_mul_left h5 h2q
      have hhi' : w * ((3:ℤ)^(h+2+d) - 2^t) < 2^p := lt_of_mul_lt_mul_left hhi h2q.le
      have hc : (3:ℤ)^(h+2+d) - 2^t ≠ 0 := by
        intro hc
        apply hne
        have h7 : (3:ℤ)^(h+2+d) = 2^t := by linarith
        rw [h7]; ring
      exact near (h+2+d) t w N (2^p) M ha3 h2p hNM hTM hN5 hc hlo' hhi'
    · have hTM' : (2:ℤ)^p ≤ M := by linarith
      have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * (M + 1) := by
        have k1 := mul_le_mul_of_nonneg_left hNM h2q.le
        have k2 := mul_le_mul_of_nonneg_left hTM' h2q.le
        rw [← abs_mul, abs_lt]
        constructor <;> linarith
      have h8 := far (h+2+d) p m q w (M + 1) hlt h27 hb
      have h3 := le_abs_self w
      have h4 := neg_abs_le w
      constructor <;> intro _ <;> linarith

end SiblingClockConstants
