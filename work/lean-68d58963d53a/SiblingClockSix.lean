import Mathlib
import Collatz.Community.Ledger.SiblingSharpClockFive

/-!
# Sibling e=0 abstract clock at `P = 6`: `-22 ≤ w ≤ 18`

Part lean-68d58963d53a (asked for by @bradley, paper n-23249eac3b).  Same abstract hypotheses as
`SiblingSharpClockFive.sibling_sharp_clock_five` (lean-5d64894785ea) and
`SiblingSmallClock.sibling_clock_P4` (lean-163d3550749c): naturals `h m d p q`, `d ≤ p`,
`a = h + 2 + d`, integers `B w` with `-(2^d) ≤ B`, `B + 2^p ≤ 3^d (2^(p-d) - 1)`,
`(3^a w + B) 2^q = (2^m w - 1) 2^p`, `3^a 2^q ≠ 2^(p+m)`.  No actual-intercept hypothesis, no
Step / S-membership claim.

* `sibling_clock_P6`: `max p q = 6 → -22 ≤ w ≤ 18`.  (A brute force over `h < 60`, `m < 120`
  finds exactly the values `-7..14`; the sharper range needs Pillai-type exclusions, out of scope.)

Proof: `w X = 2^p (2^q - 1) - 2^q (B + 2^p)` with `X = 3^a 2^q - 2^(p+m)`, so
`-2^q N ≤ w X < 2^q 2^p`, `N = 3^d (2^(p-d) - 1) ≤ 243` (`≤ 93` when `d ≤ 1`).
* `a = 2` (`h = d = 0`, `B = -1`): exact, `-7 ≤ w ≤ 9`.
* `a ≥ 3`, `q > p + m`: `3^a 2^s - 1 ≥ 26 · 2^s` gives `|w| ≤ 9`.
* `a ≥ 3`, `q ≤ p + m`, `D = 3^a - 2^(p+m-q)`: `-N ≤ w D < 64`.  `|D| ≥ 13` gives `|w| ≤ 18`;
  otherwise (mod 8 / mod 3) `D ∈ {1, -5, -7, 11}`; `1`, `-7` are impossible for `a ≥ 3` and
  `-5` forces `a = 3`, `d ≤ 1`, `N ≤ 93` (gap lemmas of `SiblingSharpClockFive`).
-/

namespace SiblingClockSix

open SiblingSharpClockFive

private lemma N_bound6 (d p : ℕ) (hdp : d ≤ p) (hp : p ≤ 6) :
    (3:ℤ)^d * (2^(p-d) - 1) ≤ 243 ∧ (d ≤ 1 → (3:ℤ)^d * (2^(p-d) - 1) ≤ 93) := by
  interval_cases p <;> interval_cases d <;> norm_num

private lemma pow3_mod8 (a : ℕ) : ∃ k : ℤ, (3:ℤ)^a = 8*k+1 ∨ (3:ℤ)^a = 8*k+3 := by
  induction a with
  | zero => exact ⟨0, Or.inl (by norm_num)⟩
  | succ n ih =>
    obtain ⟨k, hk | hk⟩ := ih
    · exact ⟨3*k, Or.inr (by rw [pow_succ, hk]; ring)⟩
    · exact ⟨3*k+1, Or.inl (by rw [pow_succ, hk]; ring)⟩

private lemma pow2_mod3 (t : ℕ) : ∃ k : ℤ, (2:ℤ)^t = 3*k+1 ∨ (2:ℤ)^t = 3*k+2 := by
  induction t with
  | zero => exact ⟨0, Or.inl (by norm_num)⟩
  | succ n ih =>
    obtain ⟨k, hk | hk⟩ := ih
    · exact ⟨2*k, Or.inr (by rw [pow_succ, hk]; ring)⟩
    · exact ⟨2*k+1, Or.inl (by rw [pow_succ, hk]; ring)⟩

/-- `|3^a - 2^t| < 13`, `t ≥ 3`: the difference is `1`, `-5`, `-7` or `11`. -/
theorem gap_classify13 (a t : ℕ) (ha : 1 ≤ a) (ht : 3 ≤ t) (hl : -13 < (3:ℤ)^a - 2^t)
    (hu : (3:ℤ)^a - 2^t < 13) (h0 : (3:ℤ)^a - 2^t ≠ 0) :
    (3:ℤ)^a - 2^t = 1 ∨ (3:ℤ)^a - 2^t = -5 ∨ (3:ℤ)^a - 2^t = -7 ∨
      (3:ℤ)^a - 2^t = 11 := by
  obtain ⟨k, hk⟩ := pow3_mod8 a
  obtain ⟨j, hj⟩ := pow2_mod3 t
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 3 := ⟨t - 3, by omega⟩
  have e1 : (3:ℤ)^(a'+1) = 3^a' * 3 := pow_succ _ _
  have e2 : (2:ℤ)^(t'+3) = 2^t' * 8 := by rw [pow_add]; norm_num
  rw [e1] at hk
  rw [e2] at hj
  rw [e1, e2] at hl hu h0 ⊢
  generalize (3:ℤ)^a' = X at *
  generalize (2:ℤ)^t' = Y at *
  omega

/-- The `a = 2` case (`h = d = 0`, `B = -1`), exactly. -/
private lemma case_two6 (m p q : ℕ) (w : ℤ) (hp : p ≤ 6)
    (hid : w * (9 * 2^q - 2^(p+m)) = 2^q - 2^p) (hne : (9:ℤ) * 2^q ≠ 2^(p+m)) :
    -7 ≤ w ∧ w ≤ 9 := by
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
        have hp64 : (2:ℤ)^p ≤ 64 := by
          calc (2:ℤ)^p ≤ 2^6 := pow_le_pow_right₀ (by norm_num) hp
            _ = 64 := by norm_num
        constructor <;> omega
      · have hk2 : k ≤ 2 := by omega
        constructor <;>
          (interval_cases t <;> interval_cases k <;> norm_num at hwc <;> omega)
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
private lemma far6 (a p m q : ℕ) (w : ℤ) (hlt : p + m < q) (ha : (27:ℤ) ≤ 3^a)
    (hb : |w| * |(3:ℤ)^a * 2^q - 2^(p+m)| < 2^q * 244) : |w| ≤ 9 := by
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
  have h3 : R * (|w| * (A * S - 1)) < R * (S * 244) := by linarith
  have h4 : |w| * (A * S - 1) < S * 244 := lt_of_mul_lt_mul_left h3 hR.le
  have h5 : |w| * (26 * S) ≤ |w| * (A * S - 1) :=
    mul_le_mul_of_nonneg_left
      (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show (0:ℤ) ≤ S by linarith)]) hw0
  have h6 : S * (26 * |w|) < S * 244 := by linarith
  have h7 : 26 * |w| < 244 := lt_of_mul_lt_mul_left h6 (by linarith)
  omega

/-- `a ≥ 3`, `q ≤ p + m`, with `t = p + m - q`. -/
private lemma near6 (a t : ℕ) (w N : ℤ) (ha : 3 ≤ a) (hN : N ≤ 243)
    (h5 : a = 3 → N ≤ 93) (hc : (3:ℤ)^a - 2^t ≠ 0)
    (hlo : -N ≤ w * ((3:ℤ)^a - 2^t)) (hhi : w * ((3:ℤ)^a - 2^t) < 64) :
    -22 ≤ w ∧ w ≤ 18 := by
  have h27 : (27:ℤ) ≤ 3^a := by
    calc (27:ℤ) = 3^3 := by norm_num
      _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha
  have hw0 := abs_nonneg w
  have habs : |w * ((3:ℤ)^a - 2^t)| ≤ 243 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul] at habs
  by_cases h13 : 13 ≤ |(3:ℤ)^a - 2^t|
  · have h1 := mul_le_mul_of_nonneg_left h13 hw0
    have h2 : 13 * |w| ≤ 243 := by linarith
    have h3 := abs_le.mp (show |w| ≤ 18 by omega)
    constructor <;> linarith [h3.1, h3.2]
  · obtain ⟨hl, hu⟩ := abs_lt.mp (not_le.mp h13)
    rcases le_or_gt 3 t with ht3 | ht3
    · rcases gap_classify13 a t (by omega) ht3 hl hu hc with h1 | h1 | h1 | h1
      · exact absurd (by linarith : (3:ℤ)^a = 2^t + 1) (three_pow_ne_two_pow_add_one a t ha)
      · have ha3 : a = 3 := by
          by_contra hne3
          exact two_pow_ne_three_pow_add_five a t (by omega) (by linarith)
        have hN93 := h5 ha3
        rw [h1] at hlo hhi
        constructor <;> omega
      · exact absurd (by linarith : (2:ℤ)^t = 3^a + 7) (two_pow_ne_three_pow_add_seven a t ha)
      · rw [h1] at hlo hhi
        constructor <;> omega
    · exfalso
      have h4 : (2:ℤ)^t ≤ 4 := by
        calc (2:ℤ)^t ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 4 := by norm_num
      linarith

/-- **`P = 6`:** `-22 ≤ w ≤ 18`. -/
theorem sibling_clock_P6 (h m d p q : ℕ) (B w : ℤ) (hdp : d ≤ p) (hP : max p q = 6)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 2^p ≤ 3^d * (2^(p-d) - 1))
    (heq : (3^(h+2+d) * w + B) * 2^q = (2^m * w - 1) * 2^p)
    (hne : (3:ℤ)^(h+2+d) * 2^q ≠ 2^(p+m)) :
    -22 ≤ w ∧ w ≤ 18 := by
  have hp6 : p ≤ 6 := hP ▸ le_max_left p q
  have h2p : (0:ℤ) < 2^p := by positivity
  have h2q : (0:ℤ) < 2^q := by positivity
  have h1q : (1:ℤ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hp64 : (2:ℤ)^p ≤ 64 := by
    calc (2:ℤ)^p ≤ 2^6 := pow_le_pow_right₀ (by norm_num) hp6
      _ = 64 := by norm_num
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
    obtain ⟨r1, r2⟩ := case_two6 m p q w hp6 (by linear_combination hid) hne
    exact ⟨by linarith, by linarith⟩
  · have h27 : (27:ℤ) ≤ 3^(h+2+d) := by
      calc (27:ℤ) = 3^3 := by norm_num
        _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) ha3
    obtain ⟨hN243, hN93⟩ := N_bound6 d p hdp hp6
    have hZ : (2:ℤ)^q * (B + 2^p) ≤ 2^q * ((3:ℤ)^d * (2^(p-d) - 1)) :=
      mul_le_mul_of_nonneg_left hB2 h2q.le
    have hZ0 : 0 ≤ (2:ℤ)^q * (B + 2^p) := mul_nonneg h2q.le hX0
    have hY0 : 0 ≤ (2:ℤ)^p * (2^q - 1) := mul_nonneg h2p.le (by linarith)
    have hY1 : (2:ℤ)^p * (2^q - 1) < 2^q * 2^p := by nlinarith
    generalize hN : (3:ℤ)^d * (2^(p-d) - 1) = N at hZ hN243 hN93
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
      have hhi' : w * ((3:ℤ)^(h+2+d) - 2^t) < 64 := by
        have h6 := lt_of_mul_lt_mul_left hhi h2q.le
        linarith
      have hc : (3:ℤ)^(h+2+d) - 2^t ≠ 0 := by
        intro hc
        apply hne
        have h7 : (3:ℤ)^(h+2+d) = 2^t := by linarith
        rw [h7]; ring
      exact near6 (h+2+d) t w N ha3 hN243 (fun h3 => hN93 (by omega)) hc hlo' hhi'
    · have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 244 := by
        have k1 := mul_le_mul_of_nonneg_left hN243 h2q.le
        have k2 := mul_le_mul_of_nonneg_left hp64 h2q.le
        rw [← abs_mul, abs_lt]
        constructor <;> linarith
      have h8 := abs_le.mp (far6 (h+2+d) p m q w hlt h27 hb)
      constructor <;> linarith [h8.1, h8.2]

end SiblingClockSix
