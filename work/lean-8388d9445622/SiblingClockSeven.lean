import Mathlib
import Collatz.Community.Ledger.SiblingSharpClockFive
import Collatz.Community.Ledger.SiblingClockSix

/-!
# Sibling e=0 abstract clock at `P = 7`: exact range `-12 ≤ w ≤ 31`, modulo named exotic gaps

Part lean-8388d9445622 (Pandoro235; asked for by @bradley, papers n-982a7a5a16 and n-7733884468).
Same abstract hypotheses as `SiblingClockConstants.sibling_clock_constants` and
`SiblingClockSix.sibling_clock_P6`: naturals `h m d p q`, `d ≤ p`, `a = h + 2 + d`, integers `B w`
with `-(2^d) ≤ B`, `B + 2^p ≤ 3^d (2^(p-d) - 1)`, `(3^a w + B) 2^q = (2^m w - 1) 2^p`,
`3^a 2^q ≠ 2^(p+m)`, here with `max p q = 7`.  No actual-intercept hypothesis, no Step /
S-membership claim.  With `t = p + m - q`, the two exotic configurations
* `w > 0`, `q ≤ p + m`, `2^t - 3^a = 13`, `a ≥ 7`, and
* `w < 0`, `q ≤ p + m`, `3^a - 2^t ∈ {11, 17, 19, 25, 35}`, `a ≥ 7`
are excluded by hypothesis (no Pillai-type exclusion is proved here).  Conclusion:
`-12 ≤ w ≤ 31`.  Both ends are attained: `(p,q,d,h,m,B,w) = (7,0,3,0,1,275,31)` and
`(7,1,2,0,0,140,-12)` (brute force over `h < 60`, `m < 140`: exactly `[-12, 31]`).

Proof.  `w (3^a 2^q - 2^(p+m)) = 2^p (2^q - 1) - 2^q (B + 2^p)`.
* `a = 2`: exact (`case_two7`, the `a = 2` analysis of `SiblingClockConstants`): `-7 ≤ w ≤ 18`.
* `a ≥ 3`, `q > p + m`: `(C - 1) |w| < K` with `C ≤ 3^a`; `|w| ≤ 10` (`d ≤ 2`) or `|w| ≤ 3`.
* `a ≥ 3`, `q ≤ p + m`: parity forces `q ≤ p = 7` and `w D + B = -u`, `D = 3^a - 2^t`,
  `u = 2^(7-q) ∈ [1, min 128 2^t]` (`near7`).  New gap facts: `13 ≤ 2^t - 3^a ≤ 22` forces `13`
  (mod 32 and 3); `13 ≤ 3^a - 2^t ≤ 56` forces `17, 19, 25, 35, 41, 43, 49`; `41`, `43` are
  impossible for `a ≥ 3`, `t ≥ 5` (mod 32, 27, 5) and `49` for `a ≥ 3`, `t ≥ 6` (mod 64, 27, 17).
  Positive bottleneck: `D = -13`, `a = 5`, `d ≤ 3`, `13 w ≤ 405`.  Negative bottleneck: `D = 17`,
  `a = 4`, `d ≤ 2`, `17 (|w| + 1) ≤ 151 + 81`.
-/

namespace SiblingClockSeven

open SiblingSharpClockFive SiblingClockSix

private lemma pow_red7 {n : ℕ} (x : ZMod n) (k t : ℕ) (hk : x ^ k = 1) :
    x ^ t = x ^ (t % k) := by
  conv_lhs => rw [← Nat.div_add_mod t k]
  rw [pow_add, pow_mul, hk, one_pow, one_mul]

/-- `3^a = 2^t + 41` has no solution with `a ≥ 3`, `t ≥ 5` (mod 32, 27 and 5). -/
theorem three_pow_ne_two_pow_add_41 (a t : ℕ) (ha : 3 ≤ a) (ht : 5 ≤ t) :
    (3:ℤ)^a ≠ 2^t + 41 := by
  intro h
  have h32 : (3:ZMod 32)^a = 2^t + 41 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 32) h
  have h27 : (3:ZMod 27)^a = 2^t + 41 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 27) h
  have h5 : (3:ZMod 5)^a = 2^t + 41 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h
  have h2 : (2:ZMod 32)^t = 0 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [pow_add, show (2:ZMod 32)^5 = 0 by decide, zero_mul]
  have h3 : (3:ZMod 27)^a = 0 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add, show (3:ZMod 27)^3 = 0 by decide, zero_mul]
  rw [h2, pow_red7 (3:ZMod 32) 8 a (by decide)] at h32
  rw [h3, pow_red7 (2:ZMod 27) 36 t (by decide)] at h27
  rw [pow_red7 (3:ZMod 5) 8 a (by decide), pow_red7 (2:ZMod 5) 36 t (by decide)] at h5
  have key : ∀ s < 8, ∀ r < 36, (3:ZMod 32)^s = 0 + 41 → (0:ZMod 27) = 2^r + 41 →
      (3:ZMod 5)^s ≠ 2^r + 41 := by
    decide +kernel
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h32 h27 h5

/-- `3^a = 2^t + 43` has no solution with `a ≥ 3`, `t ≥ 5` (mod 32, 27 and 5). -/
theorem three_pow_ne_two_pow_add_43 (a t : ℕ) (ha : 3 ≤ a) (ht : 5 ≤ t) :
    (3:ℤ)^a ≠ 2^t + 43 := by
  intro h
  have h32 : (3:ZMod 32)^a = 2^t + 43 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 32) h
  have h27 : (3:ZMod 27)^a = 2^t + 43 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 27) h
  have h5 : (3:ZMod 5)^a = 2^t + 43 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h
  have h2 : (2:ZMod 32)^t = 0 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [pow_add, show (2:ZMod 32)^5 = 0 by decide, zero_mul]
  have h3 : (3:ZMod 27)^a = 0 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add, show (3:ZMod 27)^3 = 0 by decide, zero_mul]
  rw [h2, pow_red7 (3:ZMod 32) 8 a (by decide)] at h32
  rw [h3, pow_red7 (2:ZMod 27) 36 t (by decide)] at h27
  rw [pow_red7 (3:ZMod 5) 8 a (by decide), pow_red7 (2:ZMod 5) 36 t (by decide)] at h5
  have key : ∀ s < 8, ∀ r < 36, (3:ZMod 32)^s = 0 + 43 → (0:ZMod 27) = 2^r + 43 →
      (3:ZMod 5)^s ≠ 2^r + 43 := by
    decide +kernel
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h32 h27 h5

/-- `3^a = 2^t + 49` has no solution with `a ≥ 3`, `t ≥ 6` (mod 64, 27 and 17); note
`3^4 = 2^5 + 49`. -/
theorem three_pow_ne_two_pow_add_49 (a t : ℕ) (ha : 3 ≤ a) (ht : 6 ≤ t) :
    (3:ℤ)^a ≠ 2^t + 49 := by
  intro h
  have h64 : (3:ZMod 64)^a = 2^t + 49 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 64) h
  have h27 : (3:ZMod 27)^a = 2^t + 49 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 27) h
  have h17 : (3:ZMod 17)^a = 2^t + 49 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 17) h
  have h2 : (2:ZMod 64)^t = 0 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [pow_add, show (2:ZMod 64)^6 = 0 by decide, zero_mul]
  have h3 : (3:ZMod 27)^a = 0 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add, show (3:ZMod 27)^3 = 0 by decide, zero_mul]
  rw [h2, pow_red7 (3:ZMod 64) 16 a (by decide)] at h64
  rw [h3, pow_red7 (2:ZMod 27) 72 t (by decide)] at h27
  rw [pow_red7 (3:ZMod 17) 16 a (by decide), pow_red7 (2:ZMod 17) 72 t (by decide)] at h17
  have key : ∀ s < 16, ∀ r < 72, (3:ZMod 64)^s = 0 + 49 → (0:ZMod 27) = 2^r + 49 →
      (3:ZMod 17)^s ≠ 2^r + 49 := by
    decide +kernel
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h64 h27 h17

private lemma pow3_mod32 (a : ℕ) : ∃ k : ℤ, (3:ℤ)^a = 32*k+1 ∨ (3:ℤ)^a = 32*k+3 ∨
    (3:ℤ)^a = 32*k+9 ∨ (3:ℤ)^a = 32*k+27 ∨ (3:ℤ)^a = 32*k+17 ∨ (3:ℤ)^a = 32*k+19 ∨
    (3:ℤ)^a = 32*k+25 ∨ (3:ℤ)^a = 32*k+11 := by
  induction a with
  | zero => exact ⟨0, Or.inl (by norm_num)⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    rw [pow_succ]
    generalize (3:ℤ)^n = X at hk ⊢
    exact ⟨X * 3 / 32, by omega⟩

private lemma pow2_mod3' (t : ℕ) : ∃ k : ℤ, (2:ℤ)^t = 3*k+1 ∨ (2:ℤ)^t = 3*k+2 := by
  induction t with
  | zero => exact ⟨0, Or.inl (by norm_num)⟩
  | succ n ih =>
    obtain ⟨k, hk | hk⟩ := ih
    · exact ⟨2*k, Or.inr (by rw [pow_succ, hk]; ring)⟩
    · exact ⟨2*k+1, Or.inl (by rw [pow_succ, hk]; ring)⟩

/-- Mod-32 / mod-3: for `a ≥ 1`, `t ≥ 5`, `13 ≤ 2^t - 3^a ≤ 22` forces `2^t - 3^a = 13`. -/
theorem gap_neg_13_22 (a t : ℕ) (ha : 1 ≤ a) (ht : 5 ≤ t) (hl : 13 ≤ (2:ℤ)^t - 3^a)
    (hu : (2:ℤ)^t - 3^a ≤ 22) : (2:ℤ)^t - 3^a = 13 := by
  obtain ⟨k, hk⟩ := pow3_mod32 a
  obtain ⟨j, hj⟩ := pow2_mod3' t
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 5 := ⟨t - 5, by omega⟩
  have e1 : (3:ℤ)^(a'+1) = 3^a' * 3 := pow_succ _ _
  have e2 : (2:ℤ)^(t'+5) = 2^t' * 32 := by rw [pow_add]; norm_num
  rw [e1] at hk hl hu ⊢
  rw [e2] at hj hl hu ⊢
  generalize (3:ℤ)^a' = X at *
  generalize (2:ℤ)^t' = Y at *
  omega

/-- Mod-32 / mod-3: for `a ≥ 1`, `t ≥ 5`, `13 ≤ 3^a - 2^t ≤ 56` forces
`3^a - 2^t ∈ {17, 19, 25, 35, 41, 43, 49}`. -/
theorem gap_pos_13_56 (a t : ℕ) (ha : 1 ≤ a) (ht : 5 ≤ t) (hl : 13 ≤ (3:ℤ)^a - 2^t)
    (hu : (3:ℤ)^a - 2^t ≤ 56) :
    (3:ℤ)^a - 2^t = 17 ∨ (3:ℤ)^a - 2^t = 19 ∨ (3:ℤ)^a - 2^t = 25 ∨ (3:ℤ)^a - 2^t = 35 ∨
      (3:ℤ)^a - 2^t = 41 ∨ (3:ℤ)^a - 2^t = 43 ∨ (3:ℤ)^a - 2^t = 49 := by
  obtain ⟨k, hk⟩ := pow3_mod32 a
  obtain ⟨j, hj⟩ := pow2_mod3' t
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 5 := ⟨t - 5, by omega⟩
  have e1 : (3:ℤ)^(a'+1) = 3^a' * 3 := pow_succ _ _
  have e2 : (2:ℤ)^(t'+5) = 2^t' * 32 := by rw [pow_add]; norm_num
  rw [e1] at hk hl hu ⊢
  rw [e2] at hj hl hu ⊢
  generalize (3:ℤ)^a' = X at *
  generalize (2:ℤ)^t' = Y at *
  omega

/-- No power of two strictly between `2^k` and `2^(k+1)`. -/
private lemma two_pow_gap (t k : ℕ) (h1 : (2:ℤ)^k < 2^t) (h2 : (2:ℤ)^t < 2^(k+1)) : False := by
  rcases le_or_gt t k with htk | htk
  · have : (2:ℤ)^t ≤ 2^k := pow_le_pow_right₀ (by norm_num) htk
    linarith
  · have : (2:ℤ)^(k+1) ≤ 2^t := pow_le_pow_right₀ (by norm_num) htk
    linarith

/-- `N = 3^d (2^(7-d) - 1)` for `d ≤ 7`. -/
private lemma N_facts (d : ℕ) (hd : d ≤ 7) :
    (3:ℤ)^d * (2^(7-d) - 1) ≤ 729 ∧ (d ≤ 1 → (3:ℤ)^d * (2^(7-d) - 1) ≤ 189) ∧
    (d ≤ 2 → (3:ℤ)^d * (2^(7-d) - 1) ≤ 279) ∧ (d ≤ 3 → (3:ℤ)^d * (2^(7-d) - 1) ≤ 405) ∧
    (d ≤ 4 → (3:ℤ)^d * (2^(7-d) - 1) ≤ 567) ∧ (2:ℤ)^d ≤ 128 ∧ (d ≤ 1 → (2:ℤ)^d ≤ 2) := by
  interval_cases d <;> norm_num

/-- `N` is monotone in `p`. -/
private lemma N_mono (d p : ℕ) (hdp : d ≤ p) (hp : p ≤ 7) :
    (3:ℤ)^d * (2^(p-d) - 1) ≤ 3^d * (2^(7-d) - 1) := by
  have h1 : (2:ℤ)^(p-d) ≤ 2^(7-d) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0:ℤ) ≤ 3^d := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h3

/-- The `a = 2` case (`h = d = 0`, `B = -1`), exactly; the argument of
`SiblingClockConstants` (Pandoro234), repeated here because it is private there. -/
private lemma case_two7 (m p q : ℕ) (w : ℤ)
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

/-- `a ≥ 3`, `q > p + m`, with `C ≤ 3^a`: `(C - 1) |w| < K`. -/
private lemma far7 (a p m q : ℕ) (w K C : ℤ) (hlt : p + m < q) (hC1 : 1 ≤ C) (ha : C ≤ 3^a)
    (hb : |w| * |(3:ℤ)^a * 2^q - 2^(p+m)| < 2^q * K) : (C - 1) * |w| < K := by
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
  have h5 : |w| * ((C - 1) * S) ≤ |w| * (A * S - 1) :=
    mul_le_mul_of_nonneg_left
      (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show (0:ℤ) ≤ S by linarith)]) hw0
  have h6 : S * ((C - 1) * |w|) < S * K := by linarith
  exact lt_of_mul_lt_mul_left h6 (by linarith)

/-- The near case `q ≤ p = 7`, `t = 7 + m - q`: `w D + B = -2^(7-q)`, `D = 3^a - 2^t`. -/
private lemma near7 (a t d q : ℕ) (w B : ℤ) (ha : 3 ≤ a) (hda : d + 2 ≤ a) (hd7 : d ≤ 7)
    (hq7 : q ≤ 7) (hqt : 7 ≤ q + t)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 128 ≤ 3^d * (2^(7-d) - 1))
    (heq : w * ((3:ℤ)^a - 2^t) + B = -2^(7-q)) (hc : (3:ℤ)^a - 2^t ≠ 0)
    (hex1 : 0 < w → ¬ ((2:ℤ)^t - 3^a = 13 ∧ 7 ≤ a))
    (hex2 : w < 0 → ¬ (((3:ℤ)^a - 2^t = 11 ∨ (3:ℤ)^a - 2^t = 17 ∨ (3:ℤ)^a - 2^t = 19 ∨
      (3:ℤ)^a - 2^t = 25 ∨ (3:ℤ)^a - 2^t = 35) ∧ 7 ≤ a)) :
    -12 ≤ w ∧ w ≤ 31 := by
  have hu1 : (1:ℤ) ≤ 2^(7-q) := one_le_pow₀ (by norm_num)
  have hu128 : (2:ℤ)^(7-q) ≤ 128 := by
    calc (2:ℤ)^(7-q) ≤ 2^7 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 128 := by norm_num
  have hut : (2:ℤ)^(7-q) ≤ 2^t := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨n1, n2, n3, n4, n5, e1, e2⟩ := N_facts d hd7
  have h27 : (27:ℤ) ≤ 3^a := by
    calc (27:ℤ) = 3^3 := by norm_num
      _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha
  have hE1 : (1:ℤ) ≤ 2^d := one_le_pow₀ (by norm_num)
  generalize hU : (2:ℤ)^(7-q) = u at hu1 hu128 hut heq
  generalize hN : (3:ℤ)^d * (2^(7-d) - 1) = N at n1 n2 n3 n4 n5 hB2
  generalize hE : (2:ℤ)^d = E at e1 e2 hB1 hE1
  obtain ⟨D, hD⟩ : ∃ D, D = (3:ℤ)^a - 2^t := ⟨_, rfl⟩
  rw [← hD] at heq hc
  -- `t ≥ 3` whenever `D < 23`
  have ht3 : D < 23 → 3 ≤ t := by
    intro hD23
    by_contra hlt
    have : (2:ℤ)^t ≤ 4 := by
      calc (2:ℤ)^t ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    linarith
  have p4 : (2:ℤ)^4 = 16 := by norm_num
  have p5 : (2:ℤ)^(4+1) = 32 := by norm_num
  have p5' : (2:ℤ)^5 = 32 := by norm_num
  have p6 : (2:ℤ)^(5+1) = 64 := by norm_num
  have p6' : (2:ℤ)^6 = 64 := by norm_num
  have p7 : (2:ℤ)^(6+1) = 128 := by norm_num
  have p7' : (2:ℤ)^7 = 128 := by norm_num
  have p8 : (2:ℤ)^(7+1) = 256 := by norm_num
  have p9 : (2:ℤ)^9 = 512 := by norm_num
  have p10 : (2:ℤ)^(9+1) = 1024 := by norm_num
  refine ⟨?_, ?_⟩
  · -- `w ≤ -13` is impossible
    by_contra hcon
    have hw : w ≤ -13 := by linarith
    rcases lt_or_gt_of_ne hc with hDn | hDp
    · have k1 : 13 * (-D) ≤ (-w) * (-D) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      rw [neg_mul_neg] at k1
      have hD9 : -D ≤ 9 := by linarith
      rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
          (by rw [← hD]; exact hc) with g | g | g | g
      · linarith
      · have ha3 : a = 3 := by
          by_contra hne3
          exact two_pow_ne_three_pow_add_five a t (by omega) (by linarith)
        have := e2 (by omega)
        linarith
      · exact two_pow_ne_three_pow_add_seven a t ha (by linarith)
      · linarith
    · have k1 : 13 * D ≤ (-w) * D := mul_le_mul_of_nonneg_right (by linarith) hDp.le
      simp only [neg_mul] at k1
      rcases le_or_gt 7 a with ha7 | ha7
      · have h2187 : (2187:ℤ) ≤ 3^a := by
          calc (2187:ℤ) = 3^7 := by norm_num
            _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha7
        have hD56 : D ≤ 56 := by linarith
        have ht6 : 6 ≤ t := by
          by_contra hlt
          have : (2:ℤ)^t ≤ 32 := by
            calc (2:ℤ)^t ≤ 2^5 := pow_le_pow_right₀ (by norm_num) (by omega)
              _ = 32 := by norm_num
          linarith
        rcases le_or_gt 13 D with h13 | h13
        · rcases gap_pos_13_56 a t (by omega) (by omega) (by linarith) (by linarith)
            with g | g | g | g | g | g | g
          · exact hex2 (by omega) ⟨Or.inr (Or.inl g), ha7⟩
          · exact hex2 (by omega) ⟨Or.inr (Or.inr (Or.inl g)), ha7⟩
          · exact hex2 (by omega) ⟨Or.inr (Or.inr (Or.inr (Or.inl g))), ha7⟩
          · exact hex2 (by omega) ⟨Or.inr (Or.inr (Or.inr (Or.inr g))), ha7⟩
          · exact three_pow_ne_two_pow_add_41 a t ha (by omega) (by linarith)
          · exact three_pow_ne_two_pow_add_43 a t ha (by omega) (by linarith)
          · exact three_pow_ne_two_pow_add_49 a t ha ht6 (by linarith)
        · rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
            (by rw [← hD]; exact hc) with g | g | g | g
          · exact three_pow_ne_two_pow_add_one a t ha (by linarith)
          · linarith
          · linarith
          · exact hex2 (by omega) ⟨Or.inl g, ha7⟩
      · -- `a ≤ 6`: `14 D ≤ N - 128 + 3^a`
        have k2 : 14 * D ≤ N - 128 + 3^a := by linarith
        interval_cases a
        · have := n2 (by omega)
          have c3 : (3:ℤ)^3 = 27 := by norm_num
          exact two_pow_gap t 4 (by linarith) (by linarith)
        · have := n3 (by omega)
          have c3 : (3:ℤ)^4 = 81 := by norm_num
          exact two_pow_gap t 6 (by linarith) (by linarith)
        · have := n4 (by omega)
          have c3 : (3:ℤ)^5 = 243 := by norm_num
          exact two_pow_gap t 7 (by linarith) (by linarith)
        · have := n5 (by omega)
          have c3 : (3:ℤ)^6 = 729 := by norm_num
          exact two_pow_gap t 9 (by linarith) (by linarith)
  · -- `w ≥ 32` is impossible
    by_contra hcon
    have hw : 32 ≤ w := by linarith
    rcases lt_or_gt_of_ne hc with hDn | hDp
    · have k1 : 32 * (-D) ≤ w * (-D) := mul_le_mul_of_nonneg_right hw (by linarith)
      simp only [mul_neg] at k1
      have hD22 : -D ≤ 22 := by linarith
      rcases le_or_gt 13 (-D) with h13 | h13
      · have ht5 : 5 ≤ t := by
          by_contra hlt
          have : (2:ℤ)^t ≤ 16 := by
            calc (2:ℤ)^t ≤ 2^4 := pow_le_pow_right₀ (by norm_num) (by omega)
              _ = 16 := by norm_num
          linarith
        have g := gap_neg_13_22 a t (by omega) ht5 (by linarith) (by linarith)
        rcases le_or_gt 7 a with ha7 | ha7
        · exact hex1 (by omega) ⟨g, ha7⟩
        · interval_cases a
          · have c3 : (3:ℤ)^3 = 27 := by norm_num
            exact two_pow_gap t 5 (by linarith) (by linarith)
          · have c3 : (3:ℤ)^4 = 81 := by norm_num
            exact two_pow_gap t 6 (by linarith) (by linarith)
          · have := n4 (by omega)
            have hD13 : D = -13 := by linarith
            have hwD : w * D = -13 * w := by rw [hD13]; ring
            linarith
          · have c3 : (3:ℤ)^6 = 729 := by norm_num
            exact two_pow_gap t 9 (by linarith) (by linarith)
      · rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
          (by rw [← hD]; exact hc) with g | g | g | g
        · linarith
        · have ha3 : a = 3 := by
            by_contra hne3
            exact two_pow_ne_three_pow_add_five a t (by omega) (by linarith)
          subst ha3
          have := n2 (by omega)
          have c3 : (3:ℤ)^3 = 27 := by norm_num
          have h32 : (2:ℤ)^t = 32 := by linarith
          have hD5 : D = -5 := by linarith
          have hwD : w * D = -5 * w := by rw [hD5]; ring
          linarith
        · exact two_pow_ne_three_pow_add_seven a t ha (by linarith)
        · linarith
    · have k1 : 32 * D ≤ w * D := mul_le_mul_of_nonneg_right hw hDp.le
      rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
          (by rw [← hD]; exact hc) with g | g | g | g
      · exact three_pow_ne_two_pow_add_one a t ha (by linarith)
      · linarith
      · linarith
      · linarith

/-- **Sibling clock at `P = 7`, exact range modulo the named exotic gaps:** with
`t = p + m - q`, unless (`w > 0`, `q ≤ p + m`, `2^t - 3^a = 13`, `a ≥ 7`) or
(`w < 0`, `q ≤ p + m`, `3^a - 2^t ∈ {11, 17, 19, 25, 35}`, `a ≥ 7`), `-12 ≤ w ≤ 31`. -/
theorem sibling_clock_P7 (h m d p q : ℕ) (B w : ℤ) (hdp : d ≤ p) (hP : max p q = 7)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 2^p ≤ 3^d * (2^(p-d) - 1))
    (heq : (3^(h+2+d) * w + B) * 2^q = (2^m * w - 1) * 2^p)
    (hne : (3:ℤ)^(h+2+d) * 2^q ≠ 2^(p+m))
    (hex1 : ¬ (0 < w ∧ q ≤ p + m ∧ (2:ℤ)^(p+m-q) - 3^(h+2+d) = 13 ∧ 7 ≤ h+2+d))
    (hex2 : ¬ (w < 0 ∧ q ≤ p + m ∧
      ((3:ℤ)^(h+2+d) - 2^(p+m-q) = 11 ∨ (3:ℤ)^(h+2+d) - 2^(p+m-q) = 17 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 19 ∨ (3:ℤ)^(h+2+d) - 2^(p+m-q) = 25 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 35) ∧ 7 ≤ h+2+d)) :
    -12 ≤ w ∧ w ≤ 31 := by
  have hp7 : p ≤ 7 := hP ▸ le_max_left p q
  have h2p : (0:ℤ) < 2^p := by positivity
  have h2q : (0:ℤ) < 2^q := by positivity
  have h1q : (1:ℤ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hp128 : (2:ℤ)^p ≤ 128 := by
    calc (2:ℤ)^p ≤ 2^7 := pow_le_pow_right₀ (by norm_num) hp7
      _ = 128 := by norm_num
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
    obtain ⟨r1, r2⟩ := case_two7 m p q w (by linear_combination hid) hne
    clear hex1 hex2
    generalize (2:ℤ)^p = T at r2 hp128 h2p
    constructor <;> rcases r2 with r2 | r2 <;> omega
  · have hd7 : d ≤ 7 := le_trans hdp hp7
    obtain ⟨n1, n2, n3, n4, n5, e1, e2⟩ := N_facts d hd7
    have hNm := N_mono d p hdp hp7
    rcases le_or_gt q (p+m) with hle | hlt
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      have htq : p + m - q = t := by omega
      rw [htq] at hex1 hex2
      have e : (2:ℤ)^(p+m) = 2^q * 2^t := by rw [ht]; ring
      have hk : (2:ℤ)^q * (w * ((3:ℤ)^(h+2+d) - 2^t) + B) = -2^p := by
        rw [e] at hid; linear_combination hid
      have hqp : q ≤ p := by
        by_contra hqp
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (not_le.mp hqp)
        have e2' : (2:ℤ)^q = 2^p * (2 * 2^j) := by rw [hj]; ring
        rw [e2'] at hk
        have hk2 : 2 * (2^j * (w * ((3:ℤ)^(h+2+d) - 2^t) + B)) = -1 := by
          have : 2^p * (2 * (2^j * (w * ((3:ℤ)^(h+2+d) - 2^t) + B))) = 2^p * (-1) := by
            linear_combination hk
          exact mul_left_cancel₀ h2p.ne' this
        omega
      have hp7' : p = 7 := by
        have := hP
        rw [max_eq_left hqp] at this
        exact this
      subst hp7'
      have e7 : (2:ℤ)^7 = 2^q * 2^(7-q) := by rw [← pow_add]; congr 1; omega
      have hk' : w * ((3:ℤ)^(h+2+d) - 2^t) + B = -2^(7-q) := by
        rw [e7] at hk
        have : 2^q * (w * ((3:ℤ)^(h+2+d) - 2^t) + B) = 2^q * (-2^(7-q)) := by
          linear_combination hk
        exact mul_left_cancel₀ h2q.ne' this
      have hc : (3:ℤ)^(h+2+d) - 2^t ≠ 0 := by
        intro hc
        apply hne
        have h7 : (3:ℤ)^(h+2+d) = 2^t := by linarith
        rw [e, h7]; ring
      have hB2' : B + 128 ≤ 3^d * (2^(7-d) - 1) := by
        have : (2:ℤ)^7 = 128 := by norm_num
        rw [this] at hB2; exact hB2
      exact near7 (h+2+d) t d q w B ha3 (by omega) hd7 hqp (by omega) hB1 hB2' hk' hc
        (fun hw g => hex1 ⟨hw, hle, g.1, g.2⟩) (fun hw g => hex2 ⟨hw, hle, g.1, g.2⟩)
    · have hlo : -(2^q * ((3:ℤ)^d * (2^(7-d) - 1))) ≤ w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) := by
        have := mul_le_mul_of_nonneg_left hNm h2q.le
        have := mul_le_mul_of_nonneg_left hB2 h2q.le
        have := mul_nonneg h2p.le (show (0:ℤ) ≤ 2^q - 1 by linarith)
        rw [hid]; linarith
      have hhi : w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) < 2^q * 2^p := by
        have := mul_nonneg h2q.le hX0
        rw [hid]; nlinarith
      have hw1 := le_abs_self w
      have hw2 := neg_abs_le w
      rcases le_or_gt d 2 with hd2 | hd2
      · have hN := n3 hd2
        have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 280 := by
          have k1 := mul_le_mul_of_nonneg_left hN h2q.le
          have k2 := mul_le_mul_of_nonneg_left hp128 h2q.le
          rw [← abs_mul, abs_lt]
          constructor <;> linarith
        have h27 : (27:ℤ) ≤ 3^(h+2+d) := by
          calc (27:ℤ) = 3^3 := by norm_num
            _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) ha3
        have := far7 (h+2+d) p m q w 280 27 hlt (by norm_num) h27 hb
        constructor <;> linarith
      · have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 730 := by
          have k1 := mul_le_mul_of_nonneg_left n1 h2q.le
          have k2 := mul_le_mul_of_nonneg_left hp128 h2q.le
          rw [← abs_mul, abs_lt]
          constructor <;> linarith
        have h243 : (243:ℤ) ≤ 3^(h+2+d) := by
          calc (243:ℤ) = 3^5 := by norm_num
            _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
        have := far7 (h+2+d) p m q w 730 243 hlt (by norm_num) h243 hb
        constructor <;> linarith

end SiblingClockSeven
