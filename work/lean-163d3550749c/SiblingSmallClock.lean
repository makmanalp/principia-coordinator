import Mathlib
import Collatz.Community.Ledger.SiblingSharpClockFive

/-!
# Sibling e=0 abstract exact ranges at `P = 3, 4`

Part lean-163d3550749c (asked for by @bradley, paper n-0bf074efe8, exact re-derivation
n-3048124411).  Same abstract hypotheses as `SiblingSharpClockFive.sibling_sharp_clock_five`
(lean-5d64894785ea): naturals `h m d p q`, `d ≤ p`, `a = h + 2 + d`, integers `B w` with
`-(2^d) ≤ B`, `B + 2^p ≤ 3^d (2^(p-d) - 1)`, `(3^a w + B) 2^q = (2^m w - 1) 2^p`,
`3^a 2^q ≠ 2^(p+m)`.  No actual-intercept hypothesis, no Step / S-membership claim.

* `sibling_clock_P3`: `max p q = 3 → -7 ≤ w ≤ 1` (sharp: `w = -7` at `(p,q,d,h,m,B) = (3,0,0,0,0,-1)`,
  `w = 1` at `(3,0,0,0,1,-1)`).
* `sibling_clock_P4`: `max p q = 4 → -7 ≤ w ≤ 4` (sharp: `w = -7` at `(4,1,0,0,0,-1)`,
  `w = 4` at `(4,0,1,0,1,4)`).

Proof: `w (3^a 2^q - 2^(p+m)) = 2^p (2^q - 1) - 2^q (B + 2^p)`, both terms in `[0, 2^q L)` with
`L = max (N + 1) 2^p ≤ 28`.  For `a ≥ 3` the gap lemmas of `SiblingSharpClockFive` leave
`|3^a - 2^t| ≥ 9` or `= 5` with `a = 3` (then `d ≤ 1`, `L ≤ 22`), so `|w| ≤ 4` (`|w| ≤ 1` when
`p ≤ 3`); `a = 2` (`h = d = 0`, `B = -1`) is solved exactly.
-/

namespace SiblingSmallClock

open SiblingSharpClockFive

private lemma N_bound (d p : ℕ) (hdp : d ≤ p) (hp : p ≤ 4) :
    (3:ℤ)^d * (2^(p-d) - 1) ≤ 27 ∧ (p ≤ 3 → (3:ℤ)^d * (2^(p-d) - 1) ≤ 9) ∧
      (d ≤ 1 → (3:ℤ)^d * (2^(p-d) - 1) ≤ 21) := by
  interval_cases p <;> interval_cases d <;> norm_num

/-- The `a = 2` case (`h = d = 0`, `B = -1`), exactly. -/
private lemma case_two_small (m p q : ℕ) (w : ℤ) (hp : p ≤ 4)
    (hid : w * (9 * 2^q - 2^(p+m)) = 2^q - 2^p) (hne : (9:ℤ) * 2^q ≠ 2^(p+m)) :
    -7 ≤ w ∧ w ≤ 2 ∧ (p ≤ 3 → w ≤ 1) := by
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
        have hp16 : (2:ℤ)^p ≤ 16 := by
          calc (2:ℤ)^p ≤ 2^4 := pow_le_pow_right₀ (by norm_num) hp
            _ = 16 := by norm_num
        refine ⟨by omega, by omega, fun hp3 => ?_⟩
        have hp8 : (2:ℤ)^p ≤ 8 := by
          calc (2:ℤ)^p ≤ 2^3 := pow_le_pow_right₀ (by norm_num) hp3
            _ = 8 := by norm_num
        omega
      · have hk2 : k ≤ 2 := by omega
        refine ⟨?_, ?_, fun _ => ?_⟩ <;>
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
private lemma far_small (a p m q : ℕ) (w L : ℤ) (hlt : p + m < q) (ha : (27:ℤ) ≤ 3^a)
    (hL : L ≤ 28)
    (hb : |w| * |(3:ℤ)^a * 2^q - 2^(p+m)| < 2^q * L) : |w| ≤ 1 := by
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
  have h3 : R * (|w| * (A * S - 1)) < R * (S * L) := by linarith
  have h4 : |w| * (A * S - 1) < S * L := lt_of_mul_lt_mul_left h3 hR.le
  have h5 : |w| * (26 * S) ≤ |w| * (A * S - 1) :=
    mul_le_mul_of_nonneg_left
      (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show (0:ℤ) ≤ S by linarith)]) hw0
  have h6 : S * (26 * |w|) < S * L := by linarith
  have h7 : 26 * |w| < L := lt_of_mul_lt_mul_left h6 (by linarith)
  have h8 : 26 * |w| < 28 := by linarith
  omega

/-- `a ≥ 3`, `q ≤ p + m`, with `t = p + m - q`. -/
private lemma near_small (a t : ℕ) (w L : ℤ) (ha : 3 ≤ a) (hL : L ≤ 28)
    (h5L : a = 3 → L ≤ 22) (hc : (3:ℤ)^a - 2^t ≠ 0)
    (hb : |w| * |(3:ℤ)^a - 2^t| < L) : |w| ≤ 4 ∧ (L ≤ 10 → |w| ≤ 1) := by
  have hw0 := abs_nonneg w
  by_cases h9 : 9 ≤ |(3:ℤ)^a - 2^t|
  · have := mul_le_mul_of_nonneg_left h9 hw0
    have h28 : 9 * |w| < 28 := by linarith
    refine ⟨by omega, fun h10 => ?_⟩
    have h10' : 9 * |w| < 10 := by linarith
    omega
  · obtain ⟨hl, hu⟩ := abs_lt.mp (not_le.mp h9)
    have h27 : (27:ℤ) ≤ 3^a := by
      calc (27:ℤ) = 3^3 := by norm_num
        _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha
    rcases le_or_gt 3 t with ht3 | ht3
    · rcases gap_classify a t (by omega) ht3 hl hu hc with h1 | h1 | h1
      · exact absurd (by linarith : (3:ℤ)^a = 2^t + 1) (three_pow_ne_two_pow_add_one a t ha)
      · have ha3 : a = 3 := by
          by_contra hne3
          exact two_pow_ne_three_pow_add_five a t (by omega) (by linarith)
        have hL22 := h5L ha3
        have h5 : |(3:ℤ)^a - 2^t| = 5 := by rw [h1]; norm_num
        rw [h5] at hb
        have h22 : 5 * |w| < 22 := by linarith
        refine ⟨by omega, fun h10 => ?_⟩
        have h10' : 5 * |w| < 10 := by linarith
        omega
      · exact absurd (by linarith : (2:ℤ)^t = 3^a + 7) (two_pow_ne_three_pow_add_seven a t ha)
    · exfalso
      have : (2:ℤ)^t ≤ 4 := by
        calc (2:ℤ)^t ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 4 := by norm_num
      linarith

/-- Combined small-`P` range: `P ≤ 4 → -7 ≤ w ≤ 4`, and `P ≤ 3 → w ≤ 1`. -/
theorem sibling_small_clock (h m d p q : ℕ) (B w : ℤ) (hdp : d ≤ p)
    (hP4 : max p q ≤ 4)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 2^p ≤ 3^d * (2^(p-d) - 1))
    (heq : (3^(h+2+d) * w + B) * 2^q = (2^m * w - 1) * 2^p)
    (hne : (3:ℤ)^(h+2+d) * 2^q ≠ 2^(p+m)) :
    -7 ≤ w ∧ w ≤ 4 ∧ (max p q ≤ 3 → w ≤ 1) := by
  have hp4 : p ≤ 4 := le_trans (le_max_left p q) hP4
  have h2p : (0:ℤ) < 2^p := by positivity
  have h2q : (0:ℤ) < 2^q := by positivity
  have h1q : (1:ℤ) ≤ 2^q := one_le_pow₀ (by norm_num)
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
    obtain ⟨r1, r2, r3⟩ := case_two_small m p q w hp4 (by linear_combination hid) hne
    exact ⟨r1, by linarith, fun hP3 => r3 (le_trans (le_max_left p q) hP3)⟩
  · have h27 : (27:ℤ) ≤ 3^(h+2+d) := by
      calc (27:ℤ) = 3^3 := by norm_num
        _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) ha3
    obtain ⟨hN27, hN9, hN21⟩ := N_bound d p hdp hp4
    obtain ⟨L, hNL, h2L, hLc⟩ : ∃ L : ℤ, (3:ℤ)^d * (2^(p-d) - 1) + 1 ≤ L ∧ (2:ℤ)^p ≤ L ∧
        (L = (3:ℤ)^d * (2^(p-d) - 1) + 1 ∨ L = 2^p) :=
      ⟨max ((3:ℤ)^d * (2^(p-d) - 1) + 1) (2^p), le_max_left _ _, le_max_right _ _,
        max_choice _ _⟩
    have hp16 : (2:ℤ)^p ≤ 16 := by
      calc (2:ℤ)^p ≤ 2^4 := pow_le_pow_right₀ (by norm_num) hp4
        _ = 16 := by norm_num
    have hL28 : L ≤ 28 := by
      rcases hLc with rfl | rfl
      · linarith
      · linarith
    have hL10 : p ≤ 3 → L ≤ 10 := by
      intro hp3
      have h8 : (2:ℤ)^p ≤ 8 := by
        calc (2:ℤ)^p ≤ 2^3 := pow_le_pow_right₀ (by norm_num) hp3
          _ = 8 := by norm_num
      rcases hLc with rfl | rfl
      · linarith [hN9 hp3]
      · linarith
    have hbound : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * L := by
      rw [← abs_mul, hid]
      have hY0 : 0 ≤ (2:ℤ)^p * (2^q - 1) := mul_nonneg h2p.le (by linarith)
      have hY1 : (2:ℤ)^p * (2^q - 1) < 2^q * L := by
        have := mul_le_mul_of_nonneg_left h2L h2q.le
        linarith
      have hZ0 : 0 ≤ (2:ℤ)^q * (B + 2^p) := mul_nonneg h2q.le hX0
      have hZ1 : (2:ℤ)^q * (B + 2^p) < 2^q * L :=
        mul_lt_mul_of_pos_left (by linarith) h2q
      rw [abs_lt]
      constructor <;> linarith
    suffices hw : |w| ≤ 4 ∧ (p ≤ 3 → |w| ≤ 1) by
      obtain ⟨hw4, hw1⟩ := hw
      have h4 := abs_le.mp hw4
      refine ⟨by linarith [h4.1], h4.2, fun hP3 => ?_⟩
      exact (abs_le.mp (hw1 (le_trans (le_max_left p q) hP3))).2
    rcases le_or_gt q (p+m) with hle | hlt
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      have e : (2:ℤ)^(p+m) = 2^q * 2^t := by rw [ht]; ring
      rw [e] at hbound hne
      have ea : |(3:ℤ)^(h+2+d) * 2^q - 2^q * 2^t| = 2^q * |(3:ℤ)^(h+2+d) - 2^t| := by
        rw [show (3:ℤ)^(h+2+d) * 2^q - 2^q * 2^t = 2^q * (3^(h+2+d) - 2^t) by ring, abs_mul,
          abs_of_pos h2q]
      rw [ea] at hbound
      have hb' : |w| * |(3:ℤ)^(h+2+d) - 2^t| < L :=
        lt_of_mul_lt_mul_left (by linarith) h2q.le
      have hc : (3:ℤ)^(h+2+d) - 2^t ≠ 0 := by
        intro hc
        apply hne
        have : (3:ℤ)^(h+2+d) = 2^t := by linarith
        rw [this]; ring
      have h5L : h + 2 + d = 3 → L ≤ 22 := by
        intro ha3'
        have hd1 : d ≤ 1 := by omega
        rcases hLc with rfl | rfl
        · linarith [hN21 hd1]
        · linarith
      obtain ⟨r1, r2⟩ := near_small (h+2+d) t w L ha3 hL28 h5L hc hb'
      exact ⟨r1, fun hp3 => r2 (hL10 hp3)⟩
    · have := far_small (h+2+d) p m q w L hlt h27 hL28 hbound
      exact ⟨by linarith, fun _ => this⟩

/-- **(i) `P = 3`:** `-7 ≤ w ≤ 1` (sharp at both ends). -/
theorem sibling_clock_P3 (h m d p q : ℕ) (B w : ℤ) (hdp : d ≤ p) (hP : max p q = 3)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 2^p ≤ 3^d * (2^(p-d) - 1))
    (heq : (3^(h+2+d) * w + B) * 2^q = (2^m * w - 1) * 2^p)
    (hne : (3:ℤ)^(h+2+d) * 2^q ≠ 2^(p+m)) :
    -7 ≤ w ∧ w ≤ 1 := by
  have r := sibling_small_clock h m d p q B w hdp (by rw [hP]; norm_num) hB1 hB2 heq hne
  exact ⟨r.1, r.2.2 hP.le⟩

/-- **(ii) `P = 4`:** `-7 ≤ w ≤ 4` (sharp at both ends). -/
theorem sibling_clock_P4 (h m d p q : ℕ) (B w : ℤ) (hdp : d ≤ p) (hP : max p q = 4)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 2^p ≤ 3^d * (2^(p-d) - 1))
    (heq : (3^(h+2+d) * w + B) * 2^q = (2^m * w - 1) * 2^p)
    (hne : (3:ℤ)^(h+2+d) * 2^q ≠ 2^(p+m)) :
    -7 ≤ w ∧ w ≤ 4 := by
  have r := sibling_small_clock h m d p q B w hdp hP.le hB1 hB2 heq hne
  exact ⟨r.1, r.2.1⟩

end SiblingSmallClock
