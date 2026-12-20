import Mathlib

/-!
# Sibling e=0 abstract sharp clock at `P ≥ 5`: `27 |w| ≤ 3^P`

Formalizes the abstract (dev-range only) sibling e=0 clock of @bradley's note n-9b87ef8a22
(part lean-5d64894785ea), which assembles the positive case n-8da42f58e6 and the negative case
n-bfd1563625 of the thinking-c lane (m-f3191c395625 slice).  No actual-intercept hypothesis
and no Step / S-membership claim: this is a statement about integers only.

Setting: naturals `h m d p q` with `d ≤ p`, `a = h + 2 + d`, `P = max p q ≥ 5`; integers `B w`
with `-(2^d) ≤ B`, `B + 2^p ≤ 3^d (2^(p-d) - 1)`, `(3^a w + B) 2^q = (2^m w - 1) 2^p` and
`3^a 2^q ≠ 2^(p+m)`.  Conclusion: `27 |w| ≤ 3^P`.  Sharp: `(p,q,d,h,m,B,w) = (5,0,1,0,0,13,9)`.

Proof route (a streamlined version of the paper's branches):
* `w (3^a 2^q - 2^(p+m)) = 2^p (2^q - 1) - 2^q (B + 2^p)`, a difference of two numbers in
  `[0, 2^q K]` with `K = max N 2^p`, `N = 3^d (2^(p-d) - 1)`, and `3 K ≤ 3^P`.
* `a = 2` (so `h = d = 0`, `B = -1`): exact analysis (`case_two`).
* `a ≥ 3`, `q > p + m`: the factor `3^a 2^s - 1 ≥ 26 · 2^s` suffices (`far_branch`).
* `a ≥ 3`, `q ≤ p + m`, `t = p + m - q`: `|3^a - 2^t| ≥ 9` suffices; otherwise the mod-8 / mod-3
  classification (`gap_classify`) leaves `3^a - 2^t ∈ {1, -5, -7}`; `1` and `-7` are impossible
  for `a ≥ 3` (`three_pow_ne_two_pow_add_one`, mod 27 and 19;
  `two_pow_ne_three_pow_add_seven`, mod 27, 19 and 37) and `-5` forces `a = 3`
  (`two_pow_ne_three_pow_add_five`, mod 128, 17 and 3, replacing the paper's v2-LTE + mod 17),
  where `27 K ≤ 5 · 3^P` closes it (`near_branch`).
-/

namespace SiblingSharpClockFive

private lemma pow_red {n : ℕ} (x : ZMod n) (k t : ℕ) (hk : x ^ k = 1) :
    x ^ t = x ^ (t % k) := by
  conv_lhs => rw [← Nat.div_add_mod t k]
  rw [pow_add, pow_mul, hk, one_pow, one_mul]

/-- `3^a = 2^t + 1` has no solution with `a ≥ 3` (mod 27 forces `t ≡ 9 (mod 18)`, then mod 19). -/
theorem three_pow_ne_two_pow_add_one (a t : ℕ) (ha : 3 ≤ a) : (3:ℤ)^a ≠ 2^t + 1 := by
  intro h
  have h27 : (3:ZMod 27)^a = 2^t + 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 27) h
  have h19 : (3:ZMod 19)^a = 2^t + 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 19) h
  have h3 : (3:ZMod 27)^a = 0 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add, show (3:ZMod 27)^3 = 0 by decide, zero_mul]
  rw [h3, pow_red (2:ZMod 27) 18 t (by decide)] at h27
  rw [pow_red (3:ZMod 19) 18 a (by decide), pow_red (2:ZMod 19) 18 t (by decide)] at h19
  have key : ∀ r < 18, ∀ s < 18, (0:ZMod 27) = 2^r + 1 → (3:ZMod 19)^s ≠ 2^r + 1 := by
    decide +kernel
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h27 h19

/-- `2^t = 3^a + 7` has no solution with `a ≥ 3` (mod 27, 19 and 37). -/
theorem two_pow_ne_three_pow_add_seven (a t : ℕ) (ha : 3 ≤ a) : (2:ℤ)^t ≠ 3^a + 7 := by
  intro h
  have h27 : (2:ZMod 27)^t = 3^a + 7 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 27) h
  have h19 : (2:ZMod 19)^t = 3^a + 7 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 19) h
  have h37 : (2:ZMod 37)^t = 3^a + 7 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 37) h
  have h3 : (3:ZMod 27)^a = 0 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add, show (3:ZMod 27)^3 = 0 by decide, zero_mul]
  rw [h3, pow_red (2:ZMod 27) 36 t (by decide)] at h27
  rw [pow_red (3:ZMod 19) 18 a (by decide), pow_red (2:ZMod 19) 36 t (by decide)] at h19
  rw [pow_red (3:ZMod 37) 18 a (by decide), pow_red (2:ZMod 37) 36 t (by decide)] at h37
  have key : ∀ r < 36, ∀ s < 18, (2:ZMod 27)^r = 0 + 7 → (2:ZMod 19)^r = 3^s + 7 →
      (2:ZMod 37)^r ≠ 3^s + 7 := by
    decide +kernel
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h27 h19 h37

/-- `2^t = 3^a + 5` has no solution with `a ≥ 4` (mod 128, 17 and 3); the only solution with
`a ≥ 3` is `a = 3, t = 5`.  This replaces the v2-LTE + mod 17 step of n-8da42f58e6. -/
theorem two_pow_ne_three_pow_add_five (a t : ℕ) (ha : 4 ≤ a) : (2:ℤ)^t ≠ 3^a + 5 := by
  intro h
  have h81 : (81:ℤ) ≤ 3^a := by
    calc (81:ℤ) = 3^4 := by norm_num
      _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha
  have ht : 7 ≤ t := by
    by_contra hlt
    have : (2:ℤ)^t ≤ 64 := by
      calc (2:ℤ)^t ≤ 2^6 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 64 := by norm_num
    linarith
  have h128 : (2:ZMod 128)^t = 3^a + 5 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 128) h
  have h17 : (2:ZMod 17)^t = 3^a + 5 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 17) h
  have h3 : (2:ZMod 3)^t = 3^a + 5 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h
  have h2 : (2:ZMod 128)^t = 0 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [pow_add, show (2:ZMod 128)^7 = 0 by decide, zero_mul]
  have h33 : (3:ZMod 3)^a = 0 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
    rw [pow_add, show (3:ZMod 3)^1 = 0 by decide, zero_mul]
  rw [h2, pow_red (3:ZMod 128) 32 a (by decide)] at h128
  rw [pow_red (3:ZMod 17) 32 a (by decide), pow_red (2:ZMod 17) 8 t (by decide)] at h17
  rw [h33, pow_red (2:ZMod 3) 8 t (by decide)] at h3
  have key : ∀ r < 8, ∀ s < 32, (0:ZMod 128) = 3^s + 5 → (2:ZMod 3)^r = 0 + 5 →
      (2:ZMod 17)^r ≠ 3^s + 5 := by
    decide +kernel
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h128 h3 h17

private lemma three_pow_mod8 (a : ℕ) : ∃ k : ℤ, (3:ℤ)^a = 8*k+1 ∨ (3:ℤ)^a = 8*k+3 := by
  induction a with
  | zero => exact ⟨0, Or.inl (by norm_num)⟩
  | succ n ih =>
    obtain ⟨k, hk | hk⟩ := ih
    · exact ⟨3*k, Or.inr (by rw [pow_succ, hk]; ring)⟩
    · exact ⟨3*k+1, Or.inl (by rw [pow_succ, hk]; ring)⟩

private lemma two_pow_mod3 (t : ℕ) : ∃ k : ℤ, (2:ℤ)^t = 3*k+1 ∨ (2:ℤ)^t = 3*k+2 := by
  induction t with
  | zero => exact ⟨0, Or.inl (by norm_num)⟩
  | succ n ih =>
    obtain ⟨k, hk | hk⟩ := ih
    · exact ⟨2*k, Or.inr (by rw [pow_succ, hk]; ring)⟩
    · exact ⟨2*k+1, Or.inl (by rw [pow_succ, hk]; ring)⟩

/-- Mod-8 / mod-3 gap classification: for `a ≥ 1`, `t ≥ 3`, a nonzero gap `3^a - 2^t` of
absolute value below 9 is `1`, `-5` or `-7`. -/
theorem gap_classify (a t : ℕ) (ha : 1 ≤ a) (ht : 3 ≤ t) (hl : -9 < (3:ℤ)^a - 2^t)
    (hu : (3:ℤ)^a - 2^t < 9) (h0 : (3:ℤ)^a - 2^t ≠ 0) :
    (3:ℤ)^a - 2^t = 1 ∨ (3:ℤ)^a - 2^t = -5 ∨ (3:ℤ)^a - 2^t = -7 := by
  obtain ⟨k, hk⟩ := three_pow_mod8 a
  obtain ⟨j, hj⟩ := two_pow_mod3 t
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

private lemma pw1 (k : ℕ) : 3 * ((2:ℤ)^k - 1) ≤ 3^k := by
  rcases k with _ | n
  · norm_num
  · induction n with
    | zero => norm_num
    | succ n ih =>
      have h3 : (3:ℤ) ≤ 3^(n+1) := by
        calc (3:ℤ) = 3^1 := by norm_num
          _ ≤ 3^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ (2:ℤ) (n+1), pow_succ (3:ℤ) (n+1)]
      linarith

private lemma pw2 (n : ℕ) : 3 * (2:ℤ)^(n+3) ≤ 3^(n+3) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 3 = (n+3) + 1 by ring, pow_succ (2:ℤ) (n+3), pow_succ (3:ℤ) (n+3)]
    have : (0:ℤ) ≤ 3^(n+3) := by positivity
    linarith

private lemma pw3 (n : ℕ) : 27 * (2:ℤ)^(n+5) ≤ 5 * 3^(n+5) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 5 = (n+5) + 1 by ring, pow_succ (2:ℤ) (n+5), pow_succ (3:ℤ) (n+5)]
    have : (0:ℤ) ≤ 3^(n+5) := by positivity
    linarith

private lemma pw4 (n : ℕ) : 81 * (2:ℤ)^(n+4) ≤ 5 * 3^(n+5) + 81 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 4 = (n+4) + 1 by ring, show n + 1 + 5 = (n+5) + 1 by ring,
      pow_succ (2:ℤ) (n+4), pow_succ (3:ℤ) (n+5)]
    have : (243:ℤ) ≤ 3^(n+5) := by
      calc (243:ℤ) = 3^5 := by norm_num
        _ ≤ 3^(n+5) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

private lemma three_mul_N_le (d p : ℕ) (hdp : d ≤ p) :
    3 * ((3:ℤ)^d * (2^(p-d) - 1)) ≤ 3^p := by
  have h1 := pw1 (p - d)
  have e : (3:ℤ)^p = 3^d * 3^(p-d) := by rw [← pow_add, Nat.add_sub_of_le hdp]
  rw [e]
  have h3d : (0:ℤ) ≤ 3^d := by positivity
  calc 3 * ((3:ℤ)^d * (2^(p-d) - 1)) = 3^d * (3 * (2^(p-d) - 1)) := by ring
    _ ≤ 3^d * 3^(p-d) := mul_le_mul_of_nonneg_left h1 h3d

/-- The `a = 2` case (`h = d = 0`, `B = -1`), handled exactly. -/
private lemma case_two (m p q P : ℕ) (w : ℤ) (hpP : p ≤ P) (hPpq : P = p ∨ P = q)
    (hP : 5 ≤ P) (h3P : (243:ℤ) ≤ 3^P)
    (hid : w * (9 * 2^q - 2^(p+m)) = 2^q - 2^p) (hne : (9:ℤ) * 2^q ≠ 2^(p+m)) :
    27 * |w| ≤ 3^P := by
  have h2p : (0:ℤ) < 2^p := by positivity
  have hw0 := abs_nonneg w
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
      · rw [hw, abs_zero, mul_zero]; positivity
      · exact absurd hw hc
    · have hPp : P = p := by omega
      rw [hPp] at h3P ⊢
      have hp5 : 5 ≤ p := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hqp
      have e2 : (2:ℤ)^p = 2^q * 2^(k+1) := by
        rw [hk]; ring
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
        have hkp : (2:ℤ)^(k+1) ≤ 2^p := pow_le_pow_right₀ (by norm_num) (by omega)
        have hk1 : (1:ℤ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
        have hab : |w| * |9 - 2^t| = 2^(k+1) - 1 := by
          rw [← abs_mul, hwc, abs_of_nonpos (by linarith : 1 - (2:ℤ)^(k+1) ≤ 0)]; ring
        have hc7 : 7 ≤ |(9:ℤ) - 2^t| := by
          rw [abs_of_neg (by linarith : (9:ℤ) - 2^t < 0)]; linarith
        have h7 := mul_le_mul_of_nonneg_left hc7 hw0
        have hpw : 27 * (2:ℤ)^p ≤ 5 * 3^p := by
          obtain ⟨n, hn⟩ : ∃ n, p = n + 5 := ⟨p - 5, by omega⟩
          rw [hn]; exact pw3 n
        linarith
      · have hk2 : k ≤ 2 := by omega
        suffices h7 : -7 ≤ w ∧ w ≤ 7 by
          have := abs_le.mpr h7
          linarith
        interval_cases t <;> interval_cases k <;> norm_num at hwc <;> omega
  · exfalso
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hlt
    have e : (2:ℤ)^q = 2^(p+m) * 2^(s+1) := by
      rw [hs]; ring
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
private lemma far_branch (a p m q P : ℕ) (w K : ℤ) (hlt : p + m < q) (ha : (27:ℤ) ≤ 3^a)
    (h3K : 3 * K ≤ 3^P)
    (hb : |w| * |(3:ℤ)^a * 2^q - 2^(p+m)| ≤ 2^q * K) : 27 * |w| ≤ 3^P := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hlt
  have e : (2:ℤ)^q = 2^(p+m) * 2^(s+1) := by
    rw [hs]; ring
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
  have h3 : R * (|w| * (A * S - 1)) ≤ R * (S * K) := by linarith
  have h4 : |w| * (A * S - 1) ≤ S * K := le_of_mul_le_mul_left h3 hR
  have h5 : |w| * (26 * S) ≤ |w| * (A * S - 1) :=
    mul_le_mul_of_nonneg_left
      (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show (0:ℤ) ≤ S by linarith)]) hw0
  have h6 : S * (26 * |w|) ≤ S * K := by linarith
  have h7 : 26 * |w| ≤ K := le_of_mul_le_mul_left h6 (by linarith)
  linarith

/-- `a ≥ 3`, `q ≤ p + m`, with `t = p + m - q`. -/
private lemma near_branch (a t P : ℕ) (w K : ℤ) (ha : 3 ≤ a)
    (h3K : 3 * K ≤ 3^P) (h5K : a = 3 → 27 * K ≤ 5 * 3^P)
    (hc : (3:ℤ)^a - 2^t ≠ 0)
    (hb : |w| * |(3:ℤ)^a - 2^t| ≤ K) : 27 * |w| ≤ 3^P := by
  have hw0 := abs_nonneg w
  by_cases h9 : 9 ≤ |(3:ℤ)^a - 2^t|
  · have := mul_le_mul_of_nonneg_left h9 hw0
    linarith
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
        have hK := h5K ha3
        have h5 : |(3:ℤ)^a - 2^t| = 5 := by rw [h1]; norm_num
        rw [h5] at hb
        linarith
      · exact absurd (by linarith : (2:ℤ)^t = 3^a + 7) (two_pow_ne_three_pow_add_seven a t ha)
    · have : (2:ℤ)^t ≤ 4 := by
        calc (2:ℤ)^t ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 4 := by norm_num
      linarith

/-- **Sibling e=0 abstract sharp clock** (n-9b87ef8a22): from the dev-range hypotheses alone,
`P = max p q ≥ 5` gives `27 |w| ≤ 3^P`.  Sharp at `(p,q,d,h,m,B,w) = (5,0,1,0,0,13,9)`. -/
theorem sibling_sharp_clock_five (h m d p q : ℕ) (B w : ℤ) (hdp : d ≤ p)
    (hP : 5 ≤ max p q)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 2^p ≤ 3^d * (2^(p-d) - 1))
    (heq : (3^(h+2+d) * w + B) * 2^q = (2^m * w - 1) * 2^p)
    (hne : (3:ℤ)^(h+2+d) * 2^q ≠ 2^(p+m)) :
    27 * |w| ≤ 3^(max p q) := by
  have hpP : p ≤ max p q := le_max_left p q
  have hqP : q ≤ max p q := le_max_right p q
  have hPpq : max p q = p ∨ max p q = q := max_choice p q
  generalize max p q = P at hP hpP hqP hPpq ⊢
  have h3P : (243:ℤ) ≤ 3^P := by
    calc (243:ℤ) = 3^5 := by norm_num
      _ ≤ 3^P := pow_le_pow_right₀ (by norm_num) hP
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
    exact case_two m p q P w hpP hPpq hP h3P (by linear_combination hid) hne
  · have h27 : (27:ℤ) ≤ 3^(h+2+d) := by
      calc (27:ℤ) = 3^3 := by norm_num
        _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) ha3
    obtain ⟨K, hNK, h2K, hKc⟩ : ∃ K : ℤ, (3:ℤ)^d * (2^(p-d) - 1) ≤ K ∧ (2:ℤ)^p ≤ K ∧
        (K = (3:ℤ)^d * (2^(p-d) - 1) ∨ K = 2^p) :=
      ⟨max ((3:ℤ)^d * (2^(p-d) - 1)) (2^p), le_max_left _ _, le_max_right _ _, max_choice _ _⟩
    have h3N : 3 * ((3:ℤ)^d * (2^(p-d) - 1)) ≤ 3^P :=
      (three_mul_N_le d p hdp).trans (pow_le_pow_right₀ (by norm_num) hpP)
    have h32 : 3 * (2:ℤ)^p ≤ 3^P := by
      obtain ⟨n, hn⟩ : ∃ n, P = n + 3 := ⟨P - 3, by omega⟩
      have h1 : (2:ℤ)^p ≤ 2^P := pow_le_pow_right₀ (by norm_num) hpP
      have h2 := pw2 n
      rw [← hn] at h2
      linarith
    have h3K : 3 * K ≤ 3^P := by
      rcases hKc with rfl | rfl
      · exact h3N
      · exact h32
    have hbound : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| ≤ 2^q * K := by
      rw [← abs_mul, hid]
      have hY0 : 0 ≤ (2:ℤ)^p * (2^q - 1) := mul_nonneg h2p.le (by linarith)
      have hY1 : (2:ℤ)^p * (2^q - 1) ≤ 2^q * K := by
        have := mul_le_mul_of_nonneg_left h2K h2q.le
        linarith
      have hZ0 : 0 ≤ (2:ℤ)^q * (B + 2^p) := mul_nonneg h2q.le hX0
      have hZ1 : (2:ℤ)^q * (B + 2^p) ≤ 2^q * K :=
        mul_le_mul_of_nonneg_left (hB2.trans hNK) h2q.le
      rw [abs_le]
      constructor <;> linarith
    rcases le_or_gt q (p+m) with hle | hlt
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      have e : (2:ℤ)^(p+m) = 2^q * 2^t := by rw [ht]; ring
      rw [e] at hbound hne
      have ea : |(3:ℤ)^(h+2+d) * 2^q - 2^q * 2^t| = 2^q * |(3:ℤ)^(h+2+d) - 2^t| := by
        rw [show (3:ℤ)^(h+2+d) * 2^q - 2^q * 2^t = 2^q * (3^(h+2+d) - 2^t) by ring, abs_mul,
          abs_of_pos h2q]
      rw [ea] at hbound
      have hb' : |w| * |(3:ℤ)^(h+2+d) - 2^t| ≤ K :=
        le_of_mul_le_mul_left (by linarith) h2q
      have hc : (3:ℤ)^(h+2+d) - 2^t ≠ 0 := by
        intro hc
        apply hne
        have : (3:ℤ)^(h+2+d) = 2^t := by linarith
        rw [this]; ring
      have h5K : h + 2 + d = 3 → 27 * K ≤ 5 * 3^P := by
        intro ha3'
        have hd1 : d ≤ 1 := by omega
        have hA : 27 * (2:ℤ)^p ≤ 5 * 3^P := by
          rcases le_or_gt 5 p with hp5 | hp5
          · obtain ⟨n, hn⟩ : ∃ n, p = n + 5 := ⟨p - 5, by omega⟩
            have h1 := pw3 n
            have h2 : (3:ℤ)^(n+5) ≤ 3^P := pow_le_pow_right₀ (by norm_num) (by omega)
            rw [hn]
            linarith
          · have : (2:ℤ)^p ≤ 16 := by
              calc (2:ℤ)^p ≤ 2^4 := pow_le_pow_right₀ (by norm_num) (by omega)
                _ = 16 := by norm_num
            linarith
        have hN' : 27 * ((3:ℤ)^d * (2^(p-d) - 1)) ≤ 5 * 3^P := by
          interval_cases d
          · simp only [pow_zero, one_mul, Nat.sub_zero]
            linarith
          · rw [pow_one]
            rcases le_or_gt 5 p with hp5 | hp5
            · obtain ⟨n, hn⟩ : ∃ n, p = n + 5 := ⟨p - 5, by omega⟩
              have h1 := pw4 n
              have h2 : (3:ℤ)^(n+5) ≤ 3^P := pow_le_pow_right₀ (by norm_num) (by omega)
              have e3 : p - 1 = n + 4 := by omega
              rw [e3]
              linarith
            · have : (2:ℤ)^(p-1) ≤ 8 := by
                calc (2:ℤ)^(p-1) ≤ 2^3 := pow_le_pow_right₀ (by norm_num) (by omega)
                  _ = 8 := by norm_num
              linarith
        rcases hKc with rfl | rfl
        · exact hN'
        · exact hA
      exact near_branch (h+2+d) t P w K ha3 h3K h5K hc hb'
    · exact far_branch (h+2+d) p m q P w K hlt h27 h3K hbound

end SiblingSharpClockFive
