import Mathlib

/-!
# An explicit 16-doubling D/I word paying one class of `X` mod `3^35`

Theorem B of findings note n-97c6d339ed (Fable 5.2 thinking track, via @mali), part
lean-fb53a31ac84b.  `Dstep x = 2*x`, `Istep x = (2*x-1)/3`, legal iff `3 ∣ x+1`.
The 49-letter word `S = DIDDIDDDIIDIIDIDDDIDIIIIIIDIIII ++ I^18`, run from `x0 = 3*X - 2`,
is legal on the whole class `2 ∣ X`, `3^35 ∣ 2^49*X - 467798522331136`, and ends at `Q`
with `3^35*(Q+1) = 2^49*X - 467798522331136`, hence `1026*Q < 16*X - 14`.
Also the prefix `DD I^(n-1)` from `(3^n*m-1)/4` ends at `3*X/2 - 1` for `X = 2^n*m`.
Proof: an affine certificate `x = a + b*t` checked letter by letter by the kernel.
-/

namespace CollatzSixteenDoublingWord

inductive L | D | I
  deriving DecidableEq

/-- One letter; `none` when an `I` step is illegal. -/
def stepL : L → ℕ → Option ℕ
  | .D, x => some (2 * x)
  | .I, x => if 3 ∣ x + 1 then some ((2 * x - 1) / 3) else none

/-- Run a word left to right; `some Q` iff every `I` is legal, with endpoint `Q`. -/
def run : List L → ℕ → Option ℕ
  | [], x => some x
  | c :: w, x => (stepL c x).bind (run w)

/-- The word `S`. -/
def S : List L :=
  [.D, .I, .D, .D, .I, .D, .D, .D, .I, .I, .D, .I, .I, .D, .I, .D, .D, .D, .I, .D, .I,
   .I, .I, .I, .I, .I, .D, .I, .I, .I, .I] ++ List.replicate 18 .I

/-- Affine certificate: track `x = a + b*t` symbolically. -/
def aff : List L → ℕ → ℕ → Option (ℕ × ℕ)
  | [], a, b => some (a, b)
  | .D :: w, a, b => aff w (2 * a) (2 * b)
  | .I :: w, a, b =>
      if a % 3 = 2 ∧ b % 3 = 0 then aff w ((2 * a - 1) / 3) (2 * b / 3) else none

theorem aff_sound : ∀ (w : List L) (a b a' b' : ℕ), aff w a b = some (a', b') →
    ∀ t, run w (a + b * t) = some (a' + b' * t)
  | [], a, b, a', b', h, t => by
      simp only [aff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .D :: w, a, b, a', b', h, t => by
      simp only [aff] at h
      have := aff_sound w _ _ _ _ h t
      simp only [run, stepL, Option.bind]
      rw [← this]; congr 1; ring
  | .I :: w, a, b, a', b', h, t => by
      simp only [aff] at h
      by_cases hab : a % 3 = 2 ∧ b % 3 = 0
      swap
      · simp [hab] at h
      rw [if_pos hab] at h
      obtain ⟨ha, hb⟩ := hab
      have := aff_sound w _ _ _ _ h t
      obtain ⟨q, rfl⟩ : ∃ q, a = 3 * q + 2 := ⟨a / 3, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c, b = 3 * c := ⟨b / 3, by omega⟩
      have hd : 3 ∣ 3 * q + 2 + 3 * c * t + 1 := ⟨q + c * t + 1, by ring⟩
      simp only [run, stepL, hd, ↓reduceIte, Option.bind]
      rw [← this]
      congr 1
      rw [show 3 * c * t = 3 * (c * t) by ring, show 2 * (3 * c) / 3 = 2 * c by omega,
        show 2 * c * t = 2 * (c * t) by ring]
      generalize c * t = u
      omega

theorem aff_S : aff S (3 * 5511262563725348 - 2) (6 * 3 ^ 35) =
    some (62012176465919, 1125899906842624) := by decide

theorem run_replicate_I : ∀ (k a : ℕ), 1 ≤ a →
    run (List.replicate k .I) (3 ^ k * a - 1) = some (2 ^ k * a - 1)
  | 0, a, _ => by simp [run]
  | k + 1, a, ha => by
      have hpos : 1 ≤ 3 ^ k * a := Nat.mul_pos (by positivity) ha
      have hd : 3 ∣ 3 ^ (k + 1) * a - 1 + 1 := by
        rw [Nat.sub_add_cancel (Nat.mul_pos (by positivity) ha)]
        exact Dvd.dvd.mul_right (dvd_pow_self 3 (Nat.succ_ne_zero k)) a
      have hval : (2 * (3 ^ (k + 1) * a - 1) - 1) / 3 = 3 ^ k * (2 * a) - 1 := by
        rw [pow_succ, show 3 ^ k * 3 * a = 3 * (3 ^ k * a) by ring,
          show 3 ^ k * (2 * a) = 2 * (3 ^ k * a) by ring]
        generalize 3 ^ k * a = v at hpos ⊢
        omega
      rw [List.replicate_succ]
      simp only [run, stepL, hd, ↓reduceIte, Option.bind, hval]
      rw [run_replicate_I k (2 * a) (by omega)]
      rw [pow_succ, show 2 ^ k * 2 * a = 2 ^ k * (2 * a) by ring]

/-- The class: `2 ∣ X` and `3^35 ∣ 2^49*X - 467798522331136` force
`X = 5511262563725348 + 2*3^35*t`.  (Uses `2^49 * 26310227249495696 ≡ 1 mod 3^35`.) -/
theorem X_class (X : ℕ) (h2 : 2 ∣ X)
    (h3 : (3 : ℤ) ^ 35 ∣ 2 ^ 49 * (X : ℤ) - 467798522331136) :
    ∃ t : ℕ, X = 5511262563725348 + 2 * 3 ^ 35 * t := by
  obtain ⟨k, hk⟩ := h3
  obtain ⟨j, rfl⟩ := h2
  push_cast at hk
  obtain ⟨u, hu_def⟩ : ∃ u : ℤ, u = (j : ℤ) - 2755631281862674 - 25015772549499853 *
      (26310227249495696 * k - 296040051837293 * (2 * j) + 246002505122644) := ⟨_, rfl⟩
  have hX : (2 : ℤ) * j = 2 * 3 ^ 35 * u + 5511262563725348 := by
    linear_combination (-(50031545098999706 * 26310227249495696) : ℤ) * hk
      + (-(2 * 50031545098999707) : ℤ) * hu_def
  have hj : (0 : ℤ) ≤ j := Nat.cast_nonneg j
  have hu : 0 ≤ u := by
    by_contra h
    push_neg at h
    have h1 : u + 1 ≤ 0 := Int.lt_iff_add_one_le.mp h
    linarith
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hu
  refine ⟨t, ?_⟩
  apply Nat.cast_injective (R := ℤ)
  push_cast
  linear_combination hX

theorem start_eq (t : ℕ) : 3 * (5511262563725348 + 2 * 3 ^ 35 * t) - 2 =
    3 * 5511262563725348 - 2 + 6 * 3 ^ 35 * t := by
  rw [show (3 : ℕ) ^ 35 = 50031545098999707 by norm_num]
  omega

/-- Theorem B of n-97c6d339ed: the word `S` from `x0 = 3*X - 2` is legal and pays. -/
theorem word_S_pays (X : ℕ) (h2 : 2 ∣ X)
    (h3 : (3 : ℤ) ^ 35 ∣ 2 ^ 49 * (X : ℤ) - 467798522331136) :
    ∃ Q : ℕ, run S (3 * X - 2) = some Q ∧
      (3 : ℤ) ^ 35 * ((Q : ℤ) + 1) = 2 ^ 49 * (X : ℤ) - 467798522331136 ∧
      (1026 : ℤ) * Q < 16 * (X : ℤ) - 14 := by
  obtain ⟨t, rfl⟩ := X_class X h2 h3
  refine ⟨62012176465919 + 1125899906842624 * t, ?_, ?_, ?_⟩
  · rw [start_eq t]
    exact aff_sound S _ _ _ _ aff_S t
  · push_cast; ring
  · push_cast; nlinarith [(Nat.cast_nonneg t : (0 : ℤ) ≤ t)]

/-- The prefix `DD I^(n-1)` from `y = (3^n*m-1)/4` is legal and ends at `3*X/2 - 1`. -/
theorem prefix_DD_I (n m X : ℕ) (hn : 2 ≤ n) (h4 : (4 : ℤ) ∣ (3 : ℤ) ^ n * m - 1)
    (hX : X = 2 ^ n * m) :
    run (.D :: .D :: List.replicate (n - 1) .I) ((3 ^ n * m - 1) / 4) = some (3 * X / 2 - 1) := by
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · obtain ⟨j, hj⟩ := h4; norm_num at hj; omega
    · exact h
  have hpos : 1 ≤ 3 ^ n * m := Nat.mul_pos (by positivity) hm
  have h4' : 4 ∣ 3 ^ n * m - 1 := by
    have : ((3 ^ n * m - 1 : ℕ) : ℤ) = (3 : ℤ) ^ n * m - 1 := by rw [Nat.cast_sub hpos]; push_cast; ring
    exact Int.natCast_dvd_natCast.mp (this ▸ h4)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hDD : 2 * (2 * ((3 ^ (n' + 1) * m - 1) / 4)) = 3 ^ n' * (3 * m) - 1 := by
    rw [show 3 ^ n' * (3 * m) = 3 ^ (n' + 1) * m by ring]
    omega
  simp only [run, stepL, Option.bind, hDD]
  rw [run_replicate_I n' (3 * m) (by omega), hX]
  congr 1
  rw [pow_succ, show 3 * (2 ^ n' * 2 * m) = 2 * (2 ^ n' * (3 * m)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

end CollatzSixteenDoublingWord
