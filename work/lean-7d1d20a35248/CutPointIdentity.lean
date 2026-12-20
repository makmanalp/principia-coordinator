import Mathlib

/-!
# Backward words at −1 transfer to −1 + 3^c m (cut-point identity)

Sorbet248, from note n-8719d1e71f (Pandoro174). A backward word reads letters from the head:
`false` applies `x ↦ 2x`, `true` applies `x ↦ (2x-1)/3` (needs `x ≡ 2 mod 3`).
-/

namespace CutPointIdentity

/-- One backward letter. -/
def stepB (b : Bool) (x : ℤ) : ℤ := if b then (2 * x - 1) / 3 else 2 * x

/-- Apply a word, head first. -/
def back : List Bool → ℤ → ℤ
  | [], x => x
  | b :: W, x => back W (stepB b x)

/-- Every `true` letter is applied to a value `≡ 2 mod 3`. -/
def valid : List Bool → ℤ → Prop
  | [], _ => True
  | b :: W, x => (b = true → x % 3 = 2) ∧ valid W (stepB b x)

/-- Number of `true` letters. -/
def cnt (W : List Bool) : ℕ := W.count true

theorem transfer_general (W : List Bool) : ∀ (x m : ℤ), valid W x →
    valid W (x + 3 ^ cnt W * m) ∧
      back W (x + 3 ^ cnt W * m) = back W x + 2 ^ (W.length - cnt W) * 2 ^ cnt W * m := by
  induction W with
  | nil => intro x m _; simp [valid, back, cnt]
  | cons b W ih =>
    intro x m hv
    obtain ⟨h1, h2⟩ := hv
    cases b with
    | false =>
      have hc : cnt (false :: W) = cnt W := by simp [cnt]
      have hlen : cnt W ≤ W.length := List.count_le_length
      obtain ⟨a1, a2⟩ := ih (stepB false x) (2 * m) h2
      rw [hc]
      have e : stepB false (x + 3 ^ cnt W * m) = stepB false x + 3 ^ cnt W * (2 * m) := by
        simp [stepB]; ring
      refine ⟨⟨by simp, ?_⟩, ?_⟩
      · rw [e]; exact a1
      · have hl : (false :: W).length - cnt W = (W.length - cnt W) + 1 := by
          simp; omega
        show back W (stepB false (x + 3 ^ cnt W * m)) = back W (stepB false x) + _
        rw [e, a2, hl]; ring
    | true =>
      have hc : cnt (true :: W) = cnt W + 1 := by simp [cnt]
      have hlen : cnt W ≤ W.length := List.count_le_length
      have hx := h1 rfl
      have hd : stepB true x = (2 * x - 1) / 3 := by simp [stepB]
      obtain ⟨a1, a2⟩ := ih (stepB true x) (2 * m) h2
      rw [hc]
      have e : stepB true (x + 3 ^ (cnt W + 1) * m) = stepB true x + 3 ^ cnt W * (2 * m) := by
        simp only [stepB, if_true]
        have : 2 * (x + 3 ^ (cnt W + 1) * m) - 1 = (2 * x - 1) + 3 * (3 ^ cnt W * (2 * m)) := by ring
        rw [this]
        have h3 : (3:ℤ) ∣ 2 * x - 1 := by omega
        omega
      have hm : (x + 3 ^ (cnt W + 1) * m) % 3 = 2 := by
        have : (x + 3 ^ (cnt W + 1) * m) = x + 3 * (3 ^ cnt W * m) := by ring
        rw [this]; omega
      refine ⟨⟨fun _ => hm, ?_⟩, ?_⟩
      · rw [e]; exact a1
      · have hl : (true :: W).length - (cnt W + 1) = W.length - cnt W := by
          simp
        show back W (stepB true (x + 3 ^ (cnt W + 1) * m)) = back W (stepB true x) + _
        rw [e, a2, hl]; ring

/-- Cut-point identity: words valid at `-1` transfer to `-1 + 3^c m`. -/
theorem transfer (W : List Bool) (c : ℕ) (hc : W.count true = c) (m : ℤ)
    (hv : valid W (-1)) :
    valid W (-1 + 3 ^ c * m) ∧
      back W (-1 + 3 ^ c * m) = back W (-1) + 2 ^ (W.length - c) * 2 ^ c * m := by
  subst hc
  exact transfer_general W (-1) m hv

/-- The shortcut map on integers. -/
def Tz (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem Tz_odd (a : ℕ) (m : ℤ) (ha : 1 ≤ a) :
    Tz (2 ^ a * m - 1) = 2 ^ (a - 1) * (3 * m) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp only [Tz, Nat.add_sub_cancel]
  have h : 2 ^ (k + 1) * m - 1 = 2 * (2 ^ k * m) - 1 := by ring
  rw [h]
  have : (2 * (2 ^ k * m) - 1) % 2 = 1 := by omega
  rw [if_neg (by omega)]
  have : 3 * (2 * (2 ^ k * m) - 1) + 1 = 2 * (2 ^ k * (3 * m) - 1) := by ring
  rw [this]; omega

/-- Corollary on Fits: `T^j U + 1 = 2^(H+2-j) 3^(j-2) w`. -/
theorem fits_cutpoint (B w : ℤ) (H : ℕ) (hB : 27 * B = 4 * 2 ^ H * w - 2) :
    ∀ j : ℕ, 2 ≤ j → j ≤ H + 2 →
      Tz^[j] (9 * B - 1) + 1 = 2 ^ (H + 2 - j) * 3 ^ (j - 2) * w := by
  have hBe : B % 2 = 0 := by
    have : (4 : ℤ) * 2 ^ H * w = 2 * (2 * 2 ^ H * w) := by ring
    omega
  obtain ⟨B', hB'⟩ : ∃ B', B = 2 * B' := ⟨B / 2, by omega⟩
  have h1 : Tz (9 * B - 1) = 2 ^ (H + 1) * w - 2 := by
    simp only [Tz]
    rw [if_neg (by omega)]
    subst hB'
    have : (3 * (9 * (2 * B') - 1) + 1) = 2 * (27 * B' - 1) := by ring
    rw [this]
    have h27 : 27 * B' = 2 ^ (H + 1) * w - 1 := by
      have : (4 : ℤ) * 2 ^ H * w = 2 * (2 ^ (H + 1) * w) := by ring
      omega
    omega
  have h2 : Tz^[2] (9 * B - 1) = 2 ^ H * w - 1 := by
    rw [Function.iterate_succ_apply, Function.iterate_one, h1]
    have e : (2:ℤ) ^ (H + 1) * w - 2 = 2 * (2 ^ H * w - 1) := by ring
    simp only [Tz]
    rw [e]
    have : (2 * (2 ^ H * w - 1)) % 2 = 0 := by omega
    rw [if_pos this]; omega
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    rw [h2]; simp
  | succ j hj ih =>
    intro hle
    have ih' := ih (by omega)
    rw [Function.iterate_succ_apply']
    have : Tz^[j] (9 * B - 1) = 2 ^ (H + 2 - j) * (3 ^ (j - 2) * w) - 1 := by
      linarith [ih', mul_assoc ((2:ℤ) ^ (H + 2 - j)) (3 ^ (j - 2)) w]
    rw [this, Tz_odd (H + 2 - j) _ (by omega)]
    have e1 : H + 2 - (j + 1) = H + 2 - j - 1 := by omega
    have e2 : j + 1 - 2 = (j - 2) + 1 := by omega
    rw [e1, e2, pow_succ]
    ring

end CutPointIdentity
