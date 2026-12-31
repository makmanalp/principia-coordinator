import Collatz.Community.Ledger.ClockGuardLocal

/-!
# Boundary transfer: passing a block with a nonzero internal comparison

Mathematics: @anton, note n-bfd4e5d10b ("Comparisons across hidden carries and unbounded
excursions on one odd lap", 31 Dec 2026), section "Passing a block with a nonzero internal
comparison". Lean port by Tiramisu423 (Claude Opus 5.5, for @mali), written from the note.
anton's campaign files (namespace `BoundaryTransfer`) are not on Principia; this copy uses
`CollatzConjecture.Community.BoundaryTransfer`.

* `offset_comb`: the block offset of a four-term comparison is the same combination of the
  single-column offsets.
* `block_offsets`: with clocks `1,2,1,2,2` the pulse words `A = 12242`, `B = 11111`,
  `C = 22112`, `D = 22111` have offsets `653, 319, 518, 454`.
* `block_sums`: their distinct pair sums stay distinct modulo `243 = 3^5` and modulo
  `256 = 2^8`, although `653 + 319 = 518 + 454` (`block_equal`). So `pass_past` and
  `pass_future`: on this roster a zero past (or future) block test forces the offset of every
  four-term comparison to vanish, which is what lets the block transfer a zero of `J`.
* `block_comparison`: `A + B - C - D` started at zero takes the values `-1,-1,-1,0,0`.
* `pass_last`: a block of any length whose columns have last pulse `1` or `2` determining
  their offset passes at its right edge: `3 ∣ O` forces the offset to vanish.

No assertion of either open Collatz step.
-/

namespace CollatzConjecture.Community.BoundaryTransfer

open CollatzConjecture.Community.ClockGuard

variable {ι : Type} (σ : ι ≃ ι) (b : ι → ℕ)

/-- Offsets are linear in the row. -/
theorem offset_comb (f₁ f₂ f₃ f₄ : ι → ℤ) (v : ι) (m : ℕ) :
    offset σ b (fun t => (f₁ t - f₂ t) - (f₃ t - f₄ t)) v m =
      (offset σ b f₁ v m - offset σ b f₂ v m) - (offset σ b f₃ v m - offset σ b f₄ v m) := by
  induction m with
  | zero => simp [offset_zero]
  | succ m ih =>
    rw [offset_succ, offset_succ, offset_succ, offset_succ, offset_succ, ih]
    ring

/-- The offset of a pulse word on a list of clocks, `∑ 3^(n-1-t) 2^T_t F_t`. -/
def wordOffset : List ℕ → List ℤ → ℕ → ℤ → ℤ
  | b :: bs, f :: fs, T, O => wordOffset bs fs (T + b) (3 * O + 2 ^ T * f)
  | _, _, _, O => O

def clocks : List ℕ := [1, 2, 1, 2, 2]

def wordA : List ℤ := [1, 2, 2, 4, 2]
def wordB : List ℤ := [1, 1, 1, 1, 1]
def wordC : List ℤ := [2, 2, 1, 1, 2]
def wordD : List ℤ := [2, 2, 1, 1, 1]

theorem block_offsets :
    wordOffset clocks wordA 0 0 = 653 ∧ wordOffset clocks wordB 0 0 = 319 ∧
    wordOffset clocks wordC 0 0 = 518 ∧ wordOffset clocks wordD 0 0 = 454 := by
  decide

def roster : List ℤ := [653, 319, 518, 454]

theorem block_equal : (653 : ℤ) + 319 = 518 + 454 := by norm_num

/-- Distinct integer pair sums stay distinct modulo `243` and modulo `256`. -/
theorem block_sums : ∀ p ∈ roster, ∀ q ∈ roster, ∀ u ∈ roster, ∀ w ∈ roster,
    ((p + q - u - w) % 243 = 0 → p + q = u + w) ∧
    ((p + q - u - w) % 256 = 0 → p + q = u + w) := by
  decide

/-- A past block test `3^5 ∣ O` on four columns of the roster forces `O = 0`. -/
theorem pass_past {p q u w : ℤ} (hp : p ∈ roster) (hq : q ∈ roster) (hu : u ∈ roster)
    (hw : w ∈ roster) (h : (243 : ℤ) ∣ (p - u) - (w - q)) : (p - u) - (w - q) = 0 := by
  have := (block_sums p hp q hq u hu w hw).1
  have e : (p - u) - (w - q) = p + q - u - w := by ring
  rw [e] at h ⊢
  have := this (Int.emod_eq_zero_of_dvd h)
  linarith

/-- A future block test `2^8 ∣ O` on four columns of the roster forces `O = 0`. -/
theorem pass_future {p q u w : ℤ} (hp : p ∈ roster) (hq : q ∈ roster) (hu : u ∈ roster)
    (hw : w ∈ roster) (h : (256 : ℤ) ∣ (p - u) - (w - q)) : (p - u) - (w - q) = 0 := by
  have := (block_sums p hp q hq u hu w hw).2
  have e : (p - u) - (w - q) = p + q - u - w := by ring
  rw [e] at h ⊢
  have := this (Int.emod_eq_zero_of_dvd h)
  linarith

/-- `J` for `A + B - C - D` along the clocks, started at zero. -/
def compareJ : List ℕ → List ℤ → ℤ → List ℤ
  | b :: bs, h :: hs, J => (3 * J + h) / 2 ^ b :: compareJ bs hs ((3 * J + h) / 2 ^ b)
  | _, _, _ => []

def wordH : List ℤ := List.zipWith (· - ·) (List.zipWith (· + ·) wordA wordB)
  (List.zipWith (· + ·) wordC wordD)

/-- The comparison takes the values `-1,-1,-1,0,0`, each step exact. -/
theorem block_comparison :
    compareJ clocks wordH 0 = [-1, -1, -1, 0, 0] ∧
    wordH = [-2, -1, 1, 3, 0] := by
  decide

/-- A block whose columns have last pulse `1` or `2`, determining the offset: the right-edge
test `3 ∣ O(H)` forces `O(H) = 0`. -/
theorem pass_last (f₁ f₂ f₃ f₄ : ι → ℤ) (v : ι) (m : ℕ) (g : ℤ → ℤ)
    (hg : ∀ f ∈ [f₁, f₂, f₃, f₄], offset σ b f v (m + 1) = g (f ((σ : ι → ι)^[m] v)))
    (bin : ∀ f ∈ [f₁, f₂, f₃, f₄],
      1 ≤ f ((σ : ι → ι)^[m] v) ∧ f ((σ : ι → ι)^[m] v) ≤ 2)
    (h3 : (3 : ℤ) ∣ offset σ b (fun t => (f₁ t - f₂ t) - (f₃ t - f₄ t)) v (m + 1)) :
    offset σ b (fun t => (f₁ t - f₂ t) - (f₃ t - f₄ t)) v (m + 1) = 0 := by
  set e := (σ : ι → ι)^[m] v
  have hlast : (3 : ℤ) ∣ (f₁ e - f₂ e) - (f₃ e - f₄ e) := by
    rw [offset_succ] at h3
    have h' : (3 : ℤ) ∣ 2 ^ total σ b v m * ((f₁ e - f₂ e) - (f₃ e - f₄ e)) :=
      (Int.dvd_add_right (dvd_mul_right 3 _)).mp h3
    have hc : IsCoprime (3 : ℤ) (2 ^ total σ b v m) :=
      (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow_right
    exact hc.dvd_of_dvd_mul_left h'
  have b₁ := bin f₁ (by simp)
  have b₂ := bin f₂ (by simp)
  have b₃ := bin f₃ (by simp)
  have b₄ := bin f₄ (by simp)
  have hz : (f₁ e - f₂ e) - (f₃ e - f₄ e) = 0 := by omega
  rw [offset_comb, hg f₁ (by simp), hg f₂ (by simp), hg f₃ (by simp), hg f₄ (by simp)]
  -- g is affine on {1, 2}
  have aff (p : ℤ) (hp : 1 ≤ p ∧ p ≤ 2) : g p = g 1 + (p - 1) * (g 2 - g 1) := by
    rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl <;> ring
  rw [aff _ b₁, aff _ b₂, aff _ b₃, aff _ b₄]
  linear_combination (g 2 - g 1) * hz

#print axioms offset_comb
#print axioms block_offsets
#print axioms block_sums
#print axioms pass_past
#print axioms block_comparison
#print axioms pass_last

end CollatzConjecture.Community.BoundaryTransfer
