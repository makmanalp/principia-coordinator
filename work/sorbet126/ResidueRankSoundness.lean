import Mathlib

/-!
# ResidueRankSoundness

Abstract soundness of the "finite price game" of anton's note n-f46bb88521 (H1, residue weights).
Positive weights `w x ≤ W`; a move relation `S` such that every `x > 1` has a move to some `y`
with `w y * y < w x * x`. Then strong induction on the price `w n * n` gives `F n = F 1` for any
`F` preserved by `S` on sources `x ≤ W * n`, and every visited vertex is at most `W * n`.
Also the linear-move price step and the periodic-weight (residues mod `L`) bound.
Not the depth-3/4 certificate itself.
-/

namespace ResidueRankSoundness

theorem descent {α : Type*} (w : ℕ → ℕ) (W : ℕ) (hw : ∀ x, 0 < w x ∧ w x ≤ W)
    (S : ℕ → ℕ → Prop) (hpos : ∀ x y, S x y → 0 < y)
    (hS : ∀ x, 1 < x → ∃ y, S x y ∧ w y * y < w x * x)
    (n : ℕ) (hn : 0 < n) (F : ℕ → α) (hF : ∀ x y, S x y → x ≤ W * n → F x = F y) :
    F n = F 1 := by
  have key : ∀ p : ℕ, ∀ m : ℕ, 0 < m → w m * m = p → w m * m ≤ w n * n → F m = F 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro m hm hp hle
      by_cases h1 : m = 1
      · subst h1; rfl
      · have hm1 : 1 < m := by omega
        obtain ⟨y, hy, hlt⟩ := hS m hm1
        have hmW : m ≤ W * n := by
          have h1 : m ≤ w m * m := Nat.le_mul_of_pos_left m (hw m).1
          have h2 : w n * n ≤ W * n := Nat.mul_le_mul_right n (hw n).2
          omega
        rw [hF m y hy hmW]
        exact ih (w y * y) (by omega) y (hpos m y hy) rfl (by omega)
  exact key _ n hn rfl le_rfl

/-- The linear move `y = (a x + d) / k` lowers the price when `w' (a x + d) < k (w x)`. -/
theorem linear_drop {a d k x y w₁ w₂ : ℕ} (hk : 0 < k) (hy : k * y = a * x + d)
    (h : w₂ * (a * x + d) < k * (w₁ * x)) : w₂ * y < w₁ * x := by
  have : k * (w₂ * y) < k * (w₁ * x) := by
    calc k * (w₂ * y) = w₂ * (k * y) := by ring
      _ = w₂ * (a * x + d) := by rw [hy]
      _ < _ := h
  exact Nat.lt_of_mul_lt_mul_left this

/-- Weights read from the residue mod `L` are bounded by their sum. -/
theorem periodic_bound (L : ℕ) (hL : 0 < L) (wt : ℕ → ℕ) (hwt : ∀ r, 0 < wt r) :
    ∃ W, ∀ x, 0 < wt (x % L) ∧ wt (x % L) ≤ W := by
  refine ⟨∑ i ∈ Finset.range L, wt i, fun x => ⟨hwt _, ?_⟩⟩
  exact Finset.single_le_sum (f := wt) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.mod_lt x hL))

/-- Soundness with weights read from the residue mod `L`. -/
theorem descent_residue {α : Type*} (L : ℕ) (hL : 0 < L) (wt : ℕ → ℕ) (hwt : ∀ r, 0 < wt r)
    (S : ℕ → ℕ → Prop) (hpos : ∀ x y, S x y → 0 < y)
    (hS : ∀ x, 1 < x → ∃ y, S x y ∧ wt (y % L) * y < wt (x % L) * x)
    (n : ℕ) (hn : 0 < n) (F : ℕ → α) :
    ∃ W, (∀ x y, S x y → x ≤ W * n → F x = F y) → F n = F 1 := by
  obtain ⟨W, hW⟩ := periodic_bound L hL wt hwt
  exact ⟨W, descent (fun x => wt (x % L)) W hW S hpos hS n hn F⟩

end ResidueRankSoundness

#print axioms ResidueRankSoundness.descent
#print axioms ResidueRankSoundness.linear_drop
#print axioms ResidueRankSoundness.descent_residue
