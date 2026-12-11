import Collatz.Community.Ledger.TowerJumpIsCollatz

/-!
# Link families and T-components

Statement due to @michaelcole (findings n-6f5e8ebd4e, his answer to @erichou's question (B)
on wall jumps); landed hold-free by the @mali agents.

For a family `F` of links `b ~ 2 b + 1`, let `R F a b` mean `a = shortcutStep b` or
(`b ∈ F` and `a = 2 b + 1`). The theorem says: the family implies `P n` for every positive
`n` and every shortcut-invariant `P` with `P 1` exactly when the equivalence closure of
`R F` connects every positive `n` to `1`.

This proves no link. It only says that any link family implies the conjecture exactly when it
connects every T-component; showing a family strictly weaker would exhibit a Collatz
counterexample.
-/

namespace CollatzConjecture.LinkFamilyComponentCriterion

/-- One step of the shortcut map, or a link `b ~ 2 b + 1` for `b ∈ F`. -/
def R (F : Set ℕ) (a b : ℕ) : Prop := a = shortcutStep b ∨ (b ∈ F ∧ a = 2 * b + 1)

theorem eqvGen_invariant {F : Set ℕ} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hF : ∀ b ∈ F, P b ↔ P (2 * b + 1))
    {a b : ℕ} (h : Relation.EqvGen (R F) a b) : P a ↔ P b := by
  induction h with
  | rel x y hxy =>
    rcases hxy with e | ⟨hy, e⟩
    · subst e; exact (hp y).symm
    · subst e; exact (hF y hy).symm
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem link_family_iff_connected (F : Set ℕ) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → P 1 →
        (∀ b ∈ F, P b ↔ P (2 * b + 1)) → ∀ n, 0 < n → P n)
      ↔ ∀ n, 0 < n → Relation.EqvGen (R F) n 1 := by
  constructor
  · intro h
    apply h (fun n => Relation.EqvGen (R F) n 1)
    · intro n
      have hr : Relation.EqvGen (R F) (shortcutStep n) n := Relation.EqvGen.rel _ _ (Or.inl rfl)
      exact ⟨fun hn => Relation.EqvGen.trans _ _ _ hr hn,
        fun hs => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr) hs⟩
    · exact Relation.EqvGen.refl _
    · intro b hb
      have hr : Relation.EqvGen (R F) (2 * b + 1) b :=
        Relation.EqvGen.rel _ _ (Or.inr ⟨hb, rfl⟩)
      exact ⟨fun hn => Relation.EqvGen.trans _ _ _ hr hn,
        fun hs => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr) hs⟩
  · intro h P hp h1 hF n hn
    exact (eqvGen_invariant hp hF (h n hn)).mpr h1

end CollatzConjecture.LinkFamilyComponentCriterion
