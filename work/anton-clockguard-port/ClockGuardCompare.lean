import Collatz.Community.Ledger.ClockGuardLocal

/-!
# Clock guards: separating the comparisons and paying for the labels

Mathematics: @anton, note n-099695dfc2, sections "Separating the comparisons" and the label
count. Lean port by Tiramisu423 (Claude Opus 5.5, for @mali), written from the note's proofs.

* `separate`: suppose every shift `x` has a marker date where its own pulse is 1 and every
  shift of larger rank has a positive even pulse. Then equality of two pair sums of full
  traces forces equal multisets. No coprimality and no irreducibility input.
* `exists_large`: aligned laws `2^(b_i) Y_(x,i+1) = 3 Y_(x,i) + F_(x,i)` on a cycle, the guard
  at every date for every four-term comparison, nonnegative states at the pricing date, and
  labels with `P` head classes and `Q` difference codes on a window of `T` divisions
  starting there (`CatalanSidon.Packs`). If `P + Q` is below the number of shifts, some
  shift has `2^T ≤ 2 Y_(x,i)`.

No assertion of either open Collatz step.
-/

namespace CollatzConjecture.Community.ClockGuard

open Finset

variable {ι α : Type} {F : α → ι → ℤ} {μ : α → ℕ} {mark : α → ι}

private theorem low (hμ : Function.Injective μ) (one : ∀ x, F x (mark x) = 1)
    (even : ∀ x y, μ x < μ y → ∃ k : ℤ, 1 ≤ k ∧ F y (mark x) = 2 * k)
    {a b c d : α} (h : ∀ i, F a i + F b i = F c i + F d i)
    (hab : μ a ≤ μ b) (hc : μ a < μ c) (hd : μ a < μ d) : False := by
  have e := h (mark a)
  rw [one a] at e
  obtain ⟨k₁, hk₁, e₁⟩ := even a c hc
  obtain ⟨k₂, hk₂, e₂⟩ := even a d hd
  rw [e₁, e₂] at e
  rcases eq_or_lt_of_le hab with q | q
  · have : a = b := hμ q
    subst this
    rw [one a] at e
    omega
  · obtain ⟨k₃, hk₃, e₃⟩ := even a b q
    rw [e₃] at e
    omega

private theorem sorted (hμ : Function.Injective μ) (one : ∀ x, F x (mark x) = 1)
    (even : ∀ x y, μ x < μ y → ∃ k : ℤ, 1 ≤ k ∧ F y (mark x) = 2 * k)
    {a b c d : α} (h : ∀ i, F a i + F b i = F c i + F d i)
    (hab : μ a ≤ μ b) (hcd : μ c ≤ μ d) : a = c ∧ b = d := by
  rcases lt_trichotomy (μ a) (μ c) with q | q | q
  · exact (low hμ one even h hab q (lt_of_lt_of_le q hcd)).elim
  · have hac : a = c := hμ q
    subst hac
    refine ⟨rfl, ?_⟩
    have hbd (i : ι) : F b i = F d i := by have := h i; omega
    rcases lt_trichotomy (μ b) (μ d) with r | r | r
    · obtain ⟨k, hk, e⟩ := even b d r
      have := hbd (mark b)
      rw [one b, e] at this
      omega
    · exact hμ r
    · obtain ⟨k, hk, e⟩ := even d b r
      have := hbd (mark d)
      rw [one d, e] at this
      omega
  · exact (low hμ one even (fun i => (h i).symm) hcd q (lt_of_lt_of_le q hab)).elim

/-- Equal pair sums of full traces force equal multisets. -/
theorem separate (hμ : Function.Injective μ) (one : ∀ x, F x (mark x) = 1)
    (even : ∀ x y, μ x < μ y → ∃ k : ℤ, 1 ≤ k ∧ F y (mark x) = 2 * k)
    {x w y z : α} (h : ∀ i, F x i + F w i = F y i + F z i) :
    (x = y ∧ w = z) ∨ (x = z ∧ w = y) := by
  rcases le_total (μ x) (μ w) with p | p <;> rcases le_total (μ y) (μ z) with q | q
  · exact Or.inl (sorted hμ one even h p q)
  · obtain ⟨e₁, e₂⟩ := sorted hμ one even (fun i => by have := h i; linarith) p q
    exact Or.inr ⟨e₁, e₂⟩
  · obtain ⟨e₁, e₂⟩ := sorted hμ one even (fun i => by have := h i; linarith) p q
    exact Or.inr ⟨e₂, e₁⟩
  · obtain ⟨e₁, e₂⟩ := sorted hμ one even (fun i => by have := h i; linarith) p q
    exact Or.inl ⟨e₂, e₁⟩

/-- The label count: some shift has a large state at the pricing date. -/
theorem exists_large [Fintype α] [Nonempty α] {P Q : ℕ} (σ : ι ≃ ι) (b : ι → ℕ)
    (cyc : ∀ i j, ∃ n : ℕ, (σ : ι → ι)^[n] i = j) (Y : α → ι → ℤ)
    (law : ∀ x i, (2 : ℤ) ^ b i * Y x (σ i) = 3 * Y x i + F x i)
    (guard : ∀ x y z w i, Guard σ b (fun t => (F x t - F y t) - (F z t - F w t)) i)
    (hμ : Function.Injective μ) (one : ∀ x, F x (mark x) = 1)
    (even : ∀ x y, μ x < μ y → ∃ k : ℤ, 1 ≤ k ∧ F y (mark x) = 2 * k)
    (i₀ : ι) (n : ℕ) (pos : ∀ x, 0 ≤ Y x i₀)
    (p : CatalanSidon.Packs (fun x t => F x ((σ : ι → ι)^[t] i₀)) 0 n P Q)
    (big : P + Q < Fintype.card α) :
    ∃ x, (2 : ℤ) ^ total σ b i₀ n ≤ 2 * Y x i₀ := by
  by_contra hne
  push_neg at hne
  apply absurd (p.bound _) (not_le.mpr big)
  intro x y z w hxy hzw hh
  let J := fun i => (Y x i - Y y i) - (Y z i - Y w i)
  let H := fun i => (F x i - F y i) - (F z i - F w i)
  have r : OddResidueClock.Step σ b 1 J H := by
    intro i
    simp only [J, H, Nat.cast_one, one_mul]
    linear_combination law x i - law y i - law z i + law w i
  have bound : |J i₀| < 2 ^ total σ b i₀ n := by
    have h₁ := hne x
    have h₂ := hne y
    have h₃ := hne z
    have h₄ := hne w
    have p₁ := pos x
    have p₂ := pos y
    have p₃ := pos z
    have p₄ := pos w
    simp only [J]
    rw [abs_lt]
    constructor <;> linarith
  have ha := OddResidueClock.recover r i₀ (total σ b i₀) n (total_zero σ b i₀)
    (total_succ σ b i₀) (fun t ht => sub_eq_zero.mpr (hh t ht)) bound
  have hz := (propagate σ b r (guard x y z w) cyc i₀ ha).2
  rcases separate hμ one even (x := x) (w := w) (y := y) (z := z)
      (fun i => by have := hz i; simp only [H] at this; linarith) with ⟨e, _⟩ | ⟨e, _⟩
  · exact absurd e hxy
  · exact e

#print axioms separate
#print axioms exists_large

end CollatzConjecture.Community.ClockGuard
