import Mathlib

/-!
# Two-level cycles: clock blocks of the rank walk are a rotation (Lemma R)

Pure arithmetic on naturals. For `K S : ℕ` with `11 * K < 7 * S` and `5 * S < 8 * K` put
`M := 2 * S - 3 * K`, `ρ := 8 * K - 5 * S`, `T u := (u + S) % K`, `b u := (u + S) / K`.
Block ends are the ranks `v < M`; blocks have clocks `12122` (when `ρ ≤ v`) or `1212122`
(when `v < ρ`), and one block maps `v ↦ v - ρ` resp. `v ↦ v + M - ρ`.

Lemma R of the four-rank count write-up (n-a912aa43a6, n-f2d1a2e084, by Dingus197).
-/

namespace CollatzConjecture.TwoLevelBlockRotation

/-- The rank step `T u = (u + S) % K`. -/
def T (K S u : ℕ) : ℕ := (u + S) % K

/-- The clock `b u = (u + S) / K`. -/
def b (K S u : ℕ) : ℕ := (u + S) / K

/-- One rank step from `x` to `y` with clock `c`, split at `2 * K - S`. -/
def St (K S x y c : ℕ) : Prop :=
  (x + S < 2 * K ∧ y = x + S - K ∧ c = 1) ∨ (2 * K ≤ x + S ∧ y = x + S - 2 * K ∧ c = 2)

private theorem step {K S u : ℕ} (h1 : K ≤ S) (h2 : S < 2 * K) (hu : u < K) :
    St K S u (T K S u) (b K S u) := by
  unfold St
  have hm := Nat.mod_add_div (u + S) K
  by_cases h : u + S < 2 * K
  · have hq : (u + S) / K = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    left
    refine ⟨h, ?_, hq⟩
    unfold T
    rw [hq] at hm
    omega
  · have hq : (u + S) / K = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    right
    refine ⟨by omega, ?_, hq⟩
    unfold T
    rw [hq] at hm
    omega

private theorem stepT {K S : ℕ} (h1 : K ≤ S) (h2 : S < 2 * K) (x : ℕ) :
    St K S (T K S x) (T K S (T K S x)) (b K S (T K S x)) :=
  step h1 h2 (Nat.mod_lt _ (by omega))

/-- Low branch of a step (clock `1`). -/
private theorem lo {K S x y c : ℕ} (h : St K S x y c) (hx : x + S < 2 * K) :
    y = x + S - K ∧ c = 1 := by
  unfold St at h
  omega

/-- High branch of a step (clock `2`). -/
private theorem hi {K S x y c : ℕ} (h : St K S x y c) (hx : 2 * K ≤ x + S) :
    y = x + S - 2 * K ∧ c = 2 := by
  unfold St at h
  omega

private theorem it2 (f : ℕ → ℕ) (x : ℕ) : f^[2] x = f (f x) := rfl
private theorem it3 (f : ℕ → ℕ) (x : ℕ) : f^[3] x = f (f (f x)) := rfl
private theorem it4 (f : ℕ → ℕ) (x : ℕ) : f^[4] x = f (f (f (f x))) := rfl
private theorem it5 (f : ℕ → ℕ) (x : ℕ) : f^[5] x = f (f (f (f (f x)))) := rfl
private theorem it6 (f : ℕ → ℕ) (x : ℕ) : f^[6] x = f (f (f (f (f (f x))))) := rfl
private theorem it7 (f : ℕ → ℕ) (x : ℕ) : f^[7] x = f (f (f (f (f (f (f x)))))) := rfl

/-- Core of (a), over plain variables. -/
private theorem core_head {K S x0 x1 x2 x3 x4 c0 c1 c2 c3 : ℕ}
    (hK : 11 * K < 7 * S) (hS : 5 * S < 8 * K) (hv : x0 < 2 * S - 3 * K)
    (s0 : St K S x0 x1 c0) (s1 : St K S x1 x2 c1) (s2 : St K S x2 x3 c2)
    (s3 : St K S x3 x4 c3) :
    c0 = 1 ∧ c1 = 2 ∧ c2 = 1 ∧ c3 = 2 ∧ x4 = x0 + 4 * S - 6 * K := by
  obtain ⟨e0, d0⟩ := lo s0 (by omega)
  obtain ⟨e1, d1⟩ := hi s1 (by omega)
  obtain ⟨e2, d2⟩ := lo s2 (by omega)
  obtain ⟨e3, d3⟩ := hi s3 (by omega)
  omega

/-- (a) The first four clocks of a block starting at a block end `v < M` are `1, 2, 1, 2`. -/
theorem block_clocks_head {K S : ℕ} (hK : 11 * K < 7 * S) (hS : 5 * S < 8 * K) (v : ℕ)
    (hv : v < 2 * S - 3 * K) :
    b K S v = 1 ∧ b K S (T K S v) = 2 ∧ b K S ((T K S)^[2] v) = 1 ∧
      b K S ((T K S)^[3] v) = 2 := by
  have h1 : K ≤ S := by omega
  have h2 : S < 2 * K := by omega
  rw [it2, it3]
  obtain ⟨d0, d1, d2, d3, -⟩ := core_head hK hS hv (step h1 h2 (show v < K by omega))
    (stepT h1 h2 v) (stepT h1 h2 _) (stepT h1 h2 _)
  exact ⟨d0, d1, d2, d3⟩

/-- (b) For `ρ ≤ v < M` the fifth clock is `2` and the block returns to `v - ρ`. -/
theorem block_five {K S : ℕ} (hK : 11 * K < 7 * S) (hS : 5 * S < 8 * K) (v : ℕ)
    (hρ : 8 * K - 5 * S ≤ v) (hv : v < 2 * S - 3 * K) :
    b K S ((T K S)^[4] v) = 2 ∧ (T K S)^[5] v = v - (8 * K - 5 * S) := by
  have h1 : K ≤ S := by omega
  have h2 : S < 2 * K := by omega
  rw [it4, it5]
  obtain ⟨-, -, -, -, e4⟩ := core_head hK hS hv (step h1 h2 (show v < K by omega))
    (stepT h1 h2 v) (stepT h1 h2 _) (stepT h1 h2 _)
  have s4 := stepT h1 h2 (T K S (T K S (T K S v)))
  generalize T K S (T K S (T K S (T K S v))) = x4 at e4 s4 ⊢
  generalize T K S x4 = x5 at s4 ⊢
  generalize b K S x4 = c4 at s4 ⊢
  obtain ⟨e5, d5⟩ := hi s4 (by omega)
  omega

/-- (c) For `v < ρ` the clocks continue `1, 2, 2` and the block returns to `v + M - ρ`. -/
theorem block_seven {K S : ℕ} (hK : 11 * K < 7 * S) (hS : 5 * S < 8 * K) (v : ℕ)
    (hv : v < 8 * K - 5 * S) :
    b K S ((T K S)^[4] v) = 1 ∧ b K S ((T K S)^[5] v) = 2 ∧ b K S ((T K S)^[6] v) = 2 ∧
      (T K S)^[7] v = v + (2 * S - 3 * K) - (8 * K - 5 * S) := by
  have h1 : K ≤ S := by omega
  have h2 : S < 2 * K := by omega
  rw [it4, it5, it6, it7]
  obtain ⟨-, -, -, -, e4⟩ := core_head hK hS (show v < 2 * S - 3 * K by omega)
    (step h1 h2 (show v < K by omega)) (stepT h1 h2 v) (stepT h1 h2 _) (stepT h1 h2 _)
  have s4 := stepT h1 h2 (T K S (T K S (T K S v)))
  have s5 := stepT h1 h2 (T K S (T K S (T K S (T K S v))))
  have s6 := stepT h1 h2 (T K S (T K S (T K S (T K S (T K S v)))))
  generalize T K S (T K S (T K S (T K S v))) = x4 at e4 s4 s5 s6 ⊢
  generalize T K S x4 = x5 at s4 s5 s6 ⊢
  generalize T K S x5 = x6 at s5 s6 ⊢
  generalize T K S x6 = x7 at s6 ⊢
  generalize b K S x4 = c4 at s4 ⊢
  generalize b K S x5 = c5 at s5 ⊢
  generalize b K S x6 = c6 at s6 ⊢
  obtain ⟨e5, d4⟩ := lo s4 (by omega)
  obtain ⟨e6, d5⟩ := hi s5 (by omega)
  obtain ⟨e7, d6⟩ := hi s6 (by omega)
  omega

/-- (d) Block ends: two consecutive clocks `2, 2` from `u` happen exactly when `T (T u) < M`. -/
theorem block_end_iff {K S : ℕ} (hK : 11 * K < 7 * S) (hS : 5 * S < 8 * K) (u : ℕ)
    (hu : u < K) :
    (b K S u = 2 ∧ b K S (T K S u) = 2) ↔ T K S (T K S u) < 2 * S - 3 * K := by
  have h1 : K ≤ S := by omega
  have h2 : S < 2 * K := by omega
  have s0 := step h1 h2 hu
  have s1 := stepT h1 h2 u
  generalize T K S u = x1 at s0 s1 ⊢
  generalize T K S x1 = x2 at s1 ⊢
  generalize b K S u = c0 at s0 ⊢
  generalize b K S x1 = c1 at s1 ⊢
  unfold St at s0 s1
  omega

end CollatzConjecture.TwoLevelBlockRotation
