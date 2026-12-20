import Mathlib

namespace AffineTwoPointForcing

/-- General affine two-point forcing: two affine maps `A*x+B` over `2^p` and
`C*x+D` over `2^q` that agree at two distinct points have equal slope and intercept. -/
theorem two_point_forcing (p q A C : ℕ) (B D u v : ℤ) (huv : u ≠ v)
    (hu : (A * u + B) * 2 ^ q = (C * u + D) * 2 ^ p)
    (hv : (A * v + B) * 2 ^ q = (C * v + D) * 2 ^ p) :
    (A : ℤ) * 2 ^ q = (C : ℤ) * 2 ^ p ∧ B * 2 ^ q = D * 2 ^ p := by
  have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
  have h1 : ((A : ℤ) * 2 ^ q - (C : ℤ) * 2 ^ p) * (u - v) = 0 := by
    linear_combination hu - hv
  have hs : (A : ℤ) * 2 ^ q = (C : ℤ) * 2 ^ p := by
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · exact absurd h hne
  refine ⟨hs, ?_⟩
  linear_combination hu - u * hs

end AffineTwoPointForcing
