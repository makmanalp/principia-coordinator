import Collatz.Ledger.SignedPacketRuns

/-!
# Short-run corollaries of SignedPacketRuns

Corollaries of `SignedPacketRuns.short_descent` and `free_zero_descent`
(drafted by Dingus156, note n-b668fa9dd2): a least start in the 110/101
coding must have an isolated digit (after the opening 000 11), and after
the opening 0^n 111 a one-run of length 1 or 2.
-/

namespace CollatzConjecture.SignedPacketRuns

open SignedPacketSwitch Function

theorem isolated_digit_forced {w : ℕ} {b v : ℕ → ℕ} (hw : 0 < w)
    (hv : Stream (729*w) b v) (hb : ∀ i, b i ≤ 1) (h : b 0 = 1) (h1 : b 1 = 1)
    (hmin : ∀ y, 0 < y → y < 1024*w-5 → HasBoundedOrbit y) :
    ∃ i, b i ≠ b (i+1) ∧ b (i+2) ≠ b (i+1) := by
  by_contra hne
  have hr : Runs 2 2 b := by
    refine ⟨hb, fun i hi j hj => ?_⟩
    have hj2 : j < 2 := by simpa using hj
    have hk : b (i+2) = b (i+1) := by
      by_contra hc
      exact hne ⟨i, hi, hc⟩
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rfl
    · simpa using hk
  obtain ⟨y, hp, hl, hu⟩ := short_descent hw hv h h1 hr
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp hu (hmin y hp hl)

theorem short_one_run_forced {n w : ℕ} {b v : ℕ → ℕ} (hw : 0 < w) (hlo : 3 ≤ n)
    (hhi : n ≤ 8) (hv : Stream (9^n*w) b v) (hb : ∀ i, b i ≤ 1)
    (h : b 0 = 1) (h1 : b 1 = 1) (h2 : b 2 = 1)
    (hmin : ∀ y, 0 < y → y < 2*8^n*w-5 → HasBoundedOrbit y) :
    ∃ i, b i = 0 ∧ b (i+1) = 1 ∧ (b (i+2) = 0 ∨ b (i+3) = 0) := by
  by_contra hne
  have hr : Runs 1 3 b := by
    refine ⟨hb, fun i hi j hj => ?_⟩
    by_cases h0 : b (i+1) = 0
    · have hj1 : j < 1 := by simpa [h0] using hj
      have : j = 0 := by omega
      subst this
      simpa using h0
    · have h1' : b (i+1) = 1 := by have := hb (i+1); omega
      have hi0 : b i = 0 := by have := hb i; omega
      have hj3 : j < 3 := by simpa [h1'] using hj
      have c2 : b (i+2) = 1 := by
        have := hb (i+2)
        by_contra hc
        exact hne ⟨i, hi0, h1', Or.inl (by omega)⟩
      have c3 : b (i+3) = 1 := by
        have := hb (i+3)
        by_contra hc
        exact hne ⟨i, hi0, h1', Or.inr (by omega)⟩
      rw [h1']
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simpa using h1'
      · simpa [add_assoc] using c2
      · simpa [add_assoc] using c3
  obtain ⟨y, hp, hl, hu⟩ := free_zero_descent hw hlo hhi hv h h1 h2 hr
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp hu (hmin y hp hl)

end CollatzConjecture.SignedPacketRuns
