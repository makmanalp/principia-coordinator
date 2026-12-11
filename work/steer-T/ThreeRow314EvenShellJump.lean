import Collatz.Community.Ledger.ThreeRow314EvenFarShell
import Collatz.Community.Ledger.TowerJumpIsCollatz

/-! # Row 314, every even height `a = 2t ≥ 16`, shells `V ≥ 24`: the callback is one tower comparison

Row-314 parent `B = 82 + 288k` with `46 + 162k = 2^(2t) n`, `t ≥ 8`; shell `V`:
`3^(t+1) n + 1 = 2^V w`. Under `TriplingAgreementBelowWith rank P B` at the original Three rank,
on BOTH half-shells (no hypothesis on `3^V w mod 4`). The binders are exactly those of part
m-1d5a5b16d1c7 / n-8b8ed1fb45 section 4 (`w1 : 1 ≤ w` is kept as stated; it also follows from `hs`).

* `q314_even_shell_iff`: `(P B ↔ P (9B - 1)) ↔ (P (3^(V-1) w - 1) ↔ P (3^V w - 1))`;
* `q314_even_near_shell_jump`: on the near half (`3^(V-1) w = 4y + 1`) the callback is exactly
  the tower jump `P y ↔ P (9y + 2)` of @erichou's wtower family T (findings n-d0209f2523);
* `tower_jump`: `(P (4y) ↔ P (12y + 2)) ↔ (P y ↔ P (9y + 2))`.

The proof is the body of `ThreeRow314EvenFarShell.q314_even_far_shell` with its half-dependent
tail `tailB` replaced by two escalators of length `V - 1` (`tailE`). This is a reduction, not a
proof of any callback: it funds no height and moves no share.

Helpers and hand proof: @mali's worker Pinhead (findings n-27dcc6e0fc); reduction to T: @mali's
worker Nitwit3 (addendum n-8b8ed1fb45); T: @erichou (wtower, n-d0209f2523); template: @anton's
`ThreeRow303OddFarShell.q303_odd_shell_iff`. Row-314 framework and API: @DreamingOfClouds and
@erichou. Imports `TowerJumpIsCollatz` (the tower jump over every crest is Collatz).
Formalized by @mali's worker Pastiera2. No axiom. -/

namespace CollatzConjecture.ThreeRow314EvenShellJump
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices CollatzConjecture.ThreeRow314EvenFarShell

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- Escalator tails of `H3` and `9B - 1`, for either half: length `u + 23`. -/
theorem tailE (u w Y : ℕ) (w1 : 1 ≤ w) (hy : Y = 2^u*w) :
    (P (8388608*Y - 1) ↔ P (3^(u+23)*w - 1)) ∧ (P (25165824*Y - 1) ↔ P (3^(u+24)*w - 1)) := by
  have e1 : 8388608*Y = 2^(u+23)*w := by rw [hy]; ring
  have e3 : 25165824*Y = 2^(u+23)*(3*w) := by rw [hy]; ring
  have g3 : 3^(u+23)*(3*w) = 3^(u+24)*w := by ring
  clear hy
  constructor
  · rw [e1]; exact esc_iff hp (u+23) w w1
  · rw [e3, esc_iff hp (u+23) (3*w) (by omega), g3]

/-- **Tower jump normal form**: `4y ↦ y` and `12y + 2 ↦ 6y + 1 ↦ 9y + 2`. -/
theorem tower_jump (y : ℕ) : (P (4*y) ↔ P (12*y + 2)) ↔ (P y ↔ P (9*y + 2)) := by
  have e1 : P (12*y + 2) ↔ P (4*(3*y) + 2) := pc (P := P) (by ring)
  have e2 : P (3*(3*y) + 2) ↔ P (9*y + 2) := pc (P := P) (by ring)
  exact iff_congr (two_even hp y) (e1.trans ((two_odd hp (3*y)).trans e2))

omit hp in
/-- `V - 1 = u + 23` without unfolding subtraction in the main proof. -/
theorem vpred (u V w : ℕ) (e : V = u + 24) :
    3^(u+23)*w - 1 = 3^(V-1)*w - 1 ∧ 3^(u+24)*w - 1 = 3^V*w - 1 := by
  subst e
  rw [show u + 24 - 1 = u + 23 by omega]
  exact ⟨rfl, rfl⟩

/-- **Row 314, every even height `2t ≥ 16`, every shell `V ≥ 24`, both halves**: under Below at
the original Three rank the callback is the comparison of the adjacent tower nodes
`3^(V-1) w - 1` and `3^V w - 1`. -/
theorem q314_even_shell_iff (t k n V w : ℕ) (ht : 8 ≤ t) (h : 46 + 162*k = 2^(2*t)*n)
    (hV : 24 ≤ V) (hs : 3^(t+1)*n + 1 = 2^V*w) (w1 : 1 ≤ w)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k)) :
    (P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1)) ↔ (P (3^(V-1)*w - 1) ↔ P (3^V*w - 1)) := by
  obtain ⟨u, hu⟩ : ∃ u, V = u + 24 := ⟨V - 24, by omega⟩
  obtain ⟨vp1, vp2⟩ := vpred u V w hu
  rw [hu] at hs
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 8 := ⟨t - 8, by omega⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2^u*w := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 3^s*n := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 4^s*n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 27*A := ⟨_, rfl⟩
  have hX : 729*m + 1 = 16777216*Y := by
    have e1 : 729*m + 1 = 3^(s+8+1)*n + 1 := by rw [hm, hA]; ring
    have e2 : 16777216*Y = 2^(u+24)*w := by rw [hY]; ring
    exact e1.trans (hs.trans e2.symm)
  have h' : 46 + 162*k = 65536*Q := by
    have e : 2^(2*(s+8))*n = 65536*Q := by
      rw [hQ, pow_mul, show (2:ℕ)^2 = 4 by norm_num]; ring
    exact h.trans e
  have hAQ : A ≤ Q := by
    rw [hA, hQ]; exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by norm_num) s)
  -- the two height-dependent ladders
  have LB : P (1 + 65536*Q) ↔ P (1 + 6561*A) := by
    have e1 : 1 + 4^(s+8)*n = 1 + 65536*Q := by rw [hQ]; ring
    have e2 : 1 + 3^(s+8)*n = 1 + 6561*A := by rw [hA]; ring
    exact (pc (P := P) e1).symm.trans ((ladder_iff hp (s+8) n).trans (pc (P := P) e2))
  have LU : P (1 + 1048576*Q) ↔ P (1 + 59049*A) := by
    have e1 : 1 + 4^(s+10)*n = 1 + 1048576*Q := by rw [hQ]; ring
    have e2 : 1 + 3^(s+10)*n = 1 + 59049*A := by rw [hA]; ring
    exact (pc (P := P) e1).symm.trans ((ladder_iff hp (s+10) n).trans (pc (P := P) e2))
  -- the fixed ladders
  have L11 : P (1 + 4194304*Y) ↔ P (1 + 177147*Y) :=
    (pc (P := P) (by ring : 1 + 4^11*Y = 1 + 4194304*Y)).symm.trans
      ((ladder_iff hp 11 Y).trans (pc (P := P) (by ring : 1 + 3^11*Y = 1 + 177147*Y)))
  have L7 : P (1 + 147456*Y) ↔ P (1 + 19683*Y) :=
    (pc (P := P) (by ring : 1 + 4^7*(9*Y) = 1 + 147456*Y)).symm.trans
      ((ladder_iff hp 7 (9*Y)).trans (pc (P := P) (by ring : 1 + 3^7*(9*Y) = 1 + 19683*Y)))
  have L9 : P (1 + 262144*Y) ↔ P (1 + 19683*Y) :=
    (pc (P := P) (by ring : 1 + 4^9*Y = 1 + 262144*Y)).symm.trans
      ((ladder_iff hp 9 Y).trans (pc (P := P) (by ring : 1 + 3^9*Y = 1 + 19683*Y)))
  obtain ⟨tA2, tA3⟩ := tailA hp u w Y w1 hY
  obtain ⟨tE1, tE2⟩ := tailE hp u w Y w1 hY
  obtain ⟨z, hYz, hmz⟩ := coords m Y hX
  obtain ⟨aH1, aU1, aH2, aU2, aH3, aU3⟩ := helper_arms hp m Y z hYz hmz
  have Bc : P (82 + 288*k) ↔ P (1 + 177147*Y) := by
    exact (b_entry hp k).trans ((pc (P := P) (ar_k1 k Q h')).trans (LB.trans
      ((pc (P := P) (by rw [hm]; ring : 1 + 6561*A = 1 + 243*m)).trans
        ((b_tail hp m Y z hmz hYz).trans L11))))
  have Uc : P (9*(82 + 288*k) - 1) ↔ P (25165824*Y - 1) := by
    exact (pc (P := P) (ar_k2 k Q h')).trans (LU.trans
      ((pc (P := P) (by rw [hm]; ring : 1 + 59049*A = 1 + 9*(243*m))).trans
        (u_tail hp m Y z hmz hYz)))
  have A1 : 1 ≤ A := ar_A A m Y hm hX
  obtain ⟨f1, f2, f3, bB⟩ := facts k Q A m h' hAQ hm A1
  -- the helpers, bought below B at the original rank
  have buy : ∀ x : ℕ, Bottom x → 0 < x → x % 9 = 1 → x < 82 + 288*k → (P x ↔ P (9*x - 1)) := by
    intro x bx px mx lx
    apply below x px mx
    rw [rank_bottom _ bx, rank_bottom _ bB]
    exact lx
  have b1 := buy _ f1.1 f1.2.1 f1.2.2.1 f1.2.2.2
  have b2 := buy _ f2.1 f2.2.1 f2.2.2.1 f2.2.2.2
  have b3 := buy _ f3.1 f3.2.1 f3.2.2.1 f3.2.2.2
  have hB : P (82 + 288*k) ↔ P (8388608*Y - 1) :=
    Bc.trans (aU1.symm.trans (b1.symm.trans ((aH1.trans L7).trans ((aH2.trans L9).symm.trans
      (b2.trans ((aU2.trans tA2).trans ((aU3.trans tA3).symm.trans (b3.symm.trans aH3))))))))
  exact iff_congr (hB.trans (tE1.trans (pc (P := P) vp1)))
    (Uc.trans (tE2.trans (pc (P := P) vp2)))

omit hp in
theorem near_eqs (V w y : ℕ) (hV : 1 ≤ V) (hy : 3^(V-1)*w = 4*y + 1) :
    3^(V-1)*w - 1 = 4*y ∧ 3^V*w - 1 = 12*y + 2 := by
  have eV : 3^V*w = 3*(3^(V-1)*w) := by
    obtain ⟨u, rfl⟩ : ∃ u, V = u + 1 := ⟨V - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  rw [eV, hy]
  constructor <;> omega

/-- **Near half-shells** (`3^(V-1) w = 4y + 1`, i.e. `3^V w ≡ 3 mod 4`): the row-314 callback
is exactly one tower jump `P y ↔ P (9y + 2)`. -/
theorem q314_even_near_shell_jump (t k n V w y : ℕ) (ht : 8 ≤ t) (h : 46 + 162*k = 2^(2*t)*n)
    (hV : 24 ≤ V) (hs : 3^(t+1)*n + 1 = 2^V*w) (w1 : 1 ≤ w)
    (hy : 3^(V-1)*w = 4*y + 1) (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k)) :
    (P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1)) ↔ (P y ↔ P (9*y + 2)) := by
  have key := q314_even_shell_iff hp t k n V w ht h hV hs w1 below
  obtain ⟨n1, n2⟩ := near_eqs V w y (by omega) hy
  exact key.trans ((iff_congr (pc (P := P) n1) (pc (P := P) n2)).trans (tower_jump hp y))

#print axioms q314_even_shell_iff
#print axioms q314_even_near_shell_jump
#print axioms tower_jump

end CollatzConjecture.ThreeRow314EvenShellJump
