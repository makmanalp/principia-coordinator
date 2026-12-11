import Collatz.Community.Ledger.ThreeOriginalWalletCoverage

/-! # Row 314 at the original Three wallet, height 22: the far half-shells `V ≥ 10`

Row-314 parent `B = 82 + 288k` with `46 + 162k = 2^22 n`. Shell `V`: `3^12 n + 1 = 2^V w`;
far half: `3^V w ≡ 1 (mod 4)`. For EVERY `V ≥ 10` the callback `P B ↔ P (9B - 1)` follows from
`TriplingAgreementBelowWith rank P B` at the original rank, using three bottom helpers below `B`
whose centres do not depend on `V`:
`h1 = 3·2^21 n + 148` (row 224), `h2 = B - 1728` (row 314), `h3 = 3·2^20 n - 236` (row 224).

Write `V = u + 10`, `y = 2^u w`, so `3^12 n + 1 = 2^10 y` and `y ≡ 9955696 (mod 3^16)`;
put `y = 9955696 + 3^16 z`. Joins (forced runs, then the escalator
`T^[j] (2^j y - 1) = 3^j y - 1` whose length grows with `V`):
* J1: `T^36(B) = T^31(9h1 - 1) = 81y + 1`;
* J2: `T^27(h1) = T^32(9h2 - 1) = 16y + 1`;
* J3: `T^34(h2) = 12y - 1`, `T^28(9h3 - 1) = 36y - 1`, then escalator `u+2` and two steps:
  both reach `(3^(V-6) w - 1)/4`;
* J4: `T^21(h3) = 512y - 1`, `T^27(9B - 1) = 1536y - 1`, then escalator `u+9` and two steps:
  both reach `(3^V w - 1)/4`.

Hand proof and exact replay: @mali's worker Dunderhead (findings n-85d3e588c8, write-up
n-0877655f54). Row-314 framework and API (`affine_run`, `oddc`, `rank_bottom`, the original
Three wallet): @DreamingOfClouds and @erichou (`ThreeGradeLadder`, `ThreeOriginalPrices`,
`ThreeRow314Height41Classes`). Formalized by @mali's worker Pasticcino. No axiom. -/

namespace CollatzConjecture.ThreeRow314Height22FarShell
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices

theorem step_zero : shortcutStep 0 = 0 := by decide

theorem step_half (s : ℕ) : shortcutStep (2*s) = s := by
  have := step_even_add 0 s (by decide)
  rw [step_zero, Nat.zero_add, Nat.zero_add] at this
  exact this

/-- **Escalator**: `j` odd steps `2^j y - 1 ↦ 3^j y - 1`. -/
theorem escalator : ∀ j y : ℕ, 1 ≤ y → shortcutStep^[j] (2^j*y - 1) = 3^j*y - 1
  | 0, y, _ => by simp
  | j+1, y, hy => by
    rw [Function.iterate_succ_apply]
    obtain ⟨a, ha⟩ : ∃ a, a = 2^j*y := ⟨_, rfl⟩
    have a1 : 1 ≤ a := by
      rw [ha]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (by omega))
    have e1 : 2^(j+1)*y = 2*a := by rw [ha]; ring
    have e2 : 2^j*(3*y) = 3*a := by rw [ha]; ring
    rw [e1, show 2*a - 1 = 1 + 2*(a-1) by omega, step_one_two,
      show 2 + 3*(a-1) = 2^j*(3*y) - 1 by omega, escalator j (3*y) (by omega)]
    rw [show 3^j*(3*y) = 3^(j+1)*y by ring]

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

theorem iter_iff : ∀ (j x : ℕ), P x ↔ P (shortcutStep^[j] x)
  | 0, x => Iff.rfl
  | j+1, x => by rw [Function.iterate_succ_apply]; exact (hp x).trans (iter_iff j _)

theorem esc_iff (j y : ℕ) (hy : 1 ≤ y) : P (2^j*y - 1) ↔ P (3^j*y - 1) := by
  rw [iter_iff hp j (2^j*y - 1), escalator j y hy]

theorem two_odd (b : ℕ) : P (4*b + 2) ↔ P (3*b + 2) := by
  rw [hp (4*b+2), show 4*b + 2 = 2*(2*b+1) by ring, step_half, hp (2*b+1),
    show 2*b + 1 = 1 + 2*b by ring, step_one_two]
  rw [show 2 + 3*b = 3*b + 2 by ring]

theorem two_even (b : ℕ) : P (4*b) ↔ P b := by
  rw [hp (4*b), show 4*b = 2*(2*b) by ring, step_half, hp (2*b), step_half]

/-- A forced run with a decided centre. -/
theorem run_iff (S c t x x' v o : ℕ) (hx : x = c + 2^S*t)
    (hd : shortcutStep^[S] c = v ∧ oddc S c = o) (hx' : v + 3^o*t = x') : P x ↔ P x' := by
  rw [hx, affine_run hp S c t, hd.1, hd.2, hx']

/-! Decided centre runs (numbers from Dunderhead's `verify.py` coordinates, `y0 = 9955696`). -/
omit hp in
theorem dB : shortcutStep^[36] 143038815346 = 806411377 ∧ oddc 36 143038815346 = 18 := by decide
omit hp in
theorem dU1 : shortcutStep^[31] 1086201005363 = 806411377 ∧ oddc 31 1086201005363 = 13 := by decide
omit hp in
theorem dH1 : shortcutStep^[27] 120689000596 = 159291137 ∧ oddc 27 120689000596 = 11 := by decide
omit hp in
theorem dU2 : shortcutStep^[32] 1287349322561 = 159291137 ∧ oddc 32 1287349322561 = 12 := by decide
omit hp in
theorem dH2 : shortcutStep^[34] 143038813618 = 119468351 ∧ oddc 34 143038813618 = 15 := by decide
omit hp in
theorem dU3 : shortcutStep^[28] 543100499891 = 358405055 ∧ oddc 28 543100499891 = 11 := by decide
omit hp in
theorem dH3 : shortcutStep^[21] 60344499988 = 5097316351 ∧ oddc 21 60344499988 = 11 := by decide
omit hp in
theorem dUB : shortcutStep^[27] 1287349338113 = 15291949055 ∧ oddc 27 1287349338113 = 13 := by decide

omit hp in
theorem c1 (k n : ℕ) (h' : 46 + 162*k = 4194304*n) : 81*(17*k + 4) + 67 = 35651584*n := by omega

omit hp in
theorem c2 (k n : ℕ) (e1 : 81*(17*k + 4) + 67 = 35651584*n) :
    n = 67 + 81*(17*k + 4 - 440143*n) := by omega

omit hp in
theorem c3 (q y : ℕ) (hs' : 531441*(67 + 81*q) + 1 = 1024*y) :
    q + 6872063764 + 1024*(8113298*q) = 1024*(193*y) := by omega

omit hp in
theorem c4 (q y : ℕ) (e2 : q + 6872063764 + 1024*(8113298*q) = 1024*(193*y)) :
    q = 236 + 1024*(193*y - 8113298*q - 6711000) := by omega

omit hp in
theorem c5 (k z y : ℕ) (h' : 46 + 162*k = 4194304*(67 + 81*(236 + 1024*z)))
    (hs' : 531441*(67 + 81*(236 + 1024*z)) + 1 = 1024*y) :
    y = 9955696 + 43046721*z ∧ 82 + 288*k = 143038815346 + 618475290624*z := by
  constructor <;> omega

omit hp in
/-- Coordinates: `y = 9955696 + 3^16 z` and `B = 143038815346 + 2^36·9 z` (so
`n = 19183 + 82944 z`); the residues come from explicit witnesses (`17 = 2^21⁻¹ mod 81`,
`193 = 3^16⁻¹ mod 1024`), so every step is linear. -/
theorem coords (k n y : ℕ) (h' : 46 + 162*k = 4194304*n) (hs' : 531441*n + 1 = 1024*y) :
    ∃ z, y = 9955696 + 43046721*z ∧ 82 + 288*k = 143038815346 + 618475290624*z := by
  obtain ⟨q, hq⟩ : ∃ q, n = 67 + 81*q := ⟨_, c2 k n (c1 k n h')⟩
  subst hq
  obtain ⟨z, hz⟩ : ∃ z, q = 236 + 1024*z := ⟨_, c4 q y (c3 q y hs')⟩
  subst hz
  exact ⟨z, c5 k z y h' hs'⟩

/-- J1 and J2: four fixed forced runs. -/
theorem fixed_arms (k y z : ℕ) (hyz : y = 9955696 + 43046721*z)
    (hkz : 82 + 288*k = 143038815346 + 618475290624*z) :
    (P (82 + 288*k) ↔ P (81*y + 1)) ∧
    (P (9*(120689000596 + 521838526464*z) - 1) ↔ P (81*y + 1)) ∧
    (P (120689000596 + 521838526464*z) ↔ P (16*y + 1)) ∧
    (P (9*(143038813618 + 618475290624*z) - 1) ↔ P (16*y + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact run_iff hp 36 143038815346 (9*z) _ _ _ _ (by rw [hkz]; ring) dB (by rw [hyz]; ring)
  · exact run_iff hp 31 1086201005363 (2187*z) _ _ _ _ (by norm_num <;> omega) dU1 (by rw [hyz]; ring)
  · exact run_iff hp 27 120689000596 (3888*z) _ _ _ _ (by ring) dH1 (by rw [hyz]; ring)
  · exact run_iff hp 32 1287349322561 (1296*z) _ _ _ _ (by norm_num <;> omega) dU2 (by rw [hyz]; ring)

/-- J3 and J4 entry runs. -/
theorem entry_arms (k y z : ℕ) (hyz : y = 9955696 + 43046721*z)
    (hkz : 82 + 288*k = 143038815346 + 618475290624*z) :
    (P (143038813618 + 618475290624*z) ↔ P (12*y - 1)) ∧
    (P (9*(60344499988 + 260919263232*z) - 1) ↔ P (36*y - 1)) ∧
    (P (60344499988 + 260919263232*z) ↔ P (512*y - 1)) ∧
    (P (9*(82 + 288*k) - 1) ↔ P (1536*y - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact run_iff hp 34 143038813618 (36*z) _ _ _ _ (by ring) dH2 (by rw [hyz]; norm_num <;> omega)
  · exact run_iff hp 28 543100499891 (8748*z) _ _ _ _ (by norm_num <;> omega) dU3 (by rw [hyz]; norm_num <;> omega)
  · exact run_iff hp 21 60344499988 (124416*z) _ _ _ _ (by ring) dH3 (by rw [hyz]; norm_num <;> omega)
  · exact run_iff hp 27 1287349338113 (41472*z) _ _ _ _ (by norm_num <;> omega) dUB (by rw [hyz]; norm_num <;> omega)

/-- J3 tails: escalator of length `u + 2`, then two steps. -/
theorem tail3 (u w y : ℕ) (w1 : 1 ≤ w) (hy : y = 2^u*w) (hw : 3^(u+10)*w % 4 = 1) :
    ∃ b, (P (12*y - 1) ↔ P (3*b + 2)) ∧ (P (36*y - 1) ↔ P (3*b + 2)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 3^(u+3)*w := ⟨_, rfl⟩
  have ea : 3^(u+10)*w = 2187*a := by rw [ha]; ring
  rw [ea] at hw
  have a4 : a % 4 = 3 := by omega
  have e12 : 12*y = 2^(u+2)*(3*w) := by rw [hy]; ring
  have e36 : 36*y = 2^(u+2)*(9*w) := by rw [hy]; ring
  have f3 : 3^(u+2)*(3*w) = a := by rw [ha]; ring
  have f9 : 3^(u+2)*(9*w) = 3*a := by rw [ha]; ring
  clear hy ha
  refine ⟨a/4, ?_, ?_⟩
  · rw [e12, esc_iff hp (u+2) (3*w) (by omega), f3, show a - 1 = 4*(a/4) + 2 by omega, two_odd hp]
  · rw [e36, esc_iff hp (u+2) (9*w) (by omega), f9, show 3*a - 1 = 4*(3*(a/4) + 2) by omega,
      two_even hp]

/-- J4 tails: escalator of length `u + 9`, then two steps. -/
theorem tail4 (u w y : ℕ) (w1 : 1 ≤ w) (hy : y = 2^u*w) (hw : 3^(u+10)*w % 4 = 1) :
    ∃ b, (P (512*y - 1) ↔ P (3*b + 2)) ∧ (P (1536*y - 1) ↔ P (3*b + 2)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 3^(u+9)*w := ⟨_, rfl⟩
  have ec : 3^(u+10)*w = 3*c := by rw [hc]; ring
  rw [ec] at hw
  have c4 : c % 4 = 3 := by omega
  have e512 : 512*y = 2^(u+9)*w := by rw [hy]; ring
  have e1536 : 512*y*3 = 2^(u+9)*(3*w) := by rw [hy]; ring
  have g1 : 3^(u+9)*w = c := hc.symm
  have g3 : 3^(u+9)*(3*w) = 3*c := by rw [hc]; ring
  clear hy hc
  refine ⟨c/4, ?_, ?_⟩
  · rw [e512, esc_iff hp (u+9) w w1, g1, show c - 1 = 4*(c/4) + 2 by omega, two_odd hp]
  · rw [show 1536*y = 512*y*3 by ring, e1536, esc_iff hp (u+9) (3*w) (by omega), g3,
      show 3*c - 1 = 4*(3*(c/4) + 2) by omega, two_even hp]

/-- **Row 314, height 22, far half-shells `V ≥ 10`**: the callback at the original Three rank. -/
theorem q314_a22_far_shell (k n V w : ℕ) (h : 46 + 162*k = 2^22*n) (hV : 10 ≤ V)
    (hs : 3^12*n + 1 = 2^V*w) (hw : 3^V*w % 4 = 1)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, V = u + 10 := ⟨V - 10, by omega⟩
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at hw; exact absurd hw (by decide)
    · exact h0
  obtain ⟨y, hy⟩ : ∃ y, y = 2^u*w := ⟨_, rfl⟩
  have hs' : 531441*n + 1 = 1024*y := by
    rw [hy, show 1024*(2^u*w) = 2^(u+10)*w by ring, ← hs]; norm_num
  have h' : 46 + 162*k = 4194304*n := by rw [h]; norm_num
  obtain ⟨z, hyz, hkz⟩ := coords k n y h' hs'
  obtain ⟨b, t1, t2⟩ := tail3 hp u w y w1 hy hw
  obtain ⟨b', t3, t4⟩ := tail4 hp u w y w1 hy hw
  clear h hs hw hy hs' h'
  -- the helpers, bought below B at the original rank
  have bB : Bottom (82 + 288*k) := by unfold Bottom; omega
  have buy : ∀ x : ℕ, Bottom x → 0 < x → x % 9 = 1 → x < 82 + 288*k → (P x ↔ P (9*x - 1)) := by
    intro x bx px mx lx
    apply below x px mx
    rw [rank_bottom _ bx, rank_bottom _ bB]
    exact lx
  have b1 := buy (120689000596 + 521838526464*z) (by unfold Bottom; omega) (by omega) (by omega)
    (by omega)
  have b2 := buy (143038813618 + 618475290624*z) (by unfold Bottom; omega) (by omega) (by omega)
    (by omega)
  have b3 := buy (60344499988 + 260919263232*z) (by unfold Bottom; omega) (by omega) (by omega)
    (by omega)
  obtain ⟨aB, aU1, aH1, aU2⟩ := fixed_arms hp k y z hyz hkz
  obtain ⟨aH2, aU3, aH3, aUB⟩ := entry_arms hp k y z hyz hkz
  exact aB.trans (aU1.symm.trans (b1.symm.trans (aH1.trans (aU2.symm.trans (b2.symm.trans
    ((aH2.trans t1).trans ((aU3.trans t2).symm.trans (b3.symm.trans
      ((aH3.trans t3).trans (aUB.trans t4).symm)))))))))

#print axioms q314_a22_far_shell

end CollatzConjecture.ThreeRow314Height22FarShell
