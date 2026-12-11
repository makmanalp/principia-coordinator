import Collatz.Community.Ledger.ThreeOriginalWalletCoverage

/-! # Row 314 at the original Three wallet, every even height `a = 2t ≥ 16`: far half-shells `V ≥ 24`

Row-314 parent `B = 82 + 288k` with `46 + 162k = 2^(2t) n`, `t ≥ 8`. Shell `V`:
`X = 3^(t+1) n + 1 = 2^V w`; far half: `3^V w ≡ 1 (mod 4)`. For EVERY even height `a = 2t ≥ 16`
and EVERY `V ≥ 24` the callback `P B ↔ P (9B - 1)` follows from
`TriplingAgreementBelowWith rank P B` at the original rank, using three row-224 helpers below `B`
that are the same affine functions of `m = 3^(t-5) n` (so `X = 729 m + 1`) at every height:
`H1 = 2^11 m + 244`, `H2 = 2^8·3 m - 44`, `H3 = 2^12 m - 44`.

Write `V = u + 24`, `Y = 2^u w`, so `729 m + 1 = 2^24 Y`, `Y = 73 + 729 z`,
`m = 1680023 + 2^24 z`. Joins:
* `B`: four forced steps to `1 + 4^t n`, the ladder `T^2 (1 + 4s) = 1 + 3s` (`t` times),
  two steps to `1 + 4^11 Y`, ladder 11 times to `1 + 3^11 Y`; `T^35 (9 H1 - 1) = 1 + 3^11 Y`;
* `T^21 H1 = 1 + 9·4^7 Y` and `T^14 H2 = 1 + 4^9 Y`, both laddering to `1 + 3^9 Y`;
* `T^15 (9 H2 - 1) = 3·2^17 Y - 1` and `T^23 (9 H3 - 1) = 3^5·2^13 Y - 1`, then the escalator
  `T^[j] (2^j y - 1) = 3^j y - 1`: both reach `3^(V-6) w - 1`;
* `T^13 H3 = 2^23 Y - 1`; `9B - 1 = 1 + 4^(t+2) n` ladders to `1 + 3^(t+2) n`, one step to
  `3·2^23 Y - 1`; escalator `u + 23` and two steps: both reach `(3^V w - 1)/4`.
Price: `9·2^12·3^(t-5) < 2^(2t+4)` for `t ≥ 8`, so all helpers lie below `B`.

Hand proof and exact replay: @mali's worker Pinhead (findings n-27dcc6e0fc). Height-22 template
`ThreeRow314Height22FarShell` (@mali's workers Dunderhead and Pasticcino). Row-314 framework and
API (`affine_run`, `oddc`, `rank_bottom`, the original Three wallet): @DreamingOfClouds and
@erichou. Formalized by @mali's worker Pastiera. No axiom. -/

namespace CollatzConjecture.ThreeRow314EvenFarShell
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

/-- **Ladder**: `T^2 (1 + 4s) = 1 + 3s`, iterated `j` times. -/
theorem ladder_iff : ∀ (j s : ℕ), P (1 + 4^j*s) ↔ P (1 + 3^j*s)
  | 0, s => by simp
  | j+1, s => by
    rw [show 1 + 4^(j+1)*s = 1 + 2*(2*(4^j*s)) by ring, hp (1 + 2*(2*(4^j*s))), step_one_two,
      show 2 + 3*(2*(4^j*s)) = 2*(1 + 4^j*(3*s)) by ring, hp (2*(1 + 4^j*(3*s))), step_half,
      ladder_iff j (3*s), show 3^j*(3*s) = 3^(j+1)*s by ring]

omit hp in
/-- Transport along an equation (no `rw` against big-literal arguments). -/
theorem pc {x y : ℕ} (e : x = y) : P x ↔ P y := by subst e; exact Iff.rfl

/-- A forced run with a decided centre. -/
theorem run_iff (S c t x x' v o : ℕ) (hx : x = c + 2^S*t)
    (hd : shortcutStep^[S] c = v ∧ oddc S c = o) (hx' : v + 3^o*t = x') : P x ↔ P x' := by
  rw [hx, affine_run hp S c t, hd.1, hd.2, hx']

/-- The four forced steps of `B = 82 + 288k`. -/
theorem b_entry (k : ℕ) : P (82 + 288*k) ↔ P (47 + 162*k) := by
  rw [hp (82 + 288*k), show 82 + 288*k = 2*(41 + 144*k) by ring, step_half,
    hp (41 + 144*k), show 41 + 144*k = 1 + 2*(20 + 72*k) by ring, step_one_two,
    show 2 + 3*(20 + 72*k) = 2*(31 + 108*k) by ring, hp (2*(31 + 108*k)), step_half,
    hp (31 + 108*k), show 31 + 108*k = 1 + 2*(15 + 54*k) by ring, step_one_two]
  rw [show 2 + 3*(15 + 54*k) = 47 + 162*k by ring]

omit hp in
theorem ar_k1 (k Q : ℕ) (h' : 46 + 162*k = 65536*Q) : 47 + 162*k = 1 + 65536*Q := by omega

omit hp in
theorem ar_k2 (k Q : ℕ) (h' : 46 + 162*k = 65536*Q) :
    9*(82 + 288*k) - 1 = 1 + 1048576*Q := by omega

omit hp in
theorem ar_A (A m Y : ℕ) (hm : m = 27*A) (hX : 729*m + 1 = 16777216*Y) : 1 ≤ A := by omega

omit hp in
/-- Rows, residues and the price `9·2^12·3^(t-5) < 2^(2t+4)` (here `A = 3^s n ≤ Q = 4^s n`). -/
theorem facts (k Q A m : ℕ) (h' : 46 + 162*k = 65536*Q) (hAQ : A ≤ Q) (hm : m = 27*A)
    (A1 : 1 ≤ A) :
    (Bottom (2048*m + 244) ∧ 0 < 2048*m + 244 ∧ (2048*m + 244) % 9 = 1 ∧
      2048*m + 244 < 82 + 288*k) ∧
    (Bottom (768*m - 44) ∧ 0 < 768*m - 44 ∧ (768*m - 44) % 9 = 1 ∧ 768*m - 44 < 82 + 288*k) ∧
    (Bottom (4096*m - 44) ∧ 0 < 4096*m - 44 ∧ (4096*m - 44) % 9 = 1 ∧
      4096*m - 44 < 82 + 288*k) ∧
    Bottom (82 + 288*k) := by
  unfold Bottom
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

/-- `1 + 3^t n = 1 + 243 m`: two steps to `1 + 2^22 Y`. -/
theorem b_tail (m Y z : ℕ) (hm : m = 1680023 + 16777216*z) (hY : Y = 73 + 729*z) :
    P (1 + 243*m) ↔ P (1 + 4194304*Y) := by
  have e1 : 1 + 243*m = 2*(1 + 2*(102061397 + 1019215872*z)) := by rw [hm]; ring
  have e2 : 2 + 3*(102061397 + 1019215872*z) = 1 + 4194304*Y := by rw [hY]; ring
  have s1 : P (2*(1 + 2*(102061397 + 1019215872*z))) ↔ P (1 + 2*(102061397 + 1019215872*z)) := by
    have := hp (2*(1 + 2*(102061397 + 1019215872*z))); rwa [step_half] at this
  have s2 : P (1 + 2*(102061397 + 1019215872*z)) ↔ P (2 + 3*(102061397 + 1019215872*z)) := by
    have := hp (1 + 2*(102061397 + 1019215872*z)); rwa [step_one_two] at this
  exact (pc (P := P) e1).trans (s1.trans (s2.trans (pc (P := P) e2)))

/-- `1 + 3^(t+2) n = 1 + 9·243 m`: one step to `3·2^23 Y - 1`. -/
theorem u_tail (m Y z : ℕ) (hm : m = 1680023 + 16777216*z) (hY : Y = 73 + 729*z) :
    P (1 + 9*(243*m)) ↔ P (25165824*Y - 1) := by
  have e1 : 1 + 9*(243*m) = 2*(1837105151 + 18345885696*z) := by rw [hm]; ring
  have e2 : 25165824*Y - 1 = 1837105151 + 18345885696*z :=
    Nat.sub_eq_of_eq_add (by rw [hY]; ring)
  have s1 : P (2*(1837105151 + 18345885696*z)) ↔ P (1837105151 + 18345885696*z) := by
    have := hp (2*(1837105151 + 18345885696*z)); rwa [step_half] at this
  exact (pc (P := P) e1).trans (s1.trans (pc (P := P) e2).symm)

/-! Decided centre runs (`Y = 73 + 729 z`, `m = 1680023 + 2^24 z`). -/
omit hp in
theorem dH1 : shortcutStep^[21] 3440687348 = 10764289 ∧ oddc 21 3440687348 = 8 := by decide
omit hp in
theorem dU1 : shortcutStep^[35] 30966186131 = 12931732 ∧ oddc 35 30966186131 = 15 := by decide
omit hp in
theorem dH2 : shortcutStep^[14] 1290257620 = 19136513 ∧ oddc 14 1290257620 = 5 := by decide
omit hp in
theorem dU2 : shortcutStep^[15] 11612318579 = 28704767 ∧ oddc 15 11612318579 = 4 := by decide
omit hp in
theorem dH3 : shortcutStep^[13] 6881374164 = 612368383 ∧ oddc 13 6881374164 = 6 := by decide
omit hp in
theorem dU3 : shortcutStep^[23] 61932367475 = 145317887 ∧ oddc 23 61932367475 = 9 := by decide

omit hp in
theorem cY (m Y : ℕ) (hX : 729*m + 1 = 16777216*Y) :
    Y + 729*(1680023*Y) = 73 + 729*(73*m) := by omega

omit hp in
theorem cY2 (m Y : ℕ) (e : Y + 729*(1680023*Y) = 73 + 729*(73*m)) :
    Y = 73 + 729*(73*m - 1680023*Y) := by omega

omit hp in
theorem cm (m z : ℕ) (hX : 729*m + 1 = 16777216*(73 + 729*z)) :
    m = 1680023 + 16777216*z := by omega

omit hp in
/-- Coordinates: `73 = 2^-24 mod 729` (`73·2^24 = 1 + 729·1680023`). -/
theorem coords (m Y : ℕ) (hX : 729*m + 1 = 16777216*Y) :
    ∃ z, Y = 73 + 729*z ∧ m = 1680023 + 16777216*z := by
  obtain ⟨z, hz⟩ : ∃ z, Y = 73 + 729*z := ⟨_, cY2 m Y (cY m Y hX)⟩
  subst hz
  exact ⟨z, rfl, cm m z hX⟩

/-- The six helper arms (independent of the height). -/
theorem helper_arms (m Y z : ℕ) (hY : Y = 73 + 729*z) (hm : m = 1680023 + 16777216*z) :
    (P (2048*m + 244) ↔ P (1 + 147456*Y)) ∧
    (P (9*(2048*m + 244) - 1) ↔ P (1 + 177147*Y)) ∧
    (P (768*m - 44) ↔ P (1 + 262144*Y)) ∧
    (P (9*(768*m - 44) - 1) ↔ P (393216*Y - 1)) ∧
    (P (4096*m - 44) ↔ P (8388608*Y - 1)) ∧
    (P (9*(4096*m - 44) - 1) ↔ P (1990656*Y - 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact run_iff hp 21 3440687348 (16384*z) _ _ _ _ (by rw [hm]; ring) dH1 (by rw [hY]; ring)
  · exact run_iff hp 35 30966186131 (9*z) _ _ _ _ (by rw [hm]; norm_num <;> omega) dU1
      (by rw [hY]; ring)
  · exact run_iff hp 14 1290257620 (786432*z) _ _ _ _ (by rw [hm]; norm_num <;> omega) dH2
      (by rw [hY]; ring)
  · exact run_iff hp 15 11612318579 (3538944*z) _ _ _ _ (by rw [hm]; norm_num <;> omega) dU2
      (by rw [hY]; norm_num <;> omega)
  · exact run_iff hp 13 6881374164 (8388608*z) _ _ _ _ (by rw [hm]; norm_num <;> omega) dH3
      (by rw [hY]; norm_num <;> omega)
  · exact run_iff hp 23 61932367475 (73728*z) _ _ _ _ (by rw [hm]; norm_num <;> omega) dU3
      (by rw [hY]; norm_num <;> omega)

/-- Escalator tails of `9 H2 - 1` and `9 H3 - 1`: both reach `3^(u+18) w - 1`. -/
theorem tailA (u w Y : ℕ) (w1 : 1 ≤ w) (hy : Y = 2^u*w) :
    (P (393216*Y - 1) ↔ P (3^(u+18)*w - 1)) ∧ (P (1990656*Y - 1) ↔ P (3^(u+18)*w - 1)) := by
  have e1 : 393216*Y = 2^(u+17)*(3*w) := by rw [hy]; ring
  have e2 : 1990656*Y = 2^(u+13)*(243*w) := by rw [hy]; ring
  have f1 : 3^(u+17)*(3*w) = 3^(u+18)*w := by ring
  have f2 : 3^(u+13)*(243*w) = 3^(u+18)*w := by ring
  constructor
  · rw [e1, esc_iff hp (u+17) (3*w) (by omega), f1]
  · rw [e2, esc_iff hp (u+13) (243*w) (by omega), f2]

/-- Escalator tails of `H3` and `9B - 1`: escalator of length `u + 23`, then two steps. -/
theorem tailB (u w Y : ℕ) (w1 : 1 ≤ w) (hy : Y = 2^u*w) (hw : 3^(u+24)*w % 4 = 1) :
    ∃ b, (P (8388608*Y - 1) ↔ P (3*b + 2)) ∧ (P (25165824*Y - 1) ↔ P (3*b + 2)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 3^(u+23)*w := ⟨_, rfl⟩
  have ec : 3^(u+24)*w = 3*c := by rw [hc]; ring
  rw [ec] at hw
  have c4 : c % 4 = 3 := by omega
  have e1 : 8388608*Y = 2^(u+23)*w := by rw [hy]; ring
  have e3 : 25165824*Y = 2^(u+23)*(3*w) := by rw [hy]; ring
  have g1 : 3^(u+23)*w = c := hc.symm
  have g3 : 3^(u+23)*(3*w) = 3*c := by rw [hc]; ring
  clear hy hc
  refine ⟨c/4, ?_, ?_⟩
  · rw [e1, esc_iff hp (u+23) w w1, g1, show c - 1 = 4*(c/4) + 2 by omega, two_odd hp]
  · rw [e3, esc_iff hp (u+23) (3*w) (by omega), g3,
      show 3*c - 1 = 4*(3*(c/4) + 2) by omega, two_even hp]

/-- **Row 314, every even height `2t ≥ 16`, far half-shells `V ≥ 24`**: the callback at the
original Three rank, with the three row-224 helpers `2^11 m + 244`, `768 m - 44`, `2^12 m - 44`
(`m = 3^(t-5) n`). -/
theorem q314_even_far_shell (t k n V w : ℕ) (ht : 8 ≤ t) (h : 46 + 162*k = 2^(2*t)*n)
    (hV : 24 ≤ V) (hs : 3^(t+1)*n + 1 = 2^V*w) (hw : 3^V*w % 4 = 1)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, V = u + 24 := ⟨V - 24, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 8 := ⟨t - 8, by omega⟩
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at hw; exact absurd hw (by decide)
    · exact h0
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
  obtain ⟨b, tB1, tB2⟩ := tailB hp u w Y w1 hY hw
  obtain ⟨z, hYz, hmz⟩ := coords m Y hX
  obtain ⟨aH1, aU1, aH2, aU2, aH3, aU3⟩ := helper_arms hp m Y z hYz hmz
  have Bc : P (82 + 288*k) ↔ P (1 + 177147*Y) := by
    exact (b_entry hp k).trans ((pc (P := P) (ar_k1 k Q h')).trans (LB.trans
      ((pc (P := P) (by rw [hm]; ring : 1 + 6561*A = 1 + 243*m)).trans ((b_tail hp m Y z hmz hYz).trans L11))))
  have Uc : P (9*(82 + 288*k) - 1) ↔ P (3*b + 2) := by
    exact (pc (P := P) (ar_k2 k Q h')).trans (LU.trans
      ((pc (P := P) (by rw [hm]; ring : 1 + 59049*A = 1 + 9*(243*m))).trans ((u_tail hp m Y z hmz hYz).trans tB2)))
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
  exact Bc.trans (aU1.symm.trans (b1.symm.trans ((aH1.trans L7).trans ((aH2.trans L9).symm.trans
    (b2.trans ((aU2.trans tA2).trans ((aU3.trans tA3).symm.trans (b3.symm.trans
      ((aH3.trans tB1).trans Uc.symm)))))))))

#print axioms q314_even_far_shell

end CollatzConjecture.ThreeRow314EvenFarShell
