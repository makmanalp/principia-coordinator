import Collatz.Community.Ledger.AdjacentMergeRow18717

/-! # The node 87/97 dichotomy

Part m-c7bc09cd919c (proposal by @mali, paper proof and replays in n-d1cff09db8; the reduction to
the odd runs of `AdjacentMergeRow18717` was pointed out by @erichou). `T = shortcutStep`.

For `N ≥ 7`, `w` odd and `3y+14 = 2^N w`, put `Y = 3^(N-5) w`. The forced prefix gives
`T^7 y = 2^(N-7)·27w − 1` and `T^7 (9y−1) = 2^(N-7)·9w − 1` (`seven_y`, `seven_nine`); the odd
runs then give `T^(N) y = 3Y − 1` and `T^(N) (9y−1) = Y − 1` (`clock_values`), uniformly in `N`
(no separate case `N = 7`). Two more steps decide by `Y mod 4`:

* `dichotomy_merge` (a): if `w % 4 = (if N even then 1 else 3)` then
  `T^(N+2) y = T^(N+2) (9y−1)` and `4·T^(N+2) y + 1 = 3^(N−4) w`.
* `dichotomy_split` (b): otherwise there is `x` with `4x+1 = 3^(N−5) w`,
  `T^(N+2) (9y−1) = x` and `T^(N+2) y = 9x+2`.
* `node87_97_dichotomy`: both halves in one statement.
* `caller_merge`: `B % 288 = 82`, `9B+62 = 2^M w`, `M ≥ 9`, `w` odd and the case-(a)
  congruence give `T^(M+2) B = T^(M+5) (8B+2)`.
* `node_c_identities`: for `c = 55+192h` and `y = T^2 (82+288h)`, `T^5 c = T^2 y` and
  `T^3 (9c−1) = 9y−1`.

Scope: half (a) gives `P B ↔ P (8B+2)` for shortcut-invariant `P` and removes hops 1–2; it pays
no caller by itself (`Q B` still needs hop 3 onward, n-39fd7aa693 §3). Half (b) is the tower
jump at `x`; paying it under Below is the separate part m-b5cc785fc934. -/

namespace CollatzConjecture.Node8797Dichotomy

open Function
open CollatzConjecture.AdjacentMergeRow18717

theorem seven_y (t : ℕ) : shortcutStep^[7] (38+128*t) = 26+81*t := by
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (38+128*t))))))) = 26+81*t
  rw [show 38+128*t = 2*(19+64*t) by ring, step_even,
    show 19+64*t = 2*(9+32*t)+1 by ring, step_odd,
    show 3*(9+32*t)+2 = 2*(14+48*t)+1 by ring, step_odd,
    show 3*(14+48*t)+2 = 2*(2*(11+36*t)) by ring, step_even, step_even,
    show 11+36*t = 2*(5+18*t)+1 by ring, step_odd,
    show 3*(5+18*t)+2 = 2*(8+27*t)+1 by ring, step_odd]
  ring

theorem seven_nine (t : ℕ) : shortcutStep^[7] (341+1152*t) = 8+27*t := by
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (341+1152*t))))))) = 8+27*t
  rw [show 341+1152*t = 2*(170+576*t)+1 by ring, step_odd,
    show 3*(170+576*t)+2 = 2*(2*(2*(2*(2*(2*(8+27*t)))))) by ring,
    step_even, step_even, step_even, step_even, step_even, step_even]

/-- The two odd runs: with `1+3t = 2^k w` and `Y = 3^(k+2) w`,
`T^(k+7) (38+128t) = 3Y−1` and `T^(k+7) (341+1152t) = Y−1`. -/
theorem clock_values (k w t : ℕ) (hw : w % 2 = 1) (ht : 1+3*t = 2^k*w) :
    shortcutStep^[k+7] (38+128*t) = 3*(3^(k+2)*w) - 1 ∧
    shortcutStep^[k+7] (341+1152*t) = 3^(k+2)*w - 1 := by
  have e1 : 2^k*(27*w) = 27*(2^k*w) := by ring
  have e2 : 2^k*(9*w) = 9*(2^k*w) := by ring
  have h1 : 26+81*t = 2^k*(27*w) - 1 := by omega
  have h2 : 8+27*t = 2^k*(9*w) - 1 := by omega
  constructor
  · rw [iterate_add_apply, seven_y, h1, odd_run k (27*w) (by omega)]
    congr 1
    ring
  · rw [iterate_add_apply, seven_nine, h2, odd_run k (9*w) (by omega)]
    congr 1
    ring

/-- `merge_tail` with the common value: if `Y % 4 = 3` then
`T^2 (Y−1) = T^2 (3Y−1)` and `4·T^2 (3Y−1) + 1 = 3Y`. -/
theorem merge_value (Y : ℕ) (hY : Y % 4 = 3) :
    shortcutStep^[2] (Y - 1) = shortcutStep^[2] (3*Y - 1) ∧
    4 * shortcutStep^[2] (3*Y - 1) + 1 = 3*Y := by
  refine ⟨merge_tail Y hY, ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, Y = 4*a+3 := ⟨Y/4, by omega⟩
  rw [show 3*(4*a+3)-1 = 2*(2*(3*a+2)) by omega]
  change 4 * shortcutStep (shortcutStep _) + 1 = _
  rw [step_even, step_even]
  ring

theorem three_pow_mod (j : ℕ) : 3^j % 4 = if j % 2 = 0 then 1 else 3 := by
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · rw [if_pos (by omega), pow_mul, Nat.pow_mod]
    norm_num
  · rw [if_neg (by omega), pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num

/-- Reduction of the hypotheses: `3y+14 = 2^N w` with `N ≥ 7` gives `N = k+7`,
`y = 38+128t`, `9y−1 = 341+1152t` and `1+3t = 2^k w`. -/
theorem shape (N w y : ℕ) (hN : 7 ≤ N) (hy : 3 * y + 14 = 2 ^ N * w) :
    ∃ k t, N = k+7 ∧ y = 38+128*t ∧ 9*y - 1 = 341+1152*t ∧ 1+3*t = 2^k*w := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k+7 := ⟨N-7, by omega⟩
  have e : 2^(k+7)*w = 128*(2^k*w) := by ring
  rw [e] at hy
  refine ⟨k, (2^k*w-1)/3, rfl, ?_, ?_, ?_⟩ <;> generalize 2^k*w = P at hy ⊢ <;> omega

/-- `Y mod 4` in the two cases, `Y = 3^(k+2) w`. -/
theorem Y_mod (k w : ℕ) :
    (w % 4 = (if (k+7) % 2 = 0 then 1 else 3) → (3^(k+2)*w) % 4 = 3) ∧
    (w % 4 = (if (k+7) % 2 = 0 then 3 else 1) → (3^(k+2)*w) % 4 = 1) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h3 : 3^(2*m+2) % 4 = 1 := by rw [three_pow_mod, if_pos (by omega)]
    constructor <;> intro h4 <;> rw [Nat.mul_mod, h3] <;> split_ifs at h4 <;> omega
  · have h3 : 3^(2*m+1+2) % 4 = 3 := by rw [three_pow_mod, if_neg (by omega)]
    constructor <;> intro h4 <;> rw [Nat.mul_mod, h3] <;> split_ifs at h4 <;> omega

/-- **(a)** The merge half of the node 87/97 dichotomy. -/
theorem dichotomy_merge (N w y : ℕ) (hN : 7 ≤ N) (hw : w % 2 = 1)
    (hy : 3 * y + 14 = 2 ^ N * w) (h4 : w % 4 = (if N % 2 = 0 then 1 else 3)) :
    shortcutStep^[N+2] y = shortcutStep^[N+2] (9 * y - 1) ∧
      4 * shortcutStep^[N+2] y + 1 = 3 ^ (N - 4) * w := by
  obtain ⟨k, t, rfl, rfl, h9, ht⟩ := shape N w y hN hy
  obtain ⟨hA, hB⟩ := clock_values k w t hw ht
  obtain ⟨m1, m2⟩ := merge_value _ ((Y_mod k w).1 h4)
  rw [h9, show k+7+2 = 2+(k+7) by omega, iterate_add_apply shortcutStep 2 (k+7),
    iterate_add_apply shortcutStep 2 (k+7), hA, hB, show k+7-4 = k+3 by omega]
  refine ⟨m1.symm, ?_⟩
  rw [m2]
  ring

/-- **(b)** The split half: the pair lands on the tower pair `(x, 9x+2)` at the clock. -/
theorem dichotomy_split (N w y : ℕ) (hN : 7 ≤ N) (hw : w % 2 = 1)
    (hy : 3 * y + 14 = 2 ^ N * w) (h4 : w % 4 = (if N % 2 = 0 then 3 else 1)) :
    ∃ x, 4 * x + 1 = 3 ^ (N - 5) * w ∧ shortcutStep^[N+2] (9 * y - 1) = x ∧
      shortcutStep^[N+2] y = 9 * x + 2 := by
  obtain ⟨k, t, rfl, rfl, h9, ht⟩ := shape N w y hN hy
  obtain ⟨hA, hB⟩ := clock_values k w t hw ht
  have hY := (Y_mod k w).2 h4
  obtain ⟨s1, s2⟩ := split_tail _ hY
  refine ⟨(3^(k+2)*w - 1)/4, ?_, ?_, ?_⟩
  · rw [show k+7-5 = k+2 by omega]
    generalize 3^(k+2)*w = Y at hY ⊢
    omega
  · rw [h9, show k+7+2 = 2+(k+7) by omega, iterate_add_apply shortcutStep 2 (k+7), hB, s1]
  · rw [show k+7+2 = 2+(k+7) by omega, iterate_add_apply shortcutStep 2 (k+7), hA, s2]

/-- **The node 87/97 dichotomy** (both halves). -/
theorem node87_97_dichotomy (N w y : ℕ) (hN : 7 ≤ N) (hw : w % 2 = 1)
    (hy : 3 * y + 14 = 2 ^ N * w) :
    (w % 4 = (if N % 2 = 0 then 1 else 3) →
        shortcutStep^[N+2] y = shortcutStep^[N+2] (9 * y - 1) ∧
          4 * shortcutStep^[N+2] y + 1 = 3 ^ (N - 4) * w) ∧
    (w % 4 = (if N % 2 = 0 then 3 else 1) →
        ∃ x, 4 * x + 1 = 3 ^ (N - 5) * w ∧ shortcutStep^[N+2] (9 * y - 1) = x ∧
          shortcutStep^[N+2] y = 9 * x + 2) :=
  ⟨dichotomy_merge N w y hN hw hy, dichotomy_split N w y hN hw hy⟩

theorem two_B (h : ℕ) : shortcutStep^[2] (82+288*h) = 62+216*h := by
  change shortcutStep (shortcutStep (82+288*h)) = _
  rw [show 82+288*h = 2*(41+144*h) by ring, step_even,
    show 41+144*h = 2*(20+72*h)+1 by ring, step_odd]
  ring

theorem five_8B (h : ℕ) : shortcutStep^[5] (658+2304*h) = 557+1944*h := by
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (658+2304*h))))) = _
  rw [show 658+2304*h = 2*(329+1152*h) by ring, step_even,
    show 329+1152*h = 2*(164+576*h)+1 by ring, step_odd,
    show 3*(164+576*h)+2 = 2*(247+864*h) by ring, step_even,
    show 247+864*h = 2*(123+432*h)+1 by ring, step_odd,
    show 3*(123+432*h)+2 = 2*(185+648*h)+1 by ring, step_odd]
  ring

/-- **Caller form of half (a)**: on the node cell `B % 288 = 82` with `9B+62 = 2^M w`,
`M ≥ 9`, `w` odd and the case-(a) congruence, `T^(M+2) B = T^(M+5) (8B+2)`. -/
theorem caller_merge (B M w : ℕ) (hB : B % 288 = 82) (hw : w % 2 = 1) (hM : 9 ≤ M)
    (hBM : 9 * B + 62 = 2 ^ M * w) (h4 : w % 4 = (if M % 2 = 0 then 1 else 3)) :
    shortcutStep^[M+2] B = shortcutStep^[M+5] (8 * B + 2) := by
  obtain ⟨h, rfl⟩ : ∃ h, B = 82+288*h := ⟨B/288, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, M = N+2 := ⟨M-2, by omega⟩
  have hy : 3*(62+216*h)+14 = 2^N*w := by
    have e : 2^(N+2)*w = 4*(2^N*w) := by ring
    rw [e] at hBM
    generalize 2^N*w = P at hBM ⊢
    omega
  have h4' : w % 4 = (if N % 2 = 0 then 1 else 3) := by
    have e : (N+2) % 2 = N % 2 := by omega
    rwa [e] at h4
  obtain ⟨m, -⟩ := dichotomy_merge N w _ (by omega) hw hy h4'
  rw [show 9*(62+216*h)-1 = 557+1944*h by omega] at m
  rw [iterate_add_apply shortcutStep (N+2) 2, two_B, show 8*(82+288*h)+2 = 658+2304*h by ring,
    iterate_add_apply shortcutStep (N+2) 5, five_8B]
  exact m

theorem five_c (h : ℕ) : shortcutStep^[5] (55+192*h) = 47+162*h := by
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (55+192*h))))) = _
  rw [show 55+192*h = 2*(27+96*h)+1 by ring, step_odd,
    show 3*(27+96*h)+2 = 2*(41+144*h)+1 by ring, step_odd,
    show 3*(41+144*h)+2 = 2*(62+216*h)+1 by ring, step_odd,
    show 3*(62+216*h)+2 = 2*(2*(47+162*h)) by ring, step_even, step_even]

theorem two_y (h : ℕ) : shortcutStep^[2] (62+216*h) = 47+162*h := by
  change shortcutStep (shortcutStep (62+216*h)) = _
  rw [show 62+216*h = 2*(31+108*h) by ring, step_even,
    show 31+108*h = 2*(15+54*h)+1 by ring, step_odd]
  ring

theorem three_9c (h : ℕ) : shortcutStep^[3] (494+1728*h) = 557+1944*h := by
  change shortcutStep (shortcutStep (shortcutStep (494+1728*h))) = _
  rw [show 494+1728*h = 2*(247+864*h) by ring, step_even,
    show 247+864*h = 2*(123+432*h)+1 by ring, step_odd,
    show 3*(123+432*h)+2 = 2*(185+648*h)+1 by ring, step_odd]
  ring

/-- The `c`-side identities: for `c = 55+192h` and `y = T^2 (82+288h)`,
`T^5 c = T^2 y` and `T^3 (9c−1) = 9y−1`. -/
theorem node_c_identities (h : ℕ) :
    shortcutStep^[5] (55+192*h) = shortcutStep^[2] (shortcutStep^[2] (82+288*h)) ∧
      shortcutStep^[3] (9*(55+192*h) - 1) = 9 * shortcutStep^[2] (82+288*h) - 1 := by
  rw [two_B, two_y, five_c, show 9*(55+192*h)-1 = 494+1728*h by omega, three_9c]
  exact ⟨rfl, by omega⟩

end CollatzConjecture.Node8797Dichotomy
