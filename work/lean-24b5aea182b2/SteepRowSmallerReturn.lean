import Mathlib
import Collatz.Community.Ledger.SteepRowPaper

/-!
# The maximum-slope same-source smaller return at every large lap count

Part lean-24b5aea182b2 (task by @kelvinleung). On the steepest paper row
(`SteepRowPaper.steepFirst`, `.steepSecond`), source `n = 1661904667 + 1289945088 t`, lower parent
`C = 478628544394 + 371504185344 t`, upper parent `B = 326743752981898 + 253613523861504 t`.
With `Y = 13476627791 + 3^21 t`: `T^32 B = Y`, `T^21 C = T^16 n = 9Y - 1`.

For every `m ≥ 160` we choose (CRT) `3^(6+2m) u ≡ 15 mod 16`, `0 < u < 16·3^21`, with
`2^(11+3m) u = 13476627811 + 3^21 t`, i.e. `Y = 2^(11+3m) u - 20`. Then
* `T^(47+3m) B = T^(36+3m) C` and `T^(46+3m) B ≠ T^(35+3m) C` (`meet`, `no_meet_before`);
* the source `n` survives the full bit-length test `drops n (Nat.size n) n = false` (`live`);
* hence for every shortcut-invariant `P`, `Q P B ↔ Q P C`, and on the paper table the
  original Below of `B` settles `Q P B` (`steep_settled`).
No claim about other `t`.
-/

namespace CollatzConjecture.SteepRowSmallerReturn
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
open SteepRowPaper

theorem stp {x y : ℕ} (h : (x % 2 = 0 ∧ 2 * y = x) ∨ (x % 2 = 1 ∧ 2 * y = 3 * x + 1)) :
    shortcutStep x = y := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have e : Even x := Nat.even_iff.mpr h0
    simp only [shortcutStep, e, ite_true]; omega
  · have e : ¬Even x := by rw [Nat.even_iff]; omega
    simp only [shortcutStep, e, ite_false]; omega

/-! ## Affine runs: `T^k (a + b t)` for a parity word fixed on the whole ray -/

def affRun : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a, b)
  | k + 1, a, b => if a % 2 = 0 then affRun k (a / 2) (b / 2) else affRun k ((3 * a + 1) / 2) (3 * b / 2)

def affOk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, a, b => b % 2 == 0 &&
      (if a % 2 = 0 then affOk k (a / 2) (b / 2) else affOk k ((3 * a + 1) / 2) (3 * b / 2))

theorem chain : ∀ k a b, affOk k a b = true → ∀ t,
    shortcutStep^[k] (a + b * t) = (affRun k a b).1 + (affRun k a b).2 * t
  | 0, a, b, _, t => rfl
  | k + 1, a, b, h, t => by
    simp only [affOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hb, h⟩ := h
    obtain ⟨c, rfl⟩ : ∃ c, b = 2 * c := ⟨b / 2, by omega⟩
    have hc : 2 * c / 2 = c := by omega
    have e : 2 * c * t = 2 * (c * t) := by ring
    rw [Function.iterate_succ_apply]
    by_cases ha : a % 2 = 0
    · rw [if_pos ha, hc] at h
      have s : shortcutStep (a + 2 * c * t) = a / 2 + c * t := by
        rw [e]; exact stp (Or.inl ⟨by omega, by omega⟩)
      rw [s, chain k (a / 2) c h t]
      simp only [affRun, if_pos ha, hc]
    · rw [if_neg ha] at h
      have hc3 : 3 * (2 * c) / 2 = 3 * c := by omega
      rw [hc3] at h
      have s : shortcutStep (a + 2 * c * t) = (3 * a + 1) / 2 + 3 * c * t := by
        have e3 : 3 * c * t = 3 * (c * t) := by ring
        rw [e, e3]; exact stp (Or.inr ⟨by omega, by omega⟩)
      rw [s, chain k _ _ h t]
      simp only [affRun, if_neg ha, hc3]

/-- `T^32 B = Y`. -/
theorem cB_32 (t : ℕ) : shortcutStep^[32] (326743752981898 + 253613523861504 * t) =
    13476627791 + 10460353203 * t := chain 32 _ _ rfl t

/-- `T^21 C = 9Y - 1`. -/
theorem cC_21 (t : ℕ) : shortcutStep^[21] (478628544394 + 371504185344 * t) =
    121289650118 + 94143178827 * t := chain 21 _ _ rfl t

/-- The `-20` arm `Y = 2048 W + 2028` after eleven steps. -/
theorem cY_11 (W : ℕ) : shortcutStep^[11] (2028 + 2048 * W) = 724 + 729 * W :=
  chain 11 _ _ rfl W

/-- The `-181` arm `9Y - 1 = 18432 W + 18251` after eleven steps. -/
theorem cZ_11 (W : ℕ) : shortcutStep^[11] (18251 + 18432 * W) = 722 + 729 * W :=
  chain 11 _ _ rfl W

theorem cZ_low (i : ℕ) (hi : i ≤ 11) : affOk i 18251 18432 = true ∧
    253 ≤ (affRun i 18251 18432).1 ∧ 253 ≤ (affRun i 18251 18432).2 := by
  interval_cases i <;> exact ⟨rfl, by decide, by decide⟩

/-! ## Laps -/

theorem lap7_1 (z : ℕ) (hz : 1 ≤ z) : shortcutStep (8 * z - 7) = 12 * z - 10 :=
  stp (Or.inr ⟨by omega, by omega⟩)
theorem lap7_2 (z : ℕ) (hz : 1 ≤ z) : shortcutStep (12 * z - 10) = 6 * z - 5 :=
  stp (Or.inl ⟨by omega, by omega⟩)
theorem lap7_3 (z : ℕ) (hz : 1 ≤ z) : shortcutStep (6 * z - 5) = 9 * z - 7 :=
  stp (Or.inr ⟨by omega, by omega⟩)
theorem lap5_1 (z : ℕ) (hz : 1 ≤ z) : shortcutStep (8 * z - 5) = 12 * z - 7 :=
  stp (Or.inr ⟨by omega, by omega⟩)
theorem lap5_2 (z : ℕ) (hz : 1 ≤ z) : shortcutStep (12 * z - 7) = 18 * z - 10 :=
  stp (Or.inr ⟨by omega, by omega⟩)
theorem lap5_3 (z : ℕ) (hz : 1 ≤ z) : shortcutStep (18 * z - 10) = 9 * z - 5 :=
  stp (Or.inl ⟨by omega, by omega⟩)

theorem lap7 (z : ℕ) (hz : 1 ≤ z) : shortcutStep^[3] (8 * z - 7) = 9 * z - 7 := by
  show shortcutStep (shortcutStep (shortcutStep (8 * z - 7))) = _
  rw [lap7_1 z hz, lap7_2 z hz, lap7_3 z hz]

theorem lap5 (z : ℕ) (hz : 1 ≤ z) : shortcutStep^[3] (8 * z - 5) = 9 * z - 5 := by
  show shortcutStep (shortcutStep (shortcutStep (8 * z - 5))) = _
  rw [lap5_1 z hz, lap5_2 z hz, lap5_3 z hz]

theorem laps7 : ∀ j c : ℕ, 1 ≤ c → shortcutStep^[3 * j] (8 ^ j * c - 7) = 9 ^ j * c - 7
  | 0, c, _ => by simp
  | j + 1, c, hc => by
    have e1 : 8 ^ (j + 1) * c = 8 ^ j * (8 * c) := by ring
    have e2 : 9 ^ j * (8 * c) = 8 * (9 ^ j * c) := by ring
    have e3 : 9 ^ (j + 1) * c = 9 * (9 ^ j * c) := by ring
    have p : 1 ≤ 9 ^ j * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [show 3 * (j + 1) = 3 + 3 * j by ring, Function.iterate_add_apply, e1,
      laps7 j (8 * c) (by omega), e2, lap7 _ p, e3]

theorem laps5 : ∀ j c : ℕ, 1 ≤ c → shortcutStep^[3 * j] (8 ^ j * c - 5) = 9 ^ j * c - 5
  | 0, c, _ => by simp
  | j + 1, c, hc => by
    have e1 : 8 ^ (j + 1) * c = 8 ^ j * (8 * c) := by ring
    have e2 : 9 ^ j * (8 * c) = 8 * (9 ^ j * c) := by ring
    have e3 : 9 ^ (j + 1) * c = 9 * (9 ^ j * c) := by ring
    have p : 1 ≤ 9 ^ j * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [show 3 * (j + 1) = 3 + 3 * j by ring, Function.iterate_add_apply, e1,
      laps5 j (8 * c) (by omega), e2, lap5 _ p, e3]

/-- Inside the `-7` laps no value falls below `3/4` of the start (up to `7`). -/
theorem lapLow : ∀ j c : ℕ, 1 ≤ c → ∀ i, i ≤ 3 * j →
    3 * (8 ^ j * c) ≤ 4 * shortcutStep^[i] (8 ^ j * c - 7) + 28
  | 0, c, _, i, hi => by
    obtain rfl : i = 0 := by omega
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]; omega
  | j + 1, c, hc, i, hi => by
    have e1 : 8 ^ (j + 1) * c = 8 ^ j * (8 * c) := by ring
    rw [e1]
    by_cases h : i ≤ 3 * j
    · exact lapLow j (8 * c) (by omega) i h
    obtain ⟨r, rfl⟩ : ∃ r, i = r + 3 * j := ⟨i - 3 * j, by omega⟩
    have e2 : 9 ^ j * (8 * c) = 8 * (9 ^ j * c) := by ring
    have p : 1 ≤ 9 ^ j * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have g : 8 ^ j * c ≤ 9 ^ j * c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) j)
    have e3 : 8 ^ j * (8 * c) = 8 * (8 ^ j * c) := by ring
    rw [Function.iterate_add_apply, laps7 j (8 * c) (by omega), e2, e3]
    have hr : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr with rfl | rfl | rfl
    · rw [Function.iterate_one, lap7_1 _ p]; omega
    · show 3 * _ ≤ 4 * shortcutStep (shortcutStep (8 * (9 ^ j * c) - 7)) + 28
      rw [lap7_1 _ p, lap7_2 _ p]; omega
    · rw [lap7 _ p]; omega

/-! ## Final four steps -/

theorem fin5_3 (j : ℕ) : shortcutStep^[3] (16 * j + 10) = 6 * j + 4 := by
  show shortcutStep (shortcutStep (shortcutStep (16 * j + 10))) = _
  rw [stp (x := 16 * j + 10) (y := 8 * j + 5) (Or.inl ⟨by omega, by omega⟩),
    stp (x := 8 * j + 5) (y := 12 * j + 8) (Or.inr ⟨by omega, by omega⟩),
    stp (x := 12 * j + 8) (y := 6 * j + 4) (Or.inl ⟨by omega, by omega⟩)]

theorem fin7_3 (j : ℕ) : shortcutStep^[3] (16 * j + 8) = 2 * j + 1 := by
  show shortcutStep (shortcutStep (shortcutStep (16 * j + 8))) = _
  rw [stp (x := 16 * j + 8) (y := 8 * j + 4) (Or.inl ⟨by omega, by omega⟩),
    stp (x := 8 * j + 4) (y := 4 * j + 2) (Or.inl ⟨by omega, by omega⟩),
    stp (x := 4 * j + 2) (y := 2 * j + 1) (Or.inl ⟨by omega, by omega⟩)]

theorem fin5_4 (j : ℕ) : shortcutStep^[4] (16 * j + 10) = 3 * j + 2 := by
  rw [Function.iterate_succ_apply', fin5_3]; exact stp (Or.inl ⟨by omega, by omega⟩)

theorem fin7_4 (j : ℕ) : shortcutStep^[4] (16 * j + 8) = 3 * j + 2 := by
  rw [Function.iterate_succ_apply', fin7_3]; exact stp (Or.inr ⟨by omega, by omega⟩)

/-! ## Arithmetic of the chosen `u` -/

theorem pow_split (m : ℕ) : 2 ^ (11 + 3 * m) = 2048 * 8 ^ m := by
  rw [pow_add, pow_mul, show (2 : ℕ) ^ 3 = 8 by norm_num]; ring

theorem p9 : ∀ m : ℕ, 9 ^ m % 16 = 1 ∨ 9 ^ m % 16 = 9
  | 0 => by norm_num
  | m + 1 => by
    rw [pow_succ]
    rcases p9 m with h | h <;> omega

theorem x_mod (m : ℕ) : 9 ^ m * 729 % 16 = 1 ∨ 9 ^ m * 729 % 16 = 9 := by
  rcases p9 m with h | h <;> omega

theorem q_mod (m u : ℕ) (hu : u % 16 = 15 * (9 ^ m * 729) % 16) :
    (9 ^ m * (729 * u)) % 16 = 15 := by
  rw [show 9 ^ m * (729 * u) = 9 ^ m * 729 * u by ring, Nat.mul_mod]
  rcases x_mod m with h | h <;> rw [h, hu] <;> omega

theorem big_ratio (m : ℕ) (hm : 160 ≤ m) : 2 ^ 22 * 8 ^ m ≤ 9 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 160 := ⟨m - 160, by omega⟩
  have h0 : 2 ^ 22 * 8 ^ 160 ≤ 9 ^ 160 := by norm_num
  have h1 : 8 ^ k ≤ 9 ^ k := Nat.pow_le_pow_left (by norm_num) k
  calc 2 ^ 22 * 8 ^ (k + 160) = 8 ^ k * (2 ^ 22 * 8 ^ 160) := by ring
    _ ≤ 9 ^ k * 9 ^ 160 := Nat.mul_le_mul h1 h0
    _ = 9 ^ (k + 160) := by ring

/-- `n` in terms of `W` (with `Y = 2048 W + 2028`). -/
theorem n_le (t W : ℕ) (h : 2048 * W + 2028 = 13476627791 + 10460353203 * t) :
    1661904667 + 1289945088 * t ≤ 253 * W + 253 := by omega

theorem n16 (t W : ℕ) (h : 2048 * W + 2028 = 13476627791 + 10460353203 * t) :
    3122216 + 4782969 * (25358 + 19683 * t) = 18251 + 18432 * W := by omega

theorem n_tail (n W : ℕ) (hn : n ≤ 253 * W + 253) (i : ℕ) (hi : i ≤ 11) :
    n ≤ shortcutStep^[i] (18251 + 18432 * W) := by
  obtain ⟨h1, h2, h3⟩ := cZ_low i hi
  rw [chain i _ _ h1 W]
  have := Nat.mul_le_mul_right W h3
  omega

theorem lap_region (n W m u k : ℕ) (hn : n ≤ 253 * W + 253) (hV : 8 ^ m * u = W + 1)
    (hu : 1 ≤ u) (c3 : k ≤ 3 * m) :
    n ≤ shortcutStep^[k] (8 ^ m * (729 * u) - 7) := by
  have h1 := lapLow m (729 * u) (by omega) k c3
  have h2 : 8 ^ m * (729 * u) = 729 * (8 ^ m * u) := by ring
  rw [hV] at h2
  omega

theorem tail_region (n m u r : ℕ) (hm : 160 ≤ m) (hu : 1 ≤ u) (hn : n ≤ 253 * (8 ^ m * u))
    (hr : r ≤ 22) : n ≤ shortcutStep^[r] (9 ^ m * (729 * u) - 7) := by
  have hl := SteepRowSurvival.half_le r (9 ^ m * (729 * u) - 7)
  have h2r : 2 ^ r ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) hr
  have br := big_ratio m hm
  have hq : 2 ^ 22 * n + 7 ≤ 9 ^ m * (729 * u) := by
    have a1 : 2 ^ 22 * n ≤ 2 ^ 22 * (253 * (8 ^ m * u)) := Nat.mul_le_mul_left _ hn
    have a2 : 2 ^ 22 * (253 * (8 ^ m * u)) = 253 * u * (2 ^ 22 * 8 ^ m) := by ring
    have a3 : 253 * u * (2 ^ 22 * 8 ^ m) ≤ 253 * u * 9 ^ m := Nat.mul_le_mul_left _ br
    have a4 : 9 ^ m * (729 * u) = 253 * u * 9 ^ m + 476 * (u * 9 ^ m) := by ring
    have a5 : 1 ≤ u * 9 ^ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  generalize shortcutStep^[r] (9 ^ m * (729 * u) - 7) = z at hl ⊢
  by_contra hc
  have hz : z + 1 ≤ n := by omega
  have h3 : 2 ^ r * z ≤ 2 ^ 22 * z := Nat.mul_le_mul_right _ h2r
  have h4 : 2 ^ 22 * (z + 1) ≤ 2 ^ 22 * n := Nat.mul_le_mul_left _ hz
  omega

/-! ## Liveness of the source to full `Nat.size` -/

theorem live (m u t W : ℕ) (hm : 160 ≤ m) (hu : 1 ≤ u) (hu2 : u < 2 ^ 38)
    (hV : 8 ^ m * u = W + 1) (hY : 2048 * W + 2028 = 13476627791 + 10460353203 * t) :
    drops (1661904667 + 1289945088 * t) (Nat.size (1661904667 + 1289945088 * t))
      (1661904667 + 1289945088 * t) = false := by
  have hn := n_le t W hY
  have h16 := n16 t W hY
  generalize hN : 1661904667 + 1289945088 * t = n at hn ⊢
  have hw : n = 42779 + 65536 * (25358 + 19683 * t) := by rw [← hN]; ring
  -- size bound
  have p8 : 1 ≤ 8 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have hsz : Nat.size n ≤ 3 * m + 49 := by
    rw [Nat.size_le]
    have hu3 : u < 274877906944 := by
      have : (2 : ℕ) ^ 38 = 274877906944 := by norm_num
      omega
    have l1 : 8 ^ m * u < 8 ^ m * 274877906944 := Nat.mul_lt_mul_of_pos_left hu3 (by omega)
    have e : 2 ^ (3 * m + 49) = 2048 * (8 ^ m * 274877906944) := by
      rw [pow_add, pow_mul, show (2 : ℕ) ^ 3 = 8 by norm_num]; ring
    obtain ⟨A, hA⟩ : ∃ A, 8 ^ m * 274877906944 = A := ⟨_, rfl⟩
    rw [hA] at l1 e
    have l2 : n < 2048 * A := by
      clear hY h16 hN hw e hA
      omega
    exact lt_of_lt_of_eq l2 e.symm
  cases hd : drops n (Nat.size n) n with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨j, hj, -, lt⟩ := (OneFamilySparseNeverDrops.drops_iff _ _ _).mp hd
    revert lt
    rw [imp_false, not_lt]
    by_cases c1 : j ≤ 16
    · rw [hw]; exact SteepRowSurvival.prefix_ge _ j c1
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 16 := ⟨j - 16, by omega⟩
    rw [hw, Function.iterate_add_apply, SteepRowSurvival.pre_16, h16, ← hw]
    by_cases c2 : i ≤ 11
    · exact n_tail n W hn i c2
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 11 := ⟨i - 11, by omega⟩
    rw [Function.iterate_add_apply, cZ_11]
    have e7 : 722 + 729 * W = 8 ^ m * (729 * u) - 7 := by
      have : 8 ^ m * (729 * u) = 729 * (8 ^ m * u) := by ring
      rw [this, hV]; omega
    rw [e7]
    clear hY h16 hN hw hd
    by_cases c3 : k ≤ 3 * m
    · exact lap_region n W m u k hn hV hu c3
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 * m := ⟨k - 3 * m, by omega⟩
    rw [Function.iterate_add_apply, laps7 m (729 * u) (by omega)]
    exact tail_region n m u r hm hu (by rw [hV]; omega) (by omega)

/-! ## The first meeting of the two parents -/

theorem meet_core (m u W : ℕ) (hq : (9 ^ m * (729 * u)) % 16 = 15) (hV : 8 ^ m * u = W + 1) :
    shortcutStep^[14 + 3 * m] (2028 + 2048 * W) = 6 * (9 ^ m * (729 * u) / 16) + 4 ∧
    shortcutStep^[14 + 3 * m] (18251 + 18432 * W) = 2 * (9 ^ m * (729 * u) / 16) + 1 ∧
    shortcutStep^[15 + 3 * m] (2028 + 2048 * W) = 3 * (9 ^ m * (729 * u) / 16) + 2 ∧
    shortcutStep^[15 + 3 * m] (18251 + 18432 * W) = 3 * (9 ^ m * (729 * u) / 16) + 2 := by
  have hu1 : 1 ≤ 729 * u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h; simp at hq
    · omega
  have e5 : 724 + 729 * W = 8 ^ m * (729 * u) - 5 := by
    have : 8 ^ m * (729 * u) = 729 * (8 ^ m * u) := by ring
    rw [this, hV]; omega
  have e7 : 722 + 729 * W = 8 ^ m * (729 * u) - 7 := by
    have : 8 ^ m * (729 * u) = 729 * (8 ^ m * u) := by ring
    rw [this, hV]; omega
  generalize hj : 9 ^ m * (729 * u) / 16 = j
  have hqj : 9 ^ m * (729 * u) = 16 * j + 15 := by omega
  have A5 : shortcutStep^[11 + 3 * m] (2028 + 2048 * W) = 16 * j + 10 := by
    rw [show 11 + 3 * m = 3 * m + 11 by ring, Function.iterate_add_apply, cY_11, e5,
      laps5 m _ hu1, hqj]
    omega
  have A7 : shortcutStep^[11 + 3 * m] (18251 + 18432 * W) = 16 * j + 8 := by
    rw [show 11 + 3 * m = 3 * m + 11 by ring, Function.iterate_add_apply, cZ_11, e7,
      laps7 m _ hu1, hqj]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 14 + 3 * m = 3 + (11 + 3 * m) by ring, Function.iterate_add_apply, A5, fin5_3]
  · rw [show 14 + 3 * m = 3 + (11 + 3 * m) by ring, Function.iterate_add_apply, A7, fin7_3]
  · rw [show 15 + 3 * m = 4 + (11 + 3 * m) by ring, Function.iterate_add_apply, A5, fin5_4]
  · rw [show 15 + 3 * m = 4 + (11 + 3 * m) by ring, Function.iterate_add_apply, A7, fin7_4]

theorem B_to_Y (t W : ℕ) (h : 2048 * W + 2028 = 13476627791 + 10460353203 * t) :
    shortcutStep^[32] (326743752981898 + 253613523861504 * t) = 2028 + 2048 * W := by
  rw [cB_32]; omega

theorem C_to_Z (t W : ℕ) (h : 2048 * W + 2028 = 13476627791 + 10460353203 * t) :
    shortcutStep^[21] (478628544394 + 371504185344 * t) = 18251 + 18432 * W := by
  rw [cC_21]; omega

theorem meet (m u t W : ℕ) (hu : (9 ^ m * (729 * u)) % 16 = 15) (hV : 8 ^ m * u = W + 1)
    (hY : 2048 * W + 2028 = 13476627791 + 10460353203 * t) :
    shortcutStep^[47 + 3 * m] (326743752981898 + 253613523861504 * t) =
      shortcutStep^[36 + 3 * m] (478628544394 + 371504185344 * t) := by
  obtain ⟨-, -, h3, h4⟩ := meet_core m u W hu hV
  rw [show 47 + 3 * m = (15 + 3 * m) + 32 by ring, show 36 + 3 * m = (15 + 3 * m) + 21 by ring,
    Function.iterate_add_apply shortcutStep (15 + 3 * m) 32,
    Function.iterate_add_apply shortcutStep (15 + 3 * m) 21, B_to_Y t W hY, C_to_Z t W hY, h3, h4]

theorem no_meet_before (m u t W : ℕ) (hu : (9 ^ m * (729 * u)) % 16 = 15) (hV : 8 ^ m * u = W + 1)
    (hY : 2048 * W + 2028 = 13476627791 + 10460353203 * t) :
    shortcutStep^[46 + 3 * m] (326743752981898 + 253613523861504 * t) ≠
      shortcutStep^[35 + 3 * m] (478628544394 + 371504185344 * t) := by
  obtain ⟨h1, h2, -, -⟩ := meet_core m u W hu hV
  rw [show 46 + 3 * m = (14 + 3 * m) + 32 by ring, show 35 + 3 * m = (14 + 3 * m) + 21 by ring,
    Function.iterate_add_apply shortcutStep (14 + 3 * m) 32,
    Function.iterate_add_apply shortcutStep (14 + 3 * m) 21, B_to_Y t W hY, C_to_Z t W hY, h1, h2]
  omega

/-! ## The CRT choice -/

theorem crt (m : ℕ) (hm : 160 ≤ m) : ∃ u t : ℕ, 0 < u ∧ u < 16 * 3 ^ 21 ∧
    (9 ^ m * (729 * u)) % 16 = 15 ∧
    2 ^ (11 + 3 * m) * u = 13476627811 + 3 ^ 21 * t := by
  have co : Nat.Coprime 16 (3 ^ 21) := Nat.Coprime.pow_right 21 (by norm_num)
  let c := Nat.chineseRemainder co (15 * (9 ^ m * 729)) (13476627811 * 5230176602 ^ (11 + 3 * m))
  have hc1 : (c : ℕ) ≡ 15 * (9 ^ m * 729) [MOD 16] := c.2.1
  have hc2 : (c : ℕ) ≡ 13476627811 * 5230176602 ^ (11 + 3 * m) [MOD 3 ^ 21] := c.2.2
  have hlt : (c : ℕ) < 16 * 3 ^ 21 := Nat.chineseRemainder_lt_mul co _ _ (by norm_num) (by norm_num)
  have hc7 : (c : ℕ) % 16 = 15 * (9 ^ m * 729) % 16 := hc1
  have inv : 2 * 5230176602 ≡ 1 [MOD 3 ^ 21] := by
    unfold Nat.ModEq; norm_num
  have key : 2 ^ (11 + 3 * m) * (c : ℕ) ≡ 13476627811 [MOD 3 ^ 21] := by
    have h1 := hc2.mul_left (2 ^ (11 + 3 * m))
    have h2 : 2 ^ (11 + 3 * m) * (13476627811 * 5230176602 ^ (11 + 3 * m)) =
        13476627811 * (2 * 5230176602) ^ (11 + 3 * m) := by rw [mul_pow]; ring
    rw [h2] at h1
    have h3 := (inv.pow (11 + 3 * m)).mul_left 13476627811
    rw [one_pow, mul_one] at h3
    exact h1.trans h3
  have hpos : 0 < (c : ℕ) := by rcases x_mod m with h | h <;> omega
  have hge : 13476627811 ≤ 2 ^ (11 + 3 * m) * (c : ℕ) := by
    have : 2 ^ 34 ≤ 2 ^ (11 + 3 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ 34 ≤ 2 ^ (11 + 3 * m) * (c : ℕ) := this.trans (Nat.le_mul_of_pos_right _ hpos)
    have : (13476627811 : ℕ) ≤ 2 ^ 34 := by norm_num
    omega
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hge).mp key.symm
  exact ⟨c, t, hpos, hlt, q_mod m c hc7, by omega⟩

/-! ## Main theorem -/

/-- **Realization at every lap count `m ≥ 160`.** There is a `t` on the steepest paper row
whose source is live to full `Nat.size`, whose parents `B > C` first meet with clocks
`(47 + 3m, 36 + 3m)` (not at `(46 + 3m, 35 + 3m)`), and whose upper comparison is settled by
the ORIGINAL paper Below of `B`, via the cheaper same-source sparse parent `C`. -/
theorem realize (m : ℕ) (hm : 160 ≤ m) : ∃ t u : ℕ, 0 < u ∧ u < 16 * 3 ^ 21 ∧
    13476627791 + 3 ^ 21 * t + 20 = 2 ^ (11 + 3 * m) * u ∧
    drops (1661904667 + 1289945088 * t) (Nat.size (1661904667 + 1289945088 * t))
      (1661904667 + 1289945088 * t) = false ∧
    shortcutStep^[47 + 3 * m] (326743752981898 + 253613523861504 * t) =
      shortcutStep^[36 + 3 * m] (478628544394 + 371504185344 * t) ∧
    shortcutStep^[46 + 3 * m] (326743752981898 + 253613523861504 * t) ≠
      shortcutStep^[35 + 3 * m] (478628544394 + 371504185344 * t) := by
  obtain ⟨u, t, hu0, hu1, hu7, ht⟩ := crt m hm
  have p8 : 1 ≤ 8 ^ m * u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨W, hV⟩ : ∃ W, 8 ^ m * u = W + 1 := ⟨8 ^ m * u - 1, by omega⟩
  have h3 : (3 : ℕ) ^ 21 = 10460353203 := by norm_num
  have hY : 2048 * W + 2028 = 13476627791 + 10460353203 * t := by
    have h := ht
    rw [pow_split, h3, mul_assoc, hV] at h; omega
  have hu2 : u < 2 ^ 38 := by
    have h := hu1
    rw [h3] at h; omega
  refine ⟨t, u, hu0, hu1, ?_, live m u t W hm (by omega) hu2 hV hY, meet m u t W hu7 hV hY,
    no_meet_before m u t W hu7 hV hY⟩
  rw [ht]; ring

/-- Pair agreement: for every shortcut-invariant `P`, `Q P B ↔ Q P C` at a meeting `t`. -/
theorem pair_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {t m : ℕ}
    (hm : shortcutStep^[47 + 3 * m] (326743752981898 + 253613523861504 * t) =
      shortcutStep^[36 + 3 * m] (478628544394 + 371504185344 * t)) :
    Q P (326743752981898 + 253613523861504 * t) ↔ Q P (478628544394 + 371504185344 * t) := by
  have lo : P (326743752981898 + 253613523861504 * t) ↔ P (478628544394 + 371504185344 * t) := by
    have a := TriplingResidualFirstPassage.label hp (47 + 3 * m) (326743752981898 + 253613523861504 * t)
    have b := TriplingResidualFirstPassage.label hp (36 + 3 * m) (478628544394 + 371504185344 * t)
    rw [hm] at a
    exact a.trans b.symm
  have e1 : 9 * (478628544394 + 371504185344 * t) - 1 =
      2063321 + 2654208 * (1622953 + 1259712 * t) := by omega
  have e2 : 9 * (326743752981898 + 253613523861504 * t) - 1 =
      1408641497 + 1811939328 * (1622953 + 1259712 * t) := by omega
  have hi : P (9 * (326743752981898 + 253613523861504 * t) - 1) ↔
      P (9 * (478628544394 + 371504185344 * t) - 1) := by
    rw [e1, e2]
    have a := TriplingResidualFirstPassage.label hp 26 (1408641497 + 1811939328 * (1622953 + 1259712 * t))
    have b := TriplingResidualFirstPassage.label hp 15 (2063321 + 2654208 * (1622953 + 1259712 * t))
    rw [SteepRowNormalForm.u2_twentysix] at a
    rw [SteepRowNormalForm.u1_fifteen] at b
    exact a.trans b.symm
  show (P _ ↔ P _) ↔ (P _ ↔ P _)
  rw [lo, hi]

/-- **Settled on the paper table.** For a live source, the ORIGINAL Below of the upper parent
`B` buys `Q P C` at the cheaper sparse parent `C` and so settles `Q P B`, given the meeting. -/
theorem steep_settled {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {t m : ℕ}
    (live : drops (1661904667 + 1289945088 * t) (Nat.size (1661904667 + 1289945088 * t))
      (1661904667 + 1289945088 * t) = false)
    (hm : shortcutStep^[47 + 3 * m] (326743752981898 + 253613523861504 * t) =
      shortcutStep^[36 + 3 * m] (478628544394 + 371504185344 * t))
    (below : TriplingAgreementBelowWith (rank Nat.size paperRequests 196609) P
      (326743752981898 + 253613523861504 * t)) :
    Q P (326743752981898 + 253613523861504 * t) := by
  have hit1 : sparse Nat.size paperRequests (478628544394 + 371504185344 * t) = true :=
    sparse_of_request steepFirst_mem (paper_ray_bounds _ steepFirst_mem).1
      ((paper_ray_bounds _ steepFirst_mem).2 t).2.1 live
  have hit2 : sparse Nat.size paperRequests (326743752981898 + 253613523861504 * t) = true :=
    sparse_of_request steepSecond_mem (paper_ray_bounds _ steepSecond_mem).1
      ((paper_ray_bounds _ steepSecond_mem).2 t).2.1 live
  have qC : Q P (478628544394 + 371504185344 * t) :=
    below _ (by omega) (by omega) (by rw [rank_at_sparse hit1, rank_at_sparse hit2]; omega)
  exact (pair_iff hp hm).mpr qC

/-- **Every lap count `m ≥ 160`**: a literal live source on the steepest row whose upper
comparison is settled through the same-source smaller return. -/
theorem realize_settled (m : ℕ) (hm : 160 ≤ m) : ∃ t : ℕ,
    drops (1661904667 + 1289945088 * t) (Nat.size (1661904667 + 1289945088 * t))
      (1661904667 + 1289945088 * t) = false ∧
    shortcutStep^[47 + 3 * m] (326743752981898 + 253613523861504 * t) =
      shortcutStep^[36 + 3 * m] (478628544394 + 371504185344 * t) ∧
    shortcutStep^[46 + 3 * m] (326743752981898 + 253613523861504 * t) ≠
      shortcutStep^[35 + 3 * m] (478628544394 + 371504185344 * t) ∧
    ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
      TriplingAgreementBelowWith (rank Nat.size paperRequests 196609) P
        (326743752981898 + 253613523861504 * t) →
      Q P (326743752981898 + 253613523861504 * t) := by
  obtain ⟨t, u, -, -, -, hl, hmt, hne⟩ := realize m hm
  exact ⟨t, hl, hmt, hne, fun P hp below => steep_settled hp hl hmt below⟩

#print axioms live
#print axioms meet
#print axioms no_meet_before
#print axioms crt
#print axioms realize
#print axioms pair_iff
#print axioms steep_settled
#print axioms realize_settled

end CollatzConjecture.SteepRowSmallerReturn
