import Collatz.Community.Ledger.GuardedEvenSReturns

/-!
# Zero-centre exits and a compulsory block of successes after the `N = 16` second exit

Formalizes the "compulsory block" section of @erichou's note n-9c72ecec28 (building on n-e9de91fdee)
at the time rank of @anton's n-587ae2061b, with the rank, arms, first-hit counts and numerator bridge of
`GuardedEvenSReturns` (n-400532ac05).

`T` is the shortcut map `shortcutStep`, `S(x) = (x, 9 x + 2)`. For a positive `x` with
`3^11 x + 473632 = 2^M s`, `M ≥ 32`, `s` odd, put `C = ⌈M/2⌉ - 15 = (M + 1)/2 - 15`, `D = M - 17`,
`L = T^M x`, `H = T^M (9 x + 2)` (`setup`: `L = 1 + (M mod 2) + 3^C s`, `H + 1 = 3^D s`, with `C + 11` and
`M - 8` odd steps, `Φ x = 0`). A row `(v, h, d)` is one of `(4,3,1) (6,3,2) (2,4,1) (8,4,0) (10,6,0)
(32,6,-1)`; in Lean the row is stored as `(v, h, dp)` with `dp = d + 1` (`HRow`), and the hypothesis is
`H % 2^h = v`.

* `paired_return`: for even `M`, or odd `M` with `L + 1 = 2^e u`, `u` odd, `P = 3^(e-1) u ≡ 3 mod 4`, the
  input `y = 2^(2(D+d-j)-3) 3^j s`, `j = C - 1`, gives a strict paired return (`PairedReturn`): contacts
  above `2` on both arms, `Φ y = Φ x`, and both arms of `y` use exactly `10 + C` fewer odd steps.
  `paired_rank`: the same arm succeeds at `y` and the first rank coordinate drops by `10 + C`;
  `not_rankMin_of_return` removes these inputs from the rank minimum.
* `block`: for odd `M` at a minimum `μ` of the first rank coordinate (`hmin`, implied by `IsRankMin`,
  see `firstMin_of_rankMin`), every `3^j s`, `j < C`, reaches `1` with at least `μ` odd steps, except at
  least `μ - 1` when `H` succeeds and `j = C - 2`; and for `L + 1 = 2^e u`, `u` odd,
  `P = 3^(e-1) u ≡ 1 mod 4` and the fork point `(P - 1)/4` reaches `1` with at least `μ - 1` odd steps if
  `H` succeeds, at least `μ - e` if `L` succeeds (the fork prices).

Method, uniform in `M`: the `3^11` numerator walks `T^30 X = 1` (11 odd steps) and `T^17 (9 X + 2) = -1`
(9 odd steps), `X = -473632/3^11`, followed by the loops `1, 2` and `-1` (`W_loop`); the affine law of
`GuardedEvenSReturns` for the helpers `2^G Z` (signed start `2` on the `2, 1` cycle) and the six row
mergers; the odd run `T^e (2^e w - 1) = 3^e w - 1`; first-hit transport through contacts (`Tracks`).
-/

namespace CollatzConjecture.ZeroCentreExits
open Function
open CollatzConjecture.GuardedEvenSReturns

/-! ## Generic tools -/

/-- A numerator on a `p`-step loop with `c` odd steps stays there. -/
theorem W_loop (D r : ℤ) (p c : ℕ) (h : W D p r = (r, c)) : ∀ n : ℕ, W D (p * n) r = (r, c * n)
  | 0 => by simp [W_zero]
  | n + 1 => by
    rw [show p * (n + 1) = p + p * n by ring, W_add, h]
    dsimp only
    rw [W_loop D r p c h n]
    congr 1
    all_goals (try dsimp only)
    all_goals ring

/-- The affine law on natural numbers. -/
theorem nrun {t v r c : ℕ} (hW : W ((1 : ℕ) : ℤ) t (v : ℤ) = ((r : ℤ), c)) (m : ℕ) :
    shortcutStep^[t] (v + 2 ^ t * m) = r + 3 ^ c * m ∧ odds t (v + 2 ^ t * m) = c := by
  have hz : ((1 : ℕ) : ℤ) * ((v + 2 ^ t * m : ℕ) : ℤ) = (v : ℤ) + 2 ^ t * (m : ℤ) := by
    push_cast; ring
  obtain ⟨h1, h2⟩ := run_from (D := 1) (by norm_num) hz hW
  refine ⟨?_, h2⟩
  have h3 : ((shortcutStep^[t] (v + 2 ^ t * m) : ℕ) : ℤ) = ((r + 3 ^ c * m : ℕ) : ℤ) := by
    push_cast at h1 ⊢; linear_combination h1
  exact_mod_cast h3

theorem seg (z a b : ℕ) :
    shortcutStep^[a + b] z = shortcutStep^[b] (shortcutStep^[a] z) ∧
      odds (a + b) z = odds a z + odds b (shortcutStep^[a] z) :=
  ⟨by rw [add_comm, iterate_add_apply], odds_add a b z⟩

theorem odds_one (z : ℕ) : odds 1 z = if z % 2 = 1 then 1 else 0 := by
  show (if z % 2 = 1 then 1 else 0) + odds 0 (shortcutStep z) = _
  rw [odds_zero, Nat.add_zero]

theorem odds_two (z : ℕ) :
    odds 2 z = (if z % 2 = 1 then 1 else 0) + (if shortcutStep z % 2 = 1 then 1 else 0) := by
  show (if z % 2 = 1 then 1 else 0) + ((if shortcutStep z % 2 = 1 then 1 else 0) +
    odds 0 (shortcutStep (shortcutStep z))) = _
  rw [odds_zero, Nat.add_zero]

theorem iter_one' (z : ℕ) : shortcutStep^[1] z = shortcutStep z := rfl

theorem iter_two' (z : ℕ) : shortcutStep^[2] z = shortcutStep (shortcutStep z) := rfl

/-- The odd run: `T^e (2^e w - 1) = 3^e w - 1`, all `e` steps odd. -/
theorem odd_run : ∀ (e w : ℕ), 0 < w →
    shortcutStep^[e] (2 ^ e * w - 1) = 3 ^ e * w - 1 ∧ odds e (2 ^ e * w - 1) = e
  | 0, w, _ => by simp [odds_zero]
  | e + 1, w, hw => by
    have hN : 0 < 2 ^ e * w := by positivity
    have e1 : 2 ^ (e + 1) * w = 2 * (2 ^ e * w) := by ring
    have e2 : 2 ^ e * (3 * w) = 3 * (2 ^ e * w) := by ring
    have hs : shortcutStep (2 ^ (e + 1) * w - 1) = 2 ^ e * (3 * w) - 1 := by
      rw [e1, e2]
      generalize 2 ^ e * w = N at hN ⊢
      rw [TowerJumpIsCollatz.ss_odd (2 * N - 1) (by omega)]; omega
    have hodd : (2 ^ (e + 1) * w - 1) % 2 = 1 := by rw [e1]; omega
    obtain ⟨i1, i2⟩ := odd_run e (3 * w) (by omega)
    refine ⟨?_, ?_⟩
    · rw [iterate_succ_apply, hs, i1, show 3 ^ (e + 1) * w = 3 ^ e * (3 * w) by ring]
    · rw [odds_succ, if_pos hodd, hs, i2]; ring

theorem two_adic (n : ℕ) (hn : 0 < n) : ∃ e u, u % 2 = 1 ∧ n = 2 ^ e * u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n % 2 = 1
    · exact ⟨0, n, h, by simp⟩
    · obtain ⟨e, u, hu, he⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨e + 1, u, hu, ?_⟩
      have : n = 2 * (n / 2) := by omega
      rw [this, he, pow_succ]; ring

theorem odd_pow_mul (j s : ℕ) (hs : s % 2 = 1) : 3 ^ j * s % 2 = 1 := by
  have h3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have : Odd (3 ^ j * s) := Nat.odd_mul.mpr ⟨h3.pow, Nat.odd_iff.mpr hs⟩
  exact Nat.odd_iff.mp this

theorem phi_le_one (y : ℕ) : Phi y ≤ 1 := by
  unfold Phi; split_ifs <;> omega

theorem phi_pow (G Z : ℕ) (hG : 6 ≤ G) : Phi (2 ^ G * Z) = 0 := by
  have e : 2 ^ G * Z = 64 * (2 ^ (G - 6) * Z) := by
    rw [← mul_assoc, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add, Nat.add_sub_cancel' hG]
  rw [e]
  exact phi_zero (by omega) (by omega)

theorem phi_four (m Z : ℕ) (hm : 1 ≤ m) (hZ : Z % 2 = 1) : Phi (2 ^ (2 * m) * Z) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e : 2 ^ (2 * (k + 1)) * Z = 4 * (2 ^ (2 * k) * Z) := by ring
  rw [e]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.mul_zero, pow_zero, one_mul]
    exact phi_zero (by omega) (by omega)
  · have e2 : 2 ^ (2 * k) * Z = 4 * (2 ^ (2 * k - 2) * Z) := by
      rw [← mul_assoc, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 2; omega
    rw [e2]
    exact phi_zero (by omega) (by omega)

/-! ## First-hit transport -/

/-- `z` tracks `u` with price `p`: same success, and `p` more odd steps before the first `1`. -/
def Tracks (z u p : ℕ) : Prop := (Hits z ↔ Hits u) ∧ (Hits u → firstOdds z = p + firstOdds u)

theorem Tracks.trans {z u w p q : ℕ} (h1 : Tracks z u p) (h2 : Tracks u w q) : Tracks z w (p + q) :=
  ⟨h1.1.trans h2.1, fun hw => by rw [h1.2 (h2.1.mpr hw), h2.2 hw]; ring⟩

theorem track_refl (z : ℕ) : Tracks z z 0 := ⟨Iff.rfl, fun _ => (zero_add _).symm⟩

theorem track_contact {z c a : ℕ} (h : shortcutStep^[a] z = c) (hc : 2 < c) :
    Tracks z c (odds a z) :=
  ⟨(contact h hc).1, fun hh => ((contact h hc).2 hh).2⟩

/-- Contact with no `1` strictly before the clock (the endpoint itself may be small). -/
theorem track_before {z c a : ℕ} (h : shortcutStep^[a] z = c)
    (before : ∀ k, k < a → shortcutStep^[k] z ≠ 1) : Tracks z c (odds a z) := by
  have later : ∀ m, shortcutStep^[m + a] z = shortcutStep^[m] c := by
    intro m; rw [iterate_add_apply, h]
  have hiff : Hits z ↔ Hits c := by
    constructor
    · rintro ⟨k, hk⟩
      have hka : a ≤ k := by
        by_contra hh
        exact before k (by omega) hk
      refine ⟨k - a, ?_⟩
      rw [← later, Nat.sub_add_cancel hka]
      exact hk
    · rintro ⟨k, hk⟩
      exact ⟨k + a, by rw [later]; exact hk⟩
  refine ⟨hiff, fun hcH => ?_⟩
  have hzH : Hits z := hiff.mpr hcH
  have hf : firstHit z = a + firstHit c := by
    unfold firstHit
    rw [dif_pos (show ∃ k, shortcutStep^[k] z = 1 from hzH),
      dif_pos (show ∃ k, shortcutStep^[k] c = 1 from hcH), Nat.find_eq_iff]
    constructor
    · rw [add_comm, later]
      exact Nat.find_spec (show ∃ k, shortcutStep^[k] c = 1 from hcH)
    · intro n hn hn1
      by_cases hna : n < a
      · exact before n hna hn1
      · have h2 : shortcutStep^[n - a] c = 1 := by
          rw [← later, Nat.sub_add_cancel (by omega)]
          exact hn1
        exact Nat.find_min (show ∃ k, shortcutStep^[k] c = 1 from hcH) (by omega) h2
  unfold firstOdds
  rw [hf, odds_add, h]

theorem track_halve (G Z : ℕ) (hZ : 0 < Z) : Tracks (2 ^ G * Z) Z 0 := by
  obtain ⟨h1, h2⟩ := halve G Z
  have t := track_before h1 (fun k hk => by
    have e : 2 ^ G * Z = 2 ^ k * (2 ^ (G - k) * Z) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk.le]
    rw [e, (halve k _).1]
    have : 2 ≤ 2 ^ (G - k) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (G - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ≤ 2 ^ (G - k) * Z := le_trans this (Nat.le_mul_of_pos_right _ hZ)
    omega)
  rw [h2] at t
  exact t

theorem track_step {n : ℕ} (hn : n ≠ 1) : Tracks n (shortcutStep n) (odds 1 n) :=
  track_before (iter_one' n) (fun k hk => by
    obtain rfl : k = 0 := by omega
    exact hn)

/-! ## The rank and its first coordinate -/

theorem rank0 (y : ℕ) : (rank 0 y).1 = firstOdds y + Phi y := by
  show firstOdds (arm 0 y) + 2 * (0 : Fin 2).val + Phi y = _
  simp [arm_zero]

theorem rank1 (y : ℕ) : (rank 1 y).1 = firstOdds (9 * y + 2) + 2 + Phi y := by
  show firstOdds (arm 1 y) + 2 * (1 : Fin 2).val + Phi y = _
  simp [arm_one]

/-- **Probe.** At a minimum `μ` of the first coordinate, a positive `y` whose arms track `u`, `w`
bounds `μ` whenever `u`, `w` disagree. -/
theorem probe {μ y u w p0 p1 : ℕ}
    (hmin : ∀ y i', 0 < y → ExactlyArm i' y → μ ≤ (rank i' y).1) (hy : 0 < y)
    (h0 : Tracks y u p0) (h1 : Tracks (9 * y + 2) w p1) :
    (Hits u → ¬ Hits w → μ ≤ p0 + firstOdds u + Phi y) ∧
    (Hits w → ¬ Hits u → μ ≤ p1 + firstOdds w + 2 + Phi y) := by
  constructor
  · intro hu hw
    have hex : ExactlyArm 0 y := by
      refine ⟨by rw [arm_zero]; exact h0.1.mpr hu, fun k hk => ?_⟩
      rcases fin2 k with rfl | rfl
      · exact absurd rfl hk
      · rw [arm_one]; exact fun h => hw (h1.1.mp h)
    have := hmin y 0 hy hex
    rw [rank0, h0.2 hu] at this
    exact this
  · intro hw hu
    have hex : ExactlyArm 1 y := by
      refine ⟨by rw [arm_one]; exact h1.1.mpr hw, fun k hk => ?_⟩
      rcases fin2 k with rfl | rfl
      · rw [arm_zero]; exact fun h => hu (h0.1.mp h)
      · exact absurd rfl hk
    have := hmin y 1 hy hex
    rw [rank1, h1.2 hw] at this
    exact this

/-! ## The `3^11` numerator walks -/

theorem W30 : W ((177147 : ℕ) : ℤ) 30 (-473632) = (((177147 : ℕ) : ℤ), 11) := by decide

theorem W31 : W ((177147 : ℕ) : ℤ) 31 (-473632) = (((354294 : ℕ) : ℤ), 12) := by
  have := W_add ((177147 : ℕ) : ℤ) 30 1 (-473632)
  rw [W30, show W ((177147 : ℕ) : ℤ) 1 ((177147 : ℕ) : ℤ) = (((354294 : ℕ) : ℤ), 1) by decide] at this
  exact this

theorem W17 : W ((177147 : ℕ) : ℤ) 17 (-3908394) = (-177147, 9) := by decide

theorem low_even {x s n : ℕ} (heq : 3 ^ 11 * x + 473632 = 2 ^ (30 + 2 * n) * s) :
    shortcutStep^[30 + 2 * n] x = 1 + 3 ^ n * s ∧ odds (30 + 2 * n) x = 11 + n := by
  have hW : W ((177147 : ℕ) : ℤ) (30 + 2 * n) (-473632) = (((177147 : ℕ) : ℤ), 11 + n) := by
    have := W_add ((177147 : ℕ) : ℤ) 30 (2 * n) (-473632)
    rw [W30, W_loop ((177147 : ℕ) : ℤ) ((177147 : ℕ) : ℤ) 2 1 (by decide) n] at this
    simpa using this
  have hz : ((177147 : ℕ) : ℤ) * (x : ℤ) = -473632 + 2 ^ (30 + 2 * n) * (s : ℤ) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) heq
    push_cast at this ⊢; linear_combination this
  obtain ⟨h1, h2⟩ := run_from (D := 177147) (by norm_num) hz hW
  refine ⟨?_, h2⟩
  have h3 : (177147 : ℤ) * ((shortcutStep^[30 + 2 * n] x : ℕ) : ℤ) =
      177147 * ((1 + 3 ^ n * s : ℕ) : ℤ) := by
    push_cast at h1 ⊢; linear_combination h1
  exact_mod_cast mul_left_cancel₀ (by norm_num : (177147 : ℤ) ≠ 0) h3

theorem low_odd {x s n : ℕ} (heq : 3 ^ 11 * x + 473632 = 2 ^ (31 + 2 * n) * s) :
    shortcutStep^[31 + 2 * n] x = 2 + 3 ^ (n + 1) * s ∧ odds (31 + 2 * n) x = 12 + n := by
  have hW : W ((177147 : ℕ) : ℤ) (31 + 2 * n) (-473632) = (((354294 : ℕ) : ℤ), 12 + n) := by
    have := W_add ((177147 : ℕ) : ℤ) 31 (2 * n) (-473632)
    rw [W31, W_loop ((177147 : ℕ) : ℤ) ((354294 : ℕ) : ℤ) 2 1 (by decide) n] at this
    simpa using this
  have hz : ((177147 : ℕ) : ℤ) * (x : ℤ) = -473632 + 2 ^ (31 + 2 * n) * (s : ℤ) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) heq
    push_cast at this ⊢; linear_combination this
  obtain ⟨h1, h2⟩ := run_from (D := 177147) (by norm_num) hz hW
  refine ⟨?_, h2⟩
  have h3 : (177147 : ℤ) * ((shortcutStep^[31 + 2 * n] x : ℕ) : ℤ) =
      177147 * ((2 + 3 ^ (n + 1) * s : ℕ) : ℤ) := by
    push_cast at h1 ⊢; linear_combination h1
  exact_mod_cast mul_left_cancel₀ (by norm_num : (177147 : ℤ) ≠ 0) h3

theorem high_walk {x s m : ℕ} (heq : 3 ^ 11 * x + 473632 = 2 ^ (17 + m) * s) :
    shortcutStep^[17 + m] (9 * x + 2) + 1 = 3 ^ m * s ∧ odds (17 + m) (9 * x + 2) = 9 + m := by
  have hW : W ((177147 : ℕ) : ℤ) (17 + m) (-3908394) = (-177147, 9 + m) := by
    have := W_add ((177147 : ℕ) : ℤ) 17 (1 * m) (-3908394)
    rw [W17, W_loop ((177147 : ℕ) : ℤ) (-177147) 1 1 (by decide) m] at this
    simpa using this
  have hz : ((177147 : ℕ) : ℤ) * ((9 * x + 2 : ℕ) : ℤ) =
      -3908394 + 2 ^ (17 + m) * ((9 * s : ℕ) : ℤ) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) heq
    push_cast at this ⊢; linear_combination 9 * this
  obtain ⟨h1, h2⟩ := run_from (D := 177147) (by norm_num) hz hW
  refine ⟨?_, h2⟩
  have h3 : (177147 : ℤ) * (((shortcutStep^[17 + m] (9 * x + 2) + 1 : ℕ) : ℤ)) =
      177147 * ((3 ^ m * s : ℕ) : ℤ) := by
    push_cast at h1 ⊢
    linear_combination h1
  exact_mod_cast mul_left_cancel₀ (by norm_num : (177147 : ℤ) ≠ 0) h3

theorem phi_aux (x K : ℕ) (h : 177147 * x + 473632 = 64 * K) : x % 64 = 32 := by omega

/-- **Setup.** The `M` labels and their odd counts. -/
theorem setup {x s M : ℕ} (h32 : 32 ≤ M) (heq : 3 ^ 11 * x + 473632 = 2 ^ M * s) :
    shortcutStep^[M] x = 1 + M % 2 + 3 ^ ((M + 1) / 2 - 15) * s ∧
      odds M x = (M + 1) / 2 - 15 + 11 ∧
      shortcutStep^[M] (9 * x + 2) + 1 = 3 ^ (M - 17) * s ∧ odds M (9 * x + 2) = M - 8 ∧
      Phi x = 0 := by
  have hlow : shortcutStep^[M] x = 1 + M % 2 + 3 ^ ((M + 1) / 2 - 15) * s ∧
      odds M x = (M + 1) / 2 - 15 + 11 := by
    rcases Nat.even_or_odd' M with ⟨n, rfl | rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = 15 + k := ⟨n - 15, by omega⟩
      rw [show 2 * (15 + k) = 30 + 2 * k by ring] at heq ⊢
      rw [show (30 + 2 * k + 1) / 2 - 15 = k by omega, show (30 + 2 * k) % 2 = 0 by omega]
      obtain ⟨a1, a2⟩ := low_even heq
      exact ⟨by omega, by omega⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = 15 + k := ⟨n - 15, by omega⟩
      rw [show 2 * (15 + k) + 1 = 31 + 2 * k by ring] at heq ⊢
      rw [show (31 + 2 * k + 1) / 2 - 15 = k + 1 by omega, show (31 + 2 * k) % 2 = 1 by omega]
      obtain ⟨a1, a2⟩ := low_odd heq
      exact ⟨by omega, by omega⟩
  have hhigh : shortcutStep^[M] (9 * x + 2) + 1 = 3 ^ (M - 17) * s ∧
      odds M (9 * x + 2) = M - 8 := by
    obtain ⟨m, rfl⟩ : ∃ m, M = 17 + m := ⟨M - 17, by omega⟩
    obtain ⟨a1, a2⟩ := high_walk heq
    rw [show 17 + m - 17 = m by omega, show 17 + m - 8 = 9 + m by omega]
    exact ⟨a1, a2⟩
  have hphi : Phi x = 0 := by
    have e : 2 ^ M * s = 64 * (2 ^ (M - 6) * s) := by
      rw [← mul_assoc, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add, Nat.add_sub_cancel' (by omega)]
    have h' : 177147 * x + 473632 = 64 * (2 ^ (M - 6) * s) := by
      rw [← e, ← heq]; norm_num
    have := phi_aux x _ h'
    exact phi_zero (by omega) (by omega)
  exact ⟨hlow.1, hlow.2, hhigh.1, hhigh.2, hphi⟩

/-! ## The six rows -/

/-- The rows `(v, h, d)` of n-9c72ecec28, stored as `(v, h, d + 1)`. -/
def HRow (v h dp : ℕ) : Prop :=
  (v = 4 ∧ h = 3 ∧ dp = 2) ∨ (v = 6 ∧ h = 3 ∧ dp = 3) ∨ (v = 2 ∧ h = 4 ∧ dp = 2) ∨
    (v = 8 ∧ h = 4 ∧ dp = 1) ∨ (v = 10 ∧ h = 6 ∧ dp = 1) ∨ (v = 32 ∧ h = 6 ∧ dp = 0)

theorem rA (t : ℕ) : shortcutStep^[3] (4 + 8 * t) = 2 + 3 * t ∧ odds 3 (4 + 8 * t) = 1 := by
  simpa using nrun (t := 3) (v := 4) (r := 2) (c := 1) (by decide) t
theorem rA' (t : ℕ) : shortcutStep^[3] (16 + 8 * t) = 2 + t ∧ odds 3 (16 + 8 * t) = 0 := by
  simpa using nrun (t := 3) (v := 16) (r := 2) (c := 0) (by decide) t
theorem rB (t : ℕ) : shortcutStep^[3] (6 + 8 * t) = 8 + 9 * t ∧ odds 3 (6 + 8 * t) = 2 := by
  simpa using nrun (t := 3) (v := 6) (r := 8) (c := 2) (by decide) t
theorem rB' (t : ℕ) : shortcutStep^[3] (64 + 8 * t) = 8 + t ∧ odds 3 (64 + 8 * t) = 0 := by
  simpa using nrun (t := 3) (v := 64) (r := 8) (c := 0) (by decide) t
theorem rC (t : ℕ) : shortcutStep^[4] (2 + 16 * t) = 2 + 9 * t ∧ odds 4 (2 + 16 * t) = 2 := by
  simpa using nrun (t := 4) (v := 2) (r := 2) (c := 2) (by decide) t
theorem rC' (t : ℕ) : shortcutStep^[4] (10 + 16 * t) = 2 + 3 * t ∧ odds 4 (10 + 16 * t) = 1 := by
  simpa using nrun (t := 4) (v := 10) (r := 2) (c := 1) (by decide) t
theorem rD (t : ℕ) : shortcutStep^[4] (8 + 16 * t) = 2 + 3 * t ∧ odds 4 (8 + 16 * t) = 1 := by
  simpa using nrun (t := 4) (v := 8) (r := 2) (c := 1) (by decide) t
theorem rE (t : ℕ) : shortcutStep^[6] (10 + 64 * t) = 2 + 9 * t ∧ odds 6 (10 + 64 * t) = 2 := by
  simpa using nrun (t := 6) (v := 10) (r := 2) (c := 2) (by decide) t
theorem rE' (t : ℕ) : shortcutStep^[6] (12 + 64 * t) = 2 + 9 * t ∧ odds 6 (12 + 64 * t) = 2 := by
  simpa using nrun (t := 6) (v := 12) (r := 2) (c := 2) (by decide) t
theorem rF (t : ℕ) : shortcutStep^[6] (32 + 64 * t) = 2 + 3 * t ∧ odds 6 (32 + 64 * t) = 1 := by
  simpa using nrun (t := 6) (v := 32) (r := 2) (c := 1) (by decide) t

/-- **Row merger.** `H ≡ v mod 2^h` and `τ = 1 + 3^d (H + 1)` meet after `h` steps above `2`, `H` using
`d` more odd steps. -/
theorem row_merge {v h dp H τ : ℕ} (hrow : HRow v h dp) (hH : H % 2 ^ h = v)
    (hτ : 3 * (τ - 1) = 3 ^ dp * (H + 1)) (hτ1 : 1 ≤ τ) (hbig : 200 ≤ H) :
    ∃ c, 2 < c ∧ shortcutStep^[h] H = c ∧ shortcutStep^[h] τ = c ∧
      odds h H + 1 = odds h τ + dp := by
  rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hH' : H % 8 = 4 := hH
    have hτ' : 3 * (τ - 1) = 9 * (H + 1) := hτ
    obtain ⟨t, rfl⟩ : ∃ t, H = 4 + 8 * t := ⟨H / 8, by omega⟩
    obtain rfl : τ = 16 + 8 * (3 * t) := by omega
    obtain ⟨a1, a2⟩ := rA t
    obtain ⟨b1, b2⟩ := rA' (3 * t)
    exact ⟨2 + 3 * t, by omega, a1, by rw [b1], by omega⟩
  · have hH' : H % 8 = 6 := hH
    have hτ' : 3 * (τ - 1) = 27 * (H + 1) := hτ
    obtain ⟨t, rfl⟩ : ∃ t, H = 6 + 8 * t := ⟨H / 8, by omega⟩
    obtain rfl : τ = 64 + 8 * (9 * t) := by omega
    obtain ⟨a1, a2⟩ := rB t
    obtain ⟨b1, b2⟩ := rB' (9 * t)
    exact ⟨8 + 9 * t, by omega, a1, by rw [b1], by omega⟩
  · have hH' : H % 16 = 2 := hH
    have hτ' : 3 * (τ - 1) = 9 * (H + 1) := hτ
    obtain ⟨t, rfl⟩ : ∃ t, H = 2 + 16 * t := ⟨H / 16, by omega⟩
    obtain rfl : τ = 10 + 16 * (3 * t) := by omega
    obtain ⟨a1, a2⟩ := rC t
    obtain ⟨b1, b2⟩ := rC' (3 * t)
    exact ⟨2 + 9 * t, by omega, a1, by rw [b1]; ring, by omega⟩
  · have hH' : H % 16 = 8 := hH
    have hτ' : 3 * (τ - 1) = 3 * (H + 1) := hτ
    obtain ⟨t, rfl⟩ : ∃ t, H = 8 + 16 * t := ⟨H / 16, by omega⟩
    obtain rfl : τ = 10 + 16 * t := by omega
    obtain ⟨a1, a2⟩ := rD t
    obtain ⟨b1, b2⟩ := rC' t
    exact ⟨2 + 3 * t, by omega, a1, b1, by omega⟩
  · have hH' : H % 64 = 10 := hH
    have hτ' : 3 * (τ - 1) = 3 * (H + 1) := hτ
    obtain ⟨t, rfl⟩ : ∃ t, H = 10 + 64 * t := ⟨H / 64, by omega⟩
    obtain rfl : τ = 12 + 64 * t := by omega
    obtain ⟨a1, a2⟩ := rE t
    obtain ⟨b1, b2⟩ := rE' t
    exact ⟨2 + 9 * t, by omega, a1, b1, by omega⟩
  · have hH' : H % 64 = 32 := hH
    have hτ' : 3 * (τ - 1) = 1 * (H + 1) := hτ
    obtain ⟨u, rfl⟩ : ∃ u, H = 32 + 64 * (3 * u) := ⟨H / 192, by omega⟩
    obtain rfl : τ = 12 + 64 * u := by omega
    obtain ⟨a1, a2⟩ := rF (3 * u)
    obtain ⟨b1, b2⟩ := rE' u
    exact ⟨2 + 9 * u, by omega, by rw [a1]; ring, b1, by omega⟩

/-! ## The helpers `2^G Z` -/

theorem W_two_even (m : ℕ) : W ((1 : ℕ) : ℤ) (2 * m) ((2 : ℕ) : ℤ) = (((2 : ℕ) : ℤ), m) := by
  rw [W_loop ((1 : ℕ) : ℤ) ((2 : ℕ) : ℤ) 2 1 (by decide) m, one_mul]

theorem W_two_odd (g : ℕ) : W ((1 : ℕ) : ℤ) (2 * g + 1) ((2 : ℕ) : ℤ) = (((1 : ℕ) : ℤ), g) := by
  have := W_add ((1 : ℕ) : ℤ) (2 * g) 1 ((2 : ℕ) : ℤ)
  rw [W_two_even, show W ((1 : ℕ) : ℤ) 1 ((2 : ℕ) : ℤ) = (((1 : ℕ) : ℤ), 0) by decide] at this
  exact this

/-- High helper: `9 · 2^(2g+1) Z + 2` reaches `1 + 3^(g+2) Z` with `g` odd steps. -/
theorem hi_helper (g Z : ℕ) :
    shortcutStep^[2 * g + 1] (9 * (2 ^ (2 * g + 1) * Z) + 2) = 1 + 3 ^ (g + 2) * Z ∧
      odds (2 * g + 1) (9 * (2 ^ (2 * g + 1) * Z) + 2) = g := by
  have e : 9 * (2 ^ (2 * g + 1) * Z) + 2 = 2 + 2 ^ (2 * g + 1) * (9 * Z) := by ring
  rw [e]
  obtain ⟨a1, a2⟩ := nrun (W_two_odd g) (9 * Z)
  exact ⟨by rw [a1]; ring, a2⟩

/-- Low helper: `9 · 2^(2m) Z + 2` reaches `2 + 3^(m+2) Z` with `m` odd steps. -/
theorem lo_helper (m Z : ℕ) :
    shortcutStep^[2 * m] (9 * (2 ^ (2 * m) * Z) + 2) = 2 + 3 ^ (m + 2) * Z ∧
      odds (2 * m) (9 * (2 ^ (2 * m) * Z) + 2) = m := by
  have e : 9 * (2 ^ (2 * m) * Z) + 2 = 2 + 2 ^ (2 * m) * (9 * Z) := by ring
  rw [e]
  obtain ⟨a1, a2⟩ := nrun (W_two_even m) (9 * Z)
  exact ⟨by rw [a1]; ring, a2⟩

/-- **High side.** The helper `2^G 3^j s`, `G = 2(D + d - j) - 3`, meets `9 x + 2` above `2`, using
`11 + j` fewer odd steps. -/
theorem high_side {x s M v h dp j G : ℕ} (hrow : HRow v h dp) (h32 : 32 ≤ M)
    (heq : 3 ^ 11 * x + 473632 = 2 ^ M * s) (hH : shortcutStep^[M] (9 * x + 2) % 2 ^ h = v)
    (hj : j + 1 ≤ (M + 1) / 2 - 15) (hG : G = 2 * (M - 17 + dp - 1 - j) - 3) (hs : s % 2 = 1) :
    ∃ c1, 2 < c1 ∧ shortcutStep^[M + h] (9 * x + 2) = c1 ∧
      shortcutStep^[G + h] (9 * (2 ^ G * (3 ^ j * s)) + 2) = c1 ∧
      odds (G + h) (9 * (2 ^ G * (3 ^ j * s)) + 2) + (11 + j) = odds (M + h) (9 * x + 2) := by
  obtain ⟨-, -, hH1, hHo, -⟩ := setup h32 heq
  have hs1 : 1 ≤ s := by omega
  set H := shortcutStep^[M] (9 * x + 2) with hHdef
  have hbig : 200 ≤ H := by
    have : 3 ^ 15 ≤ 3 ^ (M - 17) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 3 ^ 15 ≤ 3 ^ (M - 17) * s := le_trans this (Nat.le_mul_of_pos_right _ hs1)
    have h15 : (3 : ℕ) ^ 15 = 14348907 := by norm_num
    omega
  set τ := 1 + 3 ^ (M - 17 + dp - 1) * s with hτdef
  have hτ : 3 * (τ - 1) = 3 ^ dp * (H + 1) := by
    rw [hH1, hτdef, Nat.add_sub_cancel_left, ← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add]
    congr 2; omega
  obtain ⟨c1, hc1, hHc, hτc, hodd⟩ := row_merge hrow hH hτ (by omega) hbig
  obtain ⟨g, rfl⟩ : ∃ g, G = 2 * g + 1 := ⟨(G - 1) / 2, by omega⟩
  have hgj : g + 2 + j = M - 17 + dp - 1 := by omega
  obtain ⟨y1, y2⟩ := hi_helper g (3 ^ j * s)
  have hyτ : shortcutStep^[2 * g + 1] (9 * (2 ^ (2 * g + 1) * (3 ^ j * s)) + 2) = τ := by
    rw [y1, hτdef, ← mul_assoc, ← pow_add, hgj]
  obtain ⟨sy1, sy2⟩ := seg (9 * (2 ^ (2 * g + 1) * (3 ^ j * s)) + 2) (2 * g + 1) h
  obtain ⟨sx1, sx2⟩ := seg (9 * x + 2) M h
  refine ⟨c1, hc1, by rw [sx1, ← hHdef, hHc], by rw [sy1, hyτ, hτc], ?_⟩
  rw [sy2, sx2, y2, hyτ, ← hHdef, hHo]
  omega

/-! ## Paired returns -/

/-- A strict paired return from `x` to `y` saving `S` odd steps on both arms. -/
def PairedReturn (x y S : ℕ) : Prop :=
  0 < y ∧ Phi y = Phi x ∧ ∃ ax ay bx b2 c0 c1, 2 < c0 ∧ 2 < c1 ∧
    shortcutStep^[ax] x = c0 ∧ shortcutStep^[ay] y = c0 ∧
    shortcutStep^[bx] (9 * x + 2) = c1 ∧ shortcutStep^[b2] (9 * y + 2) = c1 ∧
    odds ay y + S = odds ax x ∧ odds b2 (9 * y + 2) + S = odds bx (9 * x + 2)

/-- A paired return keeps the successful arm and lowers the first rank coordinate by `S`. -/
theorem paired_rank {x y S : ℕ} (hP : PairedReturn x y S) :
    ∀ i, ExactlyArm i x → ExactlyArm i y ∧ (rank i y).1 + S = (rank i x).1 := by
  obtain ⟨_, hPhi, ax, ay, bx, b2, c0, c1, hc0, hc1, h0x, h0y, h1x, h1y, s0, s1⟩ := hP
  have t0x := track_contact h0x hc0
  have t0y := track_contact h0y hc0
  have t1x := track_contact h1x hc1
  have t1y := track_contact h1y hc1
  have hk : ∀ k : Fin 2, Hits (arm k y) ↔ Hits (arm k x) := by
    intro k
    rcases fin2 k with rfl | rfl
    · rw [arm_zero, arm_zero, t0y.1, t0x.1]
    · rw [arm_one, arm_one, t1y.1, t1x.1]
  intro i ⟨hi, hother⟩
  refine ⟨⟨(hk i).mpr hi, fun k hki hyk => hother k hki ((hk k).mp hyk)⟩, ?_⟩
  rcases fin2 i with rfl | rfl
  · rw [arm_zero] at hi
    have hc := t0x.1.mp hi
    rw [rank0, rank0, t0y.2 hc, t0x.2 hc, hPhi]
    omega
  · rw [arm_one] at hi
    have hc := t1x.1.mp hi
    rw [rank1, rank1, t1y.2 hc, t1x.2 hc, hPhi]
    omega

theorem not_min_of_return {x y S μ : ℕ} {i : Fin 2} (hP : PairedReturn x y S) (hS : 0 < S)
    (hi : ExactlyArm i x) (hμ : (rank i x).1 = μ)
    (hmin : ∀ y i', 0 < y → ExactlyArm i' y → μ ≤ (rank i' y).1) : False := by
  obtain ⟨hyi, he⟩ := paired_rank hP i hi
  have := hmin y i hP.1 hyi
  omega

/-- **Consumer.** No rank minimum admits a strict paired return. -/
theorem not_rankMin_of_return {x y S : ℕ} (hP : PairedReturn x y S) (hS : 0 < S) :
    ¬ IsRankMin x := by
  rintro ⟨_, i, hi, hmin⟩
  obtain ⟨hyi, he⟩ := paired_rank hP i hi
  exact hmin y i hP.1 hyi (Or.inl (by omega))

theorem fork3 {P : ℕ} (hP : P % 4 = 3) :
    shortcutStep^[2] (P - 1) = (3 * P - 1) / 4 ∧ odds 2 (P - 1) = 1 ∧
      shortcutStep^[2] (3 * P - 1) = (3 * P - 1) / 4 ∧ odds 2 (3 * P - 1) = 0 := by
  have a1 : shortcutStep (P - 1) = (P - 1) / 2 := TowerJumpIsCollatz.ss_even _ (by omega)
  have a2 : shortcutStep ((P - 1) / 2) = (3 * P - 1) / 4 := by
    rw [TowerJumpIsCollatz.ss_odd ((P - 1) / 2) (by omega)]; omega
  have b1 : shortcutStep (3 * P - 1) = (3 * P - 1) / 2 := TowerJumpIsCollatz.ss_even _ (by omega)
  have b2 : shortcutStep ((3 * P - 1) / 2) = (3 * P - 1) / 4 := by
    rw [TowerJumpIsCollatz.ss_even ((3 * P - 1) / 2) (by omega)]; omega
  refine ⟨by rw [iter_two', a1, a2], ?_, by rw [iter_two', b1, b2], ?_⟩
  · rw [odds_two, a1]; split_ifs <;> omega
  · rw [odds_two, b1]; split_ifs <;> omega

/-- The odd-`M` low pair: `L = 3 Z + 2` and `Z` after `e` odd steps, `L + 1 = 2^e u`. -/
theorem low_odd_run {Z L e u : ℕ} (hL : L = 3 * Z + 2) (hu : u % 2 = 1) (he : L + 1 = 2 ^ e * u)
    (hZ : 3 ≤ Z) (hZo : Z % 2 = 1) :
    1 ≤ e ∧ ∃ w, u = 3 * w ∧ 3 ^ (e - 1) * u = 3 ^ e * w ∧ 4 ≤ 3 ^ e * w ∧
      shortcutStep^[e] Z = 3 ^ e * w - 1 ∧ odds e Z = e ∧
      shortcutStep^[e] L = 3 * (3 ^ e * w) - 1 ∧ odds e L = e := by
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · rw [pow_zero, one_mul] at he; omega
    · exact h
  have h3 : 3 ∣ 2 ^ e * u := ⟨Z + 1, by rw [← he, hL]; ring⟩
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega
  obtain ⟨w, rfl⟩ := h
  have hZw : Z + 1 = 2 ^ e * w := by
    have : 3 * (Z + 1) = 3 * (2 ^ e * w) := by
      rw [show 3 * (Z + 1) = L + 1 by omega, he]; ring
    omega
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · rw [mul_zero] at hZw; omega
    · exact h
  have hPe : 3 ^ (e - 1) * (3 * w) = 3 ^ e * w := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel he1]
  have h2e : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by norm_num) e
  have hP4 : 4 ≤ 3 ^ e * w := by
    have : 2 ^ e * w ≤ 3 ^ e * w := Nat.mul_le_mul_right _ h2e
    omega
  obtain ⟨z1, z2⟩ := odd_run e w hw
  obtain ⟨l1, l2⟩ := odd_run e (3 * w) (by omega)
  have eZ : Z = 2 ^ e * w - 1 := by omega
  have eL : L = 2 ^ e * (3 * w) - 1 := by omega
  refine ⟨he1, w, rfl, hPe, hP4, by rw [eZ, z1], by rw [eZ, z2], ?_, by rw [eL, l2]⟩
  rw [eL, l1, show 3 ^ e * (3 * w) = 3 * (3 ^ e * w) by ring]

theorem three_le_pow_mul {j s : ℕ} (hj : 1 ≤ j) (hs : 1 ≤ s) : 3 ≤ 3 ^ j * s := by
  have : 3 ≤ 3 ^ j := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  exact le_trans this (Nat.le_mul_of_pos_right _ hs)

/-- **Paired return** (even `M`, or odd `M` with `P ≡ 3 mod 4`) at
`y = 2^(2(D+d-j)-3) 3^j s`, `j = C - 1`, saving `10 + C` on both arms. -/
theorem paired_return {x s M v h dp : ℕ} (hrow : HRow v h dp) (hs : s % 2 = 1) (h32 : 32 ≤ M)
    (heq : 3 ^ 11 * x + 473632 = 2 ^ M * s) (hH : shortcutStep^[M] (9 * x + 2) % 2 ^ h = v)
    (hcase : M % 2 = 0 ∨ (M % 2 = 1 ∧ ∃ e u, u % 2 = 1 ∧ shortcutStep^[M] x + 1 = 2 ^ e * u ∧
      3 ^ (e - 1) * u % 4 = 3)) :
    PairedReturn x (2 ^ (2 * (M - 17 + dp - 1 - ((M + 1) / 2 - 15 - 1)) - 3) *
      3 ^ ((M + 1) / 2 - 15 - 1) * s) ((M + 1) / 2 - 15 + 10) := by
  obtain ⟨hL, hLo, -, -, hPx⟩ := setup h32 heq
  obtain ⟨C, hC⟩ : ∃ C, C = (M + 1) / 2 - 15 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = C - 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2 * (M - 17 + dp - 1 - j) - 3 := ⟨_, rfl⟩
  rw [← hC] at hL hLo ⊢
  rw [← hj, ← hG, mul_assoc]
  have hC1 : 1 ≤ C := by omega
  have hG6 : 6 ≤ G := by omega
  have hs1 : 1 ≤ s := by omega
  have hZodd : 3 ^ j * s % 2 = 1 := odd_pow_mul j s hs
  have hZpos : 0 < 3 ^ j * s := Nat.mul_pos (by positivity) hs1
  obtain ⟨c1, hc1, hx1, hy1, hsave1⟩ :=
    high_side (j := j) (G := G) hrow h32 heq hH (by omega) hG hs
  have h3C : 3 ^ C * s = 3 * (3 ^ j * s) := by
    rw [← mul_assoc, ← pow_succ', hj, Nat.sub_add_cancel hC1]
  have hyZ := halve G (3 ^ j * s)
  refine ⟨Nat.mul_pos (by positivity) hZpos, by rw [phi_pow G _ hG6, hPx], ?_⟩
  rcases hcase with hev | ⟨hod, e, u, hu, he, hP3⟩
  · -- even `M`: `L = 3 Z + 1` and `Z` meet at `(3 Z + 1)/2`
    rw [hev, h3C] at hL
    have hZ3 : 3 ≤ 3 ^ j * s := by
      by_contra hlt
      have hZ1 : 3 ^ j * s = 1 := by omega
      have hs1' : s = 1 := by
        have : s ≤ 3 ^ j * s := Nat.le_mul_of_pos_left s (by positivity)
        omega
      have hj0 : j = 0 := by
        by_contra hj0
        have := three_le_pow_mul (j := j) (s := s) (by omega) hs1
        omega
      have hM : M = 32 := by omega
      rw [hM, hs1'] at heq
      norm_num at heq <;> omega
    have hLs : shortcutStep (1 + 0 + 3 * (3 ^ j * s)) = (3 * (3 ^ j * s) + 1) / 2 := by
      rw [TowerJumpIsCollatz.ss_even (1 + 0 + 3 * (3 ^ j * s)) (by omega)]; omega
    have hZs : shortcutStep (3 ^ j * s) = (3 * (3 ^ j * s) + 1) / 2 :=
      TowerJumpIsCollatz.ss_odd _ hZodd
    obtain ⟨sx1, sx2⟩ := seg x M 1
    obtain ⟨sy1, sy2⟩ := seg (2 ^ G * (3 ^ j * s)) G 1
    refine ⟨M + 1, G + 1, M + h, G + h, (3 * (3 ^ j * s) + 1) / 2, c1, by omega, hc1,
      by rw [sx1, hL, iter_one', hLs], by rw [sy1, hyZ.1, iter_one', hZs], hx1, hy1, ?_, ?_⟩
    · rw [sx2, sy2, hyZ.1, hyZ.2, hL, hLo, odds_one, odds_one]
      split_ifs <;> omega
    · omega
  · -- odd `M` with `P ≡ 3 mod 4`
    rw [hod, h3C] at hL
    have hZ3 : 3 ≤ 3 ^ j * s := three_le_pow_mul (by omega) hs1
    obtain ⟨he1, w, rfl, hPe, hP4, z1, z2, l1, l2⟩ :=
      low_odd_run (Z := 3 ^ j * s) (L := shortcutStep^[M] x) (by omega) hu he hZ3 hZodd
    rw [hPe] at hP3
    obtain ⟨f1, f2, f3, f4⟩ := fork3 hP3
    obtain ⟨sx1, sx2⟩ := seg x (M + e) 2
    obtain ⟨sx3, sx4⟩ := seg x M e
    obtain ⟨sy1, sy2⟩ := seg (2 ^ G * (3 ^ j * s)) (G + e) 2
    obtain ⟨sy3, sy4⟩ := seg (2 ^ G * (3 ^ j * s)) G e
    refine ⟨M + e + 2, G + e + 2, M + h, G + h, (3 * (3 ^ e * w) - 1) / 4, c1, by omega, hc1,
      by rw [sx1, sx3, l1, f3], by rw [sy1, sy3, hyZ.1, z1, f1], hx1, hy1, ?_, ?_⟩
    · rw [sx2, sx4, sx3, l1, l2, f4, hLo, sy2, sy4, sy3, hyZ.1, hyZ.2, z1, z2, f2]
      omega
    · omega

/-! ## The compulsory block (odd `M`) -/

/-- The fork pair at the top `j = C - 1` for `P ≡ 1 mod 4`, `q = (P - 1)/4`. -/
theorem fork1_tracks {Z L e P : ℕ} (hP : P % 4 = 1) (hP9 : 9 ≤ P)
    (z1 : shortcutStep^[e] Z = P - 1) (z2 : odds e Z = e)
    (l1 : shortcutStep^[e] L = 3 * P - 1) (l2 : odds e L = e) :
    Tracks Z ((P - 1) / 4) e ∧ Tracks L (9 * ((P - 1) / 4) + 2) (e + 1) := by
  have a1 : shortcutStep (P - 1) = (P - 1) / 2 := TowerJumpIsCollatz.ss_even _ (by omega)
  have a2 : shortcutStep ((P - 1) / 2) = (P - 1) / 4 := by
    rw [TowerJumpIsCollatz.ss_even ((P - 1) / 2) (by omega)]; omega
  have b1 : shortcutStep (3 * P - 1) = (3 * P - 1) / 2 := TowerJumpIsCollatz.ss_even _ (by omega)
  have b2 : shortcutStep ((3 * P - 1) / 2) = 9 * ((P - 1) / 4) + 2 := by
    rw [TowerJumpIsCollatz.ss_odd ((3 * P - 1) / 2) (by omega)]; omega
  constructor
  · obtain ⟨s1, s2⟩ := seg Z e 1
    have t1 := track_contact (z := Z) (a := e + 1) (c := (P - 1) / 2)
      (by rw [s1, z1, iter_one', a1]) (by omega)
    have t2 := track_step (n := (P - 1) / 2) (by omega)
    rw [a2] at t2
    have t := t1.trans t2
    have hp : odds (e + 1) Z + odds 1 ((P - 1) / 2) = e := by
      rw [s2, z2, z1, odds_one, odds_one]; split_ifs <;> omega
    rw [hp] at t
    exact t
  · obtain ⟨s1, s2⟩ := seg L (e + 1) 1
    obtain ⟨s3, s4⟩ := seg L e 1
    have t := track_contact (z := L) (a := e + 1 + 1) (c := 9 * ((P - 1) / 4) + 2)
      (by rw [s1, s3, l1, iter_one', iter_one', b1, b2]) (by omega)
    have hp : odds (e + 1 + 1) L = e + 1 := by
      rw [s2, s4, s3, l1, l2, odds_one, odds_one, iter_one', b1]; split_ifs <;> omega
    rw [hp] at t
    exact t

/-- **Compulsory block.** Odd `M`, a row, and `x` at a minimum `μ` of the first rank coordinate:
every `3^j s`, `j < C`, reaches `1` with at least `μ` odd steps (at least `μ - 1` if `H` succeeds and
`j = C - 2`); for `L + 1 = 2^e u`, `u` odd, `P = 3^(e-1) u ≡ 1 mod 4` and `(P - 1)/4` reaches `1` with at
least `μ - 1` odd steps if `H` succeeds, `μ - e` if `L` succeeds. -/
theorem block {x s M v h dp : ℕ} {i : Fin 2} (hrow : HRow v h dp) (hs : s % 2 = 1)
    (h32 : 32 ≤ M) (heq : 3 ^ 11 * x + 473632 = 2 ^ M * s)
    (hH : shortcutStep^[M] (9 * x + 2) % 2 ^ h = v) (hodd : M % 2 = 1)
    (hi : ExactlyArm i x) (hmin : ∀ y i', 0 < y → ExactlyArm i' y → (rank i x).1 ≤ (rank i' y).1) :
    (∀ j, j < (M + 1) / 2 - 15 → Hits (3 ^ j * s) ∧
      (if i = 1 ∧ j = (M + 1) / 2 - 15 - 2 then (rank i x).1 ≤ firstOdds (3 ^ j * s) + 1
        else (rank i x).1 ≤ firstOdds (3 ^ j * s))) ∧
    ∀ e u, u % 2 = 1 → shortcutStep^[M] x + 1 = 2 ^ e * u →
      3 ^ (e - 1) * u % 4 = 1 ∧ Hits ((3 ^ (e - 1) * u - 1) / 4) ∧
      (i = 1 → (rank i x).1 ≤ firstOdds ((3 ^ (e - 1) * u - 1) / 4) + 1) ∧
      (i = 0 → (rank i x).1 ≤ firstOdds ((3 ^ (e - 1) * u - 1) / 4) + e) := by
  obtain ⟨hL, hLo, -, -, hPx⟩ := setup h32 heq
  obtain ⟨C, hC⟩ : ∃ C, C = (M + 1) / 2 - 15 := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (rank i x).1 := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = shortcutStep^[M] x := ⟨_, rfl⟩
  rw [← hC] at hL hLo ⊢
  rw [← hμ] at hmin ⊢
  rw [← hLdef] at hL ⊢
  rw [hodd] at hL
  have hC2 : 2 ≤ C := by omega
  have hs1 : 1 ≤ s := by omega
  have posZ : ∀ j, 0 < 3 ^ j * s := fun j => Nat.mul_pos (by positivity) hs1
  have hL' : L = 2 + 3 ^ C * s := by omega
  have hL5 : 2 < L := by have := posZ C; omega
  have tx := track_contact (z := x) (a := M) hLdef.symm hL5
  rw [hLo] at tx
  -- the high probe at every `j < C`
  have high : ∀ j, j < C → ∃ c1 pY pX, Tracks (9 * x + 2) c1 pX ∧
      (Hits (3 ^ j * s) → ¬ Hits c1 → μ ≤ firstOdds (3 ^ j * s)) ∧
      (Hits c1 → ¬ Hits (3 ^ j * s) → μ ≤ pY + firstOdds c1 + 2) ∧ pY + (11 + j) = pX := by
    intro j hj
    obtain ⟨G, hG⟩ : ∃ G, G = 2 * (M - 17 + dp - 1 - j) - 3 := ⟨_, rfl⟩
    obtain ⟨c1, hc1, hx1, hy1, hsave⟩ :=
      high_side (j := j) (G := G) hrow h32 heq hH (by omega) hG hs
    have hG6 : 6 ≤ G := by omega
    have pr := probe hmin (y := 2 ^ G * (3 ^ j * s)) (Nat.mul_pos (by positivity) (posZ j))
      (track_halve G _ (posZ j)) (track_contact hy1 hc1)
    rw [phi_pow G _ hG6] at pr
    exact ⟨c1, odds (G + h) (9 * (2 ^ G * (3 ^ j * s)) + 2), odds (M + h) (9 * x + 2),
      track_contact hx1 hc1, fun a b => by have := pr.1 a b; omega,
      fun a b => by have := pr.2 a b; omega, hsave⟩
  -- the low probe at `j ≤ C - 2`
  have low : ∀ j, j + 2 ≤ C →
      (Hits (3 ^ j * s) → ¬ Hits L → μ ≤ firstOdds (3 ^ j * s) + 1) ∧
      (j + 3 ≤ C → Hits (3 ^ j * s) → ¬ Hits L → μ ≤ firstOdds (3 ^ j * s)) ∧
      (Hits L → ¬ Hits (3 ^ j * s) → μ ≤ C - j + firstOdds L + 1) := by
    intro j hj
    obtain ⟨m, hm⟩ : ∃ m, m = C - j - 2 := ⟨_, rfl⟩
    have hyL : shortcutStep^[2 * m] (9 * (2 ^ (2 * m) * (3 ^ j * s)) + 2) = L := by
      rw [(lo_helper m _).1, hL', ← mul_assoc, ← pow_add, show m + 2 + j = C by omega]
    have pr := probe hmin (y := 2 ^ (2 * m) * (3 ^ j * s)) (Nat.mul_pos (by positivity) (posZ j))
      (track_halve _ _ (posZ j)) (track_contact hyL hL5)
    rw [(lo_helper m _).2] at pr
    have hphi1 := phi_le_one (2 ^ (2 * m) * (3 ^ j * s))
    refine ⟨fun a b => by have := pr.1 a b; omega, fun h3 a b => ?_,
      fun a b => by have := pr.2 a b; omega⟩
    have := pr.1 a b
    rw [phi_four m _ (by omega) (odd_pow_mul j s hs)] at this
    omega
  -- the top `j = C - 1`
  have h3C : L = 3 * (3 ^ (C - 1) * s) + 2 := by
    rw [hL', ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ C)]; ring
  have hZ3 : 3 ≤ 3 ^ (C - 1) * s := three_le_pow_mul (by omega) hs1
  have top : ∀ e u, u % 2 = 1 → L + 1 = 2 ^ e * u →
      1 ≤ e ∧ 3 ^ (e - 1) * u % 4 = 1 ∧ 0 < (3 ^ (e - 1) * u - 1) / 4 ∧
      Tracks (3 ^ (C - 1) * s) ((3 ^ (e - 1) * u - 1) / 4) e ∧
      Tracks L (9 * ((3 ^ (e - 1) * u - 1) / 4) + 2) (e + 1) := by
    intro e u hu he
    obtain ⟨he1, w, rfl, hPe, hP4, z1, z2, l1, l2⟩ :=
      low_odd_run h3C hu he hZ3 (odd_pow_mul _ _ hs)
    rw [hPe]
    have hP3dvd : 3 ^ e * w = 3 * (3 ^ (e - 1) * w) := by rw [← hPe]; ring
    have hPodd : 3 ^ e * w % 2 = 1 := by
      have : 3 ^ (e - 1) * (3 * w) % 2 = 1 := odd_pow_mul _ _ hu
      rwa [hPe] at this
    have hP1 : 3 ^ e * w % 4 = 1 := by
      by_contra hne
      have hP3 : 3 ^ (e - 1) * (3 * w) % 4 = 3 := by rw [hPe]; omega
      have hP := paired_return hrow hs h32 heq hH
        (Or.inr ⟨hodd, e, 3 * w, hu, by rw [← hLdef]; exact he, hP3⟩)
      exact not_min_of_return hP (by omega) hi hμ.symm hmin
    obtain ⟨t1, t2⟩ :=
      fork1_tracks (P := 3 ^ e * w) (Z := 3 ^ (C - 1) * s) (L := L) hP1 (by omega) z1 z2 l1 l2
    exact ⟨he1, hP1, by omega, t1, t2⟩
  obtain ⟨e0, u0, hu0, he0⟩ := two_adic (L + 1) (by omega)
  -- case analysis on the successful arm
  rcases fin2 i with rfl | rfl
  · -- `L` succeeds, `H` fails
    have hLx : Hits L := tx.1.mp (by have := hi.1; rwa [arm_zero] at this)
    have hHx : ¬ Hits (9 * x + 2) := by
      have := hi.2 1 (by decide); rwa [arm_one] at this
    have hμL : μ = C + 11 + firstOdds L := by
      have h1 := rank0 x
      have h2 := tx.2 hLx
      omega
    have hitsZ : ∀ j, j < C → Hits (3 ^ j * s) := by
      intro j hj
      by_contra hZj
      by_cases hjc : j + 2 ≤ C
      · have := (low j hjc).2.2 hLx hZj; omega
      · have hjt : j = C - 1 := by omega
        obtain ⟨_, _, hq, tZ, tL⟩ := top e0 u0 hu0 he0
        have pr := probe hmin hq (track_refl _) (track_refl _)
        have hZf : ¬ Hits (3 ^ (C - 1) * s) := by rw [← hjt]; exact hZj
        have h9 := tL.1.mp hLx
        have h1 := pr.2 h9 (fun hq' => hZf (tZ.1.mpr hq'))
        have h2 := phi_le_one ((3 ^ (e0 - 1) * u0 - 1) / 4)
        have h3 := tL.2 h9
        omega
    have bound : ∀ j, j < C → μ ≤ firstOdds (3 ^ j * s) := by
      intro j hj
      obtain ⟨c1, pY, pX, tX, hA, -, -⟩ := high j hj
      exact hA (hitsZ j hj) (fun hc => hHx (tX.1.mpr hc))
    refine ⟨fun j hj => ⟨hitsZ j hj, ?_⟩, fun e u hu he => ?_⟩
    · split_ifs with hcond
      · exact absurd hcond.1 (by decide)
      · exact bound j hj
    · obtain ⟨he1, hP1, hq, tZ, tL⟩ := top e u hu (by first | exact he | (rw [hLdef]; exact he))
      have hZh : Hits (3 ^ (C - 1) * s) := hitsZ (C - 1) (by omega)
      have hqh := tZ.1.mp hZh
      have hb := bound (C - 1) (by omega)
      have hb2 := tZ.2 hqh
      exact ⟨hP1, hqh, fun h10 => absurd h10 (by decide), fun _ => by omega⟩
  · -- `H` succeeds, `L` fails
    have hHx : Hits (9 * x + 2) := by have := hi.1; rwa [arm_one] at this
    have hLx : ¬ Hits L := by
      have := hi.2 0 (by decide); rw [arm_zero] at this
      exact fun h' => this (tx.1.mpr h')
    have hitsZ : ∀ j, j < C → Hits (3 ^ j * s) := by
      intro j hj
      by_contra hZj
      obtain ⟨c1, pY, pX, tX, -, hB, hsave⟩ := high j hj
      have hc := tX.1.mp hHx
      have h1 := hB hc hZj
      have h2 := rank1 x
      have h3 := tX.2 hc
      omega
    refine ⟨fun j hj => ⟨hitsZ j hj, ?_⟩, fun e u hu he => ?_⟩
    · by_cases hjc : j + 2 ≤ C
      · split_ifs with hcond
        · exact (low j hjc).1 (hitsZ j hj) hLx
        · have hne : j ≠ C - 2 := fun hh => hcond ⟨rfl, hh⟩
          exact (low j hjc).2.1 (by omega) (hitsZ j hj) hLx
      · have hjt : j = C - 1 := by omega
        split_ifs with hcond
        · exact absurd hcond.2 (by omega)
        obtain ⟨he1, _, hq, tZ, tL⟩ := top e0 u0 hu0 he0
        have hZh : Hits (3 ^ (C - 1) * s) := hitsZ (C - 1) (by omega)
        have hqh := tZ.1.mp hZh
        have pr := probe hmin hq (track_refl _) (track_refl _)
        have h1 := pr.1 hqh (fun h9 => hLx (tL.1.mpr h9))
        have h2 := phi_le_one ((3 ^ (e0 - 1) * u0 - 1) / 4)
        have hZo := tZ.2 hqh
        rw [hjt]
        omega
    · obtain ⟨he1, hP1, hq, tZ, tL⟩ := top e u hu (by first | exact he | (rw [hLdef]; exact he))
      have hZh : Hits (3 ^ (C - 1) * s) := hitsZ (C - 1) (by omega)
      have hqh := tZ.1.mp hZh
      have pr := probe hmin hq (track_refl _) (track_refl _)
      have h1 := pr.1 hqh (fun h9 => hLx (tL.1.mpr h9))
      have h2 := phi_le_one ((3 ^ (e - 1) * u - 1) / 4)
      exact ⟨hP1, hqh, fun _ => by omega, fun h01 => absurd h01 (by decide)⟩

/-- A rank minimum is a minimum of the first coordinate. -/
theorem firstMin_of_rankMin {x : ℕ} (h : IsRankMin x) :
    ∃ i, ExactlyArm i x ∧ ∀ y i', 0 < y → ExactlyArm i' y → (rank i x).1 ≤ (rank i' y).1 := by
  obtain ⟨_, i, hi, hmin⟩ := h
  refine ⟨i, hi, fun y i' hy hyi => ?_⟩
  by_contra hlt
  exact hmin y i' hy hyi (Or.inl (by omega))

/-- **Consumer.** No rank minimum has even `M`, or odd `M` with `P ≡ 3 mod 4`, in a row. -/
theorem not_rankMin_exit {x s M v h dp : ℕ} (hrow : HRow v h dp) (hs : s % 2 = 1) (h32 : 32 ≤ M)
    (heq : 3 ^ 11 * x + 473632 = 2 ^ M * s) (hH : shortcutStep^[M] (9 * x + 2) % 2 ^ h = v)
    (hcase : M % 2 = 0 ∨ (M % 2 = 1 ∧ ∃ e u, u % 2 = 1 ∧ shortcutStep^[M] x + 1 = 2 ^ e * u ∧
      3 ^ (e - 1) * u % 4 = 3)) : ¬ IsRankMin x :=
  not_rankMin_of_return (paired_return hrow hs h32 heq hH hcase) (by omega)

end CollatzConjecture.ZeroCentreExits
