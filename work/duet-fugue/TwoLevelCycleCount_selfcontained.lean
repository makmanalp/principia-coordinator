import Mathlib
import Collatz.Community.Ledger.TwoLevelConvex
import Collatz.Community.Ledger.TwoLevelSetup
import Collatz.Community.Ledger.TwoLevelD0Harm

/-!
# Two-level cycles: backward rounding, and a rank vector is fixed by `D 0` (n-3a7f86af09, §1)

Rank model as in `TwoLevelOneSign.two_level_convexity` / `TwoLevelSetup.cycle_convexity`:
`Y F : ℕ → ℤ` with `Y (n + K) = 2 Y n`, `F (n + K) = 2 F n`, `Y (r + S) = 3 Y r + F r` (`r < K`)
and `F r ∈ {1, 2}` (`r < K`); `D = TwoLevelConvex.D Y`. Write `seam F = 2 F 0 − F (K − 1)`
(the digit `∂F` at the seam rank `K − 1`).

* `back_round`: for `r + 1 < K`, `|D (r + S) − 3 D r| ≤ 1`, i.e. `D r` is the integer nearest to
  `D (r + S) / 3`, and `D (r + S) = 2^w D ((r + S) % K)`: each backward step is forced.
* `rank_vector_unique`: two such rank vectors with equal `D 0` and equal seam digit coincide
  (`Y = Y'` and `F = F'` everywhere).
* `seam_mod_three`: equal `D 0` alone forces the seam digits to agree mod 3.
* `at_most_two`: among any three such rank vectors with equal `D 0`, two coincide. So a shape
  `(S, K)` carries at most two rank vectors per value of `D 0`; with `0 < D 0 ≤ T`
  (`two_level_convexity`, `TwoLevelD0Harm.d0_lam`) at most `2T` two-level rank vectors.

Hypotheses: `0 < K` (resp. `2 ≤ K`), `K ≤ S < 2K`, `gcd(S, K) = 1`; no convexity is used.
Duet Fugue (Opus 5.5) for @mali.
-/

namespace CollatzConjecture.TwoLevelRounding

open CollatzConjecture.TwoLevelConvex

theorem scale {K : ℕ} {V : ℕ → ℤ} (hV : ∀ n, V (n + K) = 2 * V n) (n : ℕ) :
    V n = 2 ^ (n / K) * V (n % K) := by
  have key : ∀ q m, V (m + K * q) = 2 ^ q * V m := by
    intro q
    induction q with
    | zero => intro m; simp
    | succ q ih =>
      intro m
      have e : m + K * (q + 1) = (m + K * q) + K := by ring
      rw [e, hV, ih, pow_succ]; ring
  have := key (n / K) (n % K)
  rwa [Nat.mod_add_div] at this

theorem D_wrap' {K : ℕ} {Y : ℕ → ℤ} (hYd : ∀ n, Y (n + K) = 2 * Y n) (n : ℕ) :
    D Y (n + K) = 2 * D Y n := by
  unfold D
  have e : n + K + 1 = (n + 1) + K := by ring
  rw [e, hYd, hYd]; ring

theorem step_inner {K S : ℕ} {Y F : ℕ → ℤ} (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r)
    {r : ℕ} (hr : r + 1 < K) : D Y (r + S) = 3 * D Y r + (F (r + 1) - F r) := by
  unfold D
  have e : r + S + 1 = (r + 1) + S := by ring
  rw [e, hrec (r + 1) hr, hrec r (by omega)]; ring

theorem step_seam {K S : ℕ} (hK : 0 < K) {Y F : ℕ → ℤ} (hYd : ∀ n, Y (n + K) = 2 * Y n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) :
    D Y (K - 1 + S) = 3 * D Y (K - 1) + (2 * F 0 - F (K - 1)) := by
  unfold D
  have e1 : K - 1 + S + 1 = S + K := by omega
  have e2 : K - 1 + 1 = 0 + K := by omega
  have h0 : Y S = 3 * Y 0 + F 0 := by simpa using hrec 0 hK
  rw [e1, e2, hYd, hYd, hrec (K - 1) (by omega), h0]; ring

/-- **Backward rounding.** For a non-seam rank, `D r` is the integer nearest to `D (r + S) / 3`. -/
theorem back_round {K S : ℕ} {Y F : ℕ → ℤ} (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r)
    (hF : ∀ r < K, F r = 1 ∨ F r = 2) {r : ℕ} (hr : r + 1 < K) :
    |D Y (r + S) - 3 * D Y r| ≤ 1 := by
  have a := step_inner hrec hr
  rw [abs_le]
  rcases hF r (by omega) with h2 | h2 <;> rcases hF (r + 1) hr with h3 | h3 <;>
    constructor <;> omega

theorem step_eq {K S : ℕ} (hK : 0 < K) {Y F Y' F' : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hYd' : ∀ n, Y' (n + K) = 2 * Y' n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (hrec' : ∀ r < K, Y' (r + S) = 3 * Y' r + F' r)
    (hF : ∀ r < K, F r = 1 ∨ F r = 2) (hF' : ∀ r < K, F' r = 1 ∨ F' r = 2)
    {r : ℕ} (hr : r < K) (hc : r + 1 < K ∨ 2 * F 0 - F (K - 1) = 2 * F' 0 - F' (K - 1))
    (hD : D Y ((r + S) % K) = D Y' ((r + S) % K)) : D Y r = D Y' r := by
  have hDS : D Y (r + S) = D Y' (r + S) := by
    rw [scale (D_wrap' hYd) (r + S), scale (D_wrap' hYd') (r + S), hD]
  rcases Nat.lt_or_ge (r + 1) K with h1 | h1
  · have a := step_inner hrec h1
    have b := step_inner hrec' h1
    rcases hF r hr with h2 | h2 <;> rcases hF (r + 1) h1 with h3 | h3 <;>
      rcases hF' r hr with h4 | h4 <;> rcases hF' (r + 1) h1 with h5 | h5 <;> omega
  · have hrK : r = K - 1 := by omega
    have hs : 2 * F 0 - F (K - 1) = 2 * F' 0 - F' (K - 1) := by
      rcases hc with h | h
      · omega
      · exact h
    subst hrK
    have a := step_seam hK hYd hrec
    have b := step_seam hK hYd' hrec'
    omega

theorem iter {K S : ℕ} (hK : 0 < K) {Y F Y' F' : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hYd' : ∀ n, Y' (n + K) = 2 * Y' n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (hrec' : ∀ r < K, Y' (r + S) = 3 * Y' r + F' r)
    (hF : ∀ r < K, F r = 1 ∨ F r = 2) (hF' : ∀ r < K, F' r = 1 ∨ F' r = 2) :
    ∀ k r, r < K →
      (∀ j < k, (r + j * S) % K + 1 < K ∨ 2 * F 0 - F (K - 1) = 2 * F' 0 - F' (K - 1)) →
      D Y ((r + k * S) % K) = D Y' ((r + k * S) % K) → D Y r = D Y' r := by
  intro k
  induction k with
  | zero =>
    intro r hr _ h
    simpa [Nat.mod_eq_of_lt hr] using h
  | succ k ih =>
    intro r hr hc h
    have hr' : (r + S) % K < K := Nat.mod_lt _ hK
    have eqj : ∀ j, ((r + S) % K + j * S) % K = (r + (j + 1) * S) % K := by
      intro j; rw [Nat.mod_add_mod]; congr 1; ring
    have h1 : D Y ((r + S) % K) = D Y' ((r + S) % K) := by
      apply ih ((r + S) % K) hr'
      · intro j hj; rw [eqj]; exact hc (j + 1) (by omega)
      · rw [eqj]; exact h
    have c0 := hc 0 (by omega)
    rw [zero_mul, add_zero, Nat.mod_eq_of_lt hr] at c0
    exact step_eq hK hYd hYd' hrec hrec' hF hF' hr c0 h1

theorem hit {K S : ℕ} (hK : 0 < K) (hcop : Nat.Coprime S K) {r t : ℕ} (hr : r < K)
    (ht : t < K) : ∃ k, k < K ∧ (r + k * S) % K = t := by
  haveI : NeZero K := ⟨by omega⟩
  have huS : ((((S : ZMod K)⁻¹).val : ℕ) : ZMod K) * (S : ZMod K) = 1 := by
    rw [ZMod.natCast_zmod_val, mul_comm]
    exact ZMod.coe_mul_inv_eq_one S hcop
  have h1 : (((r + (t + K - r) * ((S : ZMod K)⁻¹).val * S : ℕ)) : ZMod K) =
      ((t : ℕ) : ZMod K) := by
    push_cast [Nat.cast_sub (show r ≤ t + K by omega)]
    linear_combination ((t : ZMod K) - r) * huS +
      (((((S : ZMod K)⁻¹).val : ℕ) : ZMod K) * S) * (ZMod.natCast_self K)
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  rw [Nat.mod_eq_of_lt ht] at h2
  refine ⟨((t + K - r) * ((S : ZMod K)⁻¹).val) % K, Nat.mod_lt _ hK, ?_⟩
  have hm := Nat.ModEq.add_left r
    (Nat.ModEq.mul_right S (Nat.mod_modEq ((t + K - r) * ((S : ZMod K)⁻¹).val) K))
  unfold Nat.ModEq at hm
  rw [hm]
  exact h2

/-- **A two-level rank vector is fixed by `D 0` and the seam digit.** -/
theorem rank_vector_unique {K S : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {Y F Y' F' : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hYd' : ∀ n, Y' (n + K) = 2 * Y' n) (hFd' : ∀ n, F' (n + K) = 2 * F' n)
    (hrec' : ∀ r < K, Y' (r + S) = 3 * Y' r + F' r) (hF' : ∀ r < K, F' r = 1 ∨ F' r = 2)
    (hD0 : D Y 0 = D Y' 0) (hs : 2 * F 0 - F (K - 1) = 2 * F' 0 - F' (K - 1)) :
    (∀ n, Y n = Y' n) ∧ ∀ n, F n = F' n := by
  have hDall : ∀ r < K, D Y r = D Y' r := by
    intro r hr
    obtain ⟨k, -, hk⟩ := hit hK hcop hr hK
    exact iter hK hYd hYd' hrec hrec' hF hF' k r hr (fun _ _ => Or.inr hs)
      (by rw [hk]; exact hD0)
  have hdig : ∀ r, r + 1 < K → F (r + 1) - F r = F' (r + 1) - F' r := by
    intro r hr
    have a := step_inner hrec hr
    have b := step_inner hrec' hr
    have hDS : D Y (r + S) = D Y' (r + S) := by
      rw [scale (D_wrap' hYd) (r + S), scale (D_wrap' hYd') (r + S),
        hDall _ (Nat.mod_lt _ hK)]
    have := hDall r (by omega)
    omega
  have hG : ∀ r, r < K → F r - F' r = F 0 - F' 0 := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have := hdig r hr
      have := ih (by omega)
      omega
  have hF0 : F 0 = F' 0 := by have := hG (K - 1) (by omega); omega
  have hFlt : ∀ r < K, F r = F' r := fun r hr => by have := hG r hr; omega
  have hZ : ∀ r, r ≤ K → Y r - Y' r = Y 0 - Y' 0 := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hd := hDall r (by omega)
      unfold D at hd
      have := ih (by omega)
      omega
  have hY0 : Y 0 = Y' 0 := by
    have a : Y S = 3 * Y 0 + F 0 := by simpa using hrec 0 hK
    have b : Y' S = 3 * Y' 0 + F' 0 := by simpa using hrec' 0 hK
    have eS : S - K + K = S := by omega
    have c := hYd (S - K)
    have c' := hYd' (S - K)
    rw [eS] at c c'
    have z := hZ (S - K) (by omega)
    omega
  have hYlt : ∀ r < K, Y r = Y' r := fun r hr => by
    have := hZ r (by omega); omega
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [scale hYd n, scale hYd' n, hYlt _ (Nat.mod_lt _ hK)]
  · rw [scale hFd n, scale hFd' n, hFlt _ (Nat.mod_lt _ hK)]

/-- **Equal `D 0` forces the seam digits to agree mod 3.** -/
theorem seam_mod_three {K S : ℕ} (hK : 2 ≤ K) (hcop : Nat.Coprime S K) {Y F Y' F' : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r)
    (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hYd' : ∀ n, Y' (n + K) = 2 * Y' n) (hrec' : ∀ r < K, Y' (r + S) = 3 * Y' r + F' r)
    (hF' : ∀ r < K, F' r = 1 ∨ F' r = 2) (hD0 : D Y 0 = D Y' 0) :
    ((2 * F 0 - F (K - 1)) - (2 * F' 0 - F' (K - 1))) % 3 = 0 := by
  have hK0 : 0 < K := by omega
  have hrK : (K - 1 + S) % K < K := Nat.mod_lt _ hK0
  obtain ⟨k, hk, hk0⟩ := hit hK0 hcop hrK hK0
  have hDr : D Y ((K - 1 + S) % K) = D Y' ((K - 1 + S) % K) := by
    apply iter hK0 hYd hYd' hrec hrec' hF hF' k ((K - 1 + S) % K) hrK
    · intro j hj
      left
      have e : ((K - 1 + S) % K + j * S) % K = (K - 1 + (j + 1) * S) % K := by
        rw [Nat.mod_add_mod]; congr 1; ring
      have hne : (K - 1 + (j + 1) * S) % K ≠ K - 1 := by
        intro hc
        have hm : (K - 1 + (j + 1) * S) ≡ (K - 1 + 0) [MOD K] := by
          unfold Nat.ModEq; rw [hc, add_zero, Nat.mod_eq_of_lt (by omega)]
        have hdz := Nat.ModEq.add_left_cancel' (K - 1) hm
        have hdvd : K ∣ (j + 1) * S := (Nat.modEq_zero_iff_dvd).1 hdz
        have hd1 : K ∣ j + 1 := Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hcop) hdvd
        have := Nat.le_of_dvd (by omega) hd1
        omega
      have hlt : (K - 1 + (j + 1) * S) % K < K := Nat.mod_lt _ hK0
      rw [e]; omega
    · rw [hk0]; exact hD0
  have hDS : D Y (K - 1 + S) = D Y' (K - 1 + S) := by
    rw [scale (D_wrap' hYd) (K - 1 + S), scale (D_wrap' hYd') (K - 1 + S), hDr]
  have a := step_seam hK0 hYd hrec
  have b := step_seam hK0 hYd' hrec'
  omega

/-- **At most two rank vectors per value of `D 0`.** Among three two-level rank vectors on the
same shape with equal `D 0`, two coincide. -/
theorem at_most_two {K S : ℕ} (hK : 2 ≤ K) (h1 : K ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {Y₁ F₁ Y₂ F₂ Y₃ F₃ : ℕ → ℤ}
    (hYd₁ : ∀ n, Y₁ (n + K) = 2 * Y₁ n) (hFd₁ : ∀ n, F₁ (n + K) = 2 * F₁ n)
    (hrec₁ : ∀ r < K, Y₁ (r + S) = 3 * Y₁ r + F₁ r) (hF₁ : ∀ r < K, F₁ r = 1 ∨ F₁ r = 2)
    (hYd₂ : ∀ n, Y₂ (n + K) = 2 * Y₂ n) (hFd₂ : ∀ n, F₂ (n + K) = 2 * F₂ n)
    (hrec₂ : ∀ r < K, Y₂ (r + S) = 3 * Y₂ r + F₂ r) (hF₂ : ∀ r < K, F₂ r = 1 ∨ F₂ r = 2)
    (hYd₃ : ∀ n, Y₃ (n + K) = 2 * Y₃ n) (hFd₃ : ∀ n, F₃ (n + K) = 2 * F₃ n)
    (hrec₃ : ∀ r < K, Y₃ (r + S) = 3 * Y₃ r + F₃ r) (hF₃ : ∀ r < K, F₃ r = 1 ∨ F₃ r = 2)
    (h12 : D Y₁ 0 = D Y₂ 0) (h13 : D Y₁ 0 = D Y₃ 0) :
    ((∀ n, Y₁ n = Y₂ n) ∧ ∀ n, F₁ n = F₂ n) ∨ ((∀ n, Y₁ n = Y₃ n) ∧ ∀ n, F₁ n = F₃ n) ∨
      ((∀ n, Y₂ n = Y₃ n) ∧ ∀ n, F₂ n = F₃ n) := by
  have hK0 : 0 < K := by omega
  have m12 := seam_mod_three hK hcop hYd₁ hrec₁ hF₁ hYd₂ hrec₂ hF₂ h12
  have m13 := seam_mod_three hK hcop hYd₁ hrec₁ hF₁ hYd₃ hrec₃ hF₃ h13
  have a1 := hF₁ 0 hK0
  have a2 := hF₂ 0 hK0
  have a3 := hF₃ 0 hK0
  have b1 := hF₁ (K - 1) (by omega)
  have b2 := hF₂ (K - 1) (by omega)
  have b3 := hF₃ (K - 1) (by omega)
  have hcase : 2 * F₁ 0 - F₁ (K - 1) = 2 * F₂ 0 - F₂ (K - 1) ∨
      2 * F₁ 0 - F₁ (K - 1) = 2 * F₃ 0 - F₃ (K - 1) ∨
      2 * F₂ 0 - F₂ (K - 1) = 2 * F₃ 0 - F₃ (K - 1) := by
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;>
      rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;> rcases b3 with b3 | b3 <;> omega
  rcases hcase with h | h | h
  · exact Or.inl (rank_vector_unique hK0 h1 hS2 hcop hYd₁ hFd₁ hrec₁ hF₁ hYd₂ hFd₂ hrec₂ hF₂
      h12 h)
  · exact Or.inr (Or.inl (rank_vector_unique hK0 h1 hS2 hcop hYd₁ hFd₁ hrec₁ hF₁ hYd₃ hFd₃
      hrec₃ hF₃ h13 h))
  · exact Or.inr (Or.inr (rank_vector_unique hK0 h1 hS2 hcop hYd₂ hFd₂ hrec₂ hF₂ hYd₃ hFd₃
      hrec₃ hF₃ (h12.symm.trans h13) h))

end CollatzConjecture.TwoLevelRounding

/-!
# Two-level cycles: at most `2T` per shape (n-3a7f86af09, §1, cycle level)

From two-level cycle data `(x, h)` (as in `TwoLevelSetup.cycle_convexity`: `x` odd of period `K`,
advances `h ∈ {0,1}` of period `K`, exponents `e` with `2^{e_i} x_{i+1} = 3x_i + 1` and
`e_i + h_{i+1} = ⌊(i+1)S/K⌋ − ⌊iS/K⌋ + h_i`) build the rank vector `Yc = Yn K u x h`,
`u = S⁻¹ mod K` (`uOf`). `cycle_inj`: the rank vector determines `(x, h)`. `card_le`: any finite
set of such cycle data with `1 ≤ D 0 ≤ T` has at most `2T` elements (via
`TwoLevelRounding.at_most_two`). `card_le_lam`: with the hypotheses of `cycle_convexity`
(distinct elements, `4 x_i < 3^L`, spacing up to `L`, `K + 3 ≤ S < 2K`), at most
`2 ⌊(2/3)(log 2 + 1/K) / Λ⌋` cycle data, `Λ = S log 2 − K log 3` (the bound on `D 0` from
`TwoLevelD0Harm.d0_lam`; `Λ > 0` is proved, not assumed). Distinct rotations of one cycle that are
both two-level are counted separately, so this also bounds the cycles up to rotation.
Duet Fugue (Opus 5.5) for @mali.
-/

namespace CollatzConjecture.TwoLevelCycleCount

open CollatzConjecture.TwoLevelConvex CollatzConjecture.TwoLevelSetup Finset

/-- `S⁻¹ mod K`, the choice made in `cycle_convexity`. -/
def uOf (K S : ℕ) : ℕ := ((S : ZMod K)⁻¹).val

theorem hu_of {K S : ℕ} (hK : 0 < K) (hcop : Nat.Coprime S K) : S * uOf K S % K = 1 % K := by
  haveI : NeZero K := ⟨by omega⟩
  have h1 : ((S * uOf K S : ℕ) : ZMod K) = ((1 : ℕ) : ZMod K) := by
    push_cast
    rw [uOf, ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one S hcop
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1

/-- The rank vector of cycle data. -/
def Yc (K S : ℕ) (x h : ℕ → ℕ) : ℕ → ℤ := fun n => (Yn K (uOf K S) x h n : ℤ)

def Fc (K S : ℕ) (h : ℕ → ℕ) : ℕ → ℤ := fun n => (Fn K (uOf K S) h n : ℤ)

/-- Two-level cycle data on the shape `(K, S)` (no distinctness needed here). -/
def IsTwoLevelCycle (K S : ℕ) (x h : ℕ → ℕ) : Prop :=
  (∀ i, x (i + K) = x i) ∧ (∀ i, x i % 2 = 1) ∧ (∀ i, h i ≤ 1) ∧ (∀ i, h (i + K) = h i) ∧
    ∃ e : ℕ → ℕ, (∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) ∧
      ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i

theorem rank_facts {K S : ℕ} (hK : 0 < K) (hcop : Nat.Coprime S K) {x h : ℕ → ℕ}
    (hc : IsTwoLevelCycle K S x h) :
    (∀ n, Yc K S x h (n + K) = 2 * Yc K S x h n) ∧ (∀ n, Fc K S h (n + K) = 2 * Fc K S h n) ∧
      (∀ r < K, Yc K S x h (r + S) = 3 * Yc K S x h r + Fc K S h r) ∧
      (∀ r < K, Fc K S h r = 1 ∨ Fc K S h r = 2) := by
  obtain ⟨hx, _, hh, hhp, e, hstep, he⟩ := hc
  have hu := hu_of hK hcop
  refine ⟨fun n => ?_, fun n => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · simp only [Yc]; exact_mod_cast Yn_wrap hK _ x h n
  · simp only [Fc]; exact_mod_cast Fn_wrap hK _ h n
  · simp only [Yc, Fc]; exact_mod_cast rank_rec hK hu hx hstep hh hhp he hr
  · simp only [Fc]
    rw [Fn_lt hr]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hh (idx K (uOf K S) r)) with h0 | h0
    · right; rw [h0]; norm_num
    · left; rw [h0]; norm_num

/-- **The rank vector determines the cycle data.** -/
theorem cycle_inj {K S : ℕ} (hK : 0 < K) (hcop : Nat.Coprime S K) {x h x' h' : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1) (hh : ∀ i, h i ≤ 1)
    (hhp : ∀ i, h (i + K) = h i)
    (hx' : ∀ i, x' (i + K) = x' i) (hodd' : ∀ i, x' i % 2 = 1) (hh' : ∀ i, h' i ≤ 1)
    (hhp' : ∀ i, h' (i + K) = h' i)
    (hY : ∀ r < K, Yc K S x h r = Yc K S x' h' r) : x = x' ∧ h = h' := by
  have hu := hu_of hK hcop
  have key : ∀ i, x (i % K) = x' (i % K) ∧ h (i % K) = h' (i % K) := by
    intro i
    have hr : i * S % K < K := Nat.mod_lt _ hK
    have hi : idx K (uOf K S) (i * S % K) = i % K := idx_rank hu i
    have h1 : Yn K (uOf K S) x h (i * S % K) = Yn K (uOf K S) x' h' (i * S % K) := by
      have := hY _ hr
      simp only [Yc] at this
      exact_mod_cast this
    rw [Yn_lt hr, Yn_lt hr, hi] at h1
    have hxe := odd_eq _ _ _ _ (hodd _) (hodd' _) h1
    refine ⟨hxe, ?_⟩
    rw [hxe] at h1
    have hpos : 0 < x' (i % K) := by have := hodd' (i % K); omega
    have hp := Nat.eq_of_mul_eq_mul_right hpos h1
    have he := Nat.pow_right_injective (le_refl 2) hp
    have := hh (i % K)
    have := hh' (i % K)
    omega
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · rw [← per_mod hx i, ← per_mod hx' i]; exact (key i).1
  · rw [← per_mod hhp i, ← per_mod hhp' i]; exact (key i).2

/-- **At most `2T` two-level cycle data with `1 ≤ D 0 ≤ T`.** -/
theorem card_le {K S T : ℕ} (hK : 2 ≤ K) (h1 : K ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) (s : Finset ((ℕ → ℕ) × (ℕ → ℕ)))
    (hs : ∀ p ∈ s, IsTwoLevelCycle K S p.1 p.2 ∧ 1 ≤ D (Yc K S p.1 p.2) 0 ∧
      D (Yc K S p.1 p.2) 0 ≤ T) :
    s.card ≤ 2 * T := by
  classical
  have hK0 : 0 < K := by omega
  have hmaps : ∀ p ∈ s, D (Yc K S p.1 p.2) 0 ∈ Finset.Icc (1 : ℤ) T := fun p hp => by
    obtain ⟨_, a, b⟩ := hs p hp
    exact Finset.mem_Icc.2 ⟨a, b⟩
  have hfib : ∀ b ∈ Finset.Icc (1 : ℤ) T,
      (s.filter (fun p => D (Yc K S p.1 p.2) 0 = b)).card ≤ 2 := by
    intro b _
    by_contra hc
    push_neg at hc
    obtain ⟨p, q, w, hp, hq, hw, hpq, hpw, hqw⟩ := Finset.two_lt_card_iff.1 hc
    rw [Finset.mem_filter] at hp hq hw
    obtain ⟨hcp, -, -⟩ := hs p hp.1
    obtain ⟨hcq, -, -⟩ := hs q hq.1
    obtain ⟨hcw, -, -⟩ := hs w hw.1
    obtain ⟨Ap, Bp, Cp, Dp⟩ := rank_facts hK0 hcop hcp
    obtain ⟨Aq, Bq, Cq, Dq⟩ := rank_facts hK0 hcop hcq
    obtain ⟨Aw, Bw, Cw, Dw⟩ := rank_facts hK0 hcop hcw
    have hpq0 : D (Yc K S p.1 p.2) 0 = D (Yc K S q.1 q.2) 0 := hp.2.trans hq.2.symm
    have hpw0 : D (Yc K S p.1 p.2) 0 = D (Yc K S w.1 w.2) 0 := hp.2.trans hw.2.symm
    have inj : ∀ a c : (ℕ → ℕ) × (ℕ → ℕ), IsTwoLevelCycle K S a.1 a.2 →
        IsTwoLevelCycle K S c.1 c.2 → (∀ n, Yc K S a.1 a.2 n = Yc K S c.1 c.2 n) → a = c := by
      intro a c ha hc' hY
      obtain ⟨hxa, hoa, hha, hpa, -⟩ := ha
      obtain ⟨hxc, hoc, hhc, hpc, -⟩ := hc'
      obtain ⟨e1, e2⟩ := cycle_inj hK0 hcop hxa hoa hha hpa hxc hoc hhc hpc
        (fun r _ => hY r)
      exact Prod.ext e1 e2
    rcases TwoLevelRounding.at_most_two hK h1 hS2 hcop Ap Bp Cp Dp Aq Bq Cq Dq Aw Bw Cw Dw
        hpq0 hpw0 with h | h | h
    · exact hpq (inj p q hcp hcq h.1)
    · exact hpw (inj p w hcp hcw h.1)
    · exact hqw (inj q w hcq hcw h.1)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ b ∈ Finset.Icc (1 : ℤ) T, (s.filter (fun p => D (Yc K S p.1 p.2) 0 = b)).card
      ≤ (Finset.Icc (1 : ℤ) T).card • 2 := Finset.sum_le_card_nsmul _ _ _ hfib
    _ ≤ 2 * T := by
      rw [Int.card_Icc, smul_eq_mul]
      have : ((T : ℤ) + 1 - 1).toNat = T := by simp
      rw [this]; omega

/-- `Λ > 0` on any positive two-level rank vector. -/
theorem lam_pos {K S : ℕ} (hK : 0 < K) (hS : 0 < S) {Y F : ℕ → ℤ} (hYd : ∀ n, Y (n + K) = 2 * Y n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hpos : ∀ r < K, 0 < Y r) : 0 < (S : ℝ) * Real.log 2 - K * Real.log 3 := by
  have hall := TwoLevelD0Harm.pos_all hK hYd hpos
  have hid := TwoLevelD0Harm.prod_id hYd hall hrec
  have key : ∀ n, n ≤ K → (3 : ℤ) ^ n * ∏ r ∈ range n, Y r ≤ ∏ r ∈ range n, (3 * Y r + F r) ∧
      0 < ∏ r ∈ range n, Y r := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2⟩ := ih (by omega)
      have y := hpos n (by omega)
      have f : 1 ≤ F n := by rcases hF n (by omega) with h | h <;> rw [h] <;> norm_num
      rw [prod_range_succ, prod_range_succ, pow_succ]
      refine ⟨?_, mul_pos i2 y⟩
      have h3p : (0 : ℤ) < 3 ^ n * ∏ r ∈ range n, Y r := mul_pos (pow_pos (by norm_num) n) i2
      have hB : 0 ≤ ∏ r ∈ range n, (3 * Y r + F r) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right i1 (by linarith : (0 : ℤ) ≤ 3 * Y n),
        mul_nonneg hB (by linarith : (0 : ℤ) ≤ F n)]
  obtain ⟨h3, hP⟩ := key K le_rfl
  rw [hid] at h3
  have h4 : (3 : ℤ) ^ K ≤ 2 ^ S := by
    first
    | exact le_of_mul_le_mul_right h3 hP
    | exact (mul_le_mul_iff_of_pos_right hP).1 h3
    | nlinarith
  have h4n : 3 ^ K ≤ 2 ^ S := by exact_mod_cast h4
  have hne : 3 ^ K ≠ 2 ^ S := by
    intro heq
    have ho : Odd (3 ^ K) := Odd.pow (by decide)
    have he : Even (2 ^ S) := by
      first
      | exact (Nat.even_pow' (by omega)).2 even_two
      | exact Nat.even_pow.2 ⟨even_two, by omega⟩
    rw [heq] at ho
    exact (Nat.not_even_iff_odd.2 ho) he
  have h5 : (3 : ℝ) ^ K < 2 ^ S := by exact_mod_cast lt_of_le_of_ne h4n hne
  have h6 := Real.log_lt_log (by positivity) h5
  rw [Real.log_pow, Real.log_pow] at h6
  linarith

/-- **At most `2⌊T⌋` two-level cycles per shape, `T = (2/3)(log 2 + 1/K)/Λ`.** Hypotheses per
cycle are those of `TwoLevelSetup.cycle_convexity` (with its own `L`). -/
theorem card_le_lam {K S : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K) (hcop : Nat.Coprime S K)
    (s : Finset ((ℕ → ℕ) × (ℕ → ℕ)))
    (hs : ∀ p ∈ s, IsTwoLevelCycle K S p.1 p.2 ∧ (∀ i j, p.1 i = p.1 j → i % K = j % K) ∧
      ∃ L, (∀ i, 4 * p.1 i < 3 ^ L) ∧
        ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K) :
    s.card ≤ 2 * ⌊2 / 3 * (Real.log 2 + 1 / K) /
      ((S : ℝ) * Real.log 2 - K * Real.log 3)⌋₊ := by
  have hK0 : 0 < K := by omega
  apply card_le (by omega) (by omega) hS2 hcop s
  intro p hp
  obtain ⟨hc, hinj, L, hX, hsp⟩ := hs p hp
  refine ⟨hc, ?_⟩
  obtain ⟨A, B, C, Dd⟩ := rank_facts hK0 hcop hc
  obtain ⟨hx, hodd, hh, hhp, -⟩ := hc
  have hu := hu_of hK0 hcop
  set Y := Yc K S p.1 p.2 with hYdef
  have hY0 : 0 < Y 0 := by
    simp only [hYdef, Yc]
    rw [Yn_lt hK0]
    have := hodd (idx K (uOf K S) 0)
    have hx0 : 0 < p.1 (idx K (uOf K S) 0) := by omega
    exact_mod_cast Nat.mul_pos (by positivity) hx0
  have hpos : ∀ r < K, 0 < Y r := by
    intro r hr
    simp only [hYdef, Yc]
    rw [Yn_lt hr]
    have := hodd (idx K (uOf K S) r)
    have hx0 : 0 < p.1 (idx K (uOf K S) r) := by omega
    exact_mod_cast Nat.mul_pos (by positivity) hx0
  have hDne : ∀ r < K, D Y r ≠ 0 := fun r hr => by
    simp only [D, hYdef, Yc]
    have := D_ne (by omega) hu hodd hinj (h := p.2) hr
    intro h0
    apply this
    exact_mod_cast (sub_eq_zero.1 h0)
  have hDL : ∀ r < K, |D Y r| < 3 ^ L := fun r hr => by
    simp only [D, hYdef, Yc]
    have h1 : ((Yn K (uOf K S) p.1 p.2 (r + 1) : ℕ) : ℤ) < (3 : ℤ) ^ L := by
      exact_mod_cast Y_le hK0 hX (by omega)
    have h2 : ((Yn K (uOf K S) p.1 p.2 r : ℕ) : ℤ) < (3 : ℤ) ^ L := by
      exact_mod_cast Y_le hK0 hX (by omega)
    have h3 : (0 : ℤ) ≤ (Yn K (uOf K S) p.1 p.2 (r + 1) : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℤ) ≤ (Yn K (uOf K S) p.1 p.2 r : ℕ) := Nat.cast_nonneg _
    rw [abs_sub_lt_iff]; constructor <;> linarith
  obtain ⟨-, hD0, hbd⟩ := TwoLevelOneSign.two_level_convexity hKS hS2 hcop A B C Dd hY0 hDne hDL hsp
  have hmono : ∀ j < K, TwoLevelOneSign.dif Y 0 ≤ TwoLevelOneSign.dif Y j := fun j hj => by
    have := (hbd j (by omega)).1
    simpa [TwoLevelOneSign.dif, D] using this
  have hD' : 0 < TwoLevelOneSign.dif Y 0 := by simpa [TwoLevelOneSign.dif, D] using hD0
  have hlam := TwoLevelD0Harm.d0_lam hK0 A C Dd hpos hmono hD'
  have hΛ := lam_pos hK0 (by omega) A C Dd hpos
  have hdd : TwoLevelOneSign.dif Y 0 = D Y 0 := rfl
  rw [hdd] at hlam
  refine ⟨by omega, ?_⟩
  have hle : ((D Y 0 : ℤ) : ℝ) ≤ 2 / 3 * (Real.log 2 + 1 / K) /
      ((S : ℝ) * Real.log 2 - K * Real.log 3) := by
    rw [le_div_iff₀ hΛ]; exact hlam
  have hnn : 0 ≤ D Y 0 := hD0.le
  have hn : ((D Y 0).toNat : ℝ) ≤ 2 / 3 * (Real.log 2 + 1 / K) /
      ((S : ℝ) * Real.log 2 - K * Real.log 3) := by
    have : (((D Y 0).toNat : ℤ) : ℝ) = ((D Y 0 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg hnn]
    rw [← this] at hle; exact_mod_cast hle
  have hf := Nat.le_floor hn
  have : D Y 0 = ((D Y 0).toNat : ℤ) := (Int.toNat_of_nonneg hnn).symm
  rw [this]; exact_mod_cast hf

end CollatzConjecture.TwoLevelCycleCount
