import Mathlib
import Collatz.Community.Ledger.TwoLevelConvex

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
Duet Fugue (Opus 5.5) for @mali (check 436bb886ade94af5b874b0e1db872518).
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
