import Mathlib
import Collatz.Community.Ledger.TaoFourierDecay

/-! # The sloped-boundary variant of `tao_prop78` fails as stated

Part lean-16d110aaf9b6 asked for a version of `CollatzConjecture.TaoWalk.tao_prop78` in which the
vertical strip `x < e` is replaced by a sloped line `y < α x + β` (`3 ≤ α ≤ 7/2`): bad points
below the line lie in blocks, and the bound `K^A · Q_K(x, y) ≤ C` is asked for every
`1 ≤ K ≤ (α x + β - y)/8`.

That statement is false, for every `A ≥ 1` and `λ ≥ 0` (`sloped_prop78_false`). Take `Bad` to be a
single triangle `Tri 0 M u` with `M = 6K + 2` and `u = 1/(9^K 2^M)`. It is its own block (the collar
condition is trivial), it lies below the line `y = 3x + 8K`, and the walk started at `(0, 0)` stays
inside it for `K` steps with probability at least `1/2` (`qrec_lower`, a Chernoff potential
`1 - 9^k (3/2)^y (2/3)^M` with `E (3/2)^b = 9` for the Pascal law). Inside a block every weight is
`1`, so `Q_K(0,0) ≥ 1/2` and `K^A Q_K(0,0) ≥ K/2` is unbounded.

The strip version escapes this through `depth_lt` (a block cannot reach the column `e`, so its
height above the walk is `< 16K/5`); the sloped hypothesis gives no such depth bound. -/

namespace CollatzConjecture.SlopedProp78Fails
open Real CollatzConjecture.TaoGeom CollatzConjecture.TaoWalk

/-- At a bad point the white-test weight is `1`. -/
lemma wt_bad {Bad : ℤ → ℤ → Prop} (lam : ℝ) {x y : ℤ} (h : Bad x y) (b : ℕ) :
    wt (WB Bad) lam x y b = 1 := by
  unfold wt WB
  rw [if_neg]
  rintro ⟨_, h2⟩
  apply h2
  simpa using h

/-- **Lower bound inside a black box.** If every point of `[0, K] × [0, M]` is bad, the walk
started at `(x, y)` with `0 ≤ x`, `x + k ≤ K`, `0 ≤ y` has
`Q_k(x, y) ≥ 1 - 9^k (3/2)^y (2/3)^M`. -/
lemma qrec_lower {Bad : ℤ → ℤ → Prop} {lam : ℝ} (hlam : 0 ≤ lam) {K M : ℕ}
    (hB : ∀ x y : ℤ, 0 ≤ x → x ≤ K → 0 ≤ y → y ≤ M → Bad x y) :
    ∀ (k : ℕ) (x y : ℤ), 0 ≤ x → x + k ≤ K → 0 ≤ y →
      1 - (9 : ℝ) ^ k * (3 / 2 : ℝ) ^ y.toNat * (2 / 3 : ℝ) ^ M ≤
        Qrec (wt (WB Bad) lam) (fun _ _ => 1) k x y := by
  intro k
  induction k with
  | zero =>
    intro x y _ _ _
    show _ ≤ (1 : ℝ)
    have : 0 ≤ (9 : ℝ) ^ 0 * (3 / 2 : ℝ) ^ y.toNat * (2 / 3 : ℝ) ^ M := by positivity
    linarith
  | succ k ih =>
    intro x y hx hxk hy
    have hQ0 := (Qrec_bounds (wt_nonneg (WB Bad) lam) (wt_le_one (WB Bad) hlam)
      (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (k + 1) x y).1
    by_cases hyM : y ≤ M
    · have hbad : Bad x y := hB x y hx (by push_cast at hxk; omega) hy hyM
      set c : ℝ := (9 : ℝ) ^ k * (3 / 2 : ℝ) ^ y.toNat * (2 / 3 : ℝ) ^ M with hc
      have hmgf := hasSum_pas_mgf (z := 3 / 2) (by norm_num) (by norm_num)
      have hsum : HasSum (fun b => pas b * (1 - c * (3 / 2 : ℝ) ^ b)) (1 - c * 9) := by
        have := hasSum_pas.sub (hmgf.mul_left c)
        convert this using 1
        · funext b; ring
        · norm_num
      have hf : Summable fun b => pas b *
          (wt (WB Bad) lam x y b * Qrec (wt (WB Bad) lam) (fun _ _ => 1) k (x + 1) (y + b)) :=
        summable_mul (C := 1) (fun b => by
          have h := Qrec_bounds (wt_nonneg (WB Bad) lam) (wt_le_one (WB Bad) hlam)
            (fun _ _ => zero_le_one) (fun _ _ => le_rfl) k (x + 1) (y + b)
          rw [wt_bad lam hbad, one_mul, abs_of_nonneg h.1]; exact h.2)
      have hle := hasSum_le (fun b => by
          refine mul_le_mul_of_nonneg_left ?_ (pas_nonneg b)
          rw [wt_bad lam hbad, one_mul]
          have := ih (x + 1) (y + b) (by omega) (by push_cast at hxk ⊢; omega) (by omega)
          rw [show (y + (b : ℤ)).toNat = y.toNat + b by omega, pow_add] at this
          calc 1 - c * (3 / 2 : ℝ) ^ b
              = 1 - (9 : ℝ) ^ k * ((3 / 2 : ℝ) ^ y.toNat * (3 / 2 : ℝ) ^ b) * (2 / 3 : ℝ) ^ M := by
                rw [hc]; ring
            _ ≤ _ := this) hsum hf.hasSum
      show _ ≤ Ex _
      unfold Ex
      calc 1 - (9 : ℝ) ^ (k + 1) * (3 / 2 : ℝ) ^ y.toNat * (2 / 3 : ℝ) ^ M = 1 - c * 9 := by
            rw [hc, pow_succ]; ring
        _ ≤ _ := hle
    · push_neg at hyM
      have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ y.toNat * (2 / 3 : ℝ) ^ M := by
        rw [show y.toNat = M + (y.toNat - M) by omega, pow_add, mul_comm, ← mul_assoc,
          ← mul_pow]
        norm_num
        exact one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (9 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℝ) ≤ (9 : ℝ) ^ (k + 1) * (3 / 2 : ℝ) ^ y.toNat * (2 / 3 : ℝ) ^ M := by
        rw [mul_assoc]; nlinarith
      linarith

/-- `9^K (2/3)^(6K+2) ≤ 1/2`. -/
lemma nine_pow_mul_le (K : ℕ) : (9 : ℝ) ^ K * (2 / 3 : ℝ) ^ (6 * K + 2) ≤ 1 / 2 := by
  have h : (9 : ℝ) ^ K * (2 / 3 : ℝ) ^ (6 * K + 2) = (64 / 81 : ℝ) ^ K * (4 / 9) := by
    rw [pow_add, pow_mul, ← mul_assoc, ← mul_pow]; norm_num
  rw [h]
  have : (64 / 81 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 64 / 81 by norm_num) K]

/-- **The sloped-boundary form of Tao's Proposition 7.8 is false as stated** (part
lean-16d110aaf9b6). For every `A ≥ 1` and `λ ≥ 0` there is no constant `C` such that for every
`Bad`, every line `y = α x + β` with `3 ≤ α ≤ 7/2` below which all bad points lie in blocks, and
every `1 ≤ K ≤ (α x + β - y)/8`, one has `K^A · Q_K(x, y) ≤ C`. Witness: one triangle of height
`6K + 2` under the line `y = 3x + 8K`. -/
theorem sloped_prop78_false {A lam : ℝ} (hA : 1 ≤ A) (hlam : 0 ≤ lam) :
    ¬ ∃ C : ℝ, ∀ (Bad : ℤ → ℤ → Prop) (α β : ℝ), 3 ≤ α → α ≤ 7 / 2 →
      (∀ x y : ℤ, Bad x y → (y : ℝ) < α * x + β →
        ∃ j l : ℤ, ∃ u : ℝ, Blk Bad 5 j l u ∧ Tri j l u x y) →
      ∀ (K : ℕ) (x y : ℤ), 1 ≤ K → (K : ℝ) ≤ (α * x + β - y) / 8 →
        (K : ℝ) ^ A * Qrec (wt (WB Bad) lam) (fun _ _ => 1) K x y ≤ C := by
  rintro ⟨C, hC⟩
  set K : ℕ := ⌈2 * C⌉₊ + 1 with hK
  set M : ℕ := 6 * K + 2 with hM
  set u : ℝ := 1 / ((9 : ℝ) ^ K * 2 ^ M) with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  set Bad : ℤ → ℤ → Prop := fun x y => Tri 0 (M : ℤ) u x y with hBad
  have hblk : Blk Bad 5 0 (M : ℤ) u := ⟨hu0, fun _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩
  have hin : ∀ x y : ℤ, 0 ≤ x → x ≤ K → 0 ≤ y → y ≤ M → Bad x y := by
    intro x y hx hxK hy hyM
    show Tri 0 (M : ℤ) u x y
    rw [tri_iff]
    refine ⟨hx, hyM, ?_⟩
    have e1 : (9 : ℝ) ^ (x - 0).toNat ≤ 9 ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (2 : ℝ) ^ ((M : ℤ) - y).toNat ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (9 : ℝ) ^ (x - 0).toNat * 2 ^ ((M : ℤ) - y).toNat * u ≤ 9 ^ K * 2 ^ M * u := by
          gcongr
      _ = 1 := by rw [hu]; field_simp
  have hK1 : 1 ≤ K := by omega
  have hbound := hC Bad 3 (8 * K) le_rfl (by norm_num)
    (fun x y h _ => ⟨0, M, u, hblk, h⟩) K 0 0 hK1 (by push_cast; linarith)
  have hlow := qrec_lower (Bad := Bad) hlam hin K 0 0 le_rfl (by simp) le_rfl
  simp only [Int.toNat_zero, pow_zero, mul_one] at hlow
  have hhalf : (1 : ℝ) / 2 ≤ Qrec (wt (WB Bad) lam) (fun _ _ => 1) K 0 0 := by
    have := nine_pow_mul_le K
    rw [← hM] at this
    linarith
  have hKA : (K : ℝ) ≤ (K : ℝ) ^ A := by
    have := Real.rpow_le_rpow_of_exponent_le (x := (K : ℝ)) (by exact_mod_cast hK1) hA
    rwa [Real.rpow_one] at this
  have hKC : 2 * C < K := by
    have := Nat.le_ceil (2 * C)
    rw [hK]; push_cast; linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith [mul_le_mul hKA hhalf (by norm_num) (le_trans hK0 hKA)]

end CollatzConjecture.SlopedProp78Fails
