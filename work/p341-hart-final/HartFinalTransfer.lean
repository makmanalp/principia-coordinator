import Collatz.Community.Ledger.HartOctaveExplicit
import Collatz.Community.Ledger.HartSelfImprove
import Collatz.Community.Ledger.HartLeafBridge
import Collatz.Community.Ledger.HartFluxReal
import Collatz.Community.Ledger.OrientAdjPowerTransfer
import Collatz.Community.Ledger.AffineCriterion

/-!
# Hart Part IV transfer, final assembly (#501 L6d, Pandoro341)

Source: @matthewhart, "A square-root test for every affine pair" (16 Dec, linked from
n-68676185e9), Part II §6–§7 and Part IV. Formalized by Pandoro341 (@mali's coordinator),
backlog #501, plan `work/p333-hart-bridge/L6-PLAN.md` §L6d and `work/p338-hart-octave/REMAINS.md`.

With `a K = adjRate g K = #{x ∈ [2^K, 2^{K+1}) : g x ≠ g (x+1)} / 2^K`:

* `octave_ineq`: from Pandoro338's `adj_octave_explicit` with `λ = 1/32`, `n(K)` maximal with
  `32^n T₀ ≤ K/4`, `T₀ = T_c (1+J)^2`, and the discrepancy window covered by `2r+1` octaves
  (`C_map^J ≤ 2^r`), each bounded by a hypothesis `discrepCount g P Q (2^k) ≤ Cd 2^k / k^p`:
  `a K ≤ C₃ (1+J) η^J max_{[K/2, K+2]} a + C_J K^{-p}` for `K ≥ K₀(J)`, `C₃` free of `J`.
* `octave_ineq_pow`: the same with coefficient `C₃ (1+J)^(2+2p) η^J` (the input of
  Pandoro339's `selfImprove_octave`); `adjRate_decay`: `a K = O(K^{-p})`.
* `orientPowerToAdjPower_of_equidist`: `FinDefect g D₀ → OddModEquidist g → P.norm ≠ Q.norm →
  OrientPowerToAdjPower g P Q` (discrepancy bound from `octave_transfer_rpow`, Pandoro322).
* `orientPowerToAdjPower_reachesOneBool`, `hartOrientTransfer_holds`: the equidistribution
  hypothesis discharged by the landed `oddModEquidist_of_transfer transfer_decay`.

`OrientPowerToAdjPower` is a conditional transfer (an orientation bound at exponent `1/2 + δ`
gives an adjacent-change bound). The orientation bound itself stays an open hypothesis; this
file does not prove Collatz.
-/

namespace CollatzConjecture.AffineCriterion.HartFinal

open CollatzConjecture.AffineCriterion

/-- The adjacent change rate of `g` on the octave `[2^K, 2^{K+1})`. -/
noncomputable def adjRate (g : ℕ → Bool) (K : ℕ) : ℝ :=
  (((Finset.Ico (2 ^ K) (2 * 2 ^ K)).filter (fun x => g x ≠ g (x + 1))).card : ℝ) / 2 ^ K

theorem adjRate_nonneg (g : ℕ → Bool) (K : ℕ) : 0 ≤ adjRate g K := by
  unfold adjRate; positivity

theorem adjRate_le_one (g : ℕ → Bool) (K : ℕ) : adjRate g K ≤ 1 := by
  unfold adjRate
  rw [div_le_one (by positivity)]
  have h1 := Finset.card_filter_le (Finset.Ico (2 ^ K) (2 * 2 ^ K)) (fun x => g x ≠ g (x + 1))
  rw [Nat.card_Ico] at h1
  have h2 : 2 * 2 ^ K - 2 ^ K = 2 ^ K := by omega
  rw [h2] at h1
  exact_mod_cast h1

theorem adjRate_mul (g : ℕ → Bool) (K : ℕ) :
    adjRate g K * 2 ^ K =
      (((Finset.Ico (2 ^ K) (2 * 2 ^ K)).filter (fun x => g x ≠ g (x + 1))).card : ℝ) := by
  unfold adjRate; field_simp

theorem octChanges_eq (g : ℕ → Bool) (l : ℕ) :
    (HartTransfer.ChargeSum.octChanges g l : ℝ) = adjRate g l * 2 ^ l := by
  rw [adjRate_mul]
  unfold HartTransfer.ChargeSum.octChanges HartTransfer.Charge.Changed
  rw [pow_succ']
  norm_cast
  try congr 1

/-- Choice of the depth `n`: maximal with `32^n T₀ ≤ K/4`. -/
theorem exists_octave_n {T₀ K : ℕ} (hT : 0 < T₀) (hK : T₀ ≤ K / 4) :
    ∃ n : ℕ, 32 ^ n * T₀ ≤ K / 4 ∧ K < 128 * T₀ * 32 ^ n := by
  have hq : K / 4 / T₀ ≠ 0 := by
    have : 1 ≤ K / 4 / T₀ := (Nat.one_le_div_iff hT).2 hK
    omega
  refine ⟨Nat.log 32 (K / 4 / T₀), ?_, ?_⟩
  · have h1 := Nat.pow_log_le_self 32 hq
    calc 32 ^ Nat.log 32 (K / 4 / T₀) * T₀ ≤ K / 4 / T₀ * T₀ := Nat.mul_le_mul_right _ h1
      _ ≤ K / 4 := Nat.div_mul_le_self _ _
  · have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 32) (K / 4 / T₀)
    have h3 : K / 4 < 32 ^ (Nat.log 32 (K / 4 / T₀) + 1) * T₀ := by
      rwa [Nat.div_lt_iff_lt_mul hT] at h2
    rw [pow_succ] at h3
    have h4 : K < 4 * (K / 4) + 4 := by omega
    nlinarith

/-- The discrepancies on `[2^a, 2^{a+m})` are at most the sum of the octave counts. -/
theorem disc_Ico_le (g : ℕ → Bool) (P Q : AffineForm) (a m : ℕ) :
    ((Finset.Ico (2 ^ a) (2 ^ (a + m))).filter
        (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))).card ≤
      ∑ i ∈ Finset.range m, discrepCount g P Q (2 ^ (a + i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsub : Finset.Ico (2 ^ a) (2 ^ (a + (m + 1))) =
        Finset.Ico (2 ^ a) (2 ^ (a + m)) ∪ Finset.Ico (2 ^ (a + m)) (2 * 2 ^ (a + m)) := by
      rw [Finset.Ico_union_Ico_eq_Ico]
      · rw [← pow_succ', Nat.add_assoc]
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · omega
    rw [hsub, Finset.filter_union]
    refine (Finset.card_union_le _ _).trans ?_
    unfold discrepCount at ih ⊢
    omega

/-- The discrepancy window `[⌊2^K/C^J⌋, ⌈2^K C^J⌉]` is covered by the `2r+1` octaves from
`2^{K-r}`, when `C^J ≤ 2^r` and `r ≤ K`. -/
theorem disc_Icc_le (g : ℕ → Bool) (P Q : AffineForm) {Cm : ℝ} (hCm : 1 ≤ Cm) {J r K : ℕ}
    (hr : Cm ^ J ≤ 2 ^ r) (hrK : r ≤ K) :
    ((Finset.Icc (Nat.floor (((2 ^ K : ℕ) : ℝ) / Cm ^ J))
        (Nat.ceil (((2 ^ K : ℕ) : ℝ) * Cm ^ J))).filter
      (fun m => g (P.evalNat m) ≠ g (Q.evalNat m))).card ≤
      ∑ i ∈ Finset.range (2 * r + 1), discrepCount g P Q (2 ^ (K - r + i)) := by
  refine le_trans (Finset.card_le_card ?_) (disc_Ico_le g P Q (K - r) (2 * r + 1))
  intro m hm
  rw [Finset.mem_filter] at hm ⊢
  refine ⟨?_, hm.2⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm.1
  have hCJ : 0 < Cm ^ J := pow_pos (by linarith) J
  have hKr : K - r + r = K := Nat.sub_add_cancel hrK
  have hlo : 2 ^ (K - r) ≤ Nat.floor (((2 ^ K : ℕ) : ℝ) / Cm ^ J) := by
    apply Nat.le_floor
    rw [le_div_iff₀ hCJ]
    have e : ((2 ^ K : ℕ) : ℝ) = ((2 ^ (K - r) : ℕ) : ℝ) * 2 ^ r := by
      rw [← hKr]; push_cast; rw [pow_add]; congr 2; omega
    rw [e]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hhi : Nat.ceil (((2 ^ K : ℕ) : ℝ) * Cm ^ J) ≤ 2 ^ (K + r) := by
    apply Nat.ceil_le.2
    push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hlt : 2 ^ (K + r) < 2 ^ (K - r + (2 * r + 1)) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact Finset.mem_Ico.2 ⟨hlo.trans h1, lt_of_le_of_lt (h2.trans hhi) hlt⟩

theorem hart_geom_sum_le (a m : ℕ) :
    ∑ i ∈ Finset.range m, (2 : ℝ) ^ (a + i) ≤ 2 ^ (a + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show a + (m + 1) = a + m + 1 by omega, pow_succ]
    linarith

/-- The covering sum is `≤ Cd 2^{r+2} 2^K / K^p` when every octave count is `≤ Cd 2^k / k^p`. -/
theorem disc_sum_le {g : ℕ → Bool} {P Q : AffineForm} {p Cd : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hCd : 0 ≤ Cd) {k₁ : ℕ}
    (hd : ∀ k ≥ k₁, (discrepCount g P Q (2 ^ k) : ℝ) ≤ Cd * 2 ^ k / (k : ℝ) ^ p)
    {r K : ℕ} (hK1 : k₁ + r ≤ K) (hK2 : 2 * r + 1 ≤ K) :
    (∑ i ∈ Finset.range (2 * r + 1), (discrepCount g P Q (2 ^ (K - r + i)) : ℝ)) ≤
      Cd * 2 ^ (r + 2) * 2 ^ K / (K : ℝ) ^ p := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKp : 0 < (K : ℝ) ^ p := Real.rpow_pos_of_pos hKpos p
  have hterm : ∀ i ∈ Finset.range (2 * r + 1), (discrepCount g P Q (2 ^ (K - r + i)) : ℝ) ≤
      2 * Cd / (K : ℝ) ^ p * (2 : ℝ) ^ (K - r + i) := by
    intro i _
    have hk := hd (K - r + i) (by omega)
    have hkpos : (0 : ℝ) < ((K - r + i : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - r + i by omega)
    have hkp : 0 < ((K - r + i : ℕ) : ℝ) ^ p := Real.rpow_pos_of_pos hkpos p
    have hK2k : (K : ℝ) ≤ 2 * ((K - r + i : ℕ) : ℝ) := by
      exact_mod_cast (show K ≤ 2 * (K - r + i) by omega)
    have hpow : (K : ℝ) ^ p ≤ 2 * ((K - r + i : ℕ) : ℝ) ^ p := by
      calc (K : ℝ) ^ p ≤ (2 * ((K - r + i : ℕ) : ℝ)) ^ p :=
            Real.rpow_le_rpow hKpos.le hK2k hp0
        _ = 2 ^ p * ((K - r + i : ℕ) : ℝ) ^ p := Real.mul_rpow (by norm_num) hkpos.le
        _ ≤ 2 ^ (1 : ℝ) * ((K - r + i : ℕ) : ℝ) ^ p := by
            gcongr
            · norm_num
        _ = 2 * ((K - r + i : ℕ) : ℝ) ^ p := by rw [Real.rpow_one]
    refine hk.trans ?_
    rw [div_le_iff₀ hkp]
    have e : 2 * Cd / (K : ℝ) ^ p * 2 ^ (K - r + i) * ((K - r + i : ℕ) : ℝ) ^ p =
        Cd * 2 ^ (K - r + i) * (2 * ((K - r + i : ℕ) : ℝ) ^ p / (K : ℝ) ^ p) := by
      field_simp
    rw [e]
    have h1 : 1 ≤ 2 * ((K - r + i : ℕ) : ℝ) ^ p / (K : ℝ) ^ p := by
      rw [le_div_iff₀ hKp]; linarith
    have h0 : 0 ≤ Cd * 2 ^ (K - r + i) := by positivity
    nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hg := hart_geom_sum_le (K - r) (2 * r + 1)
  have e2 : (2 : ℝ) ^ (K - r + (2 * r + 1)) = 2 ^ (r + 1) * 2 ^ K := by
    rw [← pow_add]; congr 1; omega
  rw [e2] at hg
  calc 2 * Cd / (K : ℝ) ^ p * ∑ i ∈ Finset.range (2 * r + 1), (2 : ℝ) ^ (K - r + i)
      ≤ 2 * Cd / (K : ℝ) ^ p * (2 ^ (r + 1) * 2 ^ K) := by gcongr
    _ = Cd * 2 ^ (r + 2) * 2 ^ K / (K : ℝ) ^ p := by rw [pow_succ _ (r + 1)]; ring

/-- Pure real arithmetic of the octave inequality: from the explicit bound of
`adj_octave_explicit`, divided by `X = 2^K`. -/
theorem octave_arith {cnt X K Kp Cs ηJ H L L0 T0 e E S S' J lk t dc Dc0 : ℝ}
    (hA : cnt ≤ (Cs * ηJ * X + 2 * H) * (L + 48 * e * (2 * E + 5) * S) +
        lk * (2 * t * L + 8 * e * (2 * E + 5) * (2 * E + 1) * t * S) + 2 * J * H * dc)
    (hX0 : 0 < X) (hK0 : 0 < K) (hKX : K ≤ X) (hKp0 : 0 < Kp) (hKpK : Kp ≤ K)
    (hCs : 0 ≤ Cs) (hηJ : 0 ≤ ηJ) (hH : 0 ≤ H) (hL0 : 0 ≤ L) (hL1 : L ≤ L0)
    (hLK : L * K ≤ L0 * (128 * T0)) (hT0 : 0 ≤ T0) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hE : 0 ≤ E) (hS0 : 0 ≤ S)
    (hS : S ≤ S' * (1 + J)) (hJ : 0 ≤ J) (hlk : 0 ≤ lk) (ht0 : 0 ≤ t) (htK : t * K ≤ 2 * X)
    (hdc : dc ≤ Dc0 * X / Kp) :
    cnt / X ≤ Cs * 48 * (2 * E + 5) * S' * (1 + J) * ηJ * e +
      (Cs * ηJ * (L0 * (128 * T0)) + 2 * H * (L0 + 48 * (2 * E + 5) * S) +
        lk * (2 * 2 * L0 + 2 * (8 * (2 * E + 5) * (2 * E + 1) * S)) + 2 * J * H * Dc0) / Kp := by
  have hW : 1 ≤ X / K := by rw [le_div_iff₀ hK0]; linarith
  have hL00 : 0 ≤ L0 := hL0.trans hL1
  -- the seven pieces
  have p1 : Cs * ηJ * X * (48 * e * (2 * E + 5) * S) ≤
      Cs * 48 * (2 * E + 5) * S' * (1 + J) * ηJ * e * X := by
    have : Cs * ηJ * X * (48 * e * (2 * E + 5) * S) ≤
        Cs * ηJ * X * (48 * e * (2 * E + 5) * (S' * (1 + J))) := by gcongr
    linarith [show Cs * ηJ * X * (48 * e * (2 * E + 5) * (S' * (1 + J))) =
      Cs * 48 * (2 * E + 5) * S' * (1 + J) * ηJ * e * X by ring]
  have hXL : X * L ≤ L0 * (128 * T0) * (X / K) := by
    rw [mul_div_assoc', le_div_iff₀ hK0]
    calc X * L * K = X * (L * K) := by ring
      _ ≤ X * (L0 * (128 * T0)) := by gcongr
      _ = L0 * (128 * T0) * X := by ring
  have p2 : Cs * ηJ * X * L ≤ Cs * ηJ * (L0 * (128 * T0)) * (X / K) := by
    have := mul_le_mul_of_nonneg_left hXL (mul_nonneg hCs hηJ)
    linarith [show Cs * ηJ * (X * L) = Cs * ηJ * X * L by ring,
      show Cs * ηJ * (L0 * (128 * T0) * (X / K)) = Cs * ηJ * (L0 * (128 * T0)) * (X / K) by ring]
  have hq0 : 0 ≤ L0 + 48 * (2 * E + 5) * S := by positivity
  have p3 : 2 * H * (L + 48 * e * (2 * E + 5) * S) ≤
      2 * H * (L0 + 48 * (2 * E + 5) * S) * (X / K) := by
    have h1 : L + 48 * e * (2 * E + 5) * S ≤ L0 + 48 * (2 * E + 5) * S := by
      have : 48 * e * (2 * E + 5) * S ≤ 48 * 1 * (2 * E + 5) * S := by gcongr
      linarith
    calc 2 * H * (L + 48 * e * (2 * E + 5) * S) ≤ 2 * H * (L0 + 48 * (2 * E + 5) * S) := by
          gcongr
      _ = 2 * H * (L0 + 48 * (2 * E + 5) * S) * 1 := by ring
      _ ≤ 2 * H * (L0 + 48 * (2 * E + 5) * S) * (X / K) := by gcongr
  have htW : t ≤ 2 * (X / K) := by
    rw [mul_div_assoc', le_div_iff₀ hK0]; linarith
  have p4 : lk * (2 * t * L + 8 * e * (2 * E + 5) * (2 * E + 1) * t * S) ≤
      lk * (2 * 2 * L0 + 2 * (8 * (2 * E + 5) * (2 * E + 1) * S)) * (X / K) := by
    have h1 : 2 * t * L ≤ 2 * (2 * (X / K)) * L0 := by gcongr
    have h2 : 8 * e * (2 * E + 5) * (2 * E + 1) * t * S ≤
        8 * 1 * (2 * E + 5) * (2 * E + 1) * (2 * (X / K)) * S := by gcongr
    have h3 : 2 * t * L + 8 * e * (2 * E + 5) * (2 * E + 1) * t * S ≤
        (2 * 2 * L0 + 2 * (8 * (2 * E + 5) * (2 * E + 1) * S)) * (X / K) := by
      linarith [show 2 * (2 * (X / K)) * L0 + 8 * 1 * (2 * E + 5) * (2 * E + 1) * (2 * (X / K)) * S =
        (2 * 2 * L0 + 2 * (8 * (2 * E + 5) * (2 * E + 1) * S)) * (X / K) by ring]
    have := mul_le_mul_of_nonneg_left h3 hlk
    linarith [show lk * ((2 * 2 * L0 + 2 * (8 * (2 * E + 5) * (2 * E + 1) * S)) * (X / K)) =
      lk * (2 * 2 * L0 + 2 * (8 * (2 * E + 5) * (2 * E + 1) * S)) * (X / K) by ring]
  have p5 : 2 * J * H * dc ≤ 2 * J * H * (Dc0 * X / Kp) := by
    have : 0 ≤ 2 * J * H := by positivity
    exact mul_le_mul_of_nonneg_left hdc this
  -- assemble
  set Bc := Cs * ηJ * (L0 * (128 * T0)) + 2 * H * (L0 + 48 * (2 * E + 5) * S) +
    lk * (2 * 2 * L0 + 2 * (8 * (2 * E + 5) * (2 * E + 1) * S)) with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  have htot : cnt ≤ Cs * 48 * (2 * E + 5) * S' * (1 + J) * ηJ * e * X + Bc * (X / K) +
      2 * J * H * (Dc0 * X / Kp) := by
    have hexp : (Cs * ηJ * X + 2 * H) * (L + 48 * e * (2 * E + 5) * S) +
        lk * (2 * t * L + 8 * e * (2 * E + 5) * (2 * E + 1) * t * S) + 2 * J * H * dc =
        Cs * ηJ * X * (48 * e * (2 * E + 5) * S) + Cs * ηJ * X * L +
          2 * H * (L + 48 * e * (2 * E + 5) * S) +
          lk * (2 * t * L + 8 * e * (2 * E + 5) * (2 * E + 1) * t * S) + 2 * J * H * dc := by
      ring
    have hB : Bc * (X / K) = Cs * ηJ * (L0 * (128 * T0)) * (X / K) +
        2 * H * (L0 + 48 * (2 * E + 5) * S) * (X / K) +
        lk * (2 * 2 * L0 + 2 * (8 * (2 * E + 5) * (2 * E + 1) * S)) * (X / K) := by
      rw [hBc]; ring
    linarith
  have hXK : X / K ≤ X / Kp := div_le_div_of_nonneg_left hX0.le hKp0 hKpK
  have hBK : Bc * (X / K) ≤ Bc * (X / Kp) := mul_le_mul_of_nonneg_left hXK hBc0
  rw [div_le_iff₀ hX0]
  have e2 : (Cs * 48 * (2 * E + 5) * S' * (1 + J) * ηJ * e + (Bc + 2 * J * H * Dc0) / Kp) * X =
      Cs * 48 * (2 * E + 5) * S' * (1 + J) * ηJ * e * X + Bc * (X / Kp) +
        2 * J * H * (Dc0 * X / Kp) := by
    field_simp
    ring
  rw [e2]
  linarith

open HartTransfer.Sample in
/-- **The octave inequality, clean form (#501 L6d).** For a finitely defective `g`, a
leaf-grouped steering guarantee `G` for `(P, Q)`, and a discrepancy bound
`discrepCount g P Q (2^k) ≤ Cd 2^k / k^p` for large `k` (`0 ≤ p ≤ 1`), there is `C₃ ≥ 0`
(independent of `J`) such that for every `J ≥ 1`, for large `K`,
`a K ≤ C₃ (1+J) η^J · max_{l ∈ [K/2, K+2]} a l + C_J K^{-p}`, `a = adjRate g`. -/
theorem octave_ineq {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {P Q : AffineForm}
    (G : LeafGroupingGuarantee P Q) {p Cd : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hCd : 0 ≤ Cd)
    {k₁ : ℕ} (hd : ∀ k ≥ k₁, (discrepCount g P Q (2 ^ k) : ℝ) ≤ Cd * 2 ^ k / (k : ℝ) ^ p) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ J : ℕ, 1 ≤ J → ∃ K₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ K, K₀ ≤ K →
      adjRate g K ≤ C₃ * (1 + (J : ℝ)) * G.η ^ J *
          (Finset.Icc (K / 2) (K + 2)).sup' (Finset.nonempty_Icc.2 (by omega)) (adjRate g) +
        C * (K : ℝ) ^ (-p) := by
  have hρ0 := rhoConst_pos
  have hρ1 := rhoConst_lt_one
  obtain ⟨c0, hc0⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hρ1
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 64) hρ1
  have hC₀ : 1 ≤ c0 + 1 := by omega
  have hρC : rhoConst ^ (c0 + 1) ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)).trans hc0.le
  set lam : ℝ := 1 / 32 with hlamdef
  have hlam : 0 < lam := by norm_num [hlamdef]
  have hlam8 : lam ≤ 1 / 8 := by norm_num [hlamdef]
  set M : ℝ := max 1
    ((2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / lam) ^ 2) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / lam) ^ 2 ≤ M :=
    le_max_right _ _
  have hM0 : 0 < M := by linarith
  set E : ℕ := ⌈M ^ 2⌉₊ with hEdef
  have hME : M ^ 2 ≤ E := Nat.le_ceil _
  set U : ℕ := ⌈(20 * Real.log M + 13) ^ 2⌉₊ with hUdef
  set Tc : ℕ := (c0 + 1) * (1 + G.C₂) ^ 2 + U * (1 + G.C₂) ^ 2 + m0 + 1 with hTcdef
  set S' : ℝ := (2 * (Real.sqrt Tc * Real.log M) + 1) * (1 + 48 * EV0Const / M) with hS'def
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hEV := HartTransfer.ChargeSum.EV0Const_nonneg
  have hS'0 : 0 ≤ S' := by positivity
  have hCs := G.hC_surv
  have hη0 := G.hη_pos
  refine ⟨G.C_surv * 48 * (2 * E + 5) * S', by positivity, ?_⟩
  intro J hJ
  set T₀ : ℕ := Tc * (1 + J) ^ 2 with hT₀def
  set H : ℕ := G.M₀ ^ J * 2 ^ (G.L₁ * J) with hHdef
  set Z : ℕ := 2 * H * (D₀ + 2 * E + 3 + 2 ^ (G.C₂ * (1 + J))) with hZdef
  set Y : ℕ := ⌈((D₀ + 1 : ℕ) : ℝ) * G.C_map ^ (2 * J)⌉₊ with hYdef
  set r : ℕ := ⌈G.C_map ^ J⌉₊ with hrdef
  set L0 : ℝ := 2 * EV0Const / M with hL0def
  set S : ℝ := (2 * (Real.sqrt (T₀ : ℝ) * Real.log M) + 1) * (1 + 48 * EV0Const / M) with hSdef
  set lk : ℝ := ((G.leafKeys J).card : ℝ) with hlkdef
  set Dc0 : ℝ := Cd * 2 ^ (r + 2) with hDc0def
  set Bc : ℝ := G.C_surv * G.η ^ J * (L0 * (128 * (T₀ : ℝ))) +
    2 * (H : ℝ) * (L0 + 48 * (2 * E + 5) * S) +
    lk * (2 * 2 * L0 + 2 * (8 * (2 * E + 5) * (2 * E + 1) * S)) + 2 * J * (H : ℝ) * Dc0
    with hBcdef
  have hS0 : 0 ≤ S := by positivity
  have hBc0 : 0 ≤ Bc := by positivity
  refine ⟨4 * T₀ + 4 * Z + Y + 2 * r + 1 + k₁, Bc, hBc0, ?_⟩
  intro K hK
  set ε := (Finset.Icc (K / 2) (K + 2)).sup' (Finset.nonempty_Icc.2 (by omega)) (adjRate g)
    with hεdef
  have hε0 : 0 ≤ ε := (adjRate_nonneg g K).trans
    (Finset.le_sup' (adjRate g) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  have hε1 : ε ≤ 1 := Finset.sup'_le _ _ (fun l _ => adjRate_le_one g l)
  have hoct : ∀ l, K / 2 ≤ l → l ≤ K + 2 →
      (HartTransfer.ChargeSum.octChanges g l : ℝ) ≤ ε * 2 ^ l := by
    intro l h1 h2
    rw [octChanges_eq]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' (adjRate g) (Finset.mem_Icc.2 ⟨h1, h2⟩)) (by positivity)
  have hTc1 : 1 ≤ Tc := by omega
  have hTcT : Tc ≤ T₀ := Nat.le_mul_of_pos_right _ (by positivity)
  have hT0pos : 0 < T₀ := by omega
  obtain ⟨n, htn, hKn⟩ := exists_octave_n hT0pos (show T₀ ≤ K / 4 by omega)
  -- the hypotheses of `adj_octave_explicit`
  have hB : 1 + G.C₂ * (1 + J) ≤ (1 + G.C₂) * (1 + J) := by nlinarith
  have hT₀ : (c0 + 1) * (1 + G.C₂ * (1 + J)) ^ 2 ≤ T₀ := by
    calc (c0 + 1) * (1 + G.C₂ * (1 + J)) ^ 2 ≤ (c0 + 1) * ((1 + G.C₂) * (1 + J)) ^ 2 := by
          gcongr
      _ = (c0 + 1) * (1 + G.C₂) ^ 2 * (1 + J) ^ 2 := by ring
      _ ≤ Tc * (1 + J) ^ 2 := by gcongr; omega
  have hθ : rhoConst ^ (31 * T₀) ≤ lam / 2 := by
    have : rhoConst ^ (31 * T₀) ≤ rhoConst ^ m0 :=
      pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    rw [hlamdef]; linarith
  have hT₀' : (20 * Real.log M + 13) ^ 2 * (1 + ((G.C₂ * (1 + J) : ℕ) : ℝ)) ^ 2 ≤ T₀ := by
    have hU : (20 * Real.log M + 13) ^ 2 ≤ (U : ℝ) := Nat.le_ceil _
    have hB' : (1 + ((G.C₂ * (1 + J) : ℕ) : ℝ)) ≤ ((1 + G.C₂ : ℕ) : ℝ) * ((1 + J : ℕ) : ℝ) := by
      exact_mod_cast hB
    have hN : U * (1 + G.C₂) ^ 2 * (1 + J) ^ 2 ≤ T₀ := by
      calc U * (1 + G.C₂) ^ 2 * (1 + J) ^ 2 ≤ Tc * (1 + J) ^ 2 := by gcongr; omega
        _ = T₀ := rfl
    have hN' : (U : ℝ) * ((1 + G.C₂ : ℕ) : ℝ) ^ 2 * ((1 + J : ℕ) : ℝ) ^ 2 ≤ (T₀ : ℝ) := by
      exact_mod_cast hN
    calc (20 * Real.log M + 13) ^ 2 * (1 + ((G.C₂ * (1 + J) : ℕ) : ℝ)) ^ 2
        ≤ (U : ℝ) * (((1 + G.C₂ : ℕ) : ℝ) * ((1 + J : ℕ) : ℝ)) ^ 2 := by gcongr
      _ = (U : ℝ) * ((1 + G.C₂ : ℕ) : ℝ) ^ 2 * ((1 + J : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ T₀ := hN'
  have hHD : Z ≤ 2 ^ (K / 4) :=
    (Nat.lt_two_pow_self (n := Z)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hX : ((D₀ + 1 : ℕ) : ℝ) * G.C_map ^ (2 * J) ≤ ((2 ^ K : ℕ) : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (Nat.lt_two_pow_self (n := Y)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hr : G.C_map ^ J ≤ 2 ^ r := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have hA := G.adj_octave_explicit hdef hJ K hC₀ hρC hT₀ hlam hlam8 hθ hM1 hM hME hε0 hT₀' n
    htn hHD hX hoct
  rw [← hHdef, ← hSdef, ← hlkdef] at hA
  -- the discrepancy term
  have hdisc := disc_Icc_le g P Q G.hC_map hr (show r ≤ K by omega)
  have hsum := disc_sum_le hp0 hp1 hCd hd (r := r) (K := K) (by omega) (by omega)
  have hXc : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; ring
  have hdc : (((Finset.Icc (Nat.floor (((2 ^ K : ℕ) : ℝ) / G.C_map ^ J))
        (Nat.ceil (((2 ^ K : ℕ) : ℝ) * G.C_map ^ J))).filter
      (fun m => g (P.evalNat m) ≠ g (Q.evalNat m))).card : ℝ) ≤
      Dc0 * ((2 ^ K : ℕ) : ℝ) / (K : ℝ) ^ p := by
    have h1 : (((Finset.Icc (Nat.floor (((2 ^ K : ℕ) : ℝ) / G.C_map ^ J))
        (Nat.ceil (((2 ^ K : ℕ) : ℝ) * G.C_map ^ J))).filter
      (fun m => g (P.evalNat m) ≠ g (Q.evalNat m))).card : ℝ) ≤
        ∑ i ∈ Finset.range (2 * r + 1), (discrepCount g P Q (2 ^ (K - r + i)) : ℝ) := by
      exact_mod_cast hdisc
    calc _ ≤ _ := h1.trans hsum
      _ = Dc0 * ((2 ^ K : ℕ) : ℝ) / (K : ℝ) ^ p := by rw [hXc, hDc0def]
  -- remaining scalar facts
  have hK1 : 1 ≤ K := by omega
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hX0 : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by positivity
  have hKX : (K : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
  have hKp0 : 0 < (K : ℝ) ^ p := Real.rpow_pos_of_pos hK0 p
  have hKpK : (K : ℝ) ^ p ≤ K := by
    calc (K : ℝ) ^ p ≤ (K : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK1) hp1
      _ = K := Real.rpow_one _
  have hηJ : 0 ≤ G.η ^ J := pow_nonneg hη0.le J
  have hln : lam ^ n ≤ 1 := pow_le_one₀ hlam.le (by norm_num [hlamdef])
  have hL0 : 0 ≤ lam ^ n * (2 * EV0Const) / M := by positivity
  have hL1 : lam ^ n * (2 * EV0Const) / M ≤ L0 := by
    rw [hL0def]
    calc lam ^ n * (2 * EV0Const) / M ≤ 1 * (2 * EV0Const) / M := by gcongr
      _ = 2 * EV0Const / M := by ring
  have hLK : lam ^ n * (2 * EV0Const) / M * K ≤ L0 * (128 * (T₀ : ℝ)) := by
    have hKr : (K : ℝ) < 128 * (T₀ : ℝ) * 32 ^ n := by exact_mod_cast hKn
    have hl32 : lam ^ n * 32 ^ n = 1 := by rw [hlamdef, ← mul_pow]; norm_num
    have hlK : lam ^ n * K ≤ 128 * (T₀ : ℝ) := by
      calc lam ^ n * K ≤ lam ^ n * (128 * (T₀ : ℝ) * 32 ^ n) := by gcongr
        _ = 128 * (T₀ : ℝ) * (lam ^ n * 32 ^ n) := by ring
        _ = 128 * (T₀ : ℝ) := by rw [hl32, mul_one]
    have hL00 : 0 ≤ L0 := by positivity
    calc lam ^ n * (2 * EV0Const) / M * K = (lam ^ n * K) * L0 := by rw [hL0def]; ring
      _ ≤ (128 * (T₀ : ℝ)) * L0 := by gcongr
      _ = L0 * (128 * (T₀ : ℝ)) := by ring
  have hS : S ≤ S' * (1 + J) := by
    have hsq : Real.sqrt (T₀ : ℝ) = Real.sqrt Tc * (1 + J) := by
      rw [hT₀def]; push_cast
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hq : 0 ≤ 1 + 48 * EV0Const / M := by positivity
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have ha : 0 ≤ Real.sqrt Tc * Real.log M := by positivity
    rw [hSdef, hS'def, hsq]
    have h1 : 2 * (Real.sqrt Tc * (1 + J) * Real.log M) + 1 ≤
        (2 * (Real.sqrt Tc * Real.log M) + 1) * (1 + J) := by
      have e : (2 * (Real.sqrt Tc * Real.log M) + 1) * (1 + J) =
          2 * (Real.sqrt Tc * (1 + J) * Real.log M) + 1 + J := by ring
      linarith
    calc (2 * (Real.sqrt Tc * (1 + J) * Real.log M) + 1) * (1 + 48 * EV0Const / M)
        ≤ ((2 * (Real.sqrt Tc * Real.log M) + 1) * (1 + J)) * (1 + 48 * EV0Const / M) := by
          gcongr
      _ = (2 * (Real.sqrt Tc * Real.log M) + 1) * (1 + 48 * EV0Const / M) * (1 + J) := by ring
  have htK : (2 : ℝ) ^ (32 ^ n * T₀) * K ≤ 2 * ((2 ^ K : ℕ) : ℝ) := by
    have h1 : 2 ^ (32 ^ n * T₀) ≤ 2 ^ (K / 4) := Nat.pow_le_pow_right (by norm_num) htn
    have h2 : K ≤ 2 * 2 ^ (K - K / 4) := by
      have := Nat.lt_two_pow_self (n := K - K / 4); omega
    have h3 : 2 ^ (K / 4) * 2 ^ (K - K / 4) = 2 ^ K := by rw [← pow_add]; congr 1; omega
    have h4 : 2 ^ (32 ^ n * T₀) * K ≤ 2 * 2 ^ K :=
      calc 2 ^ (32 ^ n * T₀) * K ≤ 2 ^ (K / 4) * (2 * 2 ^ (K - K / 4)) := Nat.mul_le_mul h1 h2
        _ = 2 * 2 ^ K := by rw [← h3]; ring
    exact_mod_cast h4
  have key := octave_arith hA hX0 hK0 hKX hKp0 hKpK hCs hηJ (Nat.cast_nonneg H) hL0 hL1 hLK
    (Nat.cast_nonneg T₀) hε0 hε1 (Nat.cast_nonneg E) hS0 hS (Nat.cast_nonneg J)
    (Nat.cast_nonneg _) (by positivity) htK hdc
  have hadj : adjRate g K = (((Finset.Ico (2 ^ K) (2 * 2 ^ K)).filter
      (fun x => g x ≠ g (x + 1))).card : ℝ) / ((2 ^ K : ℕ) : ℝ) := by
    unfold adjRate; rw [hXc]
  rw [hadj, Real.rpow_neg hK0.le]
  refine key.trans (le_of_eq ?_)
  rw [hBcdef]
  ring

/-- The octave inequality in exactly the form consumed by `selfImprove_octave`
(coefficient `C₃ (1+J)^(2+2p) η^J`). -/
theorem octave_ineq_pow {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {P Q : AffineForm}
    (G : LeafGroupingGuarantee P Q) {p Cd : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hCd : 0 ≤ Cd)
    {k₁ : ℕ} (hd : ∀ k ≥ k₁, (discrepCount g P Q (2 ^ k) : ℝ) ≤ Cd * 2 ^ k / (k : ℝ) ^ p) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ J : ℕ, 1 ≤ J → ∃ K₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ K, K₀ ≤ K →
      adjRate g K ≤ C₃ * (1 + (J : ℝ)) ^ (2 + 2 * p) * G.η ^ J *
          (Finset.Icc (K / 2) (K + 2)).sup' (Finset.nonempty_Icc.2 (by omega)) (adjRate g) +
        C * (K : ℝ) ^ (-p) := by
  obtain ⟨C₃, hC₃, h⟩ := octave_ineq hdef G hp0 hp1 hCd hd
  refine ⟨C₃, hC₃, fun J hJ => ?_⟩
  obtain ⟨K₀, C, hC, hK⟩ := h J hJ
  refine ⟨K₀, C, hC, fun K hK₀ => (hK K hK₀).trans ?_⟩
  have hJ1 : (1 : ℝ) ≤ 1 + (J : ℝ) := by have := Nat.cast_nonneg (α := ℝ) J; linarith
  have hpow : 1 + (J : ℝ) ≤ (1 + (J : ℝ)) ^ (2 + 2 * p) := by
    calc 1 + (J : ℝ) = (1 + (J : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 + (J : ℝ)) ^ (2 + 2 * p) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
  have hsup : 0 ≤ (Finset.Icc (K / 2) (K + 2)).sup' (Finset.nonempty_Icc.2 (by omega))
      (adjRate g) :=
    (adjRate_nonneg g K).trans (Finset.le_sup' (adjRate g) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  have hη := G.hη_pos.le
  gcongr

/-- **Self-improvement applied**: under the hypotheses of `octave_ineq`, `a K = O(K^{-p})`. -/
theorem adjRate_decay {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {P Q : AffineForm}
    (G : LeafGroupingGuarantee P Q) {p Cd : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hCd : 0 ≤ Cd)
    {k₁ : ℕ} (hd : ∀ k ≥ k₁, (discrepCount g P Q (2 ^ k) : ℝ) ≤ Cd * 2 ^ k / (k : ℝ) ^ p) :
    ∃ C' : ℝ, ∀ K : ℕ, 1 ≤ K → adjRate g K ≤ C' * (K : ℝ) ^ (-p) := by
  obtain ⟨C₃, hC₃, h⟩ := octave_ineq_pow hdef G hp0 hp1 hCd hd
  exact HartSelfImprove.selfImprove_octave (adjRate g) 1 G.η C₃ p (adjRate_nonneg g)
    (adjRate_le_one g) G.hη_pos G.hη_lt hC₃ hp0 h

/-- **Hart's Part IV transfer for one label and one pair**, with fixed odd-modulus
equidistribution of `g` as an explicit hypothesis: `OrientPowerToAdjPower g P Q`. -/
theorem orientPowerToAdjPower_of_equidist {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    (heq : OddModEquidist g) {P Q : AffineForm} (hne : P.norm ≠ Q.norm) :
    OrientAdjPower.OrientPowerToAdjPower g P Q := by
  obtain ⟨G⟩ := exists_leafGroupingGuarantee P Q hne
  intro δ hδ C k₀ horient
  have hm0 : 0 ≤ min δ (1 / 4) := le_min hδ.le (by norm_num)
  have hm1 : min δ (1 / 4) ≤ δ := min_le_left _ _
  have hm2 : min δ (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hp0 : (0 : ℝ) ≤ 1 / 2 + min δ (1 / 4) := by linarith
  have hp1 : (1 : ℝ) / 2 + min δ (1 / 4) ≤ 1 := by linarith
  have hβ : (0 : ℝ) ≤ 1 / 2 + δ := by linarith
  obtain ⟨C', k₁, hC'⟩ :=
    HartFluxReal.octave_transfer_rpow hdef.toHasFinDefects heq P Q hβ C k₀ horient
  have hd : ∀ k ≥ max k₁ 1, (discrepCount g P Q (2 ^ k) : ℝ) ≤
      max C' 0 * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + min δ (1 / 4)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_of_max_le_right hk)
    have hkp : 0 < (k : ℝ) ^ ((1 : ℝ) / 2 + min δ (1 / 4)) :=
      Real.rpow_pos_of_pos (by linarith) _
    have hle : (k : ℝ) ^ ((1 : ℝ) / 2 + min δ (1 / 4)) ≤ (k : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    calc (discrepCount g P Q (2 ^ k) : ℝ) ≤ C' * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
          hC' k (le_of_max_le_left hk)
      _ ≤ max C' 0 * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
          gcongr; exact le_max_left _ _
      _ ≤ max C' 0 * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + min δ (1 / 4)) :=
          div_le_div_of_nonneg_left (by positivity) hkp hle
  obtain ⟨C'', hC''⟩ := adjRate_decay hdef G hp0 hp1 (le_max_right C' 0) hd
  refine ⟨C'', 1, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [pow_succ', ← adjRate_mul]
  calc adjRate g k * 2 ^ k ≤ C'' * (k : ℝ) ^ (-((1 : ℝ) / 2 + min δ (1 / 4))) * 2 ^ k := by
        gcongr; exact hC'' k hk
    _ = C'' * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + min δ (1 / 4)) := by
        rw [Real.rpow_neg hk0]; ring

/-- The transfer for the Collatz label `reachesOneBool` (its fixed odd-modulus equidistribution
is the landed `oddModEquidist_of_transfer transfer_decay`). -/
theorem orientPowerToAdjPower_reachesOneBool {P Q : AffineForm} (hne : P.norm ≠ Q.norm) :
    OrientAdjPower.OrientPowerToAdjPower reachesOneBool P Q :=
  orientPowerToAdjPower_of_equidist reachesOneBool_finDefect
    (oddModEquidist_of_transfer transfer_decay reachesOneBool_finDefect.toHasFinDefects) hne

/-- `HartOrientTransfer` (the universal form, every finitely defective label): each such label
has fixed odd-modulus equidistribution by the landed `oddModEquidist_of_transfer transfer_decay`. -/
theorem hartOrientTransfer_holds : OrientAdjPower.HartOrientTransfer :=
  fun _ _ _ _ hdef hne => orientPowerToAdjPower_of_equidist hdef
    (oddModEquidist_of_transfer transfer_decay hdef.toHasFinDefects) hne

end CollatzConjecture.AffineCriterion.HartFinal

#print axioms CollatzConjecture.AffineCriterion.HartFinal.octave_ineq
#print axioms CollatzConjecture.AffineCriterion.HartFinal.orientPowerToAdjPower_of_equidist
#print axioms CollatzConjecture.AffineCriterion.HartFinal.orientPowerToAdjPower_reachesOneBool
#print axioms CollatzConjecture.AffineCriterion.HartFinal.hartOrientTransfer_holds
