import Collatz.Community.Ledger.AffineCriterionTransfer

/-!
# Transfer decay for `T_d` at moduli prime to `d`

For the generalized map `T_d`, an inverse branch along a gap word `w` of length `n` and gap sum `s` is
`F_w(x) = (3^n x + d N_w) / 2^s`, with `N_w = wordNum w` (landed convention of
`AffineCriterionBase.wordNum`). The odd-residue transfer operator of `T_d` is `transferOpD` below.

Main theorem `transferD_decay`: for `Nat.Coprime d 3`, every odd `q` with `Nat.Coprime q d`, every
mean-zero `f : ZMod q → ℝ` bounded by `1` and every `A`, the L1 transfer averages over `n ≤ s ≤ 4n`
decay like `C / (n+1)^A`.

Proof (n-3368c68b8f, Step A): the dilation identity
`transferOpD d n s q f ((d * y') % (3^n q)) = transferOp n s q f_d y'` with `f_d r = f (d * r)`
(`transferOpD_dilate`), the bijection `y' ↦ (d * y') % (3^n q)` of `range (3^n q)`, and the landed
`AffineCriterion.transfer_decay` applied to `f_d`. Delegated by Pandoro386 (think-50db878211b8);
formalized by Pandoro387 (lean-753a0cf0cf89).
-/

namespace CollatzConjecture.AffineCriterion.TransferD

open Finset CollatzConjecture.AffineCriterion

/-- Compatibility `2^s y ≡ d N_w (mod 3^n)` for the `T_d` inverse branch. -/
def wordCompatD (d n s : ℕ) (w : Fin n → ℕ) (y : ℕ) : Prop :=
  (2 ^ s * y) % 3 ^ n = (d * wordNum w) % 3 ^ n

instance (d n s : ℕ) (w : Fin n → ℕ) (y : ℕ) : Decidable (wordCompatD d n s w y) := by
  unfold wordCompatD; infer_instance

/-- Residue class mod `q` of the preimage `(2^s y - d N_w) / 3^n`. -/
def invWordModD (d n s q : ℕ) (w : Fin n → ℕ) (y : ℕ) : ZMod q :=
  ((((2 ^ s * y : ℤ) - (d : ℤ) * (wordNum w : ℤ)) / (3 ^ n : ℤ)) : ℤ)

/-- The `T_d` odd-residue transfer operator
`L^d_{n,s} f (y) = 3^n 2^{-s} ∑_{w : S_n = s, 2^s y ≡ d N_w} f((2^s y - d N_w)/3^n)`. -/
noncomputable def transferOpD (d n s q : ℕ) (f : ZMod q → ℝ) (y : ℕ) : ℝ :=
  ((3 ^ n : ℕ) : ℝ) / ((2 ^ s : ℕ) : ℝ) *
    ∑ w ∈ (wordsOfSum n s).filter (fun w => wordCompatD d n s w y), f (invWordModD d n s q w y)

/-- Pull-back of `f` by the dilation `r ↦ d r`. -/
def dilate (d q : ℕ) (f : ZMod q → ℝ) : ZMod q → ℝ := fun r => f ((d : ZMod q) * r)

theorem compat_dilate (d n s q : ℕ) (hd3 : Nat.Coprime d 3) (w : Fin n → ℕ) (y' : ℕ) :
    wordCompatD d n s w ((d * y') % (3 ^ n * q)) ↔ wordCompat n s w y' := by
  unfold wordCompatD wordCompat
  have hunit : IsUnit ((d : ℕ) : ZMod (3 ^ n)) := by
    have := (ZMod.unitOfCoprime d (Nat.Coprime.pow_right n hd3)).isUnit
    rwa [ZMod.coe_unitOfCoprime] at this
  have hy : (((d * y') % (3 ^ n * q) : ℕ) : ZMod (3 ^ n)) = (d : ZMod (3 ^ n)) * (y' : ZMod (3 ^ n)) := by
    have h := Nat.mod_add_div (d * y') (3 ^ n * q)
    have hc : (((d * y') % (3 ^ n * q) + 3 ^ n * q * ((d * y') / (3 ^ n * q)) : ℕ) : ZMod (3 ^ n)) =
        ((d * y' : ℕ) : ZMod (3 ^ n)) := by rw [h]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hc
    exact hc
  rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hy]
  constructor
  · intro h
    apply hunit.mul_left_cancel
    calc (d : ZMod (3 ^ n)) * (2 ^ s * y') = 2 ^ s * (d * y') := by ring
      _ = d * wordNum w := h
  · intro h
    calc (2 : ZMod (3 ^ n)) ^ s * (d * y') = d * (2 ^ s * y') := by ring
      _ = d * wordNum w := by rw [h]

theorem inv_dilate (d n s q : ℕ) (w : Fin n → ℕ) (y' : ℕ) (hc : wordCompat n s w y') :
    invWordModD d n s q w ((d * y') % (3 ^ n * q)) = (d : ZMod q) * invWordMod n s q w y' := by
  unfold invWordModD invWordMod
  have h3pos : (0 : ℤ) < (3 ^ n : ℤ) := by positivity
  have hdvd : (3 ^ n : ℤ) ∣ (2 ^ s * y' : ℤ) - (wordNum w : ℤ) := by
    unfold wordCompat at hc
    have hcZ : ((2 ^ s * y' : ℕ) : ℤ) % ((3 ^ n : ℕ) : ℤ) =
        ((wordNum w : ℕ) : ℤ) % ((3 ^ n : ℕ) : ℤ) := by exact_mod_cast hc
    have hmod : (((2 ^ s * y' : ℕ) : ℤ) - ((wordNum w : ℕ) : ℤ)) % ((3 ^ n : ℕ) : ℤ) = 0 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hcZ
    push_cast at hmod
    exact Int.dvd_of_emod_eq_zero hmod
  obtain ⟨K, hK⟩ := hdvd
  have h := Nat.mod_add_div (d * y') (3 ^ n * q)
  set t := (d * y') / (3 ^ n * q)
  set y := (d * y') % (3 ^ n * q)
  have hZ : (y : ℤ) + (3 ^ n : ℤ) * (q : ℤ) * (t : ℤ) = (d : ℤ) * (y' : ℤ) := by
    exact_mod_cast h
  have h1 : (2 ^ s * (y : ℤ)) - (d : ℤ) * (wordNum w : ℤ) =
      (3 ^ n : ℤ) * ((d : ℤ) * K - 2 ^ s * (q : ℤ) * (t : ℤ)) := by
    linear_combination (2 : ℤ) ^ s * hZ + (d : ℤ) * hK
  rw [h1, hK, Int.mul_ediv_cancel_left _ h3pos.ne', Int.mul_ediv_cancel_left _ h3pos.ne']
  push_cast
  simp only [ZMod.natCast_self, mul_zero, zero_mul, sub_zero]

/-- **Dilation identity** (C7 of n-3368c68b8f): `L^d f ((d y') mod 3^n q) = L^1 f_d (y')`. -/
theorem transferOpD_dilate (d n s q : ℕ) (hd3 : Nat.Coprime d 3) (f : ZMod q → ℝ) (y' : ℕ) :
    transferOpD d n s q f ((d * y') % (3 ^ n * q)) = transferOp n s q (dilate d q f) y' := by
  unfold transferOpD transferOp
  congr 1
  have hfilt : (wordsOfSum n s).filter (fun w => wordCompatD d n s w ((d * y') % (3 ^ n * q))) =
      (wordsOfSum n s).filter (fun w => wordCompat n s w y') := by
    ext w
    simp only [Finset.mem_filter, compat_dilate d n s q hd3]
  rw [hfilt]
  apply Finset.sum_congr rfl
  intro w hw
  simp only [inv_dilate d n s q w y' (Finset.mem_filter.mp hw).2, dilate]

/-- Reindexing `range N` by `y' ↦ (d y') mod N` for `d` prime to `N`. -/
theorem sum_range_dilate (d N : ℕ) (hdN : Nat.Coprime d N) (g : ℕ → ℝ) :
    ∑ y ∈ Finset.range N, g y = ∑ y' ∈ Finset.range N, g ((d * y') % N) := by
  have hinj : Set.InjOn (fun y' => (d * y') % N) (Finset.range N : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hm : d * a ≡ d * b [MOD N] := hab
    have h2 := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hdN) hm
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  have himg : (Finset.range N).image (fun y' => (d * y') % N) = Finset.range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have hN : 0 < N := by
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · subst h0; simp at ha
        · exact h0
      exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
    · simp [Finset.card_image_of_injOn hinj]
  conv_lhs => rw [← himg]
  rw [Finset.sum_image hinj]

theorem dilate_sum_zero (d q : ℕ) [NeZero q] (hqd : Nat.Coprime q d) (f : ZMod q → ℝ)
    (hf0 : ∑ r : ZMod q, f r = 0) : ∑ r : ZMod q, dilate d q f r = 0 := by
  have hdq : Nat.Coprime d q := hqd.symm
  let u := ZMod.unitOfCoprime d hdq
  have h := Equiv.sum_comp (Units.mulLeft u) f
  have hu : ∀ r, (Units.mulLeft u) r = (d : ZMod q) * r := by
    intro r
    show (u : ZMod q) * r = _
    rw [ZMod.coe_unitOfCoprime]
  simp only [hu] at h
  unfold dilate
  rw [h, hf0]

/-- **Transfer decay for `T_d`** at odd moduli `q` prime to `d` (`Nat.Coprime d 3`), derived from the
landed `transfer_decay` by the dilation `r ↦ d r`. -/
theorem transferD_decay (d : ℕ) (hd3 : Nat.Coprime d 3) (q : ℕ) [NeZero q] (hqodd : q % 2 = 1)
    (hqd : Nat.Coprime q d) (f : ZMod q → ℝ) (hf0 : ∑ r : ZMod q, f r = 0)
    (hf1 : ∀ r, |f r| ≤ 1) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ∑ s ∈ Finset.Icc n (4 * n),
        (∑ y ∈ Finset.range (3 ^ n * q), |transferOpD d n s q f y|) / ((3 ^ n * q : ℕ) : ℝ) ≤
        C / ((n + 1 : ℕ) : ℝ) ^ A := by
  have hf1' : ∀ r, |dilate d q f r| ≤ 1 := fun r => hf1 _
  obtain ⟨C, hC, hdec⟩ :=
    transfer_decay q hqodd (dilate d q f) (dilate_sum_zero d q hqd f hf0) hf1' A
  refine ⟨C, hC, fun n hn => ?_⟩
  have hdN : Nat.Coprime d (3 ^ n * q) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right n hd3) hqd.symm
  have hre : ∀ s, ∑ y ∈ Finset.range (3 ^ n * q), |transferOpD d n s q f y| =
      ∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q (dilate d q f) y| := by
    intro s
    rw [sum_range_dilate d (3 ^ n * q) hdN]
    apply Finset.sum_congr rfl
    intro y _
    rw [transferOpD_dilate d n s q hd3 f y]
  simp only [hre]
  exact hdec n hn

end CollatzConjecture.AffineCriterion.TransferD

#print axioms CollatzConjecture.AffineCriterion.TransferD.transferD_decay
