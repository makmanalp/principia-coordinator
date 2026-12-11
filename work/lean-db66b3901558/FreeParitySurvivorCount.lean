import Collatz.Community.Ledger.ParityCylinder

namespace CollatzConjecture.FreeParitySurvivorCount

open CollatzConjecture.ParityCylinder Finset

/-!
# Free-parity survivor count at the original C₂ clock

Formalizes the finite counting lemma of n-7cda39f4f3 (@kelvinleung): for two affine arms
`x_j(t) = u_j + v_j * t` with odd `v_j`, over `2^F` consecutive values of `t`, the number of
`t` for which some arm has a free prefix of length `s ≤ F` with fewer than `s/2 - L/1500` odd
shortcut steps (written exactly as `3000 * odd + 2 * L < 1500 * s`) is at most
`2^(F+1) * F * f^L * ρ^⌊L/750⌋`, where `ρ = 1023/1024`, `f = (ρ + ρ⁻¹)/2 = 2095105/2095104`
and `F ≤ L`.

Ingredients: the parity-vector bijection of `ParityCylinder` (each arm separately sees every
`F`-bit word at most once; no independence between the arms is used), the weight identity
`∑_w ρ^(2·odd(w)) · ρ^(-s) = 2^s f^s`, Markov per prefix, and a union over prefixes and arms.
Also: `f^750 * ρ < 1` and the resulting exponential decay of `f^L ρ^⌊L/750⌋`; the slope bound
for passing words from `3^12 > 2^19`; and the reserve margin identity
`(47/100)(11/46) - (53/100)(5/24) - 19/18000 = 761/828000`.

Not formalized here (still claims of the note): the 160-clock starter, the uniform paired
block certificate, the restriction to the fixed C₂ ternary class, and the tag bound.
-/

/-- Odd letters among the first `s` letters of a parity word. -/
def prefixOdd {F : ℕ} (s : ℕ) (w : Fin F → Fin 2) : ℕ :=
  (univ.filter (fun j : Fin F => j.val < s ∧ w j = 1)).card

/-- Odd shortcut steps among the first `s` steps of the orbit of `n`. -/
def oddPrefix (n s : ℕ) : ℕ :=
  ((range s).filter (fun j => shortcutStep^[j] n % 2 = 1)).card

theorem oddPrefix_eq (F n s : ℕ) (hs : s ≤ F) :
    oddPrefix n s = prefixOdd s (parityCode F n) := by
  have hpc : ∀ j : Fin F, (parityCode F n j = 1) ↔ shortcutStep^[j.val] n % 2 = 1 :=
    fun j => by rw [Fin.ext_iff]; rfl
  unfold oddPrefix prefixOdd
  rw [Finset.card_filter, Finset.card_filter]
  simp only [hpc]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => if j < s ∧ shortcutStep^[j] n % 2 = 1 then 1 else 0) F]
  rw [← Finset.sum_range_add_sum_Ico _ hs]
  have h2 : ∑ j ∈ Ico s F, (if j < s ∧ shortcutStep^[j] n % 2 = 1 then 1 else 0) = 0 :=
    sum_eq_zero (fun j hj => if_neg (fun h => by rw [Finset.mem_Ico] at hj; omega))
  rw [h2, add_zero]
  apply sum_congr rfl
  intro j hj
  have : j < s := mem_range.mp hj
  simp [this]

/-- Weight identity on words: `∑_w c^(odd prefix count) = (1+c)^s · 2^(F-s)`. -/
theorem weight_sum (F s : ℕ) (hs : s ≤ F) (c : ℝ) :
    ∑ w : Fin F → Fin 2, c ^ prefixOdd s w = (1 + c) ^ s * 2 ^ (F - s) := by
  have h1 : ∀ w : Fin F → Fin 2, c ^ prefixOdd s w =
      ∏ j : Fin F, (if j.val < s ∧ w j = 1 then c else 1) := by
    intro w
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  simp only [h1]
  have hps : (∑ x : Fin F → Fin 2, ∏ j : Fin F, (if j.val < s ∧ x j = 1 then c else 1)) =
      ∏ j : Fin F, ∑ b : Fin 2, (if j.val < s ∧ b = 1 then c else 1) := by
    first
      | exact (Fintype.prod_sum (fun (j : Fin F) (b : Fin 2) =>
          if j.val < s ∧ b = 1 then c else 1)).symm
      | (rw [Finset.prod_univ_sum, Fintype.piFinset_univ])
  rw [hps]
  have h2 : ∀ j : Fin F, (∑ b : Fin 2, (if j.val < s ∧ b = 1 then c else 1)) =
      (if j.val < s then 1 + c else 2) := by
    intro j
    rw [Fin.sum_univ_two]
    by_cases hj : j.val < s
    · simp [hj]
    · (simp [hj]) <;> norm_num
  simp only [h2]
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < s then 1 + c else (2 : ℝ)) F]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have e1 : ((range F).filter (fun x => x < s)) = range s := by
    ext x; simp only [mem_filter, mem_range]; omega
  have e2 : ((range F).filter (fun x => ¬ x < s)) = Ico s F := by
    ext x; simp only [mem_filter, mem_range, Finset.mem_Ico]; omega
  rw [e1, e2, card_range, Nat.card_Ico]

/-- The rational weight identity: `(∑_w ρ^(2·odd) ρ^(-s)) / 2^s = f^s`. -/
theorem weight_identity (s : ℕ) :
    (∑ w : Fin s → Fin 2, ((1023 / 1024 : ℝ) ^ 2) ^ prefixOdd s w * (1024 / 1023 : ℝ) ^ s)
      / 2 ^ s = (2095105 / 2095104 : ℝ) ^ s := by
  rw [← Finset.sum_mul, weight_sum s s le_rfl, Nat.sub_self, pow_zero, mul_one, ← mul_pow,
    show (1 + (1023 / 1024 : ℝ) ^ 2) * (1024 / 1023) = 2 * (2095105 / 2095104) by norm_num,
    mul_pow]
  field_simp

theorem f_eq : ((1023 / 1024 : ℚ) + 1024 / 1023) / 2 = 2095105 / 2095104 := by norm_num

/-- Markov bound for one prefix length. -/
theorem bad_prefix_card (F L s : ℕ) (hs : s ≤ F) :
    (((univ : Finset (Fin F → Fin 2)).filter
        (fun w => 3000 * prefixOdd s w + 2 * L < 1500 * s)).card : ℝ)
      ≤ 2 ^ F * (2095105 / 2095104 : ℝ) ^ s * (1023 / 1024 : ℝ) ^ (L / 750) := by
  set k := L / 750 with hk
  have hρ0 : (0 : ℝ) ≤ 1023 / 1024 := by norm_num
  have hρ1 : (1023 / 1024 : ℝ) ≤ 1 := by norm_num
  have key : ∀ w ∈ (univ.filter (fun w : Fin F → Fin 2 => 3000 * prefixOdd s w + 2 * L < 1500 * s)),
      (1024 / 1023 : ℝ) ^ k ≤ ((1023 / 1024 : ℝ) ^ 2) ^ (prefixOdd s w) * (1024 / 1023 : ℝ) ^ s := by
    intro w hw
    have hw' := (mem_filter.mp hw).2
    have hA : 2 * prefixOdd s w ≤ s - k := by omega
    have hks : k ≤ s := by omega
    rw [← pow_mul]
    have h1 : (1023 / 1024 : ℝ) ^ (s - k) ≤ (1023 / 1024 : ℝ) ^ (2 * prefixOdd s w) :=
      pow_le_pow_of_le_one hρ0 hρ1 hA
    have h2 : (1023 / 1024 : ℝ) ^ (s - k) * (1024 / 1023 : ℝ) ^ s = (1024 / 1023 : ℝ) ^ k := by
      obtain ⟨m, hm⟩ : ∃ m, s = k + m := ⟨s - k, by omega⟩
      rw [hm, Nat.add_sub_cancel_left, pow_add,
        show (1023 / 1024 : ℝ) ^ m * ((1024 / 1023 : ℝ) ^ k * (1024 / 1023 : ℝ) ^ m) =
          (1024 / 1023 : ℝ) ^ k * ((1023 / 1024 : ℝ) * (1024 / 1023)) ^ m by rw [mul_pow]; ring]
      norm_num
    calc (1024 / 1023 : ℝ) ^ k = (1023 / 1024 : ℝ) ^ (s - k) * (1024 / 1023 : ℝ) ^ s := h2.symm
      _ ≤ (1023 / 1024 : ℝ) ^ (2 * prefixOdd s w) * (1024 / 1023 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  have hc : (((univ : Finset (Fin F → Fin 2)).filter
        (fun w => 3000 * prefixOdd s w + 2 * L < 1500 * s)).card : ℝ) * (1024 / 1023 : ℝ) ^ k
      ≤ 2 ^ F * (2095105 / 2095104 : ℝ) ^ s := by
    calc _ = ∑ w ∈ (univ.filter (fun w : Fin F → Fin 2 => 3000 * prefixOdd s w + 2 * L < 1500 * s)),
          (1024 / 1023 : ℝ) ^ k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ (univ.filter (fun w : Fin F → Fin 2 => 3000 * prefixOdd s w + 2 * L < 1500 * s)),
          ((1023 / 1024 : ℝ) ^ 2) ^ (prefixOdd s w) * (1024 / 1023 : ℝ) ^ s := sum_le_sum key
      _ ≤ ∑ w : Fin F → Fin 2,
          ((1023 / 1024 : ℝ) ^ 2) ^ (prefixOdd s w) * (1024 / 1023 : ℝ) ^ s :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (1 + (1023 / 1024 : ℝ) ^ 2) ^ s * 2 ^ (F - s) * (1024 / 1023 : ℝ) ^ s := by
          rw [← Finset.sum_mul, weight_sum F s hs]
      _ = ((1 + (1023 / 1024 : ℝ) ^ 2) * (1024 / 1023)) ^ s * 2 ^ (F - s) := by
          rw [mul_pow]; ring
      _ = (2 * (2095105 / 2095104 : ℝ)) ^ s * 2 ^ (F - s) := by
          rw [show (1 + (1023 / 1024 : ℝ) ^ 2) * (1024 / 1023) = 2 * (2095105 / 2095104) by norm_num]
      _ = 2 ^ F * (2095105 / 2095104 : ℝ) ^ s := by
          rw [mul_pow, show (2 : ℝ) ^ F = 2 ^ s * 2 ^ (F - s) by
            rw [← pow_add]; congr 1; omega]
          ring
  calc (((univ : Finset (Fin F → Fin 2)).filter
        (fun w => 3000 * prefixOdd s w + 2 * L < 1500 * s)).card : ℝ)
      = (((univ : Finset (Fin F → Fin 2)).filter
        (fun w => 3000 * prefixOdd s w + 2 * L < 1500 * s)).card : ℝ) * (1024 / 1023 : ℝ) ^ k
          * (1023 / 1024 : ℝ) ^ k := by
        rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ 2 ^ F * (2095105 / 2095104 : ℝ) ^ s * (1023 / 1024 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hc (by positivity)

/-- Union over all prefix lengths `s ≤ F` (the length `0` never violates). -/
theorem bad_word_card (F L : ℕ) :
    (((univ : Finset (Fin F → Fin 2)).filter
        (fun w => ((range (F + 1)).filter (fun s => 3000 * prefixOdd s w + 2 * L < 1500 * s)).Nonempty)).card : ℝ)
      ≤ F * (2 ^ F * (2095105 / 2095104 : ℝ) ^ F * (1023 / 1024 : ℝ) ^ (L / 750)) := by
  have hsub : ((univ : Finset (Fin F → Fin 2)).filter
        (fun w => ((range (F + 1)).filter (fun s => 3000 * prefixOdd s w + 2 * L < 1500 * s)).Nonempty)) ⊆
      (Icc 1 F).biUnion (fun s => (univ : Finset (Fin F → Fin 2)).filter
        (fun w => 3000 * prefixOdd s w + 2 * L < 1500 * s)) := by
    intro w hw
    obtain ⟨s, hs'⟩ := (mem_filter.mp hw).2
    obtain ⟨hs, hlt⟩ := mem_filter.mp hs'
    rw [mem_range] at hs
    rw [mem_biUnion]
    refine ⟨s, ?_, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩
    rw [Finset.mem_Icc]; omega
  have hcard := (card_le_card hsub).trans card_biUnion_le
  calc _ ≤ ((∑ s ∈ Icc 1 F, ((univ : Finset (Fin F → Fin 2)).filter
        (fun w => 3000 * prefixOdd s w + 2 * L < 1500 * s)).card : ℕ) : ℝ) := by
          exact_mod_cast hcard
    _ = ∑ s ∈ Icc 1 F, (((univ : Finset (Fin F → Fin 2)).filter
        (fun w => 3000 * prefixOdd s w + 2 * L < 1500 * s)).card : ℝ) := by push_cast; rfl
    _ ≤ (Icc 1 F).card • (2 ^ F * (2095105 / 2095104 : ℝ) ^ F * (1023 / 1024 : ℝ) ^ (L / 750)) := by
          apply sum_le_card_nsmul
          intro s hs
          rw [Finset.mem_Icc] at hs
          refine (bad_prefix_card F L s hs.2).trans ?_
          have : (2095105 / 2095104 : ℝ) ^ s ≤ (2095105 / 2095104 : ℝ) ^ F :=
            pow_le_pow_right₀ (by norm_num) hs.2
          gcongr
    _ = F * (2 ^ F * (2095105 / 2095104 : ℝ) ^ F * (1023 / 1024 : ℝ) ^ (L / 750)) := by
          rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

/-- For an affine arm with odd slope, the `F`-step parity word is injective on any `2^F`
consecutive parameters. -/
theorem affine_parity_injOn (F a u v : ℕ) (hv : Odd v) :
    Set.InjOn (fun t => parityCode F (u + v * t)) (Ico a (a + 2 ^ F) : Set ℕ) := by
  intro t ht t' ht' h
  simp only at h
  rw [Finset.mem_coe, Finset.mem_Ico] at ht ht'
  let r : Fin (2 ^ F) := ⟨(u + v * t') % 2 ^ F, Nat.mod_lt _ (by positivity)⟩
  have hr : parityCode F r.val = parityCode F (u + v * t') := parityCode_mod_pow F (u + v * t')
  have hmod : (u + v * t) % 2 ^ F = (u + v * t') % 2 ^ F :=
    (parityCode_eq_iff_mod_eq F _ r hr (u + v * t)).mp h
  have hm1 : v * t ≡ v * t' [MOD 2 ^ F] := Nat.ModEq.add_left_cancel' u hmod
  have hcop : Nat.Coprime (2 ^ F) v := Nat.Coprime.pow_left F (Nat.coprime_two_left.mpr hv)
  have hm2 : t ≡ t' [MOD 2 ^ F] := Nat.ModEq.cancel_left_of_coprime hcop hm1
  rcases le_total t t' with hle | hle
  · have hd := (Nat.modEq_iff_dvd' hle).mp hm2
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd := (Nat.modEq_iff_dvd' hle).mp hm2.symm
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

/-- One arm: violating parameters are at most `F · 2^F · f^F · ρ^⌊L/750⌋`. -/
theorem arm_card (L F a u v : ℕ) (hv : Odd v) :
    ((((Ico a (a + 2 ^ F)).filter
        (fun t => ((range (F + 1)).filter (fun s => 3000 * oddPrefix (u + v * t) s + 2 * L < 1500 * s)).Nonempty)).card : ℕ) : ℝ)
      ≤ F * (2 ^ F * (2095105 / 2095104 : ℝ) ^ F * (1023 / 1024 : ℝ) ^ (L / 750)) := by
  refine le_trans ?_ (bad_word_card F L)
  rw [Nat.cast_le]
  have hinj := Set.InjOn.mono (Finset.coe_subset.mpr (filter_subset
    (fun t => ((range (F + 1)).filter
      (fun s => 3000 * oddPrefix (u + v * t) s + 2 * L < 1500 * s)).Nonempty) _))
    (affine_parity_injOn F a u v hv)
  rw [← Finset.card_image_of_injOn hinj]
  apply card_le_card
  intro w hw
  rw [mem_image] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  obtain ⟨s, hs'⟩ := (mem_filter.mp ht).2
  obtain ⟨hs, hlt⟩ := mem_filter.mp hs'
  refine mem_filter.mpr ⟨mem_univ _, s, mem_filter.mpr ⟨hs, ?_⟩⟩
  rwa [← oddPrefix_eq F _ s (by rw [mem_range] at hs; omega)]

/-- **Free-parity survivor count.** Two affine arms with odd slopes, `2^F` consecutive
parameters, `F ≤ L`: the parameters for which some arm has a free prefix `s ≤ F` with fewer
than `s/2 - L/1500` odd shortcut steps number at most `2^(F+1) · F · f^L · ρ^⌊L/750⌋`. -/
theorem survivor_count (L F a u₁ v₁ u₂ v₂ : ℕ) (hF : F ≤ L) (hv₁ : Odd v₁) (hv₂ : Odd v₂) :
    ((((Ico a (a + 2 ^ F)).filter (fun t =>
        (((range (F + 1)).filter (fun s => 3000 * oddPrefix (u₁ + v₁ * t) s + 2 * L < 1500 * s)).Nonempty) ∨
        (((range (F + 1)).filter (fun s => 3000 * oddPrefix (u₂ + v₂ * t) s + 2 * L < 1500 * s)).Nonempty))).card : ℕ) : ℝ)
      ≤ 2 ^ (F + 1) * F * (2095105 / 2095104 : ℝ) ^ L * (1023 / 1024 : ℝ) ^ (L / 750) := by
  have hsub : ((Ico a (a + 2 ^ F)).filter (fun t =>
        (((range (F + 1)).filter (fun s => 3000 * oddPrefix (u₁ + v₁ * t) s + 2 * L < 1500 * s)).Nonempty) ∨
        (((range (F + 1)).filter (fun s => 3000 * oddPrefix (u₂ + v₂ * t) s + 2 * L < 1500 * s)).Nonempty))) ⊆
      ((Ico a (a + 2 ^ F)).filter
        (fun t => ((range (F + 1)).filter (fun s => 3000 * oddPrefix (u₁ + v₁ * t) s + 2 * L < 1500 * s)).Nonempty)) ∪
      ((Ico a (a + 2 ^ F)).filter
        (fun t => ((range (F + 1)).filter (fun s => 3000 * oddPrefix (u₂ + v₂ * t) s + 2 * L < 1500 * s)).Nonempty)) := by
    intro t ht
    rw [mem_filter] at ht
    rw [mem_union, mem_filter, mem_filter]
    rcases ht.2 with h | h
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨ht.1, h⟩
  have h1 := arm_card L F a u₁ v₁ hv₁
  have h2 := arm_card L F a u₂ v₂ hv₂
  have hf : (2095105 / 2095104 : ℝ) ^ F ≤ (2095105 / 2095104 : ℝ) ^ L :=
    pow_le_pow_right₀ (by norm_num) hF
  have hnn : (0 : ℝ) ≤ (F : ℝ) * 2 ^ F * (1023 / 1024 : ℝ) ^ (L / 750) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hf hnn
  have hu := (card_le_card hsub).trans <| card_union_le ((Ico a (a + 2 ^ F)).filter
        (fun t => ((range (F + 1)).filter (fun s => 3000 * oddPrefix (u₁ + v₁ * t) s + 2 * L < 1500 * s)).Nonempty))
      ((Ico a (a + 2 ^ F)).filter
        (fun t => ((range (F + 1)).filter (fun s => 3000 * oddPrefix (u₂ + v₂ * t) s + 2 * L < 1500 * s)).Nonempty))
  have hu' : ((((Ico a (a + 2 ^ F)).filter (fun t =>
        (((range (F + 1)).filter (fun s => 3000 * oddPrefix (u₁ + v₁ * t) s + 2 * L < 1500 * s)).Nonempty) ∨
        (((range (F + 1)).filter (fun s => 3000 * oddPrefix (u₂ + v₂ * t) s + 2 * L < 1500 * s)).Nonempty))).card
        : ℕ) : ℝ) ≤
      ((((Ico a (a + 2 ^ F)).filter
        (fun t => ((range (F + 1)).filter (fun s => 3000 * oddPrefix (u₁ + v₁ * t) s + 2 * L < 1500 * s)).Nonempty)).card
        : ℕ) : ℝ) +
      ((((Ico a (a + 2 ^ F)).filter
        (fun t => ((range (F + 1)).filter (fun s => 3000 * oddPrefix (u₂ + v₂ * t) s + 2 * L < 1500 * s)).Nonempty)).card
        : ℕ) : ℝ) := by exact_mod_cast hu
  rw [pow_succ]
  linarith [hu', h1, h2, h3]

/-- Bernoulli form of the decay inequality, for a variable exponent. -/
theorem decay_gen (n : ℕ) (hn : (n : ℝ) * (1 / 2095105) < 1 / 1024) :
    (2095105 / 2095104 : ℝ) ^ n * (1023 / 1024) < 1 := by
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 2095105) by norm_num) n
  have hg : (1 + -(1 / 2095105 : ℝ)) = 2095104 / 2095105 := by norm_num
  rw [hg] at hb
  have hρ : (1023 / 1024 : ℝ) < (2095104 / 2095105 : ℝ) ^ n := by
    refine lt_of_lt_of_le ?_ hb
    linarith
  have hpos : (0 : ℝ) < (2095105 / 2095104 : ℝ) ^ n := by positivity
  calc (2095105 / 2095104 : ℝ) ^ n * (1023 / 1024)
      < (2095105 / 2095104 : ℝ) ^ n * (2095104 / 2095105 : ℝ) ^ n :=
        mul_lt_mul_of_pos_left hρ hpos
    _ = 1 := by rw [← mul_pow]; norm_num

/-- The exact decay inequality `f^750 · ρ < 1`. -/
theorem decay_base : (2095105 / 2095104 : ℝ) ^ 750 * (1023 / 1024) < 1 :=
  decay_gen 750 (by norm_num)

/-- Exponential decay, for any base `x ≥ 1` and `y ≥ 0`. -/
theorem tail_decay_gen (x y : ℝ) (hx : 1 ≤ x) (hy : 0 ≤ y) (L : ℕ) :
    x ^ L * y ^ (L / 750) ≤ x ^ 749 * (x ^ 750 * y) ^ (L / 750) := by
  have hr : L % 750 ≤ 749 := by omega
  have e : x ^ L = x ^ (L % 750) * (x ^ 750) ^ (L / 750) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  calc x ^ L * y ^ (L / 750) = x ^ (L % 750) * ((x ^ 750) ^ (L / 750) * y ^ (L / 750)) := by
        rw [e]; ring
    _ ≤ x ^ 749 * ((x ^ 750) ^ (L / 750) * y ^ (L / 750)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx hr) (by positivity)
    _ = x ^ 749 * (x ^ 750 * y) ^ (L / 750) := by rw [mul_pow]

/-- Exponential decay of the survivor bound: `f^L ρ^⌊L/750⌋ ≤ f^749 (f^750 ρ)^⌊L/750⌋`,
with `f^750 ρ < 1` by `decay_base`. -/
theorem tail_decay (L : ℕ) :
    (2095105 / 2095104 : ℝ) ^ L * (1023 / 1024 : ℝ) ^ (L / 750)
      ≤ (2095105 / 2095104 : ℝ) ^ 749 *
        ((2095105 / 2095104 : ℝ) ^ 750 * (1023 / 1024)) ^ (L / 750) :=
  tail_decay_gen _ _ (by norm_num) (by norm_num) L

theorem two_pow_nineteen_lt_three_pow_twelve : (2 : ℕ) ^ 19 < 3 ^ 12 := by norm_num

/-- A passing prefix (`1500 s ≤ 3000 A + 2 L`) has slope `3^A / 2^s ≥ 2^(-5s/24 - 19L/18000)`,
in the exact integer form `2^(18000 s) ≤ 3^(18000 A) · 2^(3750 s + 19 L)`. -/
theorem pass_slope (A s L : ℕ) (h : 1500 * s ≤ 3000 * A + 2 * L) :
    2 ^ (18000 * s) ≤ 3 ^ (18000 * A) * 2 ^ (3750 * s + 19 * L) := by
  have h1 : 2 ^ (28500 * A) ≤ 3 ^ (18000 * A) := by
    have := Nat.pow_le_pow_left (show 2 ^ 19 ≤ 3 ^ 12 by norm_num) (1500 * A)
    rw [← pow_mul, ← pow_mul] at this
    rwa [show 19 * (1500 * A) = 28500 * A by ring,
      show 12 * (1500 * A) = 18000 * A by ring] at this
  calc 2 ^ (18000 * s) ≤ 2 ^ (28500 * A + (3750 * s + 19 * L)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ (28500 * A) * 2 ^ (3750 * s + 19 * L) := pow_add _ _ _
    _ ≤ 3 ^ (18000 * A) * 2 ^ (3750 * s + 19 * L) := Nat.mul_le_mul_right _ h1

/-- The reserve margin used at depth `D`. -/
theorem reserve_margin :
    (47 / 100 : ℚ) * (11 / 46) - (53 / 100) * (5 / 24) - 19 / 18000 = 761 / 828000 := by
  norm_num

end CollatzConjecture.FreeParitySurvivorCount
