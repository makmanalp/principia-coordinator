import Mathlib

/-!
# Stride lemma and the L-level switch count

Integer core of findings note n-f36686c343 (Dingus204 for @mali; Lemma 2 and the stride lemma).
For a `K`-periodic `3x+1` cycle with all `x i < 3 ^ l`:

* `stride_count`: for `u` coprime to `K`, `K ≤ l * #{j < K | e (u (j+1) mod K) ≠ e (u j mod K)}`.
* `level_switch_count`: for an `L`-level cycle (levels `h`, rank `i * S mod K`), with at most `Tsw`
  rank-order level changes (the `hsw` convention of `SwitchDensityAllK`), `K ≤ (Tsw + 1) * (l + 1)`.

Proof: two times whose gap windows `e a, …, e (a+l-1)` and `e b, …, e (b+l-1)` agree have
`3 ^ l ∣ x (a+l) - x (b+l)`, hence `a ≡ b (mod K)`. So the windows at `i` and `i + p` differ whenever
`K ∤ p`, and a covering count over (change point, offset) pairs gives the bounds.
-/

namespace LevelSwitchCount

/-- Equal gap windows of length `l` give `3 ^ l ∣ x (a + l) - x (b + l)`. -/
theorem dvd_window {x e : ℕ → ℕ} (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) :
    ∀ l a b, (∀ k < l, e (a + k) = e (b + k)) → (3 : ℤ) ^ l ∣ (x (a + l) : ℤ) - x (b + l) := by
  intro l
  induction l with
  | zero => intro a b _; simp
  | succ l ih =>
    intro a b h
    obtain ⟨c, hc⟩ := ih a b (fun k hk => h k (by omega))
    have hE : e (a + l) = e (b + l) := h l (by omega)
    have sa : (2 : ℤ) ^ (e (a + l)) * x (a + l + 1) = 3 * x (a + l) + 1 := by
      exact_mod_cast hstep (a + l)
    have sb : (2 : ℤ) ^ (e (a + l)) * x (b + l + 1) = 3 * x (b + l) + 1 := by
      rw [hE]; exact_mod_cast hstep (b + l)
    have hcop : IsCoprime ((3 : ℤ) ^ (l + 1)) ((2 : ℤ) ^ (e (a + l))) :=
      IsCoprime.pow (⟨1, -1, by norm_num⟩ : IsCoprime (3 : ℤ) 2)
    have hdvd : (3 : ℤ) ^ (l + 1) ∣
        ((x (a + l + 1) : ℤ) - x (b + l + 1)) * (2 : ℤ) ^ (e (a + l)) :=
      ⟨c, by rw [pow_succ]; linear_combination sa - sb + 3 * hc⟩
    have := hcop.dvd_of_dvd_mul_right hdvd
    exact this

/-- Two naturals below `3 ^ l` whose difference is divisible by `3 ^ l` are equal. -/
theorem eq_of_dvd_lt {m n l : ℕ} (hm : m < 3 ^ l) (hn : n < 3 ^ l)
    (h : (3 : ℤ) ^ l ∣ (m : ℤ) - n) : m = n := by
  obtain ⟨c, hc⟩ := h
  have hp : (0 : ℤ) < 3 ^ l := by positivity
  have hm' : (m : ℤ) < 3 ^ l := by exact_mod_cast hm
  have hn' : (n : ℤ) < 3 ^ l := by exact_mod_cast hn
  have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
  · have h1 : c ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]
  · subst hc0
    have : (m : ℤ) = n := by linarith
    exact_mod_cast this
  · have h1 : 1 ≤ c := by omega
    nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]

/-- Window lemma: equal gap windows of length `l` force equal times mod `K`. -/
theorem window_mod {K l : ℕ} {x e : ℕ → ℕ} (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hl : ∀ i, x i < 3 ^ l)
    (a b : ℕ) (h : ∀ k < l, e (a + k) = e (b + k)) : a % K = b % K := by
  have h1 := hinj _ _ (eq_of_dvd_lt (hl _) (hl _) (dvd_window hstep l a b h))
  exact Nat.ModEq.add_right_cancel' l h1

/-- The gap windows at `i` and `i + p` differ when `K ∤ p`. -/
theorem exists_diff {K l p : ℕ} {x e : ℕ → ℕ} (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hl : ∀ i, x i < 3 ^ l)
    (hp : p % K ≠ 0) (i : ℕ) : ∃ k < l, e (i + k) ≠ e (i + p + k) := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  have hm := window_mod hinj hstep hl i (i + p) hcon
  have h2 : i + 0 ≡ i + p [MOD K] := by rw [add_zero]; exact hm
  have h3 := Nat.ModEq.add_left_cancel' i h2
  apply hp
  have h4 : 0 % K = p % K := h3
  rw [Nat.zero_mod] at h4
  exact h4.symm

/-- Multiplying a residue by `p` then by an inverse `q` of `p` mod `K` gives it back. -/
theorem mod_inv {K p q : ℕ} (hpq : p * q % K = 1 % K) (n : ℕ) : n * p % K * q % K = n % K := by
  have h1 : n * p % K * q ≡ n * p * q [MOD K] := Nat.ModEq.mul_right q (Nat.mod_modEq _ _)
  have h2 : n * p * q ≡ n * 1 [MOD K] := by
    rw [mul_assoc]; exact Nat.ModEq.mul_left n hpq
  have h3 := h1.trans h2
  rw [mul_one] at h3
  exact h3

/-- Recovering a time from its residue and an offset. -/
theorem recover {K r q i k : ℕ} (hK : 1 ≤ K) (hi : i < K) (h : r * q % K = (i + k) % K) :
    (r * q + k * (K - 1)) % K = i := by
  rw [Nat.add_mod, h, ← Nat.add_mod]
  have h5 : i + k + k * (K - 1) = i + K * k := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  rw [h5, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

/-- Covering count: if every time `i < K` is `r * q + k * (K - 1) mod K` for some `r ∈ R`, `k < m`,
then `K ≤ #R * m`. -/
theorem cover_count {K m q : ℕ} (R : Finset ℕ)
    (h : ∀ i < K, ∃ r ∈ R, ∃ k < m, (r * q + k * (K - 1)) % K = i) : K ≤ R.card * m := by
  have hsub : Finset.range K ⊆
      (R ×ˢ Finset.range m).image (fun rk => (rk.1 * q + rk.2 * (K - 1)) % K) := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨r, hr, k, hk, hrk⟩ := h i hi
    rw [Finset.mem_image]
    exact ⟨(r, k), Finset.mem_product.mpr ⟨hr, Finset.mem_range.mpr hk⟩, hrk⟩
  calc K = (Finset.range K).card := (Finset.card_range K).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (R ×ˢ Finset.range m).card := Finset.card_image_le
    _ = R.card * m := by rw [Finset.card_product, Finset.card_range]

/-- An inverse mod `K` of a unit, as a natural number. -/
theorem exists_inv {K u : ℕ} (hK : 2 ≤ K) (hu : Nat.Coprime u K) :
    u * ((u : ZMod K)⁻¹).val % K = 1 % K := by
  have : NeZero K := ⟨by omega⟩
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
  exact ZMod.coe_mul_inv_eq_one u hu

/-- `p` is not `0` mod `K` when it has an inverse mod `K ≥ 2`. -/
theorem mod_ne_zero_of_inv {K p q : ℕ} (hK : 2 ≤ K) (hpq : p * q % K = 1 % K) : p % K ≠ 0 := by
  intro h0
  rw [Nat.mul_mod, h0, zero_mul, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < K)] at hpq
  exact absurd hpq (by norm_num)

/-- One step of the floor sequence `⌊n S / K⌋`, multiplied by `K`. -/
theorem floor_step {K S : ℕ} (hK0 : 0 < K) (n : ℕ) :
    K * ((n + 1) * S / K - n * S / K) + (n + 1) * S % K = S + n * S % K := by
    have h1 := Nat.div_add_mod ((n + 1) * S) K
    have h2 := Nat.div_add_mod (n * S) K
    have hle : n * S / K ≤ (n + 1) * S / K :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    have h3 : K * ((n + 1) * S / K - n * S / K) = K * ((n + 1) * S / K) - K * (n * S / K) :=
      Nat.mul_sub K _ _
    have h4 : K * (n * S / K) ≤ K * ((n + 1) * S / K) := Nat.mul_le_mul_left K hle
    have h5 : (n + 1) * S = n * S + S := by ring
    rw [h3]
    generalize K * ((n + 1) * S / K) = P at h1 h4 ⊢
    generalize K * (n * S / K) = Q at h2 h4 ⊢
    generalize (n + 1) * S % K = r1 at h1 ⊢
    generalize n * S % K = r0 at h2 ⊢
    rw [h5] at h1
    generalize n * S = N at h1 h2
    omega

/-- **Stride lemma** (A1). -/
theorem stride_count {K l u : ℕ} (hK : 2 ≤ K) (hu : Nat.Coprime u K) {x e : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hep : ∀ i, e (i + K) = e i)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hl : ∀ i, x i < 3 ^ l) :
    K ≤ l * ((Finset.range K).filter (fun j => e (u * (j + 1) % K) ≠ e (u * j % K))).card := by
  have huv := exists_inv hK hu
  generalize ((u : ZMod K)⁻¹).val = v at huv
  have hvu : v * u % K = 1 % K := by rw [mul_comm]; exact huv
  have hpK := mod_ne_zero_of_inv hK huv
  have hper : Function.Periodic e K := hep
  have hemod : ∀ a b, a % K = b % K → e a = e b := fun a b hab => by
    rw [← hper.map_mod_nat a, hab, hper.map_mod_nat b]
  rw [mul_comm]
  apply cover_count (q := u)
  intro i hi
  obtain ⟨k, hk, hne⟩ := exists_diff hinj hstep hl hpK i
  have hj : (i + k) * v % K * u % K = (i + k) % K := mod_inv hvu (i + k)
  refine ⟨(i + k) * v % K, ?_, k, hk, recover (by omega) hi hj⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  have h1 : e (u * ((i + k) * v % K) % K) = e (i + k) :=
    hemod _ _ (by rw [Nat.mod_mod, mul_comm, hj])
  have h2 : e (u * ((i + k) * v % K + 1) % K) = e (i + u + k) := by
    apply hemod
    rw [Nat.mod_mod, mul_add, mul_one, Nat.add_mod, mul_comm u, hj, ← Nat.add_mod]
    congr 1; omega
  rw [h1, h2]
  exact fun h => hne h.symm

/-- **L-level switch count** (A2, Lemma 2 of n-f36686c343). -/
theorem level_switch_count {K S L l Tsw : ℕ} (hK : 2 ≤ K) (hcop : Nat.Coprime S K)
    {x e h : ℕ → ℕ} (hx : ∀ i, x (i + K) = x i) (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hsw : ((Finset.range K).filter (fun b => b + 1 < K ∧
      h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw)
    (hl : ∀ i, x i < 3 ^ l) : K ≤ (Tsw + 1) * (l + 1) := by
  have hSw := exists_inv hK hcop
  generalize ((S : ZMod K)⁻¹).val = w at hSw hsw
  generalize hT : (Finset.range K).filter (fun b => b + 1 < K ∧
      h (b * w % K) ≠ h ((b + 1) * w % K)) = T at hsw
  have hwS : w * S % K = 1 % K := by rw [mul_comm]; exact hSw
  have hwK := mod_ne_zero_of_inv hK hwS
  have hK0 : 0 < K := by omega
  have hrank : ∀ n, n * S % K * w % K = n % K := mod_inv hSw
  have hper : Function.Periodic h K := hhp
  have hhmod : ∀ a b, a % K = b % K → h a = h b := fun a b hab => by
    rw [← hper.map_mod_nat a, hab, hper.map_mod_nat b]
  have hshift : ∀ n, (n + w) * S % K = (n * S % K + 1) % K := by
    intro n
    have : (n + w) * S ≡ n * S % K + 1 [MOD K] := by
      rw [add_mul]; exact Nat.ModEq.add (Nat.mod_modEq _ _).symm hwS
    exact this
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℕ, ∀ n, D n = (n + 1) * S / K - n * S / K := ⟨_, fun _ => rfl⟩
  have he' : ∀ n, e n + h (n + 1) = D n + h n := fun n => by rw [hD]; exact he n
  have hF : ∀ n, K * D n + (n + 1) * S % K = S + n * S % K := fun n => by
    rw [hD]; exact floor_step hK0 n
  -- levels along a rank step: if neither `n` nor `n + 1` is bad, the gaps at `n` and `n + w` agree
  have hlev : ∀ n, n * S % K + 1 ≠ K → n * S % K ∉ T → h n = h (n + w) := by
    intro n hb1 hb2
    have hr : n * S % K < K := Nat.mod_lt _ hK0
    have hr1 : n * S % K + 1 < K := by omega
    have hheq : h (n * S % K * w % K) = h ((n * S % K + 1) * w % K) := by
      by_contra hne
      exact hb2 (hT ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hr1, hne⟩)
    have hA : h n = h (n * S % K * w % K) := hhmod _ _ (by rw [Nat.mod_mod, hrank])
    have hB : h (n + w) = h ((n * S % K + 1) * w % K) := by
      apply hhmod
      rw [Nat.mod_mod, ← Nat.mod_eq_of_lt hr1, ← hshift, hrank]
    rw [hA, hB, hheq]
  have hG : ∀ n, e n ≠ e (n + w) →
      (n * S % K + 1 = K ∨ n * S % K ∈ T) ∨ ((n + 1) * S % K + 1 = K ∨ (n + 1) * S % K ∈ T) := by
    intro n hne
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hcon
    have hn0 := hlev n a1 a2
    have hn1 := hlev (n + 1) b1 b2
    have hr0 : n * S % K + 1 < K := by have := Nat.mod_lt (n * S) hK0; omega
    have hr1 : (n + 1) * S % K + 1 < K := by have := Nat.mod_lt ((n + 1) * S) hK0; omega
    have hw0 : (n + w) * S % K = n * S % K + 1 := by rw [hshift, Nat.mod_eq_of_lt hr0]
    have hw1 : (n + w + 1) * S % K = (n + 1) * S % K + 1 := by
      rw [show n + w + 1 = n + 1 + w by ring, hshift, Nat.mod_eq_of_lt hr1]
    have hFw := hF (n + w)
    rw [hw0, hw1] at hFw
    have hFn := hF n
    have hDK : K * D (n + w) = K * D n := by omega
    have hDeq : D (n + w) = D n := Nat.eq_of_mul_eq_mul_left hK0 hDK
    have e1 := he' n
    have e2 := he' (n + w)
    rw [show n + w + 1 = n + 1 + w by ring, ← hn1, ← hn0, hDeq] at e2
    exact hne (by omega)
  have hbad : ∀ m, (m * S % K + 1 = K ∨ m * S % K ∈ T) → m * S % K ∈ insert (K - 1) T := by
    intro m hm
    rcases hm with hm | hm
    · rw [show m * S % K = K - 1 by omega]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hm
  calc K ≤ (insert (K - 1) T).card * (l + 1) := by
        apply cover_count (q := w)
        intro i hi
        obtain ⟨k, hk, hne⟩ := exists_diff hinj hstep hl hwK i
        have hne' : e (i + k) ≠ e (i + k + w) := by rwa [show i + k + w = i + w + k by ring]
        rcases hG (i + k) hne' with hb | hb
        · exact ⟨(i + k) * S % K, hbad _ hb, k, by omega, recover (by omega) hi (hrank (i + k))⟩
        · exact ⟨(i + k + 1) * S % K, hbad _ hb, k + 1, by omega,
            recover (by omega) hi (hrank (i + k + 1))⟩
    _ ≤ (Tsw + 1) * (l + 1) :=
        Nat.mul_le_mul_right _ (le_trans (Finset.card_insert_le _ _) (by omega))

end LevelSwitchCount
