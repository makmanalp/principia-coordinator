import Collatz.Community.Ledger.HartLeafGrouping

/-!
# Hart Part II §6, #501 L5: the x → leaf bridge (Pandoro333)

`LeafGroupingGuarantee` extends the landed `LeafSteeringGuarantee` (unchanged) by `leaf_congr`
(from `SteerParams.leaf_congr`, HartLeafGrouping): the leaf of a class depends only on its residue
mod `M₀^J` and the `leafBits` bits read. Then:

* `leafParam_eq`: `leafParam J x = x / N_x` with `N_x = M₀^J 2^{t_x}` (`leafN`).
* `arm_card_le_leaf_windows`: the first term of `adj_leaf` (alive classes on `[X, 2X)` whose arms
  differ in label, with the range conditions) is at most `Σ_k` over the alive leaf keys `k`
  (`leafKeys`, one per leaf) of the same count on the leaf window `z ∈ [X/N_k, 2X/N_k]` for the
  arms `w^J 3^{eᵢ} z + cᵢ` of leaf `k`. The slope `w^J 3^{eᵢ}` is odd, as
  `HartChargeSum.charge_window_bound` / `sample_fail_card` need.
* `leafKeys_weight_le`: `Σ_k 2^{L₁J − t_k} ≤ #alive classes`, so (`leafKeys_window_sum`) the
  windows have total length `≤ C_surv η^J X + 2H`: the η^J gain survives.
-/

namespace CollatzConjecture.AffineCriterion

open Finset

/-- **Leaf-grouped steering guarantee.** A `LeafSteeringGuarantee` whose leaves depend only on
the class residue mod `M₀^J` and on the `leafBits` class bits read (`SteerParams.leaf_congr`). -/
structure LeafGroupingGuarantee (P Q : AffineForm) extends LeafSteeringGuarantee P Q where
  leaf_congr : ∀ J h h' : ℕ, h % M₀ ^ J = h' % M₀ ^ J →
    h / M₀ ^ J % 2 ^ leafBits J h = h' / M₀ ^ J % 2 ^ leafBits J h →
    leaf J h' = leaf J h ∧ leafBits J h' = leafBits J h

namespace LeafGroupingGuarantee

variable {P Q : AffineForm} (G : LeafGroupingGuarantee P Q)

theorem M₀_pos : 0 < G.M₀ := by
  rw [G.hM₀]
  have := G.hw_odd
  exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)

/-- The modulus `M₀^J 2^t` of the leaf of `x` (`t` = bits read for the class of `x`). -/
def leafN (J x : ℕ) : ℕ :=
  G.M₀ ^ J * 2 ^ G.leafBits J (x % (G.M₀ ^ J * 2 ^ (G.L₁ * J)))

/-- The leaf key of `x`: its residue mod `leafN J x`. -/
def leafKey (J x : ℕ) : ℕ := x % G.leafN J x

theorem leafN_pos (J x : ℕ) : 0 < G.leafN J x :=
  Nat.mul_pos (Nat.pow_pos G.M₀_pos) (Nat.pow_pos (by norm_num))

theorem class_div_mod (J x t : ℕ) (ht : t ≤ G.L₁ * J) :
    x % (G.M₀ ^ J * 2 ^ (G.L₁ * J)) / G.M₀ ^ J % 2 ^ t = x / G.M₀ ^ J % 2 ^ t := by
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 ht)]

/-- The key of `x` carries the leaf of `x`: same leaf state and same `leafBits`. -/
theorem leafKey_spec (J x : ℕ) :
    G.leaf J (G.leafKey J x) = G.leaf J (x % (G.M₀ ^ J * 2 ^ (G.L₁ * J))) ∧
    G.leafBits J (G.leafKey J x) = G.leafBits J (x % (G.M₀ ^ J * 2 ^ (G.L₁ * J))) := by
  have ht := (G.leaf_class J x).1
  set t := G.leafBits J (x % (G.M₀ ^ J * 2 ^ (G.L₁ * J))) with htdef
  apply G.leaf_congr
  · unfold leafKey leafN
    rw [← htdef, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod]
  · unfold leafKey leafN
    rw [← htdef, G.class_div_mod J x t ht, Nat.mod_mul_right_div_self, Nat.mod_mod]

/-- The leaf parameter is the quotient by the leaf modulus. -/
theorem leafParam_eq (J x : ℕ) : G.leafParam J x = ((x / G.leafN J x : ℕ) : ℤ) := by
  obtain ⟨ht, hx⟩ := G.leaf_class J x
  set t := G.leafBits J (x % (G.M₀ ^ J * 2 ^ (G.L₁ * J))) with htdef
  have hN : G.leafN J x = G.M₀ ^ J * 2 ^ t := rfl
  rw [G.class_div_mod J x t ht] at hx
  have hmod : x % (G.M₀ ^ J * 2 ^ t) = x % G.M₀ ^ J + G.M₀ ^ J * (x / G.M₀ ^ J % 2 ^ t) :=
    Nat.mod_mul
  have hnat := Nat.mod_add_div x (G.M₀ ^ J * 2 ^ t)
  rw [hmod] at hnat
  have hpos : (0 : ℤ) < ((G.M₀ ^ J : ℕ) : ℤ) * 2 ^ t := by
    have := G.M₀_pos; positivity
  have key : ((G.M₀ ^ J : ℕ) : ℤ) * 2 ^ t *
      (G.leafParam J x - ((x / (G.M₀ ^ J * 2 ^ t) : ℕ) : ℤ)) = 0 := by
    generalize x % G.M₀ ^ J = a at hx hnat
    generalize x / G.M₀ ^ J % 2 ^ t = b at hx hnat
    generalize x / (G.M₀ ^ J * 2 ^ t) = q at hnat ⊢
    have hz : (x : ℤ) = ((a + G.M₀ ^ J * b + G.M₀ ^ J * 2 ^ t * q : ℕ) : ℤ) := by rw [hnat]
    push_cast at hz hx ⊢
    linear_combination hz - hx
  rw [hN]
  have := (mul_eq_zero.mp key).resolve_left hpos.ne'
  linarith

theorem leafN_le (J x : ℕ) : G.leafN J x ≤ G.M₀ ^ J * 2 ^ (G.L₁ * J) :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (G.leaf_class J x).1)

/-- The alive leaf keys at depth `J`: residues `k < H` alive with `k < M₀^J 2^{leafBits J k}`.
Each alive leaf has exactly one key. -/
def leafKeys (J : ℕ) : Finset ℕ :=
  (Finset.range (G.M₀ ^ J * 2 ^ (G.L₁ * J))).filter
    (fun k => (G.leaf J k).merged = false ∧ k < G.M₀ ^ J * 2 ^ G.leafBits J k)

theorem window_mem {X N x : ℕ} (hx : x ∈ Finset.Ico X (2 * X)) :
    x / N ∈ Finset.Ico (X / N) (X / N + (2 * X / N - X / N + 1)) := by
  rw [Finset.mem_Ico] at hx ⊢
  have h1 : X / N ≤ x / N := Nat.div_le_div_right hx.1
  have h2 : x / N ≤ 2 * X / N := Nat.div_le_div_right hx.2.le
  omega

/-- **The x → leaf bridge.** Arm discrepancies of alive classes on `x ∈ [X, 2X)` (the first term of
`adj_leaf`) are at most, summed over the alive leaf keys `k` (each leaf counted once), the arm
discrepancies of the leaf `k` on the window `z ∈ [X/N_k, 2X/N_k]`, `N_k = M₀^J 2^{leafBits J k}`.
The arms there are `w^J 3^{eᵢ} z + cᵢ` with odd slope (`w` odd). -/
theorem arm_card_le_leaf_windows (g : ℕ → Bool) (J X : ℕ) :
    let H := G.M₀ ^ J * 2 ^ (G.L₁ * J)
    let arm₀ := fun x : ℕ => (G.leaf J (x % H)).eval₀ G.w J (G.leafParam J x)
    let arm₁ := fun x : ℕ => (G.leaf J (x % H)).eval₁ G.w J (G.leafParam J x)
    ((Finset.Ico X (2 * X)).filter (fun x => (G.leaf J (x % H)).merged = false ∧
        g (arm₀ x).toNat ≠ g (arm₁ x).toNat ∧
        ((X : ℝ) / G.A ^ J ≤ (arm₀ x : ℝ) ∧ (arm₀ x : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J) ∧
        ((X : ℝ) / G.A ^ J ≤ (arm₁ x : ℝ) ∧ (arm₁ x : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J))).card ≤
      ∑ k ∈ G.leafKeys J,
        ((Finset.Ico (X / (G.M₀ ^ J * 2 ^ G.leafBits J k))
            (X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
              (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) -
                X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1))).filter (fun z : ℕ =>
          g ((G.leaf J k).eval₀ G.w J z).toNat ≠ g ((G.leaf J k).eval₁ G.w J z).toNat ∧
          ((X : ℝ) / G.A ^ J ≤ ((G.leaf J k).eval₀ G.w J z : ℝ) ∧
            ((G.leaf J k).eval₀ G.w J z : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J) ∧
          ((X : ℝ) / G.A ^ J ≤ ((G.leaf J k).eval₁ G.w J z : ℝ) ∧
            ((G.leaf J k).eval₁ G.w J z : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J))).card := by
  intro H arm₀ arm₁
  set S := (Finset.Ico X (2 * X)).filter (fun x => (G.leaf J (x % H)).merged = false ∧
        g (arm₀ x).toNat ≠ g (arm₁ x).toNat ∧
        ((X : ℝ) / G.A ^ J ≤ (arm₀ x : ℝ) ∧ (arm₀ x : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J) ∧
        ((X : ℝ) / G.A ^ J ≤ (arm₁ x : ℝ) ∧ (arm₁ x : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J)) with hS
  -- for every `x`, its key's leaf modulus is the modulus of `x`
  have hNk : ∀ x, G.M₀ ^ J * 2 ^ G.leafBits J (G.leafKey J x) = G.leafN J x := by
    intro x; rw [(G.leafKey_spec J x).2]; rfl
  have hmaps : ∀ x ∈ S, G.leafKey J x ∈ G.leafKeys J := by
    intro x hx
    have hxS := (Finset.mem_filter.mp hx).2
    unfold leafKeys
    rw [Finset.mem_filter, Finset.mem_range, hNk x, (G.leafKey_spec J x).1]
    have hlt : G.leafKey J x < G.leafN J x := Nat.mod_lt _ (G.leafN_pos J x)
    exact ⟨lt_of_lt_of_le hlt (G.leafN_le J x), hxS.1, hlt⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_le_sum fun k hk => ?_
  set N := G.M₀ ^ J * 2 ^ G.leafBits J k with hNdef
  refine Finset.card_le_card_of_injOn (fun x => x / N) ?_ ?_
  · intro x hx
    obtain ⟨hxS, hkey⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxI, hal, hne, hr₀, hr₁⟩ := Finset.mem_filter.mp hxS
    have hN : N = G.leafN J x := by rw [hNdef, ← hkey, hNk x]
    have hlf : G.leaf J k = G.leaf J (x % H) := by rw [← hkey]; exact (G.leafKey_spec J x).1
    have hz : G.leafParam J x = ((x / N : ℕ) : ℤ) := by rw [hN]; exact G.leafParam_eq J x
    have e₀ : arm₀ x = (G.leaf J k).eval₀ G.w J ((x / N : ℕ) : ℤ) := by
      show (G.leaf J (x % H)).eval₀ G.w J (G.leafParam J x) = _
      rw [hlf, hz]
    have e₁ : arm₁ x = (G.leaf J k).eval₁ G.w J ((x / N : ℕ) : ℤ) := by
      show (G.leaf J (x % H)).eval₁ G.w J (G.leafParam J x) = _
      rw [hlf, hz]
    rw [Finset.mem_coe, Finset.mem_filter]
    rw [e₀, e₁] at hne
    rw [e₀] at hr₀
    rw [e₁] at hr₁
    exact ⟨window_mem hxI, hne, hr₀, hr₁⟩
  · intro x hx y hy hxy
    obtain ⟨_, hkx⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hky⟩ := Finset.mem_filter.mp hy
    have hNx : N = G.leafN J x := by rw [hNdef, ← hkx, hNk x]
    have hNy : N = G.leafN J y := by rw [hNdef, ← hky, hNk y]
    have hmx : x % N = k := by rw [hNx]; exact hkx
    have hmy : y % N = k := by rw [hNy]; exact hky
    have hxy' : x / N = y / N := hxy
    rw [← Nat.mod_add_div x N, ← Nat.mod_add_div y N, hmx, hmy, hxy']

/-- **Each alive leaf has `2^{L₁ J − t}` classes.** The alive keys, weighted by the number
`2^{L₁ J − leafBits J k}` of residue classes mod `H` in their leaf, sum to at most the number
of alive classes. -/
theorem leafKeys_weight_le (J : ℕ) :
    ∑ k ∈ G.leafKeys J, 2 ^ (G.L₁ * J - G.leafBits J k) ≤
      ((Finset.range (G.M₀ ^ J * 2 ^ (G.L₁ * J))).filter
        (fun h => (G.leaf J h).merged = false)).card := by
  set MJ := G.M₀ ^ J with hMJ
  have hMJpos : 0 < MJ := Nat.pow_pos G.M₀_pos
  have hsum : ∑ k ∈ G.leafKeys J, 2 ^ (G.L₁ * J - G.leafBits J k) =
      ((G.leafKeys J).sigma fun k => Finset.range (2 ^ (G.L₁ * J - G.leafBits J k))).card := by
    rw [Finset.card_sigma]; simp
  rw [hsum]
  -- the class of `(k, s)` is `k + M^J 2^{t_k} s`
  have hcls : ∀ k ∈ G.leafKeys J, ∀ s : ℕ,
      G.leaf J (k + MJ * (2 ^ G.leafBits J k * s)) = G.leaf J k ∧
      G.leafBits J (k + MJ * (2 ^ G.leafBits J k * s)) = G.leafBits J k := by
    intro k _ s
    apply G.leaf_congr
    · rw [Nat.add_mul_mod_self_left]
    · rw [Nat.add_mul_div_left _ _ hMJpos, Nat.add_mul_mod_self_left]
  have htk : ∀ k ∈ G.leafKeys J, G.leafBits J k ≤ G.L₁ * J := by
    intro k hk
    have hkH : k < MJ * 2 ^ (G.L₁ * J) :=
      Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have := (G.leaf_class J k).1
    rwa [Nat.mod_eq_of_lt hkH] at this
  refine Finset.card_le_card_of_injOn
    (fun p => p.1 + MJ * (2 ^ G.leafBits J p.1 * p.2)) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_sigma] at hp
    obtain ⟨hk, hs⟩ := hp
    rw [Finset.mem_range] at hs
    have hk' := hk
    unfold leafKeys at hk'
    obtain ⟨_, hal, hlt⟩ := Finset.mem_filter.mp hk'
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, by rw [(hcls _ hk _).1]; exact hal⟩
    have hpow : 2 ^ G.leafBits J p.1 * 2 ^ (G.L₁ * J - G.leafBits J p.1) = 2 ^ (G.L₁ * J) := by
      rw [← pow_add, Nat.add_sub_of_le (htk _ hk)]
    have h1 : p.1 + MJ * (2 ^ G.leafBits J p.1 * p.2) <
        MJ * 2 ^ G.leafBits J p.1 * (p.2 + 1) := by
      rw [← hMJ] at hlt; nlinarith
    have h2 : MJ * 2 ^ G.leafBits J p.1 * (p.2 + 1) ≤ MJ * 2 ^ (G.L₁ * J) := by
      rw [← hpow, ← mul_assoc]; exact Nat.mul_le_mul_left _ hs
    exact lt_of_lt_of_le h1 h2
  · intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_sigma] at hp hq
    have hpq' : p.1 + MJ * (2 ^ G.leafBits J p.1 * p.2) =
        q.1 + MJ * (2 ^ G.leafBits J q.1 * q.2) := hpq
    have ht : G.leafBits J p.1 = G.leafBits J q.1 := by
      rw [← (hcls _ hp.1 p.2).2, hpq', (hcls _ hq.1 q.2).2]
    have hpk := hp.1
    have hqk := hq.1
    unfold leafKeys at hpk hqk
    have hplt := (Finset.mem_filter.mp hpk).2.2
    have hqlt := (Finset.mem_filter.mp hqk).2.2
    rw [ht] at hplt hpq'
    have hm : ∀ a b : ℕ, a < MJ * 2 ^ G.leafBits J q.1 →
        (a + MJ * (2 ^ G.leafBits J q.1 * b)) % (MJ * 2 ^ G.leafBits J q.1) = a := by
      intro a b ha
      rw [← mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have h1 : p.1 = q.1 := by
      rw [← hm p.1 p.2 hplt, hpq', hm q.1 q.2 hqlt]
    rw [h1] at hpq'
    have hpos : 0 < MJ * 2 ^ G.leafBits J q.1 := Nat.mul_pos hMJpos (Nat.pow_pos (by norm_num))
    have h2 : p.2 = q.2 := by
      have := Nat.add_left_cancel hpq'
      rw [← mul_assoc, ← mul_assoc] at this
      exact Nat.eq_of_mul_eq_mul_left hpos this
    exact Sigma.ext h1 (heq_of_eq h2)

/-- **The η^J gain survives the grouping.** The leaf windows of `arm_card_le_leaf_windows`
have total length at most `C_surv η^J X + 2 H`. -/
theorem leafKeys_window_sum {J : ℕ} (hJ : 1 ≤ J) (X : ℕ) :
    (∑ k ∈ G.leafKeys J, ((2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) -
        X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1 : ℕ) : ℝ)) ≤
      G.C_surv * G.η ^ J * X + 2 * ((G.M₀ ^ J * 2 ^ (G.L₁ * J) : ℕ) : ℝ) := by
  set MJ := G.M₀ ^ J with hMJ
  set H := MJ * 2 ^ (G.L₁ * J) with hH
  have hMJpos : 0 < MJ := Nat.pow_pos G.M₀_pos
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    have : 0 < H := Nat.mul_pos hMJpos (Nat.pow_pos (by norm_num))
    exact_mod_cast this
  have htk : ∀ k ∈ G.leafKeys J, G.leafBits J k ≤ G.L₁ * J := by
    intro k hk
    have hkH : k < MJ * 2 ^ (G.L₁ * J) :=
      Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have := (G.leaf_class J k).1
    rwa [Nat.mod_eq_of_lt hkH] at this
  -- each term is at most `X 2^{L₁J - t}/H + 2`
  have hterm : ∀ k ∈ G.leafKeys J, ((2 * X / (MJ * 2 ^ G.leafBits J k) -
      X / (MJ * 2 ^ G.leafBits J k) + 1 : ℕ) : ℝ) ≤
      (X : ℝ) * ((2 ^ (G.L₁ * J - G.leafBits J k) : ℕ) : ℝ) / H + 2 := by
    intro k hk
    set N := MJ * 2 ^ G.leafBits J k with hN
    have hNpos : 0 < N := Nat.mul_pos hMJpos (Nat.pow_pos (by norm_num))
    have hNH : N * 2 ^ (G.L₁ * J - G.leafBits J k) = H := by
      rw [hN, hH, mul_assoc, ← pow_add, Nat.add_sub_of_le (htk k hk)]
    have h2X : 2 * X / N ≤ 2 * (X / N) + 1 := by
      have h1 := Nat.lt_mul_div_succ X hNpos
      have h2 : 2 * X < N * (2 * (X / N) + 2) := by nlinarith
      have h3 : 2 * X / N < 2 * (X / N) + 2 := (Nat.div_lt_iff_lt_mul hNpos).mpr (by linarith)
      omega
    have hnat : 2 * X / N - X / N + 1 ≤ X / N + 2 := by omega
    have hdiv : ((X / N : ℕ) : ℝ) ≤ (X : ℝ) * ((2 ^ (G.L₁ * J - G.leafBits J k) : ℕ) : ℝ) / H := by
      rw [← hNH, Nat.cast_mul, le_div_iff₀ (by rw [← Nat.cast_mul, hNH]; exact hHpos)]
      have := Nat.div_mul_le_self X N
      have hc : ((X / N : ℕ) : ℝ) * (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
      have hw : (0 : ℝ) ≤ ((2 ^ (G.L₁ * J - G.leafBits J k) : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have : ((2 * X / N - X / N + 1 : ℕ) : ℝ) ≤ ((X / N : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  have hw := G.leafKeys_weight_le J
  have hsurv := G.surv J hJ
  have hcard : ((G.leafKeys J).card : ℝ) ≤ H := by
    have : (G.leafKeys J).card ≤ H := by
      unfold leafKeys; exact (Finset.card_filter_le _ _).trans (by simp [hH, hMJ])
    exact_mod_cast this
  have h1 : ∑ k ∈ G.leafKeys J,
      (X : ℝ) * ((2 ^ (G.L₁ * J - G.leafBits J k) : ℕ) : ℝ) / H =
      (X : ℝ) / H * ((∑ k ∈ G.leafKeys J, 2 ^ (G.L₁ * J - G.leafBits J k) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hw' : ((∑ k ∈ G.leafKeys J, 2 ^ (G.L₁ * J - G.leafBits J k) : ℕ) : ℝ) ≤
      G.C_surv * G.η ^ J * H := by
    have : ((∑ k ∈ G.leafKeys J, 2 ^ (G.L₁ * J - G.leafBits J k) : ℕ) : ℝ) ≤
        (((Finset.range (G.M₀ ^ J * 2 ^ (G.L₁ * J))).filter
          (fun h => (G.leaf J h).merged = false)).card : ℝ) := by exact_mod_cast hw
    exact this.trans hsurv
  have hX0 : (0 : ℝ) ≤ (X : ℝ) / H := by positivity
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  have h3 : (X : ℝ) / H * ((∑ k ∈ G.leafKeys J, 2 ^ (G.L₁ * J - G.leafBits J k) : ℕ) : ℝ) ≤
      (X : ℝ) / H * (G.C_surv * G.η ^ J * H) := mul_le_mul_of_nonneg_left hw' hX0
  have h4 : (X : ℝ) / H * (G.C_surv * G.η ^ J * H) = G.C_surv * G.η ^ J * X := by
    field_simp
  linarith

end LeafGroupingGuarantee

/-- Build the leaf-grouped guarantee from steering parameters. -/
noncomputable def SteerParams.toLeafGroupingGuarantee {P Q : AffineForm} (sp : SteerParams P Q)
    (hK_box : ∀ st : ArmState, sp.inSmallSet st = false → sp.K < sp.V st) :
    LeafGroupingGuarantee P Q where
  toLeafSteeringGuarantee := sp.toLeafSteeringGuarantee hK_box
  leaf_congr := fun J h h' hr ha => sp.leaf_congr J h h' hr ha

/-- **Every pair with `P.norm ≠ Q.norm` has a leaf-grouped steering guarantee.** -/
theorem exists_leafGroupingGuarantee (P Q : AffineForm) (hne : P.norm ≠ Q.norm) :
    Nonempty (LeafGroupingGuarantee P Q) := by
  obtain ⟨sp, hK_box⟩ := exists_steerParams_box P Q hne
  exact ⟨sp.toLeafGroupingGuarantee hK_box⟩

end CollatzConjecture.AffineCriterion
