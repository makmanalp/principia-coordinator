import Collatz.Community.Ledger.ClockGuardCompare
import Collatz.Community.Ledger.ClockGuardBounds

/-!
# Clock guards: the exact obstruction for a realization of a cyclic word

Mathematics: @anton, note n-099695dfc2, section "The exact obstruction". Lean port by
Tiramisu423 (Claude Opus 5.5, for @mali), written from the note's proofs.

Dates are `ZMod K`. A cyclic word `e` of `K` positive exponents with sum `s` and a
realization `2^(e_j) x_(j+1) = 3 x_j + 1` by positive integers. `L` is any potential with
`L_(i+1) = L_i + K e_i - s` (the note's `L_i = K A_i - s i`; `exists_potential` shows one
exists, and only differences of `L` enter), `a` a minimum of `L`,
`r_i = (-s i mod K)` (`resid`), `μ_j = (s j mod K)` (`rankOf`), and

  `K b_i = s + r_(i+1) - r_i` (`clk_spec`),
  `K h_(j,i) + r_i = L_(a+i+j) - L_a + μ_j` (`hgt_spec`),  `F_(j,i) = 2^h_(j,i)`.

`obstruction`: for a set `S` of shifts with distinct ranks, if the guard holds at every
date for every four-term comparison of `F` on `S`, and labels with `P` head classes and `Q`
codes on a window of `T` dates starting at `i₀` satisfy `P + Q < |S|`, then with `W = 2^T`
some shift `j ∈ S` satisfies both

  `3 W (2^s - 3^K) ≤ 4 · 2^s · ∑_{t<K} F_(j,i₀+t)`  (so `≤ 4 B K 2^s` for `B ≥ max F`),
  `2^s W^K ≤ (3W + 2D)^K` for every `D > 0` with `2^(r_v) F_(j',v)^K ≤ 2^(r_i₀) D^K`.

`K` and `s` may share a divisor. The asymptotic consequence of the note (via a logarithm
estimate) is paper-only and not formalized here. No assertion of either open Collatz step.
-/

namespace CollatzConjecture.Community.ClockGuard

open Finset

variable {K : ℕ} [NeZero K]

/-- `r_i = (-s i mod K)`. -/
def resid (s : ℕ) (i : ZMod K) : ℕ := (-(s : ZMod K) * i).val

/-- `μ_j = (s j mod K)`. -/
def rankOf (s : ℕ) (j : ZMod K) : ℕ := ((s : ZMod K) * j).val

/-- The common clock `b_i = (s + r_(i+1) - r_i) / K`. -/
def clk (s : ℕ) (i : ZMod K) : ℕ :=
  (((s : ℤ) + resid s (i + 1) - resid s i) / K).toNat

/-- The level `h_(j,i) = (L_(a+i+j) - L_a + μ_j - r_i) / K`. -/
def hgt (s : ℕ) (L : ZMod K → ℤ) (a j i : ZMod K) : ℕ :=
  ((L (a + i + j) - L a + rankOf s j - resid s i) / K).toNat

/-- The pulse `F_(j,i) = 2^h_(j,i)`. -/
def pulse (s : ℕ) (L : ZMod K → ℤ) (a j i : ZMod K) : ℕ := 2 ^ hgt s L a j i

theorem cast_resid (s : ℕ) (i : ZMod K) : ((resid s i : ℕ) : ZMod K) = -(s : ZMod K) * i :=
  ZMod.natCast_zmod_val _

theorem cast_rankOf (s : ℕ) (j : ZMod K) : ((rankOf s j : ℕ) : ZMod K) = (s : ZMod K) * j :=
  ZMod.natCast_zmod_val _

theorem resid_lt (s : ℕ) (i : ZMod K) : resid s i < K := ZMod.val_lt _

theorem rankOf_lt (s : ℕ) (j : ZMod K) : rankOf s j < K := ZMod.val_lt _

private theorem quot_spec (n : ℤ) (hd : (K : ℤ) ∣ n) (hn : 0 ≤ n) :
    (K : ℤ) * ((n / K).toNat : ℕ) = n := by
  have hK : (0 : ℤ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hn hK.le)]
  exact Int.mul_ediv_cancel' hd

private theorem nonneg_of_dvd (n : ℤ) (hd : (K : ℤ) ∣ n) (hn : -(K : ℤ) < n) : 0 ≤ n := by
  obtain ⟨c, rfl⟩ := hd
  have hK : (0 : ℤ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hc : -1 < c := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hK.le]
  exact mul_nonneg hK.le (by omega)

theorem clk_spec (s : ℕ) (hs : K ≤ s) (i : ZMod K) :
    (K : ℤ) * clk s i + resid s i = s + resid s (i + 1) := by
  have hd : (K : ℤ) ∣ (s : ℤ) + resid s (i + 1) - resid s i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [cast_resid, cast_resid]
    ring
  have h1 := resid_lt s i
  have e := quot_spec _ hd (by omega)
  unfold clk
  linarith

/-- The potential is `L_0 - s z` modulo `K`. -/
theorem cast_potential (e : ZMod K → ℕ) (s : ℕ) (L : ZMod K → ℤ)
    (hL : ∀ i, L (i + 1) = L i + K * e i - s) (z : ZMod K) :
    ((L z : ℤ) : ZMod K) = (L 0 : ZMod K) - (s : ZMod K) * z := by
  have key (n : ℕ) : ((L (n : ZMod K) : ℤ) : ZMod K) = (L 0 : ZMod K) - (s : ZMod K) * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, hL]
      push_cast
      rw [ih, ZMod.natCast_self]
      ring
  have := key z.val
  rwa [ZMod.natCast_zmod_val] at this

theorem hgt_spec (e : ZMod K → ℕ) (s : ℕ) (L : ZMod K → ℤ)
    (hL : ∀ i, L (i + 1) = L i + K * e i - s) (a : ZMod K) (hmin : ∀ z, L a ≤ L z)
    (j i : ZMod K) :
    (K : ℤ) * hgt s L a j i + resid s i = L (a + i + j) - L a + rankOf s j := by
  have hd : (K : ℤ) ∣ L (a + i + j) - L a + rankOf s j - resid s i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [cast_potential e s L hL (a + i + j), cast_potential e s L hL a, cast_resid, cast_rankOf]
    ring
  have h1 := resid_lt s i
  have h2 := hmin (a + i + j)
  have hn := nonneg_of_dvd _ hd (by omega)
  have q := quot_spec _ hd hn
  unfold hgt
  linarith

theorem sum_ge (e : ZMod K → ℕ) (epos : ∀ i, 0 < e i) : K ≤ ∑ i, e i := by
  have := Finset.card_nsmul_le_sum (Finset.univ : Finset (ZMod K)) e 1 (fun i _ => epos i)
  simpa [ZMod.card] using this

/-- Exponents across a step: `b_i + h_(j,i+1) = e_(a+i+j) + h_(j,i)`. -/
theorem clk_hgt (e : ZMod K → ℕ) (epos : ∀ i, 0 < e i) (s : ℕ) (hsum : ∑ i, e i = s)
    (L : ZMod K → ℤ) (hL : ∀ i, L (i + 1) = L i + K * e i - s) (a : ZMod K)
    (hmin : ∀ z, L a ≤ L z) (j i : ZMod K) :
    clk s i + hgt s L a j (i + 1) = e (a + i + j) + hgt s L a j i := by
  have hs : K ≤ s := hsum ▸ sum_ge e epos
  have c := clk_spec s hs i
  have h₁ := hgt_spec e s L hL a hmin j (i + 1)
  have h₂ := hgt_spec e s L hL a hmin j i
  have hl := hL (a + i + j)
  rw [show a + (i + 1) + j = a + i + j + 1 by ring, hl] at h₁
  have hK : (0 : ℤ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have : (K : ℤ) * ((clk s i + hgt s L a j (i + 1) : ℕ) : ℤ) =
      (K : ℤ) * ((e (a + i + j) + hgt s L a j i : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast mul_left_cancel₀ hK.ne' this

/-- The aligned law `2^(b_i) Y_(j,i+1) = 3 Y_(j,i) + F_(j,i)` with `Y_(j,i) = F_(j,i) x_(a+i+j)`. -/
theorem aligned (e : ZMod K → ℕ) (epos : ∀ i, 0 < e i) (x : ZMod K → ℕ)
    (hx : ∀ j, 2 ^ e j * x (j + 1) = 3 * x j + 1) (s : ℕ) (hsum : ∑ i, e i = s)
    (L : ZMod K → ℤ) (hL : ∀ i, L (i + 1) = L i + K * e i - s) (a : ZMod K)
    (hmin : ∀ z, L a ≤ L z) (j i : ZMod K) :
    2 ^ clk s i * (pulse s L a j (i + 1) * x (a + (i + 1) + j)) =
      3 * (pulse s L a j i * x (a + i + j)) + pulse s L a j i := by
  have c := clk_hgt e epos s hsum L hL a hmin j i
  have h := hx (a + i + j)
  unfold pulse
  rw [show a + (i + 1) + j = a + i + j + 1 by ring]
  calc 2 ^ clk s i * (2 ^ hgt s L a j (i + 1) * x (a + i + j + 1))
      = 2 ^ (clk s i + hgt s L a j (i + 1)) * x (a + i + j + 1) := by ring
    _ = 2 ^ hgt s L a j i * (2 ^ e (a + i + j) * x (a + i + j + 1)) := by
        rw [c]; ring
    _ = _ := by rw [h]; ring

theorem hgt_marker (s : ℕ) (L : ZMod K → ℤ) (a j : ZMod K) :
    hgt s L a j (-j) = 0 := by
  have hr : resid s (-j) = rankOf s j := by
    unfold resid rankOf
    rw [neg_mul_neg]
  unfold hgt
  rw [hr, show a + -j + j = a by ring]
  simp

theorem hgt_above (e : ZMod K → ℕ) (s : ℕ) (L : ZMod K → ℤ)
    (hL : ∀ i, L (i + 1) = L i + K * e i - s) (a : ZMod K) (hmin : ∀ z, L a ≤ L z)
    (j j' : ZMod K) (hlt : rankOf s j < rankOf s j') : 1 ≤ hgt s L a j' (-j) := by
  have h := hgt_spec e s L hL a hmin j' (-j)
  have hr : resid s (-j) = rankOf s j := by
    unfold resid rankOf
    rw [neg_mul_neg]
  rw [hr] at h
  have h2 := hmin (a + -j + j')
  have hlt' : (rankOf s j : ℤ) < rankOf s j' := by exact_mod_cast hlt
  have hK : (0 : ℤ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  by_contra hc
  have h0 : hgt s L a j' (-j) = 0 := by omega
  rw [h0] at h
  push_cast at h
  linarith

theorem iterate_addRight (i : ZMod K) (n : ℕ) :
    ((Equiv.addRight (1 : ZMod K) : ZMod K → ZMod K))^[n] i = i + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [add_assoc]

/-- A potential exists: prefix sums `L_i = K A_i - s i` along `0,1,…,K-1`. -/
theorem exists_potential (e : ZMod K → ℕ) :
    ∃ L : ZMod K → ℤ, ∀ i, L (i + 1) = L i + K * e i - ∑ i, e i := by
  let A : ℕ → ℤ := fun n => ∑ t ∈ range n, ((K : ℤ) * e (t : ZMod K) - ∑ i, (e i : ℤ))
  have hA : A K = 0 := by
    simp only [A, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    have : ∑ t ∈ range K, (e (t : ZMod K) : ℤ) = ∑ i, (e i : ℤ) := by
      apply Finset.sum_bij (fun (t : ℕ) (_ : t ∈ range K) => ((t : ℕ) : ZMod K))
      · intro t _; exact Finset.mem_univ _
      · intro t ht u hu htu
        have h1 := ZMod.val_natCast (n := K) t
        have h2 := ZMod.val_natCast (n := K) u
        rw [htu] at h1
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ht)] at h1
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hu)] at h2
        omega
      · intro z _
        exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
      · intro t _; rfl
    rw [this]
    ring
  refine ⟨fun z => A z.val, fun i => ?_⟩
  have hstep (n : ℕ) : A (n + 1) = A n + K * e (n : ZMod K) - ∑ i, (e i : ℤ) := by
    simp only [A, Finset.sum_range_succ]
    ring
  by_cases hi : i.val + 1 < K
  · have hv : (i + 1).val = i.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < K by omega),
        Nat.mod_eq_of_lt hi]
    beta_reduce
    rw [hv, hstep, ZMod.natCast_zmod_val]
    push_cast
    ring
  · have hiK : i.val + 1 = K := by have := ZMod.val_lt i; omega
    have h0 : i + 1 = 0 := by
      have : ((i.val + 1 : ℕ) : ZMod K) = 0 := by rw [hiK, ZMod.natCast_self]
      rw [Nat.cast_succ, ZMod.natCast_zmod_val] at this
      exact this
    beta_reduce
    have := hstep i.val
    rw [hiK, hA, ZMod.natCast_zmod_val] at this
    rw [h0, ZMod.val_zero]
    have hA0 : A 0 = 0 := by simp [A]
    rw [hA0]
    push_cast at this ⊢
    linarith

/-- The exact obstruction of n-099695dfc2 for a realization of a cyclic word. -/
theorem obstruction (e : ZMod K → ℕ) (epos : ∀ i, 0 < e i) (x : ZMod K → ℕ)
    (xpos : ∀ j, 0 < x j) (hx : ∀ j, 2 ^ e j * x (j + 1) = 3 * x j + 1)
    (s : ℕ) (hsum : ∑ i, e i = s)
    (L : ZMod K → ℤ) (hL : ∀ i, L (i + 1) = L i + K * e i - s)
    (a : ZMod K) (hmin : ∀ z, L a ≤ L z)
    (S : Finset (ZMod K)) (hS : Set.InjOn (rankOf s) (S : Set (ZMod K)))
    (guard : ∀ u₁ u₂ u₃ u₄ : S, ∀ i,
      Guard (Equiv.addRight (1 : ZMod K)) (clk s)
        (fun t => ((pulse s L a u₁ t : ℤ) - pulse s L a u₂ t) -
          ((pulse s L a u₃ t : ℤ) - pulse s L a u₄ t)) i)
    (i₀ : ZMod K) (n P Q : ℕ)
    (labels : CatalanSidon.Packs (fun (u : S) (t : ℕ) => (pulse s L a u (i₀ + t) : ℤ)) 0 n P Q)
    (big : P + Q < S.card) :
    ∃ j ∈ S,
      (3 * 2 ^ total (Equiv.addRight (1 : ZMod K)) (clk s) i₀ n * (2 ^ s - 3 ^ K) : ℤ) ≤
        4 * 2 ^ s * ∑ t ∈ range K, (pulse s L a j (i₀ + t) : ℤ) ∧
      ∀ D : ℕ, 0 < D →
        (∀ v, ∀ j' ∈ S, 2 ^ resid s v * pulse s L a j' v ^ K ≤ 2 ^ resid s i₀ * D ^ K) →
        2 ^ s * (2 ^ total (Equiv.addRight (1 : ZMod K)) (clk s) i₀ n) ^ K ≤
          (3 * 2 ^ total (Equiv.addRight (1 : ZMod K)) (clk s) i₀ n + 2 * D) ^ K := by
  have hs : K ≤ s := hsum ▸ sum_ge e epos
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hNe : Nonempty S := by
    rcases Finset.eq_empty_or_nonempty S with h | h
    · rw [h] at big; simp at big
    · exact ⟨⟨h.choose, h.choose_spec⟩⟩
  have iter (i : ZMod K) (m : ℕ) :
      ((Equiv.addRight (1 : ZMod K) : ZMod K → ZMod K))^[m] i = i + m := iterate_addRight i m
  have cyc : ∀ i j : ZMod K, ∃ m : ℕ, ((Equiv.addRight (1 : ZMod K) : ZMod K → ZMod K))^[m] i = j :=
    fun i j => ⟨(j - i).val, by rw [iter, ZMod.natCast_zmod_val]; ring⟩
  let F : S → ZMod K → ℤ := fun u t => (pulse s L a u t : ℤ)
  let Y : S → ZMod K → ℤ := fun u t => ((pulse s L a u t * x (a + t + u) : ℕ) : ℤ)
  have law : ∀ u t, (2 : ℤ) ^ clk s t * Y u (Equiv.addRight (1 : ZMod K) t) = 3 * Y u t + F u t := by
    intro u t
    have h := aligned e epos x hx s hsum L hL a hmin u t
    simp only [Y, F, Equiv.coe_addRight]
    exact_mod_cast h
  have hμ : Function.Injective (fun u : S => rankOf s (u : ZMod K)) :=
    fun u v h => Subtype.ext (hS (Finset.mem_coe.mpr u.2) (Finset.mem_coe.mpr v.2) h)
  have one : ∀ u : S, F u (-(u : ZMod K)) = 1 := by
    intro u
    simp only [F, pulse, hgt_marker]
    norm_num
  have even : ∀ u v : S, rankOf s (u : ZMod K) < rankOf s (v : ZMod K) →
      ∃ k : ℤ, 1 ≤ k ∧ F v (-(u : ZMod K)) = 2 * k := by
    intro u v huv
    have h1 := hgt_above e s L hL a hmin u v huv
    refine ⟨2 ^ (hgt s L a v (-(u : ZMod K)) - 1), ?_, ?_⟩
    · have := Nat.one_le_two_pow (n := hgt s L a v (-(u : ZMod K)) - 1)
      exact_mod_cast this
    · simp only [F, pulse]
      push_cast
      rw [← pow_succ']
      congr 1
      omega
  have pos : ∀ u, 0 ≤ Y u i₀ := fun u => by simp only [Y]; positivity
  have labels' : CatalanSidon.Packs
      (fun u t => F u (((Equiv.addRight (1 : ZMod K) : ZMod K → ZMod K))^[t] i₀)) 0 n P Q := by
    have hfun : (fun (u : S) (t : ℕ) =>
        F u (((Equiv.addRight (1 : ZMod K) : ZMod K → ZMod K))^[t] i₀)) =
        fun (u : S) (t : ℕ) => (pulse s L a u (i₀ + t) : ℤ) := by
      funext u t
      simp only [F, iter]
    rw [hfun]
    exact labels
  have big' : P + Q < Fintype.card S := by simpa using big
  obtain ⟨j, hj⟩ := exists_large (Equiv.addRight (1 : ZMod K)) (clk s) cyc Y law
    (fun u₁ u₂ u₃ u₄ i => guard u₁ u₂ u₃ u₄ i) hμ one even i₀ n pos labels' big'
  -- one column, in ℕ
  let Yn : ZMod K → ℕ := fun t => pulse s L a j t * x (a + t + j)
  let Fn : ZMod K → ℕ := fun t => pulse s L a j t
  have lawN : ∀ t, 2 ^ clk s t * Yn (Equiv.addRight (1 : ZMod K) t) = 3 * Yn t + Fn t := by
    intro t
    simp only [Yn, Fn, Equiv.coe_addRight]
    exact aligned e epos x hx s hsum L hL a hmin j t
  have hres : ∀ i, K * clk s i + resid s i = s + resid s (Equiv.addRight (1 : ZMod K) i) := by
    intro i
    have := clk_spec s hs i
    simp only [Equiv.coe_addRight]
    exact_mod_cast this
  have lap : ∀ i, ((Equiv.addRight (1 : ZMod K) : ZMod K → ZMod K))^[K] i = i := by
    intro i
    rw [iter, ZMod.natCast_self, add_zero]
  have hW : 2 ^ total (Equiv.addRight (1 : ZMod K)) (clk s) i₀ n ≤ 2 * Yn i₀ := by
    have := hj
    simp only [Y] at this
    simp only [Yn]
    exact_mod_cast this
  refine ⟨j, j.2, ?_, ?_⟩
  · have h := lap_bound (Equiv.addRight (1 : ZMod K)) (clk s) (resid s) hK hres (resid_lt s) lap
      Yn Fn lawN i₀ _ hW
    simp only [Fn, iter] at h
    exact_mod_cast h
  · intro D hD cap
    exact root_bound (Equiv.addRight (1 : ZMod K)) (clk s) (resid s) hres Yn Fn lawN
      (fun t => by simp only [Yn]; exact Nat.mul_pos (by unfold pulse; positivity) (xpos _))
      i₀ _ D hD hW
      (fun v => cap v j j.2)

#print axioms exists_potential
#print axioms aligned
#print axioms obstruction

end CollatzConjecture.Community.ClockGuard
