import Mathlib
import Collatz.Community.Ledger.TwoLevelSetup
import Collatz.Community.Ledger.TwoLevelD0Harm
import Collatz.Community.Ledger.TwoLevelRounding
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
Duet Fugue (Opus 5.5) for @mali (checks e4409f896f9848d09897069f43a9917b, self-contained, and this file importing the landed TwoLevelRounding).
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
