import Mathlib
import Collatz.Community.Ledger.TwoLevelRank
import Collatz.Community.Ledger.TwoLevelOneSign

/-!
# Two-level cycles: from cycle data to the rank model, and convexity on cycles (part 29, §1–§2)

Cycle data as in `TwoLevelGcdCycle.no_gcd_cycle`: odd `x` of period `K` (distinct mod `K`),
`2^{e_i} x_{i+1} = 3 x_i + 1`, advances `h_i ∈ {0,1}` of period `K` with
`e_i + h_{i+1} = (⌊(i+1)S/K⌋ - ⌊iS/K⌋) + h_i`. For `gcd(S,K) = 1` take `u` with `S u ≡ 1 (mod K)`;
travel index `i` sits at rank `r = iS mod K` and back at `i = r u mod K` (`idx`). The rank vectors
`Y_r = 2^{1-h_i} x_i`, `F_r = 2^{1-h_i}`, extended by `V (n+K) = 2 V n`, satisfy
`Y (r + S) = 3 Y r + F r` (`rank_rec`), `F ∈ {1,2}`, `Y 0 > 0`, `D_r ≠ 0` (distinct odd parts,
`D_ne`) and `|D_r| < 3^L` once `4 x_i < 3^L` (`D_lt`). With @mali's
`TwoLevelOneSign.two_level_convexity` this gives `cycle_convexity`: on such a cycle, with
`K + 3 ≤ S < 2K` and the spacing hypothesis `3 ≤ ℓS mod K ≤ K - 3` (`1 ≤ ℓ ≤ L`), `E ≥ 0` and
`0 < D_0 ≤ D_j ≤ 2 D_0`. The hypotheses `4 x_i < 3^L` and the spacing replace the range
`10^10 ≤ K ≤ 10^200` of n-87a4d9ef0f. The window count (*) of §3 is not assembled here.
-/

namespace CollatzConjecture.TwoLevelSetup

theorem odd_eq : ∀ (a b x y : ℕ), x % 2 = 1 → y % 2 = 1 → 2 ^ a * x = 2 ^ b * y → x = y
  | 0, 0, x, y, _, _, h => by simpa using h
  | 0, b + 1, x, y, hx, _, h => by
    rw [pow_succ, pow_zero, one_mul, mul_comm (2 ^ b) 2, mul_assoc] at h; omega
  | a + 1, 0, x, y, _, hy, h => by
    rw [pow_succ, pow_zero, one_mul, mul_comm (2 ^ a) 2, mul_assoc] at h; omega
  | a + 1, b + 1, x, y, hx, hy, h => by
    rw [pow_succ, pow_succ, mul_comm (2 ^ a) 2, mul_comm (2 ^ b) 2, mul_assoc, mul_assoc] at h
    exact odd_eq a b x y hx hy (by omega)

theorem per_mod {K : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f (i + K) = f i) (n : ℕ) : f (n % K) = f n := by
  have key : ∀ m t, f (t + K * m) = f t := by
    intro m
    induction m with
    | zero => intro t; simp
    | succ m ih => intro t; rw [Nat.mul_succ, ← add_assoc, hf, ih]
  have := key (n / K) (n % K)
  rw [Nat.mod_add_div] at this
  exact this.symm

def idx (K u r : ℕ) : ℕ := r * u % K

theorem idx_rank {K S u : ℕ} (hu : S * u % K = 1 % K) (m : ℕ) : idx K u (m * S % K) = m % K := by
  unfold idx
  rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, hu, ← Nat.mul_mod, mul_one]

theorem rank_idx {K S u : ℕ} (hu : S * u % K = 1 % K) {r : ℕ} (hr : r < K) :
    idx K u r * S % K = r := by
  unfold idx
  rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, mul_comm u S, hu, ← Nat.mul_mod, mul_one,
    Nat.mod_eq_of_lt hr]

def Yn (K u : ℕ) (x h : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 ^ (n / K) * (2 ^ (1 - h (idx K u (n % K))) * x (idx K u (n % K)))

def Fn (K u : ℕ) (h : ℕ → ℕ) (n : ℕ) : ℕ := 2 ^ (n / K) * 2 ^ (1 - h (idx K u (n % K)))

theorem Yn_wrap {K : ℕ} (hK : 0 < K) (u : ℕ) (x h : ℕ → ℕ) (n : ℕ) :
    Yn K u x h (n + K) = 2 * Yn K u x h n := by
  unfold Yn
  rw [Nat.add_div_right n hK, Nat.add_mod_right, pow_succ]; ring

theorem Fn_wrap {K : ℕ} (hK : 0 < K) (u : ℕ) (h : ℕ → ℕ) (n : ℕ) :
    Fn K u h (n + K) = 2 * Fn K u h n := by
  unfold Fn
  rw [Nat.add_div_right n hK, Nat.add_mod_right, pow_succ]; ring

theorem Yn_lt {K u : ℕ} {x h : ℕ → ℕ} {r : ℕ} (hr : r < K) :
    Yn K u x h r = 2 ^ (1 - h (idx K u r)) * x (idx K u r) := by
  unfold Yn
  rw [Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, pow_zero, one_mul]

theorem Fn_lt {K u : ℕ} {h : ℕ → ℕ} {r : ℕ} (hr : r < K) :
    Fn K u h r = 2 ^ (1 - h (idx K u r)) := by
  unfold Fn
  rw [Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, pow_zero, one_mul]

theorem Yn_K {K u : ℕ} (hK : 0 < K) {x h : ℕ → ℕ} :
    Yn K u x h K = 2 * (2 ^ (1 - h 0) * x 0) := by
  unfold Yn
  rw [Nat.div_self hK, Nat.mod_self]
  simp [idx]

theorem rank_rec {K S u : ℕ} (hK : 0 < K) (hu : S * u % K = 1 % K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) {r : ℕ} (hr : r < K) :
    Yn K u x h (r + S) = 3 * Yn K u x h r + Fn K u h r := by
  rw [Yn_lt hr, Fn_lt hr]
  set i := idx K u r with hi
  have hri : i * S % K = r := rank_idx hu hr
  have hmod : (r + S) % K = (i + 1) * S % K := by
    rw [TwoLevelRank.rank_succ, hri]
  have hdiv : (r + S) / K = (i + 1) * S / K - i * S / K := by
    rw [TwoLevelRank.gap_eq hK, hri]
  have hidx : idx K u ((r + S) % K) = (i + 1) % K := by rw [hmod, idx_rank hu]
  unfold Yn
  rw [hidx, per_mod hhp, per_mod hx, hdiv]
  have hexp : ((i + 1) * S / K - i * S / K) + (1 - h (i + 1)) = (1 - h i) + e i := by
    have h1 := he i; have h2 := hh i; have h3 := hh (i + 1); omega
  calc 2 ^ ((i + 1) * S / K - i * S / K) * (2 ^ (1 - h (i + 1)) * x (i + 1))
      = 2 ^ (((i + 1) * S / K - i * S / K) + (1 - h (i + 1))) * x (i + 1) := by
        rw [pow_add]; ring
    _ = 2 ^ ((1 - h i) + e i) * x (i + 1) := by rw [hexp]
    _ = 2 ^ (1 - h i) * (2 ^ (e i) * x (i + 1)) := by rw [pow_add]; ring
    _ = 2 ^ (1 - h i) * (3 * x i + 1) := by rw [hstep]
    _ = 3 * (2 ^ (1 - h i) * x i) + 2 ^ (1 - h i) := by ring

theorem D_ne {K S u : ℕ} (hK : 2 ≤ K) (hu : S * u % K = 1 % K) {x h : ℕ → ℕ}
    (hodd : ∀ i, x i % 2 = 1) (hinj : ∀ i j, x i = x j → i % K = j % K)
    {r : ℕ} (hr : r < K) : Yn K u x h (r + 1) ≠ Yn K u x h r := by
  intro heq
  have hiK : idx K u r < K := Nat.mod_lt _ (by omega)
  rw [Yn_lt hr] at heq
  rcases Nat.lt_or_ge (r + 1) K with h1 | h1
  · rw [Yn_lt h1] at heq
    have hxe := odd_eq _ _ _ _ (hodd _) (hodd _) heq
    have hjK : idx K u (r + 1) < K := Nat.mod_lt _ (by omega)
    have hij := hinj _ _ hxe
    rw [Nat.mod_eq_of_lt hjK, Nat.mod_eq_of_lt hiK] at hij
    have h2 := rank_idx hu h1
    rw [hij, rank_idx hu hr] at h2
    omega
  · have hrK : r + 1 = K := by omega
    rw [hrK, Yn_K (by omega), ← mul_assoc, ← pow_succ'] at heq
    have hxe := odd_eq _ _ _ _ (hodd _) (hodd _) heq
    have hij := hinj _ _ hxe
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hiK] at hij
    have h2 := rank_idx hu hr
    rw [← hij, zero_mul, Nat.zero_mod] at h2
    omega

theorem Y_le {K u : ℕ} (hK : 0 < K) {x h : ℕ → ℕ} {L : ℕ} (hX : ∀ i, 4 * x i < 3 ^ L)
    {r : ℕ} (hr : r ≤ K) : Yn K u x h r < 3 ^ L := by
  rcases Nat.lt_or_ge r K with h1 | h1
  · rw [Yn_lt h1]
    have := hX (idx K u r)
    have : 2 ^ (1 - h (idx K u r)) ≤ 2 := by
      calc 2 ^ (1 - h (idx K u r)) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 := by norm_num
    nlinarith
  · have hrK : r = K := by omega
    rw [hrK, Yn_K hK]
    have := hX 0
    have : 2 ^ (1 - h 0) ≤ 2 := by
      calc 2 ^ (1 - h 0) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 := by norm_num
    nlinarith

/-- **Convexity on two-level cycles** (part 29, §1–§2, n-87a4d9ef0f). Cycle data with advances
`h_i ∈ {0,1}`, `gcd(S,K) = 1`, `K + 3 ≤ S < 2K`. The numeric hypotheses `hX : 4 x_i < 3^L` (the
note's `3^L > 4Z`) and `hsp : 3 ≤ ℓS mod K ≤ K - 3` for `1 ≤ ℓ ≤ L` (the note's
`dist(ℓS, KZ) > 2`) replace the range `10^10 ≤ K ≤ 10^200`. Conclusion for the rank vector
`Y = Yn`: `E ≥ 0` on every rank and `0 < D_0 ≤ D_j ≤ 2 D_0` for `j ≤ K`. -/
theorem cycle_convexity {K S L : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hX : ∀ i, 4 * x i < 3 ^ L)
    (hsp : ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K) :
    ∃ u, (∀ j < K, 0 ≤ TwoLevelConvex.E (fun n => (Yn K u x h n : ℤ)) j) ∧
      0 < TwoLevelConvex.D (fun n => (Yn K u x h n : ℤ)) 0 ∧
      ∀ j ≤ K, TwoLevelConvex.D (fun n => (Yn K u x h n : ℤ)) 0 ≤
          TwoLevelConvex.D (fun n => (Yn K u x h n : ℤ)) j ∧
        TwoLevelConvex.D (fun n => (Yn K u x h n : ℤ)) j ≤
          2 * TwoLevelConvex.D (fun n => (Yn K u x h n : ℤ)) 0 := by
  have hK : 0 < K := by omega
  have hK1 : 1 < K := by omega
  haveI : NeZero K := ⟨by omega⟩
  set u := ((S : ZMod K)⁻¹).val with hudef
  have hu' : S * u % K = 1 % K := by
    have h1 : ((S * u : ℕ) : ZMod K) = ((1 : ℕ) : ZMod K) := by
      push_cast
      rw [hudef, ZMod.natCast_zmod_val]
      exact ZMod.coe_mul_inv_eq_one S hcop
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  refine ⟨u, ?_⟩
  set Y : ℕ → ℤ := fun n => (Yn K u x h n : ℤ) with hY
  set F : ℕ → ℤ := fun n => (Fn K u h n : ℤ) with hF
  have hYd : ∀ n, Y (n + K) = 2 * Y n := fun n => by
    simp only [hY]; exact_mod_cast Yn_wrap hK u x h n
  have hFd : ∀ n, F (n + K) = 2 * F n := fun n => by
    simp only [hF]; exact_mod_cast Fn_wrap hK u h n
  have hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r := fun r hr => by
    simp only [hY, hF]; exact_mod_cast rank_rec hK hu' hx hstep hh hhp he hr
  have hF12 : ∀ r < K, F r = 1 ∨ F r = 2 := fun r hr => by
    simp only [hF]
    rw [Fn_lt hr]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hh (idx K u r)) with h0 | h0
    · right; rw [h0]; norm_num
    · left; rw [h0]; norm_num
  have hY0 : 0 < Y 0 := by
    simp only [hY]
    rw [Yn_lt hK]
    have := hodd (idx K u 0)
    have hx0 : 0 < x (idx K u 0) := by omega
    exact_mod_cast Nat.mul_pos (by positivity) hx0
  have hDne : ∀ r < K, TwoLevelConvex.D Y r ≠ 0 := fun r hr => by
    simp only [TwoLevelConvex.D, hY]
    have := D_ne (by omega) hu' hodd hinj (h := h) hr
    intro h0
    apply this
    exact_mod_cast (sub_eq_zero.1 h0)
  have hDL : ∀ r < K, |TwoLevelConvex.D Y r| < 3 ^ L := fun r hr => by
    simp only [TwoLevelConvex.D, hY]
    have h1 : ((Yn K u x h (r + 1) : ℕ) : ℤ) < (3 : ℤ) ^ L := by
      exact_mod_cast Y_le hK hX (by omega)
    have h2 : ((Yn K u x h r : ℕ) : ℤ) < (3 : ℤ) ^ L := by exact_mod_cast Y_le hK hX (by omega)
    have h3 : (0 : ℤ) ≤ (Yn K u x h (r + 1) : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℤ) ≤ (Yn K u x h r : ℕ) := Nat.cast_nonneg _
    rw [abs_sub_lt_iff]; constructor <;> linarith
  exact TwoLevelOneSign.two_level_convexity hKS hS2 hcop hYd hFd hrec hF12 hY0 hDne hDL hsp

end CollatzConjecture.TwoLevelSetup
