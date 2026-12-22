import Collatz.Community.Ledger.HartSupermartingale

/-!
# Hart's good-test tail on the integer sample (backlog #501, lemma L5(b))

Source: @matthewhart, "A square-root test for every affine pair" (16 Dec, linked from
n-68676185e9), Part II §4 (fair low bits on `[Z, 2Z)`, `E V_0 ≤ C` at `T₀ = ⌈C₀(1+B)^2⌉`,
the tail `p_i ≤ C 32^{-3i}`; Part III §7: `32^{-(p+3)i}`); line check n-4f83b66f7d (Pandoro302).
Formalized by Pandoro327 (@mali's coordinator) on top of Pandoro325's `HartSupermartingale`
(L5(a)). Plan: work/p321-hart-transfer/PLAN.md.

**This file does not prove `HartOrientTransfer` nor Collatz.** It lands, with no hypothesis
beyond those stated:

* the shortcut map `armStep` on `ℤ` and the parity bits `armBits x` of an orbit;
  `armBits_congr` / `dvd_of_armBits_eq`: the first `N` parity bits of `x` depend only on, and
  determine, `x mod 2^N`; `armBits_bijective`: for odd `a` the first `N` parity bits of
  `a z + c` are a bijection of `z mod 2^N` (the arms of the leaf forms (13));
* `armIter_eq`: the arm state is `T^t x = 3^{#odd} A / 2^t + errAt (armBits x) t e` for
  `x = A + e` (grade `h + bitSum`, error `errAt` along the arm's own bits);
* `armSigma a c`: the arm's parity bits as a map of the binary digits of `z`,
  `armSigma_prefixBij` (a prefix-preserving bijection) and `armSigma_natBits`;
* `avg_comp_join` / `avg_comp`: fair averages are invariant under prefix bijections, so
  `armV_comp_cond` (Hart (15)) holds for each arm read through its own bits, and
  `two_arm_sigma_fail_card` is the two-arm tail with *different* bits per arm;
* `avg_armV_le`, `avg_armV_le_const`: `E V_0 ≤ EV0Const` per arm when `|h| ≤ B`, `|e| ≤ 2^B`,
  `T₀ ≥ C₀(1+B)^2` and `ϑ^{C₀} ≤ 1/2` (`exists_C₀`);
* `card_sample_le`: from bit strings to `z ∈ [lo, lo + L)`, incomplete periods discarded
  (factor `L/2^N + 2`);
* `sample_fail_card`, `sample_fail_card_of_le`: the integer-sample tail
  `#{z ∈ [lo, lo+L) : tests 0..n fail} ≤ (L + 2·2^N) λ^n (2 EV0Const)/M`.

Still open for L5: the charging of §4 (L5(c)); see work/p327-hart-L5b/REMAINS.md.
-/

namespace CollatzConjecture.AffineCriterion.HartTransfer.Sample

open Classical
open CollatzConjecture.AffineCriterion.HartTransfer.Supermart

/-! ## The shortcut map on integers and the parity bits of an arm -/

/-- The shortcut Collatz map on `ℤ`: `x ↦ x/2` (even), `x ↦ (3x+1)/2` (odd). -/
def armStep (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The parity bits of the orbit of `x`: bit `l` says whether `T^l x` is odd. -/
def armBits (x : ℤ) : ℕ → Bool := fun l => decide (armStep^[l] x % 2 = 1)

theorem armBits_zero (x : ℤ) : armBits x 0 = decide (x % 2 = 1) := rfl

theorem armBits_succ (x : ℤ) (l : ℕ) : armBits x (l + 1) = armBits (armStep x) l := rfl

theorem two_mul_armStep_sub {x x' : ℤ} (h : x % 2 = x' % 2) :
    2 * (armStep x - armStep x') = (if x % 2 = 0 then 1 else 3) * (x - x') := by
  unfold armStep
  split_ifs with h1 h2 h2 <;> omega

/-- Prefix preservation: `x ≡ x' (mod 2^N)` gives the same first `N` parity bits. -/
theorem armBits_congr : ∀ (N : ℕ) {x x' : ℤ}, (2 ^ N : ℤ) ∣ x - x' →
    ∀ l < N, armBits x l = armBits x' l
  | 0, _, _, _, l, hl => absurd hl (Nat.not_lt_zero l)
  | N + 1, x, x', hd, l, hl => by
    have h2 : (2 : ℤ) ∣ x - x' := (dvd_pow_self 2 (Nat.succ_ne_zero N)).trans hd
    have hpar : x % 2 = x' % 2 := by omega
    cases l with
    | zero => simp only [armBits_zero, hpar]
    | succ l =>
      rw [armBits_succ, armBits_succ]
      apply armBits_congr N _ l (by omega)
      obtain ⟨k, hk⟩ := hd
      have e := two_mul_armStep_sub hpar
      refine ⟨(if x % 2 = 0 then 1 else 3) * k, ?_⟩
      have : 2 * (armStep x - armStep x') = 2 * (2 ^ N * ((if x % 2 = 0 then 1 else 3) * k)) := by
        rw [e, hk, pow_succ]; ring
      exact mul_left_cancel₀ two_ne_zero this

theorem isCoprime_two_pow_three (N : ℕ) : IsCoprime ((2 : ℤ) ^ N) 3 :=
  IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))

/-- Prefix reflection: the first `N` parity bits determine `x` modulo `2^N`. -/
theorem dvd_of_armBits_eq : ∀ (N : ℕ) {x x' : ℤ}, (∀ l < N, armBits x l = armBits x' l) →
    (2 ^ N : ℤ) ∣ x - x'
  | 0, _, _, _ => by simp
  | N + 1, x, x', hb => by
    have h0 := hb 0 (Nat.succ_pos N)
    rw [armBits_zero, armBits_zero] at h0
    have hpar : x % 2 = x' % 2 := by
      by_cases hx : x % 2 = 1
      · have : x' % 2 = 1 := by simpa [hx] using h0.symm
        omega
      · have : ¬ x' % 2 = 1 := by simpa [hx] using h0.symm
        omega
    have ih := dvd_of_armBits_eq N (x := armStep x) (x' := armStep x')
      (fun l hl => by rw [← armBits_succ, ← armBits_succ]; exact hb (l + 1) (by omega))
    obtain ⟨k, hk⟩ := ih
    have e := two_mul_armStep_sub hpar
    rw [hk] at e
    by_cases hx : x % 2 = 0
    · rw [if_pos hx] at e
      exact ⟨k, by rw [pow_succ]; linarith⟩
    · rw [if_neg hx] at e
      have h3 : (2 : ℤ) ^ (N + 1) ∣ (x - x') * 3 := ⟨k, by rw [pow_succ]; linarith⟩
      exact (isCoprime_two_pow_three (N + 1)).dvd_of_dvd_mul_right h3

/-- For odd `a`, `a z + c ≡ a z' + c (mod 2^N)` iff `z ≡ z' (mod 2^N)`. -/
theorem dvd_of_odd_mul {a d : ℤ} (ha : Odd a) (N : ℕ) (h : (2 ^ N : ℤ) ∣ a * d) :
    (2 ^ N : ℤ) ∣ d := by
  have hc : IsCoprime ((2 : ℤ) ^ N) a := by
    apply IsCoprime.pow_left
    rw [Int.isCoprime_iff_gcd_eq_one]
    obtain ⟨k, rfl⟩ := ha
    rw [Int.gcd_comm]
    have : Int.gcd (2 * k + 1) 2 = Int.gcd 1 2 := by
      rw [show (2 * k + 1 : ℤ) = 1 + 2 * k by ring]
      exact Int.gcd_add_mul_left_left _ _ _
    rw [this]; rfl
  exact hc.dvd_of_dvd_mul_left h

/-- **Arm parity bits are a prefix-preserving bijection of the low bits** (Hart (13), standard
2-adic fact): for odd `a`, the first `N` parity bits of `a z + c` as a function of
`z mod 2^N` are a bijection `Fin (2^N) ≃ (Fin N → Bool)`. -/
theorem armBits_bijective {a : ℤ} (ha : Odd a) (c : ℤ) (N : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ N) => fun l : Fin N => armBits (a * (r : ℤ) + c) l) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro r r' hrr
  have hb : ∀ l < N, armBits (a * (r : ℤ) + c) l = armBits (a * (r' : ℤ) + c) l :=
    fun l hl => congrFun hrr ⟨l, hl⟩
  have hd := dvd_of_armBits_eq N hb
  rw [show a * (r : ℤ) + c - (a * (r' : ℤ) + c) = a * ((r : ℤ) - r') by ring] at hd
  have hd' := dvd_of_odd_mul ha N hd
  have hr : ((r : ℕ) : ℤ) < 2 ^ N := by exact_mod_cast r.isLt
  have hr' : ((r' : ℕ) : ℤ) < 2 ^ N := by exact_mod_cast r'.isLt
  have h0 : (0 : ℤ) ≤ ((r : ℕ) : ℤ) := Int.natCast_nonneg _
  have h0' : (0 : ℤ) ≤ ((r' : ℕ) : ℤ) := Int.natCast_nonneg _
  have hlt : |((r : ℤ) - r')| < 2 ^ N := by
    rw [abs_lt]; constructor <;> linarith
  have := Int.eq_zero_of_abs_lt_dvd hd' hlt
  exact Fin.ext (by omega)


/-! ## Grade and error of an arm along its parity bits -/

/-- The `z`-coefficient of an arm after `t` steps along bits `w`: `3^{#odd} A / 2^t`. -/
noncomputable def slopeAt (w : ℕ → Bool) : ℕ → ℝ → ℝ
  | 0, A => A
  | t + 1, A => if w t then 3 * slopeAt w t A / 2 else slopeAt w t A / 2

/-- Number of `true` bits below `t`. -/
def oddCount (w : ℕ → Bool) (t : ℕ) : ℕ := ((Finset.range t).filter (fun l => w l = true)).card

theorem armStep_cast (y : ℤ) : ((armStep y : ℤ) : ℝ) = halfStep (decide (y % 2 = 1)) y := by
  unfold armStep halfStep
  by_cases hy : y % 2 = 0
  · have h : (2 : ℤ) * (y / 2) = y := by omega
    have h' : (2 : ℝ) * ((y / 2 : ℤ) : ℝ) = (y : ℝ) := by exact_mod_cast h
    have hd : decide (y % 2 = 1) = false := decide_eq_false (by omega)
    rw [if_pos hy, hd]
    simp only [Bool.false_eq_true, if_false]
    linarith
  · have h : (2 : ℤ) * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
    have h' : (2 : ℝ) * (((3 * y + 1) / 2 : ℤ) : ℝ) = 3 * (y : ℝ) + 1 := by exact_mod_cast h
    have hd : decide (y % 2 = 1) = true := decide_eq_true (by omega)
    rw [if_neg hy, hd, if_pos rfl]
    linarith

/-- **The arm state along its parity bits** (Hart (13)): if `x = A + e` (e.g. `A = a z`,
`e = c`), then `T^t x = slope_t + e_t` with `slope_t = 3^{#odd} A / 2^t` (`slopeAt`) and
`e_t = errAt (armBits x) t e`, the error driven by the arm's own parity bits. -/
theorem armIter_eq (x : ℤ) (A e : ℝ) (hx : (x : ℝ) = A + e) :
    ∀ t : ℕ, ((armStep^[t] x : ℤ) : ℝ) = slopeAt (armBits x) t A + errAt (armBits x) t e
  | 0 => by simpa [slopeAt, errAt] using hx
  | t + 1 => by
    rw [Function.iterate_succ_apply', armStep_cast, armIter_eq x A e hx t]
    have hb : armBits x t = decide (armStep^[t] x % 2 = 1) := rfl
    simp only [slopeAt, errAt, ← hb]
    unfold halfStep
    split_ifs <;> ring

theorem slopeAt_eq (w : ℕ → Bool) (A : ℝ) :
    ∀ t : ℕ, slopeAt w t A = 3 ^ oddCount w t * A / 2 ^ t
  | 0 => by simp [slopeAt, oddCount]
  | t + 1 => by
    have hc : oddCount w (t + 1) = oddCount w t + (if w t = true then 1 else 0) := by
      unfold oddCount
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    simp only [slopeAt, slopeAt_eq w A t, hc]
    split_ifs with h <;> simp_all [pow_succ] <;> ring

theorem bitSum_eq_oddCount (w : ℕ → Bool) (t : ℕ) : bitSum w t = (oddCount w t : ℝ) := by
  unfold bitSum oddCount
  rw [Finset.sum_boole]

/-! ## Arm bits as a map on the binary digits of `z` -/

/-- The integer with binary digits `w 0, …, w (n-1)`. -/
noncomputable def num (w : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (if w i = true then (2 : ℤ) ^ i else 0)

/-- The binary digits of a natural number. -/
def natBits (z : ℕ) : ℕ → Bool := fun l => decide (z / 2 ^ l % 2 = 1)

/-- The parity bits of the arm `a z + c` as a function of the binary digits of `z`
(bit `l` only reads the digits below `l + 1`). -/
noncomputable def armSigma (a c : ℤ) (w : ℕ → Bool) : ℕ → Bool :=
  fun l => armBits (a * num w (l + 1) + c) l

theorem num_succ (w : ℕ → Bool) (n : ℕ) :
    num w (n + 1) = num w n + (if w n = true then (2 : ℤ) ^ n else 0) := by
  unfold num; rw [Finset.sum_range_succ]

theorem num_congr {w w' : ℕ → Bool} {n : ℕ} (h : ∀ l < n, w l = w' l) : num w n = num w' n := by
  unfold num
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem num_bounds (w : ℕ → Bool) : ∀ n : ℕ, 0 ≤ num w n ∧ num w n < 2 ^ n
  | 0 => by simp [num]
  | n + 1 => by
    obtain ⟨h0, h1⟩ := num_bounds w n
    have hp : (0 : ℤ) < 2 ^ n := by positivity
    rw [num_succ, pow_succ]
    split_ifs <;> constructor <;> linarith

theorem num_eq_imp (w w' : ℕ → Bool) : ∀ n : ℕ, num w n = num w' n → ∀ l < n, w l = w' l
  | 0, _, l, hl => absurd hl (Nat.not_lt_zero l)
  | n + 1, h, l, hl => by
    rw [num_succ, num_succ] at h
    obtain ⟨a0, a1⟩ := num_bounds w n
    obtain ⟨b0, b1⟩ := num_bounds w' n
    have key : w n = w' n ∧ num w n = num w' n := by
      cases hw : w n <;> cases hw' : w' n <;> simp only [hw, hw'] at h <;>
        simp only [Bool.false_eq_true, if_false, if_true] at h <;>
        first | exact ⟨rfl, by linarith⟩ | (exfalso; linarith)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
    · exact num_eq_imp w w' n key.2 l hl
    · rw [hl]; exact key.1

theorem num_sub_dvd (w : ℕ → Bool) (m : ℕ) : ∀ k : ℕ, (2 ^ m : ℤ) ∣ num w (m + k) - num w m
  | 0 => by simp
  | k + 1 => by
    rw [← Nat.add_assoc, num_succ]
    have ih := num_sub_dvd w m k
    have ht : (2 ^ m : ℤ) ∣ (if w (m + k) = true then (2 : ℤ) ^ (m + k) else 0) := by
      split_ifs
      · exact pow_dvd_pow 2 (Nat.le_add_right m k)
      · exact dvd_zero _
    have := dvd_add ih ht
    rwa [show num w (m + k) - num w m + (if w (m + k) = true then (2 : ℤ) ^ (m + k) else 0) =
      num w (m + k) + (if w (m + k) = true then (2 : ℤ) ^ (m + k) else 0) - num w m by ring] at this

theorem num_natBits (z : ℕ) : ∀ n : ℕ, num (natBits z) n = ((z % 2 ^ n : ℕ) : ℤ)
  | 0 => by simp [num, Nat.mod_one]
  | n + 1 => by
    rw [num_succ, num_natBits z n, Nat.mod_pow_succ]
    have h2 : z / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    unfold natBits
    by_cases hb : z / 2 ^ n % 2 = 1
    · simp only [hb, decide_true, if_true]; push_cast; ring
    · have hb0 : z / 2 ^ n % 2 = 0 := by omega
      simp only [hb, hb0, decide_false, Bool.false_eq_true, if_false]; push_cast; ring

/-- On the digits of an actual integer `z`, `armSigma` gives the parity bits of `a z + c`. -/
theorem armSigma_natBits (a c : ℤ) (z : ℕ) : armSigma a c (natBits z) = armBits (a * z + c) := by
  funext l
  unfold armSigma
  apply armBits_congr (l + 1) _ l (Nat.lt_succ_self l)
  rw [num_natBits]
  refine ⟨-(a * ((z / 2 ^ (l + 1) : ℕ) : ℤ)), ?_⟩
  have h := Nat.mod_add_div z (2 ^ (l + 1))
  have h' : ((z % 2 ^ (l + 1) : ℕ) : ℤ) + 2 ^ (l + 1) * ((z / 2 ^ (l + 1) : ℕ) : ℤ) = (z : ℤ) := by
    exact_mod_cast h
  rw [← h']; ring

/-- A map of bit strings that preserves and reflects agreement on every prefix. -/
def PrefixBij (σ : (ℕ → Bool) → ℕ → Bool) : Prop :=
  ∀ (N : ℕ) (w w' : ℕ → Bool), (∀ l < N, w l = w' l) ↔ (∀ l < N, σ w l = σ w' l)

/-- **Each arm's parity bits are a prefix-preserving bijection of the low bits of `z`** (odd
slope `a`): agreement of the first `N` digits of `z` is equivalent to agreement of the first `N`
parity bits of `a z + c`. -/
theorem armSigma_prefixBij {a : ℤ} (ha : Odd a) (c : ℤ) : PrefixBij (armSigma a c) := by
  intro N w w'
  constructor
  · intro h l hl
    unfold armSigma
    rw [num_congr (fun i hi => h i (by omega))]
  · intro h
    have hl : ∀ (v : ℕ → Bool) l, l < N → armSigma a c v l = armBits (a * num v N + c) l := by
      intro v l hl
      unfold armSigma
      apply armBits_congr (l + 1) _ l (Nat.lt_succ_self l)
      obtain ⟨k, hk⟩ : ∃ k, N = (l + 1) + k := ⟨N - (l + 1), by omega⟩
      obtain ⟨q, hq⟩ := num_sub_dvd v (l + 1) k
      rw [← hk] at hq
      exact ⟨-(a * q), by rw [show a * num v (l + 1) + c - (a * num v N + c) =
        -(a * (num v N - num v (l + 1))) by ring, hq]; ring⟩
    have hb : ∀ l < N, armBits (a * num w N + c) l = armBits (a * num w' N + c) l :=
      fun l hl' => by rw [← hl w l hl', ← hl w' l hl']; exact h l hl'
    have hd := dvd_of_armBits_eq N hb
    rw [show a * num w N + c - (a * num w' N + c) = a * (num w N - num w' N) by ring] at hd
    have hd' := dvd_of_odd_mul ha N hd
    obtain ⟨a0, a1⟩ := num_bounds w N
    obtain ⟨b0, b1⟩ := num_bounds w' N
    have hlt : |num w N - num w' N| < 2 ^ N := by rw [abs_lt]; constructor <;> linarith
    have := Int.eq_zero_of_abs_lt_dvd hd' hlt
    exact num_eq_imp w w' N (by linarith)


/-! ## Fair averages are invariant under prefix bijections -/

theorem join_bitsExt_prefix (a : ℕ) (w : ℕ → Bool) {m : ℕ} (q : Fin m → Bool) :
    ∀ l < a, join a w (bitsExt q) l = w l := fun l hl => join_lt w _ hl

/-- **Conditional transfer.** For a prefix bijection `σ` and `G` depending on the bits below
`a + m`, averaging `G ∘ σ` over the `m` bits after a fixed prefix `w` equals averaging `G` over
the `m` bits after the prefix `σ w`. -/
theorem avg_comp_join {σ : (ℕ → Bool) → ℕ → Bool} (hσ : PrefixBij σ) (a m : ℕ)
    {G : (ℕ → Bool) → ℝ} (hG : DepBelow (a + m) G) (w : ℕ → Bool) :
    avg m (fun v => G (σ (join a w v))) = avg m (fun v => G (join a (σ w) v)) := by
  unfold avg
  congr 1
  have hpre : ∀ (q : Fin m → Bool), ∀ l < a, σ (join a w (bitsExt q)) l = σ w l :=
    fun q => (hσ a _ w).mp (join_bitsExt_prefix a w q)
  let φ : (Fin m → Bool) → (Fin m → Bool) := fun q i => σ (join a w (bitsExt q)) (a + i)
  have hagree : ∀ q, ∀ l < a + m,
      σ (join a w (bitsExt q)) l = join a (σ w) (bitsExt (φ q)) l := by
    intro q l hl
    by_cases hla : l < a
    · rw [hpre q l hla, join_lt _ _ hla]
    · have hlm : l - a < m := by omega
      simp only [join, if_neg hla, bitsExt, dif_pos hlm, φ]
      congr 1; omega
  have hinj : Function.Injective φ := by
    intro q q' hqq
    have hs : ∀ l < a + m, σ (join a w (bitsExt q)) l = σ (join a w (bitsExt q')) l := by
      intro l hl
      rw [hagree q l hl, hagree q' l hl, hqq]
    have hj := (hσ (a + m) _ _).mpr hs
    funext i
    have := hj (a + i) (by omega)
    simp only [join, show ¬ (a + (i : ℕ) < a) by omega, if_false, Nat.add_sub_cancel_left,
      bitsExt, dif_pos i.isLt] at this
    exact this
  have hbij : Function.Bijective φ := Finite.injective_iff_bijective.mp hinj
  calc ∑ q : Fin m → Bool, G (σ (join a w (bitsExt q)))
      = ∑ q : Fin m → Bool, G (join a (σ w) (bitsExt (φ q))) :=
        Finset.sum_congr rfl fun q _ => hG _ _ (hagree q)
    _ = ∑ q : Fin m → Bool, G (join a (σ w) (bitsExt q)) :=
        hbij.sum_comp (fun q => G (join a (σ w) (bitsExt q)))

/-- Unconditional form: a prefix bijection preserves the fair average of any `G` depending on
the first `m` bits. -/
theorem avg_comp {σ : (ℕ → Bool) → ℕ → Bool} (hσ : PrefixBij σ) (m : ℕ)
    {G : (ℕ → Bool) → ℝ} (hG : DepBelow m G) :
    avg m (fun w => G (σ w)) = avg m G := by
  have h := avg_comp_join hσ 0 m (G := G) (by simpa using hG) (fun _ => false)
  simp only [join_zero] at h
  exact h

theorem dep_comp {σ : (ℕ → Bool) → ℕ → Bool} (hσ : PrefixBij σ) {t : ℕ}
    {G : (ℕ → Bool) → ℝ} (hG : DepBelow t G) : DepBelow t (fun w => G (σ w)) :=
  fun w w' hw => hG _ _ ((hσ t w w').mp hw)

/-- **(15) for one arm read through a prefix bijection**: `armV_cond` for `armV ∘ σ`. -/
theorem armV_comp_cond {σ : (ℕ → Bool) → ℕ → Bool} (hσ : PrefixBij σ) (h e₀ : ℝ) {a m : ℕ}
    (ha : 0 < a) (ham : 4 * a ≤ a + m) (w : ℕ → Bool) :
    avg m (fun v => armV h e₀ (a + m) (σ (join a w v))) ≤
      1 / (2 * (1 - rhoConst)) + 2 * Real.exp (1 / 8) * Real.sqrt (armV h e₀ a (σ w)) +
        rhoConst ^ m * armV h e₀ a (σ w) := by
  rw [avg_comp_join hσ a m (armV_dep h e₀ (a + m)) w]
  exact armV_cond h e₀ ha ham (σ w)

/-- **Two arms with their own parity bits** (Hart's `V_i = Σ_arms`, each arm read through its
own prefix bijection `σ₁`, `σ₂` of the low bits), at Hart's times `t_i = 32^i T₀`:
at most `2^N λ^n (E V₁ + E V₂)/M` bit strings of length `N ≥ t_n` fail the tests `0, …, n`;
the initial moments are the plain fair averages of each arm. -/
theorem two_arm_sigma_fail_card {σ₁ σ₂ : (ℕ → Bool) → ℕ → Bool} (hσ₁ : PrefixBij σ₁)
    (hσ₂ : PrefixBij σ₂) (h₁ e₁ h₂ e₂ : ℝ) {T₀ : ℕ} {lam M : ℝ} (hT₀ : 0 < T₀)
    (hlam : 0 < lam) (hθ : rhoConst ^ (31 * T₀) ≤ lam / 2) (hM1 : 1 ≤ M)
    (hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / lam) ^ 2 ≤ M)
    (n N : ℕ) (hN : 32 ^ n * T₀ ≤ N) :
    ((Finset.univ.filter (fun q : Fin N → Bool =>
        Fail M (fun i w => armV h₁ e₁ (32 ^ i * T₀) (σ₁ w) + armV h₂ e₂ (32 ^ i * T₀) (σ₂ w)) n
          (bitsExt q))).card : ℝ) ≤
      2 ^ N * (lam ^ n * (avg T₀ (armV h₁ e₁ T₀) + avg T₀ (armV h₂ e₂ T₀)) / M) := by
  set t : ℕ → ℕ := fun i => 32 ^ i * T₀ with htdef
  have ht4 : ∀ i, 4 * t i ≤ t (i + 1) := fun i => by
    simp only [htdef, pow_succ]; nlinarith [Nat.zero_le (32 ^ i * T₀)]
  have hmono : Monotone t := monotone_nat_of_le_succ fun i => by have := ht4 i; omega
  have hpos : ∀ i, 0 < t i := fun i => by simp only [htdef]; positivity
  have hdiff : ∀ i, 31 * T₀ ≤ t (i + 1) - t i := fun i => by
    have h1 : 1 ≤ 32 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have e : t (i + 1) = t i + 31 * (32 ^ i * T₀) := by simp only [htdef, pow_succ]; ring
    have h2 : 31 * T₀ ≤ 31 * (32 ^ i * T₀) := by nlinarith
    omega
  have hθi : ∀ i, rhoConst ^ (t (i + 1) - t i) ≤ lam / 2 := fun i =>
    (pow_le_pow_of_le_one rhoConst_pos.le rhoConst_lt_one.le (hdiff i)).trans hθ
  have hA : 0 ≤ 1 / (2 * (1 - rhoConst)) := by
    have := rhoConst_lt_one; apply div_nonneg zero_le_one; linarith
  have hcond : ∀ {σ : (ℕ → Bool) → ℕ → Bool}, PrefixBij σ → ∀ (hh ee : ℝ) i w,
      avg (t (i + 1) - t i) (fun v => armV hh ee (t (i + 1)) (σ (join (t i) w v))) ≤
      1 / (2 * (1 - rhoConst)) + 2 * Real.exp (1 / 8) * Real.sqrt (armV hh ee (t i) (σ w)) +
        rhoConst ^ (t (i + 1) - t i) * armV hh ee (t i) (σ w) := by
    intro σ hσ hh ee i w
    have e : t i + (t (i + 1) - t i) = t (i + 1) := by have := ht4 i; omega
    have hc := armV_comp_cond hσ hh ee (hpos i) (by rw [e]; exact ht4 i) w
    rw [e] at hc
    exact hc
  have := two_arm_fail_card (V₁ := fun i w => armV h₁ e₁ (t i) (σ₁ w))
    (V₂ := fun i w => armV h₂ e₂ (t i) (σ₂ w))
    (θ := fun i => rhoConst ^ (t (i + 1) - t i)) hmono hA (by positivity) hlam hθi hM1 hM
    (fun i w => armV_nonneg _ _ _ _) (fun i w => armV_nonneg _ _ _ _)
    (fun i => dep_comp hσ₁ (armV_dep _ _ _)) (fun i => dep_comp hσ₂ (armV_dep _ _ _))
    (hcond hσ₁ h₁ e₁) (hcond hσ₂ h₂ e₂) n N hN
  have ht0 : t 0 = T₀ := by simp [htdef]
  rw [avg_add, ht0, avg_comp hσ₁ T₀ (armV_dep h₁ e₁ T₀), avg_comp hσ₂ T₀ (armV_dep h₂ e₂ T₀)]
    at this
  simpa [htdef] using this


/-! ## The initial moment `E V_0` at `T₀ = C₀ (1+B)^2` -/

/-- **Initial moment of one arm**: `E armV(h, e, T) ≤ 2e^{1/8} exp(|h|/√T) + ϑ^T √|e| + 1/(2(1-ϑ))`. -/
theorem avg_armV_le (h e : ℝ) (T : ℕ) :
    avg T (armV h e T) ≤ 2 * Real.exp (1 / 8) * Real.exp (|h| / Real.sqrt T) +
      rhoConst ^ T * Real.sqrt |e| + 1 / (2 * (1 - rhoConst)) := by
  unfold armV
  rw [avg_add]
  have hsT : 0 ≤ Real.sqrt (T : ℝ) := Real.sqrt_nonneg _
  have hpt : ∀ w, Real.exp (|h + bitSum w T - (T : ℝ) / 2| / Real.sqrt T) ≤
      Real.exp (|h| / Real.sqrt T) *
        Real.exp ((1 / Real.sqrt T) * |bitSum w T - (T : ℝ) / 2|) := by
    intro w
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc |h + bitSum w T - (T : ℝ) / 2| / Real.sqrt T
        = |h + (bitSum w T - (T : ℝ) / 2)| / Real.sqrt T := by ring_nf
      _ ≤ (|h| + |bitSum w T - (T : ℝ) / 2|) / Real.sqrt T :=
          div_le_div_of_nonneg_right (abs_add_le _ _) hsT
      _ = _ := by ring
  have hc : (T : ℝ) * (1 / Real.sqrt T) ^ 2 ≤ 1 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0]
    · have hT : (0 : ℝ) < T := by exact_mod_cast h0
      rw [div_pow, Real.sq_sqrt hT.le, one_pow, mul_one_div, div_self hT.ne']
  have h1 : avg T (fun w => Real.exp (|h + bitSum w T - (T : ℝ) / 2| / Real.sqrt T)) ≤
      2 * Real.exp (1 / 8) * Real.exp (|h| / Real.sqrt T) := by
    calc _ ≤ _ := avg_mono hpt
      _ = Real.exp (|h| / Real.sqrt T) *
          avg T (fun w => Real.exp ((1 / Real.sqrt T) * |bitSum w T - (T : ℝ) / 2|)) :=
          avg_mul_left _ _ _
      _ ≤ Real.exp (|h| / Real.sqrt T) * (2 * Real.exp (1 / 8)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          refine (avg_exp_abs_centred_le T _).trans ?_
          have : Real.exp ((T : ℝ) * (1 / Real.sqrt T) ^ 2 / 8) ≤ Real.exp (1 / 8) :=
            Real.exp_le_exp.mpr (by linarith)
          linarith
      _ = _ := by ring
  have h2 := sqrt_err_cond 0 T (fun _ => false) e
  simp only [join_zero, Nat.zero_add] at h2
  have he0 : errAt (fun _ => false) 0 e = e := rfl
  rw [he0] at h2
  linarith

/-- The absolute constant bounding each arm's initial moment. -/
noncomputable def EV0Const : ℝ := 2 * Real.exp (1 / 8) * Real.exp 1 + 1 + 1 / (2 * (1 - rhoConst))

/-- A threshold `C₀ ≥ 1` with `ϑ^{C₀} ≤ 1/2` and `ϑ^{C₀} ≤ λ/2` exists for every `λ > 0`. -/
theorem exists_C₀ {lam : ℝ} (hlam : 0 < lam) :
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ rhoConst ^ C₀ ≤ 1 / 2 ∧ rhoConst ^ C₀ ≤ lam / 2 := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < min (1 / 2) (lam / 2) by positivity)
    rhoConst_lt_one
  refine ⟨k + 1, by omega, ?_, ?_⟩
  · have := (pow_le_pow_of_le_one rhoConst_pos.le rhoConst_lt_one.le (Nat.le_succ k)).trans hk.le
    exact this.trans (min_le_left _ _)
  · have := (pow_le_pow_of_le_one rhoConst_pos.le rhoConst_lt_one.le (Nat.le_succ k)).trans hk.le
    exact this.trans (min_le_right _ _)

/-- **`E V_0 ≤ C` at `T₀ ≥ C₀ (1+B)^2`** (Hart §4; n-4f83b66f7d: `h/√T₀` bounded and
`ϑ^{T₀} 2^{B/2}` bounded): for initial grade `|h| ≤ B` and initial error `|e| ≤ 2^B`,
each arm's initial moment is at most the absolute constant `EV0Const`. -/
theorem avg_armV_le_const (h e : ℝ) {B C₀ T : ℕ} (hC₀ : 1 ≤ C₀) (hρ : rhoConst ^ C₀ ≤ 1 / 2)
    (hT : C₀ * (1 + B) ^ 2 ≤ T) (hh : |h| ≤ B) (he : |e| ≤ 2 ^ B) :
    avg T (armV h e T) ≤ EV0Const := by
  refine (avg_armV_le h e T).trans ?_
  unfold EV0Const
  have hB1 : (1 + B) ≤ T := by nlinarith
  have hT1 : ((1 + B : ℕ) : ℝ) ≤ Real.sqrt T := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : (1 + B) ^ 2 ≤ T := by nlinarith
    exact_mod_cast this
  have hTpos : 0 < Real.sqrt (T : ℝ) := lt_of_lt_of_le (by positivity) hT1
  have hq : |h| / Real.sqrt T ≤ 1 := by
    rw [div_le_one hTpos]; push_cast at hT1; linarith
  have hexp : Real.exp (|h| / Real.sqrt T) ≤ Real.exp 1 := Real.exp_le_exp.mpr hq
  have hρT : rhoConst ^ T ≤ (1 / 2) ^ (1 + B) := by
    have h1 : C₀ * (1 + B) ≤ T := by nlinarith
    calc rhoConst ^ T ≤ rhoConst ^ (C₀ * (1 + B)) :=
          pow_le_pow_of_le_one rhoConst_pos.le rhoConst_lt_one.le h1
      _ = (rhoConst ^ C₀) ^ (1 + B) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (1 + B) := pow_le_pow_left₀ (pow_nonneg rhoConst_pos.le _) hρ _
  have hse : Real.sqrt |e| ≤ 2 ^ B := by
    have h2B : (1 : ℝ) ≤ 2 ^ B := one_le_pow₀ (by norm_num)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hprod : rhoConst ^ T * Real.sqrt |e| ≤ 1 := by
    have e2 : ((1 : ℝ) / 2) ^ (1 + B) * 2 ^ B = 1 / 2 := by
      rw [pow_add, pow_one, mul_assoc, ← mul_pow]; norm_num
    calc rhoConst ^ T * Real.sqrt |e| ≤ (1 / 2) ^ (1 + B) * 2 ^ B :=
          mul_le_mul hρT hse (Real.sqrt_nonneg _) (by positivity)
      _ ≤ 1 := by rw [e2]; norm_num
  have : 2 * Real.exp (1 / 8) * Real.exp (|h| / Real.sqrt T) ≤
      2 * Real.exp (1 / 8) * Real.exp 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
  linarith

/-! ## From bit strings to the integer sample `z ∈ [lo, lo + L)` -/

/-- At most `L/m + 2` integers of `[lo, lo + L)` lie in one residue class mod `m`. -/
theorem card_Ico_mod_le (lo L m r : ℕ) (hm : 0 < m) :
    ((Finset.Ico lo (lo + L)).filter (fun z => z % m = r)).card ≤ L / m + 2 := by
  have hinj : Set.InjOn (fun z => z / m) ↑((Finset.Ico lo (lo + L)).filter (fun z => z % m = r)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    have e1 := Nat.div_add_mod x m
    have e2 := Nat.div_add_mod y m
    simp only at hxy
    rw [hxy, hx.2] at e1
    rw [hy.2] at e2
    omega
  have hmaps : ∀ z ∈ (Finset.Ico lo (lo + L)).filter (fun z => z % m = r),
      z / m ∈ Finset.Icc (lo / m) ((lo + L) / m) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_Ico] at hz
    simp only [Finset.mem_Icc]
    exact ⟨Nat.div_le_div_right hz.1.1, Nat.div_le_div_right hz.1.2.le⟩
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Nat.card_Icc] at this
  have hadd := Nat.add_div hm (a := lo) (b := L)
  generalize ((Finset.Ico lo (lo + L)).filter (fun z => z % m = r)).card = K at this ⊢
  generalize (lo + L) / m = A at this hadd
  generalize lo / m = B at this hadd
  generalize L / m = C at this hadd ⊢
  split_ifs at hadd <;> omega

/-- **Integer sample to bit strings, incomplete periods discarded**: for a property `P` of the
digits of `z` that only reads the first `N` digits, the number of `z ∈ [lo, lo + L)` with `P`
is at most `(L / 2^N + 2)` times the number of length-`N` bit strings with `P`. -/
theorem card_sample_le (lo L N : ℕ) (P : (ℕ → Bool) → Prop)
    (hP : ∀ w w', (∀ l < N, w l = w' l) → (P w ↔ P w')) :
    (((Finset.Ico lo (lo + L)).filter (fun z => P (natBits z))).card : ℝ) ≤
      ((L : ℝ) / 2 ^ N + 2) *
        ((Finset.univ.filter (fun q : Fin N → Bool => P (bitsExt q))).card : ℝ) := by
  set trunc : ℕ → (Fin N → Bool) := fun z i => natBits z i with htr
  have hagree : ∀ z, ∀ l < N, natBits z l = bitsExt (trunc z) l := by
    intro z l hl; simp [htr, bitsExt, hl]
  have hmaps : ∀ z ∈ (Finset.Ico lo (lo + L)).filter (fun z => P (natBits z)),
      trunc z ∈ Finset.univ.filter (fun q : Fin N → Bool => P (bitsExt q)) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact (hP _ _ (hagree z)).mp hz.2
  have hfib : ∀ q ∈ Finset.univ.filter (fun q : Fin N → Bool => P (bitsExt q)),
      (((Finset.Ico lo (lo + L)).filter (fun z => P (natBits z))).filter
        (fun z => trunc z = q)).card ≤ L / 2 ^ N + 2 := by
    intro q _
    refine le_trans (Finset.card_le_card ?_)
      (card_Ico_mod_le lo L (2 ^ N) ((num (bitsExt q) N).toNat) (by positivity))
    intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1.1, ?_⟩
    have h1 : num (natBits z) N = num (bitsExt q) N := by
      rw [← hz.2]; exact num_congr (hagree z)
    rw [num_natBits] at h1
    rw [← h1, Int.toNat_natCast]
  have hc := Finset.card_le_mul_card_image_of_maps_to hmaps _ hfib
  have hdiv : ((L / 2 ^ N : ℕ) : ℝ) ≤ (L : ℝ) / 2 ^ N := by
    have := Nat.cast_div_le (α := ℝ) (m := L) (n := 2 ^ N)
    push_cast at this; exact this
  calc (((Finset.Ico lo (lo + L)).filter (fun z => P (natBits z))).card : ℝ)
      ≤ ((L / 2 ^ N + 2 : ℕ) : ℝ) *
          ((Finset.univ.filter (fun q : Fin N → Bool => P (bitsExt q))).card : ℝ) := by
        exact_mod_cast hc
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        push_cast; linarith


/-- The failure event of the tests `0, …, n` for the two arms `a₁ z + c₁`, `a₂ z + c₂` of a
leaf (Hart (13)) at the integer `z`, at times `t_l = 32^l T₀`: every potential
`V_l = armV(h₁, c₁, t_l) + armV(h₂, c₂, t_l)` along the arms' own parity bits exceeds `M`. -/
def SampleFail (a₁ c₁ a₂ c₂ : ℤ) (h₁ h₂ : ℝ) (T₀ : ℕ) (M : ℝ) (n z : ℕ) : Prop :=
  ∀ l ≤ n, M < armV h₁ c₁ (32 ^ l * T₀) (armBits (a₁ * z + c₁)) +
    armV h₂ c₂ (32 ^ l * T₀) (armBits (a₂ * z + c₂))

/-- **Hart's good-test tail on the integer sample** (Part II §4 / Part III §7, L5(b) of
backlog #501). Two arms `a₁ z + c₁`, `a₂ z + c₂` with odd slopes (the leaf forms (13)),
initial grades `|hₖ| ≤ B`, offsets `|cₖ| ≤ 2^B`, `T₀ ≥ C₀ (1+B)^2` with `ϑ^{C₀} ≤ 1/2`,
`ϑ^{31 T₀} ≤ λ/2` and `M` above the absolute threshold of (15). For any `N ≥ 32^n T₀` and any
window `[lo, lo + L)` of integers, the number of `z` failing all tests `0, …, n` is at most
`(L + 2·2^N) λ^n (2 EV0Const) / M`. With `2^N ≤ L` this is `p_n ≤ C λ^n` (`λ = 32^{-(p+3)}`). -/
theorem sample_fail_card {a₁ a₂ : ℤ} (ha₁ : Odd a₁) (ha₂ : Odd a₂) (c₁ c₂ : ℤ) (h₁ h₂ : ℝ)
    {B C₀ T₀ : ℕ} {lam M : ℝ} (hC₀ : 1 ≤ C₀) (hρ : rhoConst ^ C₀ ≤ 1 / 2)
    (hT₀ : C₀ * (1 + B) ^ 2 ≤ T₀) (hh₁ : |h₁| ≤ B) (hh₂ : |h₂| ≤ B)
    (hc₁ : |(c₁ : ℝ)| ≤ 2 ^ B) (hc₂ : |(c₂ : ℝ)| ≤ 2 ^ B)
    (hlam : 0 < lam) (hθ : rhoConst ^ (31 * T₀) ≤ lam / 2) (hM1 : 1 ≤ M)
    (hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / lam) ^ 2 ≤ M)
    (n N : ℕ) (hN : 32 ^ n * T₀ ≤ N) (lo L : ℕ) :
    (((Finset.Ico lo (lo + L)).filter
        (fun z => SampleFail a₁ c₁ a₂ c₂ h₁ h₂ T₀ M n z)).card : ℝ) ≤
      ((L : ℝ) + 2 * 2 ^ N) * (lam ^ n * (2 * EV0Const) / M) := by
  have hT0pos : 0 < T₀ := by
    have : 1 ≤ (1 + B) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  set σ₁ := armSigma a₁ c₁
  set σ₂ := armSigma a₂ c₂
  have hσ₁ : PrefixBij σ₁ := armSigma_prefixBij ha₁ c₁
  have hσ₂ : PrefixBij σ₂ := armSigma_prefixBij ha₂ c₂
  set V : ℕ → (ℕ → Bool) → ℝ :=
    fun i w => armV h₁ c₁ (32 ^ i * T₀) (σ₁ w) + armV h₂ c₂ (32 ^ i * T₀) (σ₂ w) with hV
  have hiff : ∀ z, SampleFail a₁ c₁ a₂ c₂ h₁ h₂ T₀ M n z ↔ Fail M V n (natBits z) := by
    intro z
    simp only [SampleFail, Fail, hV, σ₁, σ₂, armSigma_natBits]
  have hfilt : (Finset.Ico lo (lo + L)).filter (fun z => SampleFail a₁ c₁ a₂ c₂ h₁ h₂ T₀ M n z) =
      (Finset.Ico lo (lo + L)).filter (fun z => Fail M V n (natBits z)) :=
    Finset.filter_congr fun z _ => hiff z
  have hP : ∀ w w', (∀ l < N, w l = w' l) → (Fail M V n w ↔ Fail M V n w') := by
    intro w w' hw
    have hmono : ∀ l ≤ n, 32 ^ l * T₀ ≤ N := fun l hl =>
      le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hl)) hN
    have heq : ∀ l ≤ n, V l w = V l w' := by
      intro l hl
      have hw' : ∀ i < 32 ^ l * T₀, w i = w' i := fun i hi => hw i (by have := hmono l hl; omega)
      simp only [hV]
      have e1 : armV h₁ c₁ (32 ^ l * T₀) (σ₁ w) = armV h₁ c₁ (32 ^ l * T₀) (σ₁ w') :=
        dep_comp hσ₁ (armV_dep h₁ c₁ _) w w' hw'
      have e2 : armV h₂ c₂ (32 ^ l * T₀) (σ₂ w) = armV h₂ c₂ (32 ^ l * T₀) (σ₂ w') :=
        dep_comp hσ₂ (armV_dep h₂ c₂ _) w w' hw'
      rw [e1, e2]
    unfold Fail
    exact ⟨fun h l hl => heq l hl ▸ h l hl, fun h l hl => (heq l hl).symm ▸ h l hl⟩
  have h1 := card_sample_le lo L N (Fail M V n) hP
  have h2 := two_arm_sigma_fail_card hσ₁ hσ₂ h₁ c₁ h₂ c₂ hT0pos hlam hθ hM1 hM n N hN
  have hE : avg T₀ (armV h₁ c₁ T₀) + avg T₀ (armV h₂ c₂ T₀) ≤ 2 * EV0Const := by
    have := avg_armV_le_const h₁ c₁ hC₀ hρ hT₀ hh₁ hc₁
    have := avg_armV_le_const h₂ c₂ hC₀ hρ hT₀ hh₂ hc₂
    linarith
  have hM0 : 0 < M := by linarith
  have hlamn : 0 ≤ lam ^ n := pow_nonneg hlam.le n
  have h3 : lam ^ n * (avg T₀ (armV h₁ c₁ T₀) + avg T₀ (armV h₂ c₂ T₀)) / M ≤
      lam ^ n * (2 * EV0Const) / M :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE hlamn) hM0.le
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hfac : (0 : ℝ) ≤ (L : ℝ) / 2 ^ N + 2 := by positivity
  rw [hfilt]
  calc _ ≤ ((L : ℝ) / 2 ^ N + 2) *
        ((Finset.univ.filter (fun q : Fin N → Bool => Fail M V n (bitsExt q))).card : ℝ) := h1
    _ ≤ ((L : ℝ) / 2 ^ N + 2) * (2 ^ N * (lam ^ n * (2 * EV0Const) / M)) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 h2N.le)) hfac
    _ = ((L : ℝ) + 2 * 2 ^ N) * (lam ^ n * (2 * EV0Const) / M) := by
        field_simp

/-- The window form `p_n ≤ C λ^n`: when the window is at least one full period (`2^N ≤ L`),
the failing proportion of `[lo, lo + L)` is at most `3 λ^n (2 EV0Const) / M`. -/
theorem sample_fail_card_of_le {a₁ a₂ : ℤ} (ha₁ : Odd a₁) (ha₂ : Odd a₂) (c₁ c₂ : ℤ) (h₁ h₂ : ℝ)
    {B C₀ T₀ : ℕ} {lam M : ℝ} (hC₀ : 1 ≤ C₀) (hρ : rhoConst ^ C₀ ≤ 1 / 2)
    (hT₀ : C₀ * (1 + B) ^ 2 ≤ T₀) (hh₁ : |h₁| ≤ B) (hh₂ : |h₂| ≤ B)
    (hc₁ : |(c₁ : ℝ)| ≤ 2 ^ B) (hc₂ : |(c₂ : ℝ)| ≤ 2 ^ B)
    (hlam : 0 < lam) (hθ : rhoConst ^ (31 * T₀) ≤ lam / 2) (hM1 : 1 ≤ M)
    (hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / lam) ^ 2 ≤ M)
    (n N : ℕ) (hN : 32 ^ n * T₀ ≤ N) (lo L : ℕ) (hL : (2 : ℝ) ^ N ≤ L) :
    (((Finset.Ico lo (lo + L)).filter
        (fun z => SampleFail a₁ c₁ a₂ c₂ h₁ h₂ T₀ M n z)).card : ℝ) ≤
      3 * L * (lam ^ n * (2 * EV0Const) / M) := by
  have h := sample_fail_card ha₁ ha₂ c₁ c₂ h₁ h₂ hC₀ hρ hT₀ hh₁ hh₂ hc₁ hc₂ hlam hθ hM1 hM n N hN
    lo L
  have hE : 0 ≤ EV0Const := by
    unfold EV0Const
    have := rhoConst_lt_one
    have : 0 ≤ 1 / (2 * (1 - rhoConst)) := div_nonneg zero_le_one (by linarith)
    positivity
  have hq : 0 ≤ lam ^ n * (2 * EV0Const) / M :=
    div_nonneg (mul_nonneg (pow_nonneg hlam.le n) (by linarith)) (by linarith)
  calc _ ≤ _ := h
    _ ≤ 3 * L * (lam ^ n * (2 * EV0Const) / M) := by nlinarith

/-- The leaf arms of `LeafSteeringGuarantee` (`ArmState.eval₀/eval₁`, slope `w^J 3^e` with `w`
odd) have odd slope, so `sample_fail_card` applies to them. -/
theorem odd_leaf_slope {w : ℕ} (hw : w % 2 = 1) (J e : ℕ) : Odd ((w ^ J * 3 ^ e : ℕ) : ℤ) := by
  have hw' : Odd w := Nat.odd_iff.mpr hw
  have : Odd (w ^ J * 3 ^ e) := (hw'.pow).mul (by decide : Odd 3).pow
  exact_mod_cast this.natCast


end CollatzConjecture.AffineCriterion.HartTransfer.Sample

#print axioms CollatzConjecture.AffineCriterion.HartTransfer.Sample.sample_fail_card
#print axioms CollatzConjecture.AffineCriterion.HartTransfer.Sample.armBits_bijective
