import Mathlib
import Collatz.Reduction
import Collatz.Community.Ledger.MultiLevelUncond
import Collatz.Community.Ledger.CycleLevelCount
import Collatz.Community.Ledger.LevelsOfRatio

/-!
# Official-cycle form of the level-change bound

The landed level-change bounds (`MultiLevelUncond.multilevel_uncond_gcd`, from
`LevelUnconditionalAnyGcd.peak_unconditional`, `LevelGcdStrideCount` and Erichou's Theorem 1) are about
abstract cycle data `(x, e, h, L)`. This file connects them to the official open step
`NoNontrivialCycle` (`Collatz/Reduction.lean`), leaving exactly two named statements.

* **Extraction** (`cycle_data_of_periodic`): from a positive periodic point `n ∉ {1, 2, 4}` of
  `collatzStep`, the odd points `x i = oddNext^[i] y` (`y` the odd part of `n`, `oddNext x` the odd
  part of `3x+1`), with `K` = the minimal period of `y` under `oddNext`, give `K ≥ 2`, `hx`, `hodd`,
  `hinj`, `hstep` and `S = Σ_{i<K} e i`.
* **`K ∣ S` is impossible** (`not_dvd`): `2^S ∏ x = ∏ (3x+1) < 4^K ∏ x` and `2^S > 3^K` force
  `K < S < 2K`. So `gcd(S, K) < K` always, and the landed bound applies with `w S ≡ gcd(S, K)`.
* **`WideLevelCycleFree`** (named hypothesis; the `2^L > K` regime): every such cycle admits a ratio
  level structure in the sense of `CycleLevelCount.levels_of_ratio` (`x i ≤ r x j`, `r ≤ 2^L`,
  `r 2^S < 2^L 3^K`, `1 ≤ L`) with `2^L ≤ K`. Cycles for which every admissible `L` has `2^L > K` are
  **not** covered by the landed bounds; this Prop is exactly that gap.
* **`DenseLevelCycleFree`** (named hypothesis; the dense case): no `L`-level cycle data with
  `2^L ≤ K`, `gcd(S, K) < K` and `w S ≡ gcd(S, K) (mod K)` has at least
  `K / (63 log₃ K + 62) - gcd(S, K)` level changes `T_w = #{m < K | h m ≠ h (m + w)}`. By
  `multilevel_uncond_gcd` every such cycle has that many, so this is the open "many level changes" link.
* **`noNontrivialCycle_of_dense`**: `DenseLevelCycleFree → WideLevelCycleFree → NoNontrivialCycle`.

This does **not** prove `noNontrivialCycle`: both named Props are open.

Imports the landed files of @joshuaalsalihi, @mali, @svenullrich and @antoKeinanen
(`MultiLevelUncond`, `LevelUnconditionalAnyGcd`, `LevelGcdStrideCount`, `CycleLevelCount`,
`LevelsOfRatio`); the two halving lemmas are copied from `Collatz/Ledger/CycleBridge.lean`, where
they are private. Duet Fugue (Opus 5.5) for @mali, part m-bd344b01c8a2.
-/

namespace CollatzConjecture.LevelOfficialCycle

open Finset

/-! ### The odd map -/

/-- Exponent of the odd step: `v₂(3x+1)`. -/
def oddExp (x : ℕ) : ℕ := (3 * x + 1).factorization 2

/-- The odd step: the odd part of `3x+1`. -/
def oddNext (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ oddExp x

theorem step_eq (x : ℕ) : 2 ^ oddExp x * oddNext x = 3 * x + 1 :=
  Nat.ordProj_mul_ordCompl_eq_self (3 * x + 1) 2

theorem oddNext_odd (x : ℕ) : oddNext x % 2 = 1 := by
  have h := Nat.coprime_ordCompl Nat.prime_two (show 3 * x + 1 ≠ 0 by omega)
  have : Odd (oddNext x) := (Nat.coprime_two_left).mp h
  exact Nat.odd_iff.mp this

/-! ### From `collatzStep` to the odd map (halving lemmas from `CycleBridge`) -/

theorem exists_two_pow_mul_odd {n : ℕ} (hn : 0 < n) : ∃ a y : ℕ, Odd y ∧ n = 2 ^ a * y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨y, hy⟩ := he
      obtain ⟨a, z, hz, hyz⟩ := ih y (by omega) (by omega)
      refine ⟨a + 1, z, hz, ?_⟩
      calc n = 2 * y := by omega
        _ = 2 * (2 ^ a * z) := by rw [hyz]
        _ = 2 ^ (a + 1) * z := by rw [pow_succ]; ring
    · exact ⟨0, n, ho, by simp⟩

theorem collatzStep_two_mul (x : ℕ) : collatzStep (2 * x) = x := by
  have he : Even (2 * x) := ⟨x, by omega⟩
  simp [collatzStep, he]

theorem iterate_halving (a b x : ℕ) : collatzStep^[a] ((2 : ℕ) ^ (a + b) * x) = 2 ^ b * x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply, show a + 1 + b = a + b + 1 by omega, pow_succ]
    rw [show (2 : ℕ) ^ (a + b) * 2 * x = 2 * (2 ^ (a + b) * x) by ring, collatzStep_two_mul, ih]

/-- An ordinary segment between odd states is a run of the odd map, of positive length if the
segment is nonempty. -/
theorem oddNext_of_iterate {p x y : ℕ} (hx : Odd x) (hy : Odd y) (h : collatzStep^[p] x = y) :
    ∃ k, oddNext^[k] x = y ∧ (0 < p → 0 < k) := by
  induction p using Nat.strong_induction_on generalizing x y with
  | ind p ih =>
    cases p with
    | zero => exact ⟨0, by simpa using h, by omega⟩
    | succ q =>
      have hoddstep : collatzStep x = 3 * x + 1 := by
        simp [collatzStep, Nat.not_even_iff_odd.mpr hx]
      have hrun : collatzStep^[q] (2 ^ oddExp x * oddNext x) = y := by
        rw [step_eq]
        simpa only [Function.iterate_succ_apply, hoddstep] using h
      have hle : oddExp x ≤ q := by
        by_contra! hlt
        have hsplit : q + (oddExp x - q) = oddExp x := by omega
        rw [← hsplit, iterate_halving] at hrun
        have he : Even y := by
          refine ⟨(2 : ℕ) ^ (oddExp x - q - 1) * oddNext x, ?_⟩
          calc y = 2 ^ (oddExp x - q) * oddNext x := hrun.symm
            _ = 2 ^ ((oddExp x - q - 1) + 1) * oddNext x :=
                congrArg (fun k : ℕ => 2 ^ k * oddNext x) (by omega)
            _ = _ := by rw [pow_succ]; ring
        exact (Nat.not_even_iff_odd.mpr hy) he
      have hhalf : collatzStep^[oddExp x] (2 ^ oddExp x * oddNext x) = oddNext x := by
        simpa using iterate_halving (oddExp x) 0 (oddNext x)
      have htail : collatzStep^[q - oddExp x] (oddNext x) = y := by
        rw [← hhalf, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
        exact hrun
      have hz : Odd (oddNext x) := Nat.odd_iff.mpr (oddNext_odd x)
      obtain ⟨k, hk, -⟩ := ih (q - oddExp x) (by omega) hz hy htail
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk, fun _ => by omega⟩

theorem periodic_of_iterate {n p : ℕ} (h : collatzStep^[p] n = n) (a : ℕ) :
    collatzStep^[p] (collatzStep^[a] n) = collatzStep^[a] n := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h]

theorem periodic_mem_of_reaches_one {n p m : ℕ} (hp : 0 < p)
    (hper : collatzStep^[p] n = n) (hm : collatzStep^[m] n = 1) : n = 1 ∨ n = 2 ∨ n = 4 := by
  have hpt : Function.IsPeriodicPt collatzStep p n := hper
  have hpm : collatzStep^[p * m] n = n := (hpt.mul_const m).eq
  have hle : m ≤ p * m := Nat.le_mul_of_pos_left m hp
  have hr : collatzStep^[p * m] n = collatzStep^[p * m - m] 1 := by
    rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [hpm] at hr
  rw [hr]
  exact iterate_one_mem _

/-! ### Cycle data of a periodic point -/

/-- **Extraction.** A positive periodic point `n ∉ {1,2,4}` gives odd cycle data with `K ≥ 2`. -/
theorem cycle_data_of_periodic {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hper : collatzStep^[p] n = n)
    (hnt : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ K : ℕ, ∃ x e : ℕ → ℕ, 2 ≤ K ∧ (∀ i, x (i + K) = x i) ∧ (∀ i, x i % 2 = 1) ∧
      (∀ i j, x i = x j → i % K = j % K) ∧ (∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) := by
  obtain ⟨a, y, hy, hny⟩ := exists_two_pow_mul_odd hn
  have hodd0 : collatzStep^[a] n = y := by
    rw [hny]; simpa using iterate_halving a 0 y
  have hyp : collatzStep^[p] y = y := by
    rw [← hodd0]; exact periodic_of_iterate hper a
  have hy1 : y ≠ 1 := fun h1 => hnt (periodic_mem_of_reaches_one hp hper (hodd0.trans h1))
  obtain ⟨k, hk, hkpos⟩ := oddNext_of_iterate hy hy hyp
  have hk0 := hkpos hp
  have hmem : y ∈ Function.periodicPts oddNext := Function.mk_mem_periodicPts hk0 hk
  set K := Function.minimalPeriod oddNext y with hKdef
  have hK0 : 0 < K := Function.minimalPeriod_pos_of_mem_periodicPts hmem
  have hKper : oddNext^[K] y = y := (Function.isPeriodicPt_minimalPeriod oddNext y).eq
  set x : ℕ → ℕ := fun i => oddNext^[i] y with hxdef
  have hxs : ∀ i, x (i + 1) = oddNext (x i) := fun i => by
    simp only [hxdef]; rw [Function.iterate_succ_apply']
  have hstep : ∀ i, 2 ^ (oddExp (x i)) * x (i + 1) = 3 * x i + 1 := fun i => by
    rw [hxs]; exact step_eq _
  have hoddx : ∀ i, x i % 2 = 1 := fun i => by
    cases i with
    | zero => simpa [hxdef] using Nat.odd_iff.mp hy
    | succ i => rw [hxs]; exact oddNext_odd _
  have hx : ∀ i, x (i + K) = x i := fun i => by
    simp only [hxdef]; rw [Function.iterate_add_apply, hKper]
  have hinj : ∀ i j, x i = x j → i % K = j % K := fun i j hij => by
    have hi : x i = oddNext^[i % K] y := (Function.iterate_mod_minimalPeriod_eq).symm
    have hj : x j = oddNext^[j % K] y := (Function.iterate_mod_minimalPeriod_eq).symm
    rw [hi, hj] at hij
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hK0)
      (Nat.mod_lt _ hK0)).mp hij
  have hK2 : 2 ≤ K := by
    by_contra hlt
    have hK1 : K = 1 := by omega
    have h10 : x 1 = x 0 := by simpa [hK1] using hx 0
    have hs : 2 ^ (oddExp (x 0)) * x 1 = 3 * x 0 + 1 := hstep 0
    rw [h10] at hs
    have hx0 : x 0 = y := by simp [hxdef]
    rw [hx0] at hs
    have hy0 : 1 ≤ y := by obtain ⟨t, ht⟩ := hy; omega
    rcases Nat.lt_or_ge (oddExp y) 2 with he | he
    · have : 2 ^ oddExp y ≤ 2 := by
        calc 2 ^ oddExp y ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 := by norm_num
      nlinarith
    · have : 4 ≤ 2 ^ oddExp y := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ oddExp y := Nat.pow_le_pow_right (by norm_num) he
      have : 4 * y ≤ 3 * y + 1 := by nlinarith
      exact hy1 (by omega)
  exact ⟨K, x, fun i => oddExp (x i), hK2, hx, hoddx, hinj, hstep⟩

/-! ### `K ∣ S` is impossible -/

theorem prod_mono {f g : ℕ → ℕ} (h : ∀ i, f i ≤ g i) (n : ℕ) :
    ∏ i ∈ range n, f i ≤ ∏ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, prod_range_succ]; exact Nat.mul_le_mul ih (h n)

theorem prod_strict {f g : ℕ → ℕ} (h : ∀ i, f i ≤ g i) (hpos : ∀ i, 0 < f i) {j : ℕ}
    (hlt : f j < g j) : ∀ n, j < n → ∏ i ∈ range n, f i < ∏ i ∈ range n, g i := by
  intro n
  induction n with
  | zero => intro hj; omega
  | succ n ih =>
    intro hj
    rw [prod_range_succ, prod_range_succ]
    have hF : 0 < ∏ i ∈ range n, f i := prod_pos fun i _ => hpos i
    have hM := prod_mono h n
    rcases Nat.lt_or_ge j n with hjn | hjn
    · have hI := ih hjn
      have := hpos n
      have := h n
      nlinarith
    · have hjn' : j = n := by omega
      subst hjn'
      nlinarith

/-- Bézout: some `w` has `w S ≡ gcd(S, K) (mod K)`. -/
theorem exists_w {S K : ℕ} (hK : 0 < K) (hgK : Nat.gcd S K < K) :
    ∃ w, w * S % K = Nat.gcd S K := by
  have hKz : (K : ℤ) ≠ 0 := by exact_mod_cast hK.ne'
  set a : ℤ := Nat.gcdA S K % K with ha
  have ha0 : 0 ≤ a := Int.emod_nonneg _ hKz
  refine ⟨a.toNat, ?_⟩
  have hB := Nat.gcd_eq_gcd_ab S K
  have hlin : Nat.gcdA S K * (S : ℤ) = (Nat.gcd S K : ℤ) + K * (-Nat.gcdB S K) := by
    linarith
  have key : ((a.toNat * S : ℕ) : ℤ) % K = ((Nat.gcd S K : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg ha0, ha, Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
      hlin, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hgK)
  exact_mod_cast key

/-- A cycle of `K ≥ 2` distinct odd points has `¬ K ∣ S`. -/
theorem not_dvd {K S : ℕ} {x e : ℕ → ℕ} (hK : 2 ≤ K) (hx : ∀ i, x (i + K) = x i)
    (hodd : ∀ i, x i % 2 = 1) (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hS : ∑ i ∈ range K, e i = S) :
    ¬ K ∣ S := by
  intro hdvd
  have hpos : ∀ i, 0 < x i := fun i => by have := hodd i; omega
  have hP := LevelsOfRatio.prod_identity hx hpos hstep hS
  set P := ∏ i ∈ range K, x i with hPdef
  have hP0 : 0 < P := prod_pos fun i _ => hpos i
  -- lower bound: `3^K P ≤ 2^S P`
  have hlow : 3 ^ K * P ≤ 2 ^ S * P := by
    rw [hP]
    calc 3 ^ K * P = ∏ i ∈ range K, (3 * x i) := by
          rw [prod_mul_distrib, prod_const, card_range]
      _ ≤ ∏ i ∈ range K, (3 * x i + 1) := prod_mono (fun _ => by omega) K
  have h3S : 3 ^ K ≤ 2 ^ S := Nat.le_of_mul_le_mul_right hlow hP0
  have hSK : K < S := by
    by_contra hle
    have hle' : S ≤ K := not_lt.mp hle
    have : 2 ^ S ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hle'
    have : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by norm_num) (by omega)
    omega
  have h2K : 2 * K ≤ S := by
    obtain ⟨c, hc⟩ := hdvd
    have : 2 ≤ c := by
      by_contra hc2
      interval_cases c <;> omega
    rw [hc]; nlinarith
  -- strict upper bound: `∏ (3x+1) < 4^K P`
  have hdiff : x 0 ≠ x 1 := by
    intro h01
    have := hinj 0 1 h01
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hle4 : ∀ i, 3 * x i + 1 ≤ 4 * x i := fun i => by have := hpos i; omega
  have hup : ∏ i ∈ range K, (3 * x i + 1) < ∏ i ∈ range K, (4 * x i) := by
    by_cases h0 : 2 ≤ x 0
    · exact prod_strict hle4 (fun _ => by omega) (j := 0) (by omega) K (by omega)
    · have h1 : 2 ≤ x 1 := by have := hpos 0; have := hpos 1; omega
      exact prod_strict hle4 (fun _ => by omega) (j := 1) (by omega) K (by omega)
  have h4 : ∏ i ∈ range K, (4 * x i) = 4 ^ K * P := by
    rw [prod_mul_distrib, prod_const, card_range]
  have h4S : 4 ^ K ≤ 2 ^ S := by
    calc 4 ^ K = 2 ^ (2 * K) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) h2K
  have : 4 ^ K * P ≤ 2 ^ S * P := Nat.mul_le_mul_right _ h4S
  rw [hP, ← h4] at this
  omega

/-! ### The two named statements -/

/-- **The `2^L > K` regime, as a named hypothesis.** Every cycle of `K ≥ 2` distinct odd points
admits a ratio level structure (`CycleLevelCount.levels_of_ratio`) with `2^L ≤ K`. The landed
level-change bounds need `2^L ≤ K`; cycles where every admissible `L` has `2^L > K` are not
covered, and this Prop is exactly that gap. -/
def WideLevelCycleFree : Prop :=
  ∀ (K S : ℕ) (x e : ℕ → ℕ), 2 ≤ K → (∀ i, x (i + K) = x i) → (∀ i, x i % 2 = 1) →
    (∀ i j, x i = x j → i % K = j % K) → (∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) →
    ∑ i ∈ range K, e i = S →
    ∃ r L : ℕ, 1 ≤ L ∧ 2 ^ L ≤ K ∧ (∀ i j, x i ≤ r * x j) ∧ r ≤ 2 ^ L ∧
      r * 2 ^ S < 2 ^ L * 3 ^ K

/-- **The dense case, as a named hypothesis.** No `L`-level cycle data with `2^L ≤ K`,
`gcd(S, K) < K` and `w S ≡ gcd(S, K) (mod K)` has at least `K / (63 log₃ K + 62) - gcd(S, K)` level
changes `T_w = #{m < K | h m ≠ h (m + w)}` (the count of `MultiLevelUncond.multilevel_uncond_gcd`,
which shows every such cycle has that many). -/
def DenseLevelCycleFree : Prop :=
  ∀ (K S L w : ℕ) (x e h : ℕ → ℕ), 2 ≤ K → Nat.gcd S K < K → w * S % K = Nat.gcd S K →
    (∀ i, x (i + K) = x i) → (∀ i, x i % 2 = 1) → (∀ i j, x i = x j → i % K = j % K) →
    (∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) → (∀ i, h i < L) → (∀ i, h (i + K) = h i) →
    (∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) → 2 ^ L ≤ K →
    (K : ℝ) / (63 * Real.logb 3 K + 62) - Nat.gcd S K ≤
      (((range K).filter (fun m => h m ≠ h (m + w))).card : ℝ) → False

/-- **The bridge.** The dense case and the `2^L > K` regime, as named statements, give the
official cycle open step. -/
theorem noNontrivialCycle_of_dense (hD : DenseLevelCycleFree) (hW : WideLevelCycleFree) :
    NoNontrivialCycle := by
  intro n p hn hp hper
  by_contra hnt
  obtain ⟨K, x, e, hK, hx, hodd, hinj, hstep⟩ := cycle_data_of_periodic hn hp hper hnt
  set S := ∑ i ∈ range K, e i with hS
  obtain ⟨r, L, hL1, hLK, hratio, hrL, hΛ⟩ := hW K S x e hK hx hodd hinj hstep rfl
  obtain ⟨i0, h, hhL, hhp, he⟩ := CycleLevelCount.levels_of_ratio (by omega) hx hodd hstep rfl
    hratio hrL hΛ hL1
  -- re-phase at `i0`
  set x' : ℕ → ℕ := fun i => x (i0 + i) with hx'
  set e' : ℕ → ℕ := fun i => e (i0 + i) with he'
  have hx1 : ∀ i, x' (i + K) = x' i := fun i => by
    simp only [hx']; rw [show i0 + (i + K) = (i0 + i) + K by ring, hx]
  have hodd1 : ∀ i, x' i % 2 = 1 := fun i => hodd _
  have hinj1 : ∀ i j, x' i = x' j → i % K = j % K := fun i j hij => by
    have := hinj _ _ hij
    exact Nat.ModEq.add_left_cancel' i0 this
  have hstep1 : ∀ i, 2 ^ (e' i) * x' (i + 1) = 3 * x' i + 1 := fun i => by
    simp only [hx', he']; rw [show i0 + (i + 1) = (i0 + i) + 1 by ring]; exact hstep _
  have hh : ∀ i, h i < L := fun i => by have := hhL i; omega
  have hgK : Nat.gcd S K < K := by
    rcases Nat.lt_or_ge (Nat.gcd S K) K with hlt | hge
    · exact hlt
    · exfalso
      have hle : Nat.gcd S K ≤ K := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right S K)
      have heq : Nat.gcd S K = K := le_antisymm hle hge
      have hd : K ∣ S := by
        have h0 := Nat.gcd_dvd_left S K
        rwa [heq] at h0
      exact not_dvd hK hx hodd hinj hstep rfl hd
  obtain ⟨w, hwS⟩ := exists_w (by omega) hgK
  have hB := MultiLevelUncond.multilevel_uncond_gcd hK hgK hwS hx1 hodd1 hinj1 hstep1 hh hhp he hLK
  apply hD K S L w x' e' h hK hgK hwS hx1 hodd1 hinj1 hstep1 hh hhp he hLK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hlog : 0 ≤ Real.logb 3 K := Real.logb_nonneg (by norm_num) hK1
  have hD0 : (0 : ℝ) < 63 * Real.logb 3 K + 62 := by linarith
  rw [sub_le_iff_le_add, div_le_iff₀ hD0]
  exact hB

end CollatzConjecture.LevelOfficialCycle
