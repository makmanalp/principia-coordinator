import Collatz.Community.Ledger.TriplingFullHorizonProgression

/-!
# Full-horizon dyadic shell census

Starting with the original definition of `Live`, this file proves the exact
binomial law on the physical shortcut parity words, a gated ballot recurrence,
and upper and lower counts that include the final binary-length iterate.
The two bounds coincide on the dyadic shells of heights 16, 24, 32 and 48.
-/

namespace CollatzConjecture.FullHorizonOccupancy
open Function

/-- Staying above the start at clock `i` forces a lower bound on the
prefix multiplier, uniform over all starts with at least i binary digits. -/
theorem twice_slope_gt_of_no_drop {i n : ℕ} (large : 2^i ≤ n)
    (survives : n ≤ shortcutStep^[i] n) :
    2^i < 2 * shortcutSlope i n := by
  let d := 2^i
  let u := n / d + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have upper : n < d * u := by
    have h := Nat.mod_add_div n d
    have hr := Nat.mod_lt n hd
    dsimp [u]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have two : d * u ≤ n + n := by
    have h := Nat.mod_add_div n d
    change d ≤ n at large
    dsimp [u]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have orbit := (shortcutIterate_lt_slope_mul_iff i n u).2 upper
  have strict : d * n < (2 * shortcutSlope i n) * n := calc
    d * n < d * (shortcutSlope i n * u) :=
      Nat.mul_lt_mul_of_pos_left (survives.trans_lt orbit) hd
    _ = shortcutSlope i n * (d * u) := by ring
    _ ≤ shortcutSlope i n * (n+n) := Nat.mul_le_mul_left _ two
    _ = (2 * shortcutSlope i n) * n := by ring
  exact Nat.lt_of_mul_lt_mul_right strict

/-- Every prefix of a live dyadic-shell source lies above a fixed ballot
barrier. This exact integer form supplies the input to the counting bound. -/
theorem dyadic_live_prefix_barrier {m n : ℕ} (lower : 2^m ≤ n) (live : Live n)
    {i : ℕ} (hi : i ≤ m) :
    2^i < 2 * 3^(shortcutOddCount i n) := by
  have hlog : m ≤ Nat.log2 n := (Nat.le_log2 live.1.ne').2 lower
  rw [← shortcutSlope_eq_three_pow]
  exact twice_slope_gt_of_no_drop ((Nat.pow_le_pow_right (by decide) hi).trans lower)
    (live.2 i (by omega))

#print axioms twice_slope_gt_of_no_drop
#print axioms dyadic_live_prefix_barrier
end CollatzConjecture.FullHorizonOccupancy

/-! Exact multiplicities of the shortcut odd-step count on dyadic blocks. -/

namespace CollatzConjecture.FullHorizonOccupancy

open Function Finset

/-- Translation by a multiple of the parity-word modulus leaves the odd count fixed. -/
theorem odd_count_period (m n q : ℕ) :
    shortcutOddCount m (n + 2 ^ m * q) = shortcutOddCount m n := by
  apply Nat.pow_right_injective (by decide : 2 ≤ 3)
  simpa only [← shortcutSlope_eq_three_pow] using shortcutSlope_add_pow m n q

private theorem odd_count_append (m n : ℕ) :
    shortcutOddCount (m + 1) n =
      shortcutOddCount m n + if Even (shortcutStep^[m] n) then 0 else 1 := by
  have h := shortcutSlope_add m 1 n
  simp only [shortcutSlope_eq_three_pow, ← pow_add] at h
  have h' := Nat.pow_right_injective (by decide : 2 ≤ 3) h
  simpa [shortcutOddCount] using h'

private def indicator (k c : ℕ) : ℕ := if c = k then 1 else 0

private theorem paired_indicators (m k n : ℕ) :
    indicator k (shortcutOddCount (m + 1) n) +
        indicator k (shortcutOddCount (m + 1) (2 ^ m + n)) =
      indicator k (shortcutOddCount m n) + indicator k (shortcutOddCount m n + 1) := by
  have hp : shortcutOddCount m (n + 2 ^ m) = shortcutOddCount m n := by
    simpa only [Nat.mul_one] using odd_count_period m n 1
  have ht : shortcutStep^[m] (n + 2 ^ m) = shortcutStep^[m] n + shortcutSlope m n := by
    simpa only [Nat.mul_one] using shortcutIterate_add_pow m n 1
  have hs : ¬ Even (shortcutSlope m n) := by
    rw [Nat.not_even_iff_odd, shortcutSlope_eq_three_pow]
    exact (by decide : Odd (3 : ℕ)).pow
  rw [Nat.add_comm (2 ^ m) n, odd_count_append, odd_count_append, hp, ht]
  by_cases he : Even (shortcutStep^[m] n) <;>
    simp [Nat.even_add, hs, he, Nat.add_comm]

private def tally (m k : ℕ) : ℕ :=
  ∑ n ∈ range (2 ^ m), indicator k (shortcutOddCount m n)

private theorem tally_eq_choose (m k : ℕ) : tally m k = m.choose k := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp [tally, indicator, shortcutOddCount]
  | succ m ih =>
    have hsplit : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, Nat.mul_two]
    unfold tally
    rw [hsplit, Finset.sum_range_add, ← Finset.sum_add_distrib]
    simp_rw [paired_indicators]
    rw [Finset.sum_add_distrib]
    cases k with
    | zero =>
      have hz (n : ℕ) : indicator 0 (shortcutOddCount m n + 1) = 0 := by simp [indicator]
      simp only [hz, Finset.sum_const_zero, Nat.add_zero]
      exact (ih 0).trans (by simp)
    | succ k =>
      have hs (n : ℕ) : indicator (k + 1) (shortcutOddCount m n + 1) =
          indicator k (shortcutOddCount m n) := by simp [indicator]
      simp_rw [hs]
      change tally m (k + 1) + tally m k = (m + 1).choose (k + 1)
      rw [ih, ih, Nat.choose_succ_succ, Nat.add_comm]

/-- The `2^m` initial residues realize the binomial distribution exactly. -/
theorem binomial_odd_count (m k : ℕ) :
    ((range (2 ^ m)).filter (fun n => shortcutOddCount m n = k)).card = m.choose k := by
  simpa [tally, indicator] using tally_eq_choose m k

/-- The same multiplicities hold on the full dyadic block with binary logarithm `m`. -/
theorem binomial_dyadic_block (m k : ℕ) :
    ((Ico (2 ^ m) (2 ^ (m + 1))).filter (fun n => shortcutOddCount m n = k)).card =
      m.choose k := by
  have hshift (n : ℕ) : shortcutOddCount m (2 ^ m + n) = shortcutOddCount m n := by
    simpa only [Nat.mul_one, Nat.add_comm n] using odd_count_period m n 1
  have hsize : (2 : ℕ) ^ (m + 1) - 2 ^ m = 2 ^ m := by
    rw [pow_succ, Nat.mul_two, Nat.add_sub_cancel_left]
  calc
    _ = ∑ n ∈ Ico (2 ^ m) (2 ^ (m + 1)), indicator k (shortcutOddCount m n) := by
      simp [indicator]
    _ = tally m k := by rw [Finset.sum_Ico_eq_sum_range, hsize]; simp only [hshift, tally]
    _ = m.choose k := tally_eq_choose m k

#print axioms binomial_odd_count
#print axioms binomial_dyadic_block

end CollatzConjecture.FullHorizonOccupancy

/-! Dynamic counts of dyadic parity words satisfying a prescribed test at each positive prefix. -/

namespace CollatzConjecture.FullHorizonOccupancy

open Function Finset

/-- A word passes when each nonempty prefix passes the test on its length and odd count. -/
def prefixPass (gate : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | m + 1, n => prefixPass gate m n && gate (m + 1) (shortcutOddCount (m + 1) n)

/-- Number of surviving words of length `m` and weight `k`, computed by Pascal's rule. -/
def ballotCount (gate : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | m + 1, k => if gate (m + 1) k then
      ballotCount gate m k + match k with
        | 0 => 0
        | j + 1 => ballotCount gate m j
    else 0

private theorem odd_count_lift {i m : ℕ} (h : i ≤ m) (n : ℕ) :
    shortcutOddCount i (2^m + n) = shortcutOddCount i n := by
  have hpow : (2 : ℕ)^m = 2^i * 2^(m-i) := by rw [← pow_add, Nat.add_sub_of_le h]
  rw [Nat.add_comm, hpow, odd_count_period]

private theorem prefixPass_lift (gate : ℕ → ℕ → Bool) {i m : ℕ} (h : i ≤ m) (n : ℕ) :
    prefixPass gate i (2^m + n) = prefixPass gate i n := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [prefixPass, ih (by omega), odd_count_lift h]

private theorem last_step (m n : ℕ) : shortcutOddCount (m+1) n =
    shortcutOddCount m n + if Even (shortcutStep^[m] n) then 0 else 1 := by
  have h := shortcutSlope_add m 1 n
  simp only [shortcutSlope_eq_three_pow, ← pow_add] at h
  simpa [shortcutOddCount] using Nat.pow_right_injective (by decide : 2 ≤ 3) h

private theorem count_pair (m n : ℕ) :
    let c := shortcutOddCount m n
    let x := shortcutOddCount (m+1) n
    let y := shortcutOddCount (m+1) (2^m + n)
    (x = c ∧ y = c+1) ∨ (x = c+1 ∧ y = c) := by
  dsimp only
  have ht : shortcutStep^[m] (2^m + n) = shortcutStep^[m] n + shortcutSlope m n := by
    simpa only [Nat.mul_one, Nat.add_comm n (2^m)] using shortcutIterate_add_pow m n 1
  have hs : ¬ Even (shortcutSlope m n) := by
    rw [Nat.not_even_iff_odd, shortcutSlope_eq_three_pow]
    exact (by decide : Odd (3 : ℕ)).pow
  simp only [last_step, odd_count_lift (le_refl m), ht]
  by_cases he : Even (shortcutStep^[m] n) <;> simp [Nat.even_add, hs, he]

private def weight (gate : ℕ → ℕ → Bool) (m k n : ℕ) : ℕ :=
  if prefixPass gate m n && decide (shortcutOddCount m n = k) then 1 else 0

private theorem weight_last (g : ℕ → ℕ → Bool) (m k n : ℕ) :
    weight g (m+1) k n = if g (m+1) k then
      if prefixPass g m n && decide (shortcutOddCount (m+1) n = k) then 1 else 0
    else 0 := by
  by_cases hc : shortcutOddCount (m+1) n = k <;>
    cases hh : g (m+1) k <;> simp [weight, prefixPass, hc, hh]

private theorem weight_pair (g : ℕ → ℕ → Bool) (m k n : ℕ) :
    weight g (m+1) k n + weight g (m+1) k (2^m+n) =
      if g (m+1) k then weight g m k n +
        (match k with | 0 => 0 | j+1 => weight g m j n) else 0 := by
  simp only [weight_last, prefixPass_lift g (le_refl m)]
  rcases count_pair m n with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;>
    cases k <;> cases hp : prefixPass g m n <;> split <;>
      simp_all [weight, Nat.add_comm]

private def cell (g : ℕ → ℕ → Bool) (m k : ℕ) : ℕ :=
  ∑ n ∈ range (2^m), weight g m k n

private theorem cell_eq (g : ℕ → ℕ → Bool) (m k : ℕ) : cell g m k = ballotCount g m k := by
  induction m generalizing k with
  | zero => cases k <;> simp [cell, weight, prefixPass, ballotCount, shortcutOddCount]
  | succ m ih =>
    have hs : (2:ℕ)^(m+1)=2^m+2^m := by rw [pow_succ, Nat.mul_two]
    unfold cell
    rw [hs, Finset.sum_range_add, ← Finset.sum_add_distrib]
    simp_rw [weight_pair]
    conv_rhs => rw [ballotCount.eq_def]
    dsimp only
    split
    next _ =>
      simp only [Finset.sum_add_distrib]
      cases k with
      | zero =>
        simp only [Finset.sum_const_zero, Nat.add_zero]
        exact ih 0
      | succ k => exact congrArg₂ (· + ·) (ih (k+1)) (ih k)
    next _ => simp

/-- Exact count in each terminal weight class, for any prefix test. -/
theorem dyadic_ballot_cell (g : ℕ → ℕ → Bool) (m k : ℕ) :
    ((Ico (2^m) (2^(m+1))).filter (fun n =>
      prefixPass g m n = true ∧ shortcutOddCount m n = k)).card = ballotCount g m k := by
  have hsize : (2:ℕ)^(m+1)-2^m=2^m := by rw [pow_succ, Nat.mul_two, Nat.add_sub_cancel_left]
  calc
    _ = ∑ n ∈ Ico (2^m) (2^(m+1)), weight g m k n := by simp [weight]
    _ = cell g m k := by
      rw [Finset.sum_Ico_eq_sum_range, hsize]
      simp only [cell, weight, prefixPass_lift g (le_refl m), odd_count_lift (le_refl m)]
    _ = _ := cell_eq g m k

private theorem sum_weight (g : ℕ → ℕ → Bool) (m n : ℕ) :
    (∑ k ∈ range (m+1), weight g m k n) = if prefixPass g m n then 1 else 0 := by
  have hmem : shortcutOddCount m n ∈ range (m+1) := mem_range.mpr (by
    have := shortcutOddCount_le m n
    omega)
  cases hp : prefixPass g m n <;> simp [weight, hp, hmem]

/-- Exact total number of points in the shell satisfying all the prefix tests. -/
theorem dyadic_ballot_total (g : ℕ → ℕ → Bool) (m : ℕ) :
    ((Ico (2^m) (2^(m+1))).filter (fun n => prefixPass g m n = true)).card =
      ∑ k ∈ range (m+1), ballotCount g m k := by
  calc
    _ = ∑ n ∈ Ico (2^m) (2^(m+1)), (if prefixPass g m n then 1 else 0 : ℕ) := by simp
    _ = ∑ n ∈ Ico (2^m) (2^(m+1)), ∑ k ∈ range (m+1), weight g m k n := by simp_rw [sum_weight]
    _ = ∑ k ∈ range (m+1), ∑ n ∈ Ico (2^m) (2^(m+1)), weight g m k n := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simpa [weight] using dyadic_ballot_cell g m k

theorem prefixPass_of_all (g : ℕ → ℕ → Bool) (m n : ℕ)
    (h : ∀ i, 0 < i → i ≤ m → g i (shortcutOddCount i n) = true) :
    prefixPass g m n = true := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [prefixPass, Bool.and_eq_true]
                 exact ⟨ih (fun i hi hm => h i hi (by omega)), h _ (by omega) (by omega)⟩

def dyadicBarrier (i k : ℕ) : Bool := decide (2^i < 2*3^k)

/-- The number of full-horizon live starts in a physical dyadic block is bounded by a
two-predecessor recursion that tests every prefix. -/
theorem dyadic_live_ballot_bound (m : ℕ) [DecidablePred Live] :
    ((Ico (2^m) (2^(m+1))).filter Live).card ≤ ∑ k ∈ range (m+1), ballotCount dyadicBarrier m k := by
  rw [← dyadic_ballot_total]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hb, hl⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨hb, prefixPass_of_all _ _ _ ?_⟩
  intro i _ hi
  exact decide_eq_true (dyadic_live_prefix_barrier (Finset.mem_Ico.mp hb).1 hl hi)

/-- A prefix whose inputs are all at least B gains a factor of at most
`(3*B+1)/B` at each odd numerator. The statement uses natural numbers only. -/
theorem scaled_orbit_prefix (B i n : ℕ) (inputs : ∀ j < i, B ≤ shortcutStep^[j] n) :
    2^i * B^(shortcutOddCount i n) * shortcutStep^[i] n ≤
      (3*B+1)^(shortcutOddCount i n) * n := by
  induction i generalizing n with
  | zero => simp [shortcutOddCount]
  | succ i ih =>
    have head : B ≤ n := by simpa using inputs 0 (by omega)
    have tail := ih (shortcutStep n) (fun j hj => by
      simpa only [iterate_succ_apply] using inputs (j+1) (by omega))
    rcases Nat.even_or_odd n with he | ho
    · have ht : 2 * shortcutStep n = n := by
        simp only [shortcutStep, ite_eq_left he]
        rw [Nat.even_iff] at he
        omega
      simp only [shortcutOddCount, ite_eq_left he, Nat.add_zero, iterate_succ_apply]
      calc
        _ = 2 * (2^i * B^(shortcutOddCount i (shortcutStep n)) *
              shortcutStep^[i] (shortcutStep n)) := by rw [pow_succ]; ring
        _ ≤ 2 * ((3*B+1)^(shortcutOddCount i (shortcutStep n)) * shortcutStep n) :=
          Nat.mul_le_mul_left _ tail
        _ = (3*B+1)^(shortcutOddCount i (shortcutStep n)) * (2*shortcutStep n) := by ring
        _ = _ := by rw [ht]
    · have he : ¬Even n := Nat.not_even_iff_odd.mpr ho
      have ht : 2 * shortcutStep n = 3*n+1 := by
        simp only [shortcutStep, ite_eq_right he]
        rw [Nat.odd_iff] at ho
        omega
      have step : 2*B*shortcutStep n ≤ (3*B+1)*n := calc
        2*B*shortcutStep n = B*(2*shortcutStep n) := by ring
        _ = B*(3*n+1) := by rw [ht]
        _ ≤ _ := by nlinarith
      simp only [shortcutOddCount, ite_eq_right he, iterate_succ_apply]
      calc
        _ = (2*B) * (2^i * B^(shortcutOddCount i (shortcutStep n)) *
              shortcutStep^[i] (shortcutStep n)) := by rw [pow_succ 2, pow_succ B]; ring
        _ ≤ (2*B) * ((3*B+1)^(shortcutOddCount i (shortcutStep n)) * shortcutStep n) :=
          Nat.mul_le_mul_left _ tail
        _ = (3*B+1)^(shortcutOddCount i (shortcutStep n)) * (2*B*shortcutStep n) := by ring
        _ ≤ (3*B+1)^(shortcutOddCount i (shortcutStep n)) * ((3*B+1)*n) :=
          Nat.mul_le_mul_left _ step
        _ = _ := by rw [pow_succ]; ring

/-- The sharper test uses the lower endpoint of the physical shell. -/
def physicalGate (m i k : ℕ) : Bool := decide (2^i * (2^m)^k ≤ (3*2^m+1)^k)

theorem physicalGate_of_live {m i n : ℕ} (lower : 2^m ≤ n)
    (live : Live n) (hi : i ≤ Nat.log2 n + 1) :
    physicalGate m i (shortcutOddCount i n) = true := by
  have h := scaled_orbit_prefix (2^m) i n (fun j hj =>
    lower.trans (live.2 j (by omega)))
  have stop := live.2 i hi
  have cmp := (Nat.mul_le_mul_left (2^i * (2^m)^(shortcutOddCount i n)) stop).trans h
  apply decide_eq_true
  exact Nat.le_of_mul_le_mul_right cmp live.1

/-- Shell-height-dependent prefix upper bound on the original full-horizon live set. -/
theorem dyadic_physical_ballot_bound (m : ℕ) [DecidablePred Live] :
    ((Ico (2^m) (2^(m+1))).filter Live).card ≤
      ∑ k ∈ range (m+1), ballotCount (physicalGate m) m k := by
  rw [← dyadic_ballot_total]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hb, hl⟩ := Finset.mem_filter.mp hn
  have lower := (Finset.mem_Ico.mp hb).1
  have hlog : m ≤ Nat.log2 n := (Nat.le_log2 hl.1.ne').2 lower
  refine Finset.mem_filter.mpr ⟨hb, prefixPass_of_all _ _ _ ?_⟩
  intro i _ hi
  exact physicalGate_of_live lower hl (by omega)

private theorem prefixPass_at (g : ℕ → ℕ → Bool) {m n : ℕ} (hp : prefixPass g m n = true)
    {i : ℕ} (hi : 0 < i) (hm : i ≤ m) : g i (shortcutOddCount i n) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [prefixPass, Bool.and_eq_true] at hp
    by_cases last : i = m+1
    · exact last ▸ hp.2
    · exact ih hp.1 (by omega)

private theorem no_drop_of_count {i n : ℕ} (h : 2^i ≤ 3^(shortcutOddCount i n)) :
    n ≤ shortcutStep^[i] n := by
  rw [← shortcutSlope_eq_three_pow] at h
  exact Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right n h).trans (shortcutSlope_mul_le_shortcutIterate i n)) (by positivity)

/-- This test reserves enough terminal growth to survive the unobserved final parity bit. -/
def sufficientGate (m i k : ℕ) : Bool :=
  decide (2^i ≤ 3^k ∧ (i=m → 2^(m+1) ≤ 3^k))

theorem live_of_sufficientGate {m n : ℕ} (hm : 0 < m)
    (shell : n ∈ Ico (2^m) (2^(m+1))) (hp : prefixPass (sufficientGate m) m n = true) :
    Live n := by
  obtain ⟨lower, upper⟩ := Finset.mem_Ico.mp shell
  have pos : 0 < n := (by positivity : 0 < (2:ℕ)^m).trans_le lower
  have hlog : Nat.log2 n < m+1 := (Nat.log2_lt pos.ne').2 upper
  refine ⟨pos, ?_⟩
  intro i hi
  by_cases hz : i = 0
  · simp [hz]
  by_cases short : i ≤ m
  · have ok := of_decide_eq_true (prefixPass_at _ hp (by omega : 0 < i) short)
    exact no_drop_of_count ok.1
  · have eq : i = m+1 := by omega
    subst i
    have ok := of_decide_eq_true (prefixPass_at _ hp hm (le_refl m))
    apply no_drop_of_count
    refine (ok.2 rfl).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [last_step]
    omega

/-- A complementary lower bound on full-horizon occupancy. Its terminal guard pays for
the one extra iterate required by the inclusive binary-length horizon. -/
theorem dyadic_sufficient_ballot_bound {m : ℕ} (hm : 0 < m) [DecidablePred Live] :
    (∑ k ∈ range (m+1), ballotCount (sufficientGate m) m k) ≤
      ((Ico (2^m) (2^(m+1))).filter Live).card := by
  rw [← dyadic_ballot_total]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hb, hp⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hb, live_of_sufficientGate hm hb hp⟩

#print axioms dyadic_sufficient_ballot_bound
#print axioms dyadic_physical_ballot_bound
#print axioms dyadic_ballot_cell
#print axioms dyadic_live_ballot_bound

end CollatzConjecture.FullHorizonOccupancy

namespace CollatzConjecture.FullHorizonOccupancy

open Finset

/-- Evaluate a whole ballot row once, keeping zero padding at either end. -/
def ballotRow (g : ℕ → ℕ → Bool) : ℕ → List ℕ
  | 0 => [1]
  | m+1 =>
    let prev := ballotRow g m
    (List.range (m+2)).map fun k => if g (m+1) k then prev[k]?.getD 0 +
      (match k with | 0 => 0 | j+1 => prev[j]?.getD 0) else 0

private theorem out_of_row (g : ℕ → ℕ → Bool) {m k : ℕ} (h : m < k) :
    ballotCount g m k = 0 := by
  rw [← dyadic_ballot_cell]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  have eq := (Finset.mem_filter.mp hn).2.2
  have le := shortcutOddCount_le m n
  omega

private theorem row_as_map (g : ℕ → ℕ → Bool) (m : ℕ) :
    ballotRow g m = (List.range (m+1)).map (ballotCount g m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ballotRow]
    have prev (k : ℕ) : (ballotRow g m)[k]?.getD 0 = ballotCount g m k := by
      rw [ih, List.getElem?_map]
      by_cases hk : k < m+1
      · simp [List.getElem?_range hk]
      · have hz : (List.range (m+1))[k]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hk)
        simp [hz, out_of_row g (by omega : m < k)]
    apply List.map_congr_left
    intro k _
    rw [prev]
    cases k <;> simp [ballotCount, prev]

theorem sum_ballotRow (g : ℕ → ℕ → Bool) (m : ℕ) :
    (ballotRow g m).sum = ∑ k ∈ range (m+1), ballotCount g m k := by
  rw [row_as_map, ← List.sum_toFinset _ List.nodup_range]
  congr 1
  ext n
  simp

/-- A pair of matching computed row sums certifies the actual original shell count. -/
theorem dyadic_live_exact_of_rows {m N : ℕ} (hm : 0 < m) [DecidablePred Live]
    (lo : (ballotRow (sufficientGate m) m).sum = N)
    (hi : (ballotRow (physicalGate m) m).sum = N) :
    ((Ico (2^m) (2^(m+1))).filter Live).card = N := by
  have low := dyadic_sufficient_ballot_bound hm
  have high := dyadic_physical_ballot_bound m
  rw [← sum_ballotRow, lo] at low
  rw [← sum_ballotRow, hi] at high
  exact Nat.le_antisymm high low

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem dyadic_live_card_16 [DecidablePred Live] :
    ((Ico (2^16) (2^17)).filter Live).card = 2114 := by
  apply dyadic_live_exact_of_rows (m:=16) (by decide) <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem dyadic_live_card_24 [DecidablePred Live] :
    ((Ico (2^24) (2^25)).filter Live).card = 286581 := by
  apply dyadic_live_exact_of_rows (m:=24) (by decide) <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem dyadic_live_card_32 [DecidablePred Live] :
    ((Ico (2^32) (2^33)).filter Live).card = 41347483 := by
  apply dyadic_live_exact_of_rows (m:=32) (by decide) <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem dyadic_live_card_48 [DecidablePred Live] :
    ((Ico (2^48) (2^49)).filter Live).card = 995657382851 := by
  apply dyadic_live_exact_of_rows (m:=48) (by decide) <;> decide +kernel

#print axioms dyadic_live_card_48

end CollatzConjecture.FullHorizonOccupancy
