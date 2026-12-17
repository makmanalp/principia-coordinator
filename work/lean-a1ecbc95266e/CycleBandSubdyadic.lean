import Mathlib
import Collatz.Basic
import Collatz.Community.Ledger.CycleBandBridge
import Collatz.Community.Ledger.SturmianPacking

/-!
# Sub-dyadic cycle band for `collatzStep` (unconditional)

This links the odd-state theorem
`SturmianPacking.no_nontrivial_cycle_subdyadic_unconditional` (@joshuaalsalihi) to the project's
map `collatzStep`, in the shape of the open step `NoNontrivialCycle`.

* `cycleWord_of_collatz_cycle`: a `collatzStep` cycle `collatzStep^[P] n = n` (`0 < n`, `0 < P`)
  whose minimum is `n` gives an integral cycle word `w` (the exponents `e i` of the odd states
  from `CycleBand.oddStates_of_cycle`) with `cycleRoot w = n` and `rotVal w i = x i`: every state
  `rotVal w i` is `≥ n` and `3 * rotVal w i + 1` is visited by the `collatzStep` orbit of `n`.
* `no_nontrivial_cycle_band_subdyadic`: if every element of the cycle satisfies
  `10^19 * y ≤ (6 * 10^19 - 3) * n` (ratio `< 6 - 3e-19` to the minimum), then `n = 1`.
  The largest element of the cycle is `3 x + 1` for an odd state `x`, so the odd states satisfy
  `10^19 * x ≤ (2 * 10^19 - 1) * n`, and the sub-dyadic theorem applies with
  `p = 2 * 10^19 - 1`, `q = 10^19` (`2 q - p = 1`, `p ≤ 10^20`). Unconditional.
* `no_nontrivial_cycle_band_618_of_rhin`: under `PeriodicRank.RhinTwoLogBound` (explicit
  hypothesis, not proved here), the same with `100 * y ≤ 618 * n`, via
  `StripPackingGapFree.no_nontrivial_cycle_ratio_206`.

The hypothesis `0 < n` is needed: `n = 0` is a fixed point of `collatzStep`.
Part lean-a1ecbc95266e, from note n-329c0e76ad (dry run 6ed194a4c365).
-/

namespace CollatzConjecture.CycleBandSubdyadic

open StripPackingCycle

/-- The exponent word read off a sequence of odd-state relations is an affine word from
`x s` to `x (s + r)`. -/
theorem affineWord_range (x e : ℕ → ℕ) (hedge : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1) :
    ∀ r s, AffineWord ((List.range r).map (fun t => e (s + t))) (x s) (x (s + r))
  | 0, s => by simpa using AffineWord.nil (x s)
  | r + 1, s => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have hf : List.map ((fun t => e (s + t)) ∘ Nat.succ) (List.range r) =
          List.map (fun t => e (s + 1 + t)) (List.range r) := by
        apply List.map_congr_left
        intro t _
        simp only [Function.comp_apply]
        congr 1
        omega
      have hx : x (s + (r + 1)) = x (s + 1 + r) := by congr 1; omega
      rw [hf, hx]
      exact AffineWord.cons (hedge s) (affineWord_range x e hedge r (s + 1))

/-- **Cycle word of a `collatzStep` cycle.** A positive `collatzStep` cycle with minimum `n`
gives an integral cycle word `w` with `cycleRoot w = n` whose states `rotVal w i` are all `≥ n`
and have `3 * rotVal w i + 1` on the orbit of `n`. -/
theorem cycleWord_of_collatz_cycle {n P : ℕ} (hn : 0 < n) (hP : 0 < P)
    (hcyc : collatzStep^[P] n = n) (hmin : ∀ j, n ≤ collatzStep^[j] n) :
    ∃ w : List ℕ, w ≠ [] ∧ (∀ a ∈ w, 0 < a) ∧ 0 < cycleDenominator w ∧
      (cycleRoot w).den = 1 ∧ cycleRoot w = (n : ℚ) ∧
      ∀ i, n ≤ rotVal w i ∧ ∃ t, collatzStep^[t] n = 3 * rotVal w i + 1 := by
  obtain ⟨x, e, k, hk, hodd, hedge, hper, -, hx0, hvis, hvis3⟩ :=
    CycleBand.oddStates_of_cycle hn hP hcyc hmin
  obtain ⟨w, hw_def⟩ : ∃ w : List ℕ, w = (List.range k).map (fun t => e (0 + t)) := ⟨_, rfl⟩
  have hlen : w.length = k := by rw [hw_def, List.length_map, List.length_range]
  have hne : w ≠ [] := List.length_pos_iff.mp (by rw [hlen]; exact hk)
  have he_pos : ∀ i, 0 < e i := by
    intro i
    by_contra h0
    have h0' : e i = 0 := by omega
    have h := hedge i
    rw [h0', pow_zero, one_mul] at h
    obtain ⟨a, ha⟩ := hodd i
    obtain ⟨b, hb⟩ := hodd (i + 1)
    omega
  have ha : ∀ a ∈ w, 0 < a := by
    intro a hmem
    rw [hw_def, List.mem_map] at hmem
    obtain ⟨t, -, rfl⟩ := hmem
    exact he_pos _
  have haff : AffineWord w (x 0) (x 0) := by
    have h := affineWord_range x e hedge k 0
    rw [← hw_def, Nat.zero_add] at h
    have hk0 : x k = x 0 := by simpa using hper 0
    rwa [hk0] at h
  have hd : 0 < cycleDenominator w := cycleDenominator_pos_of_affineWord hne haff
  have hroot : cycleRoot w = (x 0 : ℚ) := cycleRoot_of_affineWord hne haff
  have hden : (cycleRoot w).den = 1 := by rw [hroot]; simp
  have he_per : ∀ i, e (i + k) = e i := by
    intro i
    have h1 := hedge (i + k)
    have h2 := hedge i
    rw [show i + k + 1 = (i + 1) + k by omega, hper, hper] at h1
    have hpos : 0 < x (i + 1) := (hodd (i + 1)).pos
    have h3 : 2 ^ e (i + k) = 2 ^ e i := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [h1, h2]
    exact Nat.pow_right_injective (le_refl 2) h3
  have he_mod : ∀ m j, e (j + k * m) = e j := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      rw [show j + k * (m + 1) = (j + k * m) + k by ring, he_per, ih]
  have hget : ∀ i, w.getD (i % w.length) 0 = e i := by
    intro i
    rw [hlen]
    have hmod : i % k < k := Nat.mod_lt i hk
    have h1 : w.getD (i % k) 0 = e (i % k) := by
      rw [hw_def]
      simp [List.getD_eq_getElem?_getD, hmod]
    rw [h1]
    have h2 := he_mod (i / k) (i % k)
    rw [Nat.mod_add_div] at h2
    exact h2.symm
  have hrot : ∀ i, rotVal w i = x i := by
    intro i
    induction i with
    | zero =>
      have hv : cycleRoot w = (cycleValue w : ℚ) := cycleRoot_eq_cycleValue hd hden
      rw [hroot] at hv
      show cycleValue (w.rotate 0) = x 0
      rw [List.rotate_zero]
      exact_mod_cast hv.symm
    | succ i ih =>
      have hs := rotVal_step hne hd hden i
      rw [hget, ih, ← hedge i] at hs
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) _) hs
  refine ⟨w, hne, ha, hd, hden, by rw [hroot, hx0], fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨t, ht⟩ := hvis i
    rw [hrot, ← ht]
    exact hmin t
  · rw [hrot]
    exact hvis3 i

/-- Arithmetic step: `10^19 (3y + 1) ≤ (6·10^19 − 3) n` gives `y · 10^19 ≤ (2·10^19 − 1) n`. -/
theorem odd_state_bound_subdyadic {y n : ℕ}
    (h : 10 ^ 19 * (3 * y + 1) ≤ (6 * 10 ^ 19 - 3) * n) :
    y * 10 ^ 19 ≤ (2 * 10 ^ 19 - 1) * n := by
  norm_num at h ⊢
  omega

/-- Arithmetic step: `100 (3y + 1) ≤ 618 n` gives `y · 100 ≤ 206 n`. -/
theorem odd_state_bound_618 {y n : ℕ} (h : 100 * (3 * y + 1) ≤ 618 * n) :
    y * 100 ≤ 206 * n := by
  omega

/-- **Sub-dyadic `collatzStep` cycle band (unconditional).** A positive `collatzStep` cycle
whose minimum is `n` and whose elements all satisfy `10^19 * y ≤ (6 * 10^19 - 3) * n`
(ratio below `6 - 3e-19`) is the trivial cycle: `n = 1`. -/
theorem no_nontrivial_cycle_band_subdyadic {n P : ℕ} (hn : 0 < n) (hP : 0 < P)
    (hcyc : collatzStep^[P] n = n) (hmin : ∀ i, n ≤ collatzStep^[i] n)
    (hband : ∀ i, 10 ^ 19 * collatzStep^[i] n ≤ (6 * 10 ^ 19 - 3) * n) : n = 1 := by
  obtain ⟨w, hne, ha, hd, hden, hroot, hstates⟩ := cycleWord_of_collatz_cycle hn hP hcyc hmin
  have key := SturmianPacking.no_nontrivial_cycle_subdyadic_unconditional hne ha hd hden
    (lo := n) (hi := (2 * 10 ^ 19 - 1) * n / 10 ^ 19) (p := 2 * 10 ^ 19 - 1) (q := 10 ^ 19)
    ?_ (by norm_num) (by norm_num) (by norm_num) (Nat.mul_div_le _ _)
  · rw [hroot] at key
    exact_mod_cast key
  · intro i
    obtain ⟨hlo, t, ht⟩ := hstates i
    refine ⟨hlo, ?_⟩
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h := hband t
    rw [ht] at h
    exact odd_state_bound_subdyadic h

/-- **`collatzStep` cycle band of ratio `6.18`, under `RhinTwoLogBound`.** With
`PeriodicRank.RhinTwoLogBound` as an explicit hypothesis, a positive `collatzStep` cycle whose
minimum is `n` and whose elements all satisfy `100 * y ≤ 618 * n` has `n = 1`. -/
theorem no_nontrivial_cycle_band_618_of_rhin (hrhin : PeriodicRank.RhinTwoLogBound)
    {n P : ℕ} (hn : 0 < n) (hP : 0 < P)
    (hcyc : collatzStep^[P] n = n) (hmin : ∀ i, n ≤ collatzStep^[i] n)
    (hband : ∀ i, 100 * collatzStep^[i] n ≤ 618 * n) : n = 1 := by
  obtain ⟨w, hne, ha, hd, hden, hroot, hstates⟩ := cycleWord_of_collatz_cycle hn hP hcyc hmin
  have key := StripPackingGapFree.no_nontrivial_cycle_ratio_206 hrhin hne ha hd hden
    (lo := n) (hi := 206 * n / 100) ?_ (Nat.mul_div_le _ _)
  · rw [hroot] at key
    exact_mod_cast key
  · intro i
    obtain ⟨hlo, t, ht⟩ := hstates i
    refine ⟨hlo, ?_⟩
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h := hband t
    rw [ht] at h
    exact odd_state_bound_618 h

end CollatzConjecture.CycleBandSubdyadic

#print axioms CollatzConjecture.CycleBandSubdyadic.cycleWord_of_collatz_cycle
#print axioms CollatzConjecture.CycleBandSubdyadic.no_nontrivial_cycle_band_subdyadic
#print axioms CollatzConjecture.CycleBandSubdyadic.no_nontrivial_cycle_band_618_of_rhin
