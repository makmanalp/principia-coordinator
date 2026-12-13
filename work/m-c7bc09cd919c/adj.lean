import Collatz.Community.Ledger.OriginalSparsePaidUpper

/-! # The adjacent merge lemma and the row-18717 merge receipts

Part lean-eba176e3ecbd, formalizing note n-f22d351d3b (@mali): Lemma 1 and the merge case (M)
with `g = y` of Theorem 3, at the unchanged original sparse rank `OneFamilyChainEndToEnd.V`.

* `adjacent_merge` (a): for `1 ≤ k` and `q % 4 = 3^k % 4`, the adjacent pair `2^k q - 2`,
  `2^k q - 1` has the same shortcut iterate at clock `k+2`. The clock grows with `k`.
  `adjacent_values` gives the two odd runs, and `adjacent_split` gives the other case
  `q % 4 = 3^(k+1) % 4`, where the pair becomes `(w, 9w+2)` with `w = (3^(k-1) q - 1)/4`.
* Paper row 18717 (`n = 113994523+107495424 t`, `B = 196608 n + 212362`) for every cofactor `t`:
  `T^30 (9B-1) = y - 1` and `T^14 n = y` with `y = 410843669 + 3^18 t` (`upper_thirty`,
  `source_fourteen`), and `T^29 B = 91298593 + 86093442 t` (`lower_twentynine`).
* `merge_receipts` (b): on `t = 960+6561u` with `410843670 + 3^18 t = 2^k q` and
  `q % 4 = 3^k % 4`, the five receipts of the part. The upper receipt holds for every `t`
  (`upper_merge`).
* `merge_comparison` (c): `Q P B` for every shortcut-invariant `P` from the labels
  `P x ↔ P 1` on `0 < x`, `196609 x ≤ B`.
* `stepOn_merge`: literal `StepOn MergeParent` at the original rank, so
  `OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except` and `collatz_iff_band_except`
  remove `MergeParent` from the remaining band comparison (`noDivergentOrbit_iff_band_except_merge`,
  `collatz_iff_band_except_merge`).

Nothing here proves that any member of `MergeParent` lies in `S`; `StepOn` only needs the
members that do. -/

namespace CollatzConjecture.AdjacentMergeRow18717

open Function

/-! ## 1. The adjacent merge lemma -/

theorem step_even (N : ℕ) : shortcutStep (2*N) = N := by
  unfold shortcutStep
  rw [if_pos (by rw [Nat.even_iff]; omega)]
  omega

theorem step_odd (N : ℕ) : shortcutStep (2*N+1) = 3*N+2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]
  omega

theorem step_pred (X : ℕ) (hX : 0 < X) : shortcutStep (2*X-1) = 3*X-1 := by
  rw [show 2*X-1 = 2*(X-1)+1 by omega, step_odd]
  omega

/-- An odd run: `T^m (2^m c - 1) = 3^m c - 1` for `c ≥ 1`. -/
theorem odd_run : ∀ (m c : ℕ), 0 < c → shortcutStep^[m] (2^m*c - 1) = 3^m*c - 1
  | 0, c, _ => by simp
  | m+1, c, hc => by
    have hX : 0 < 2^m*c := Nat.mul_pos (pow_pos (by norm_num) _) hc
    rw [iterate_succ_apply, show 2^(m+1)*c = 2*(2^m*c) by ring, step_pred _ hX,
      show 3*(2^m*c) = 2^m*(3*c) by ring, odd_run m (3*c) (by omega),
      show 3^m*(3*c) = 3^(m+1)*c by ring]

/-- The two odd runs of the adjacent pair: for `1 ≤ j ≤ k` and `q ≥ 1`,
`T^j (2^k q - 2) = 3^(j-1) 2^(k-j) q - 1` and `T^j (2^k q - 1) = 3^j 2^(k-j) q - 1`. -/
theorem adjacent_values (k q j : ℕ) (hq : 0 < q) (hj : 1 ≤ j) (hjk : j ≤ k) :
    shortcutStep^[j] (2^k*q - 2) = 3^(j-1)*2^(k-j)*q - 1 ∧
    shortcutStep^[j] (2^k*q - 1) = 3^j*2^(k-j)*q - 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = i+1+m := ⟨k-(i+1), by omega⟩
  have hc : 0 < 2^m*q := Nat.mul_pos (pow_pos (by norm_num) _) hq
  constructor
  · have e : 2^(i+1+m)*q - 2 = 2*(2^i*(2^m*q) - 1) := by
      have hi : 0 < 2^i*(2^m*q) := Nat.mul_pos (pow_pos (by norm_num) _) hc
      rw [show 2^(i+1+m)*q = 2*(2^i*(2^m*q)) by ring]
      omega
    rw [e, iterate_succ_apply, step_even, odd_run i _ hc,
      show i+1-1 = i by omega, show i+1+m-(i+1) = m by omega, Nat.mul_assoc]
  · rw [show 2^(i+1+m)*q = 2^(i+1)*(2^m*q) by ring, odd_run (i+1) _ hc,
      show i+1+m-(i+1) = m by omega, Nat.mul_assoc]

theorem three_pow_mod_four (j : ℕ) : 3^j % 4 = 1 ∨ 3^j % 4 = 3 := by
  have : 3^j % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  omega

/-- The last two steps of the merge: `T^2 (Y-1) = T^2 (3Y-1)` when `Y % 4 = 3`. -/
theorem merge_tail (Y : ℕ) (hY : Y % 4 = 3) :
    shortcutStep^[2] (Y - 1) = shortcutStep^[2] (3*Y - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, Y = 4*a+3 := ⟨Y/4, by omega⟩
  rw [show 4*a+3-1 = 2*(2*a+1) by omega, show 3*(4*a+3)-1 = 2*(2*(3*a+2)) by omega]
  change shortcutStep (shortcutStep _) = shortcutStep (shortcutStep _)
  rw [step_even, step_odd, step_even, step_even]

/-- The last two steps when `Y % 4 = 1`: `T^2 (Y-1) = w` and `T^2 (3Y-1) = 9w+2`, `w = (Y-1)/4`. -/
theorem split_tail (Y : ℕ) (hY : Y % 4 = 1) :
    shortcutStep^[2] (Y - 1) = (Y-1)/4 ∧ shortcutStep^[2] (3*Y - 1) = 9*((Y-1)/4)+2 := by
  obtain ⟨a, rfl⟩ : ∃ a, Y = 4*a+1 := ⟨Y/4, by omega⟩
  rw [show 4*a+1-1 = 2*(2*a) by omega, show 3*(4*a+1)-1 = 2*(2*(3*a)+1) by omega,
    show 2*(2*a)/4 = a by omega]
  change shortcutStep (shortcutStep _) = a ∧ shortcutStep (shortcutStep _) = 9*a+2
  rw [step_even, step_even, step_even, step_odd]
  constructor <;> omega

/-- **(a) The adjacent merge lemma.** If `1 ≤ k` and `q % 4 = 3^k % 4`, then
`T^(k+2) (2^k q - 2) = T^(k+2) (2^k q - 1)`. -/
theorem adjacent_merge (k q : ℕ) (hk : 1 ≤ k) (hq : q % 4 = 3^k % 4) :
    shortcutStep^[k+2] (2^k*q - 2) = shortcutStep^[k+2] (2^k*q - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have hq1 : 0 < q := by
    have : 3^(j+1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    omega
  have hY : (3^j*q) % 4 = 3 := by
    rw [pow_succ, Nat.mul_mod] at hq
    rw [Nat.mul_mod, hq]
    rcases three_pow_mod_four j with h | h <;> rw [h]
  obtain ⟨hL, hR⟩ := adjacent_values (j+1) q (j+1) hq1 (by omega) le_rfl
  rw [show j+1-1 = j by omega, Nat.sub_self, pow_zero, Nat.mul_one] at hL
  rw [Nat.sub_self, pow_zero, Nat.mul_one] at hR
  rw [show j+1+2 = 2+(j+1) by omega, iterate_add_apply shortcutStep 2 (j+1),
    iterate_add_apply shortcutStep 2 (j+1), hL, hR, pow_succ, show 3^j*3*q = 3*(3^j*q) by ring]
  exact merge_tail (3^j*q) hY

/-- The other case of Lemma 1: if `q % 4 = 3^(k+1) % 4`, the pair becomes `(w, 9w+2)` with
`w = (3^(k-1) q - 1)/4` at clock `k+2`. -/
theorem adjacent_split (k q : ℕ) (hk : 1 ≤ k) (hq : q % 4 = 3^(k+1) % 4) :
    shortcutStep^[k+2] (2^k*q - 2) = (3^(k-1)*q - 1)/4 ∧
    shortcutStep^[k+2] (2^k*q - 1) = 9*((3^(k-1)*q - 1)/4)+2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have hq1 : 0 < q := by
    have : 3^(j+1+1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    omega
  have hY : (3^j*q) % 4 = 1 := by
    rw [pow_succ, pow_succ, Nat.mul_mod, Nat.mul_mod (3^j) 3] at hq
    rw [Nat.mul_mod, hq]
    rcases three_pow_mod_four j with h | h <;> rw [h]
  obtain ⟨hL, hR⟩ := adjacent_values (j+1) q (j+1) hq1 (by omega) le_rfl
  rw [show j+1-1 = j by omega, Nat.sub_self, pow_zero, Nat.mul_one] at hL
  rw [Nat.sub_self, pow_zero, Nat.mul_one] at hR
  rw [show j+1+2 = 2+(j+1) by omega, iterate_add_apply shortcutStep 2 (j+1),
    iterate_add_apply shortcutStep 2 (j+1), hL, hR, show j+1-1 = j by omega, pow_succ,
    show 3^j*3*q = 3*(3^j*q) by ring]
  exact split_tail (3^j*q) hY

/-! ## 2. Paper row 18717 for every cofactor -/

theorem base30 : shortcutStep^[30] 201710118513113 = 410843668 := by decide +kernel
theorem slope30 : shortcutSlope 30 201710118513113 = 2187 := by decide +kernel
theorem base14 : shortcutStep^[14] 113994523 = 410843669 := by decide +kernel
theorem slope14 : shortcutSlope 14 113994523 = 59049 := by decide +kernel
theorem base25 : shortcutStep^[25] 80528665599 = 103309601563 := by decide +kernel
theorem slope25 : shortcutSlope 25 80528665599 = 43046721 := by decide +kernel
theorem base29 : shortcutStep^[29] 22412235390346 = 91298593 := by decide +kernel
theorem slope29 : shortcutSlope 29 22412235390346 = 2187 := by decide +kernel

/-- The upper arm at clock 30: `T^30 (9B-1) = y - 1`, `y = 410843669 + 3^18 t`. -/
theorem upper_thirty (t : ℕ) :
    shortcutStep^[30] (9*(196608*(113994523+107495424*t)+212362)-1) = 410843668 + 3^18*t := by
  have e : 9*(196608*(113994523+107495424*t)+212362)-1 = 201710118513113 + 2^30*(177147*t) := by
    rw [show (2:ℕ)^30 = 1073741824 by norm_num]
    omega
  rw [e, shortcutIterate_add_pow, base30, slope30]
  ring

/-- The source at clock 14: `T^14 n = y = 410843669 + 3^18 t`. -/
theorem source_fourteen (t : ℕ) :
    shortcutStep^[14] (113994523+107495424*t) = 410843669 + 3^18*t := by
  rw [show 113994523+107495424*t = 113994523 + 2^14*(6561*t) by ring, shortcutIterate_add_pow,
    base14, slope14]
  ring

/-- The lower arm at clock 29: `T^29 B = 91298593 + 86093442 t`. -/
theorem lower_twentynine (t : ℕ) :
    shortcutStep^[29] (196608*(113994523+107495424*t)+212362) = 91298593+86093442*t := by
  rw [show 196608*(113994523+107495424*t)+212362 = 22412235390346 + 2^29*(39366*t) by ring,
    shortcutIterate_add_pow, base29, slope29]
  ring

/-- The smaller ordinary predecessor of n-57d4c4317c: `T^25 (y0 u) = n` on `t = 960+6561u`. -/
theorem predecessor_twentyfive (u : ℕ) :
    shortcutStep^[25] (80528665599+549755813888*u) = 113994523+107495424*(960+6561*u) := by
  rw [show 80528665599+549755813888*u = 80528665599 + 2^25*(16384*u) by ring,
    shortcutIterate_add_pow, base25, slope25]
  ring

/-- The upper merge receipt, for every cofactor `t`: if `y + 1 = 2^k q` with `1 ≤ k` and
`q % 4 = 3^k % 4`, then `T^(32+k) (9B-1) = T^(16+k) n`. -/
theorem upper_merge (t k q : ℕ) (hk : 1 ≤ k) (hy : 410843670 + 3^18*t = 2^k*q)
    (hq : q % 4 = 3^k % 4) :
    shortcutStep^[32+k] (9*(196608*(113994523+107495424*t)+212362)-1) =
      shortcutStep^[16+k] (113994523+107495424*t) := by
  have e1 : 410843668 + 3^18*t = 2^k*q - 2 := by omega
  have e2 : 410843669 + 3^18*t = 2^k*q - 1 := by omega
  rw [show 32+k = (k+2)+30 by omega, iterate_add_apply shortcutStep (k+2) 30, upper_thirty, e1,
    adjacent_merge k q hk hq, ← e2, ← source_fourteen t,
    ← iterate_add_apply shortcutStep (k+2) 14, show k+2+14 = 16+k by omega]

/-! ## 3. The receipts and the comparison on the refinement `t = 960+6561u` -/

/-- **(b) The five receipts.** -/
theorem merge_receipts {u k q t n B : ℕ} (ht : t = 960+6561*u)
    (hn : n = 113994523+107495424*t) (hB : B = 196608*n+212362) (hk : 1 ≤ k)
    (hy : 410843670 + 3^18*t = 2^k*q) (hq : q % 4 = 3^k % 4) :
    shortcutStep^[32+k] (9*B-1) = shortcutStep^[16+k] n ∧
    shortcutStep^[25] (80528665599+549755813888*u) = n ∧
    196609*(80528665599+549755813888*u) ≤ B ∧
    shortcutStep^[29] B = 91298593+86093442*t ∧
    196609*(91298593+86093442*t) ≤ B := by
  subst hB hn
  refine ⟨upper_merge t k q hk hy hq, ?_, ?_, lower_twentynine t, by omega⟩
  · rw [ht]
    exact predecessor_twentyfive u
  · rw [ht]
    omega

/-- **(c) The comparison.** For every shortcut-invariant `P` whose labels agree with `P 1` on
`0 < x`, `196609 x ≤ B`, the parent `B` satisfies `Q P B`, i.e. `P B ↔ P (9B-1)`. -/
theorem merge_comparison {u k q t n B : ℕ} (ht : t = 960+6561*u)
    (hn : n = 113994523+107495424*t) (hB : B = 196608*n+212362) (hk : 1 ≤ k)
    (hy : 410843670 + 3^18*t = 2^k*q) (hq : q % 4 = 3^k % 4)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (paid : ∀ x, 0 < x → 196609*x ≤ B → (P x ↔ P 1)) :
    TriplingOneFamilySparseRequests.Q P B := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := merge_receipts ht hn hB hk hy hq
  have lower : P B ↔ P 1 := by
    have h := OneFamilyChainEndToEnd.label_iterate hp 29 B
    rw [r4] at h
    exact h.trans (paid _ (by omega) r5)
  have source : P n ↔ P 1 := by
    have h := OneFamilyChainEndToEnd.label_iterate hp 25 (80528665599+549755813888*u)
    rw [r2] at h
    exact h.symm.trans (paid _ (by omega) r3)
  have upper : P (9*B-1) ↔ P 1 := by
    have h1 := OneFamilyChainEndToEnd.label_iterate hp (32+k) (9*B-1)
    have h2 := OneFamilyChainEndToEnd.label_iterate hp (16+k) n
    rw [r1] at h1
    exact (h1.trans h2.symm).trans source
  exact lower.trans upper.symm

/-! ## 4. Literal Step at the original rank -/

/-- The merge parents on the refinement `t = 960+6561u` of row 18717. -/
def MergeParent (B : ℕ) : Prop :=
  ∃ u k q, 1 ≤ k ∧ 410843670 + 3^18*(960+6561*u) = 2^k*q ∧ q % 4 = 3^k % 4 ∧
    B = 196608*(113994523+107495424*(960+6561*u))+212362

/-- **Literal `StepOn MergeParent`** at the original sparse rank `V`. -/
theorem stepOn_merge : OneFamilyResidual.StepOn MergeParent := by
  intro P hp B _ sB mem below
  obtain ⟨u, k, q, hk, hy, hq, hB⟩ := mem
  have rankB : OneFamilyChainEndToEnd.V B = B := TriplingOneFamilySparseRequests.rank_at_sparse sB
  refine merge_comparison (u := u) rfl rfl hB hk hy hq hp (fun x px fee => ?_)
  have cash : 196609*x ≤ OneFamilyChainEndToEnd.V B := by
    rw [rankB]
    exact fee
  exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds hp below px cash

/-- `noDivergentOrbit` is equivalent to the band comparison with `MergeParent` removed. -/
theorem noDivergentOrbit_iff_band_except_merge :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → OriginalSparseFirstFailure.Sparse B →
        TriplingForwardBandResidual.ResidualBand B → ¬ MergeParent B →
          TriplingOneFamilySparseRequests.Q HasBoundedOrbit B :=
  OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except stepOn_merge

/-- The conjecture is equivalent to Step on the band with `MergeParent` removed. -/
theorem collatz_iff_band_except_merge :
    (∀ n, 0 < n → ReachesOne n) ↔
      OneFamilyResidual.StepOn
        (fun B => TriplingForwardBandResidual.ResidualBand B ∧ ¬ MergeParent B) :=
  OriginalSparsePaidUpper.collatz_iff_band_except stepOn_merge

#print axioms adjacent_merge
#print axioms adjacent_split
#print axioms upper_merge
#print axioms merge_receipts
#print axioms merge_comparison
#print axioms stepOn_merge
#print axioms noDivergentOrbit_iff_band_except_merge
#print axioms collatz_iff_band_except_merge

end CollatzConjecture.AdjacentMergeRow18717
