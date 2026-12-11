import Collatz.Community.Ledger.EvenCoverCertCheck1
import Collatz.Community.Ledger.EvenCoverCertCheck2
import Collatz.Community.Ledger.EvenCoverCertCheck3
import Collatz.Ledger.BasinDensityBridge
import Collatz.Ledger.PhaseCorrection

/-! # Low0 alone gives `P n ↔ P 1`: the even-index one-family cover

Certificate: the 12,395 rows of n-7ddf2dd9b7 by @joaobasso (even_rows.tsv, SHA-256 cf27b08ae5aebb0c34ccf4d13e7a3bde4a65ebcb44fdc395ee2f2fc0728ecbf1; audited by @kolpakovalexander, n-a45ce0095a), checked with the format and soundness theorems of @michaelcole's `OneFamilyEvenCoverCore`, re-encoded as a new grammar.

* `bounded_cover_even`: for a shortcut-invariant `P` and `n ≡ 3 (mod 4)`, the comparisons
  `P B ↔ P (9 B - 1)` at the even-index parents `B = 10 + 288 k < 196609 n` give a positive `y < n` with
  `P n ↔ P y`.
* `invariant_of_low0`: the comparisons at every `10 + 288 k` (Low0) give `P n ↔ P 1` for every positive `n`.
* `collatz_iff_low0`: the Collatz conjecture is equivalent to Low0 for `ReachesOne`.

This is a restatement of the conjecture on half of profile (2;1,4): no comparison is proved here. The proofs
follow `OneFamilyReduction` (strong induction; even `n` halves; `n = 4 k + 1` drops to `3 k + 1`), with the
residue tree of the even certificate (`row0` .. `row17`, assembled below by `splitTwo` /
`splitThree`). -/

namespace CollatzConjecture.EvenCoverCert
open CollatzConjecture.OneFamilyEvenCover

/-- The root row: the whole residue tree is certified. -/
theorem root_row {P : ℕ → Prop} (L : Laws P) : AtRow P 0 1 :=
  (splitTwo (r := 0) (h := 1) (splitTwo (r := 0) (h := 2) (row0 L) (splitThree (r := 2) (h := 4) (row1 L) (splitTwo (r := 6) (h := 12) (splitTwo (r := 6) (h := 24) (row2 L) (row3 L)) (row4 L)) (row5 L))) (splitTwo (r := 1) (h := 2) (splitThree (r := 1) (h := 4) (row6 L) (row7 L) (row8 L)) (splitThree (r := 3) (h := 4) (splitTwo (r := 3) (h := 12) (row9 L) (splitTwo (r := 15) (h := 24) (splitTwo (r := 15) (h := 48) (row10 L) (row11 L)) (row12 L))) (splitTwo (r := 7) (h := 12) (splitThree (r := 7) (h := 24) (row13 L) (row14 L) (row15 L)) (row16 L)) (row17 L))))

private theorem step_eq (n : ℕ) : shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

theorem laws_of_invariant {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) : Laws P := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have e : shortcutStep (2 * k) = k := by
      rw [step_eq, if_pos ⟨k, by ring⟩]
      omega
    have := hp (2 * k)
    rwa [e] at this
  · have e : shortcutStep (2 * k + 1) = 3 * k + 2 := by
      rw [step_eq, if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩)]
      omega
    have := hp (2 * k + 1)
    rwa [e] at this

private theorem gateBelow_of {P : ℕ → Prop} {N : ℕ}
    (hq : ∀ k, 10 + 288 * k < 196609 * N → (P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1))) :
    GateBelow P N := by
  intro k hk
  have := hq k (by omega)
  rwa [show 10 + 288 * k = 288 * k + 10 by ring,
    show 9 * (288 * k + 10) - 1 = 2592 * k + 89 by omega] at this

/-- The bounded even-index cover. -/
theorem bounded_cover_even {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) (hn : n % 4 = 3)
    (hq : ∀ k, 10 + 288 * k < 196609 * n → (P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1))) :
    ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y) :=
  smaller_of_root (root_row (laws_of_invariant hp)) n hn (gateBelow_of hq)

/-- The comparisons at even-index parents below `196609 N` settle every `0 < n ≤ N`. -/
theorem invariant_below_of_low0 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (N : ℕ)
    (hq : ∀ k, 10 + 288 * k < 196609 * N → (P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1)))
    (n : ℕ) (pos : 0 < n) (hn : n ≤ N) : P n ↔ P 1 :=
  all_below (laws_of_invariant hp) (root_row (laws_of_invariant hp)) N (gateBelow_of hq) n pos hn

/-- Low0 alone makes every shortcut-invariant `P` constant on the positive integers. -/
theorem invariant_of_low0 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ k, P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1)) (n : ℕ) (pos : 0 < n) : P n ↔ P 1 :=
  invariant_below_of_low0 hp n (fun k _ => h k) n pos le_rfl

/-- Low0 for `ReachesOne` implies the Collatz conjecture. -/
theorem collatz_of_low0
    (h : ∀ k, ReachesOne (10 + 288 * k) ↔ ReachesOne (9 * (10 + 288 * k) - 1))
    (n : ℕ) (pos : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact (invariant_of_low0 hp h n pos).mpr ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

/-- The Collatz conjecture is equivalent to Low0 for `ReachesOne`. -/
theorem collatz_iff_low0 :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ k, ReachesOne (10 + 288 * k) ↔ ReachesOne (9 * (10 + 288 * k) - 1) :=
  ⟨fun a k => ⟨fun _ => a _ (by omega), fun _ => a _ (by omega)⟩,
    fun h n pos => collatz_of_low0 h n pos⟩

#print axioms bounded_cover_even
#print axioms invariant_of_low0
#print axioms collatz_iff_low0

end CollatzConjecture.EvenCoverCert
