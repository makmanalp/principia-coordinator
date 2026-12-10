import Collatz.Community.Ledger.ThreeAlignedDefect
import Collatz.Community.Ledger.ThreeOriginalPrices
import Collatz.Community.Ledger.TriplingNineStackedThreeRankChange

/-! # The aligned 314-to-224 purchase at the landed residue rank

`TriplingNineStackedThree.residueRank` (TriplingNineStackedThreeRankChange) makes the aligned
row-224 companion `c = 3b - 2` of every row-314 parent `b = 82 + 288 h` strictly cheaper than `b`
(`aligned_224_lt`). `ThreeAlignedDefect.aligned_defect` shows that the label identity of that
purchase is one adjacent-grade gate, and `aligned_transfer` pays the gate with the ladder parent
`D (j+1) n`. This file checks the two prices at `residueRank` and concludes the callback from
`TriplingAgreementBelowWith residueRank P b`, for every companion height `j ≥ 61`.

At the original rank (`rank b = b` on bottom rows) the companion is above `b`
(`ThreeAlignedDefect.companion`), so no such statement exists there. -/

namespace CollatzConjecture.ThreeAlignedResidueRank

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- **The aligned 314-to-224 purchase closes a row-314 callback at the landed `residueRank`.**
Let `b = 82 + 288 h` be a row-314 parent whose aligned row-224 companion `c = 3b - 2` has
height `j ≥ 61` (`56 + 216 h = 2^j n`, equivalently `2^58 ∣ 7 + 27 h`). Then the callback
`P b ↔ P (9b - 1)` follows from `TriplingAgreementBelowWith residueRank P b` alone.

Two purchases are made below `b`, each strictly cheaper at `residueRank`:
* the aligned companion `c = 244 + 864 h` (`aligned_224_lt`; `residueRank b = residueRank c + 256`);
* the ladder parent `D (j+1) n` of row 224, since `128 D < 128 c < 384 b`.
`ThreeAlignedDefect.aligned_transfer` then gives `Q c → Q (D (j+1) n) → Q b`.

This is the shape of the bottom callback `cb` consumed by
`TriplingNineStackedThree.residue_agreement`. It is a slice of row 314 (the parents of 314
height 2 with `2^58 ∣ 7 + 27 h`); it does not close the row. -/
theorem aligned_q314_residue (h j n : ℕ) (hj : 61 ≤ j) (hk : 56 + 216*h = 2^j*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at hk; omega
    · exact h0
  have h4 : h % 4 = 3 := by
    obtain ⟨q, hq⟩ : ∃ q, 2^j = 32*q :=
      ⟨2^(j-5), by rw [show (32:ℕ) = 2^5 by norm_num, ← pow_add]; congr 1; omega⟩
    have hk2 := hk
    rw [hq, mul_assoc] at hk2
    omega
  have rb : TriplingNineStackedThree.residueRank (82 + 288*h) = 384*(82 + 288*h) := by
    rw [TriplingNineStackedThree.residueRank_314, if_pos h4]
  have hc : P (244 + 864*h) ↔ P (9*(244 + 864*h) - 1) := by
    apply below (244 + 864*h) (by omega) (by omega)
    have lt := TriplingNineStackedThree.aligned_224_lt h
    rwa [show 244 + 288*(3*h) = 244 + 864*h by ring] at lt
  have hg : P (ThreeSourceNormalForms.D (j+1) n) ↔ P (9*ThreeSourceNormalForms.D (j+1) n - 1) := by
    obtain ⟨pos, m9, _⟩ := ThreeOriginalPrices.D_facts (j+1) n (by omega)
    apply below (ThreeSourceNormalForms.D (j+1) n) pos m9
    obtain ⟨r, F, hr, hGF, hD⟩ := ThreeOriginalPrices.D_shape (j+1) n (by omega)
    have hrow : ThreeSourceNormalForms.D (j+1) n % 288 = 244 := by
      rw [hD]
      exact (ThreeGradeLadder.rows 4 2 (31+r) F n (by omega) (by omega) (by omega) (by omega)).2
    have lt : ThreeSourceNormalForms.D (j+1) n < 20 + 2^(31+r+(j-29-r))*n := by
      rw [hD]
      have kk : 3^0*3^F < 2^(j-29-r) :=
        ThreeOriginalPrices.key 8 0 19 F _ (by norm_num)
          (lt_of_lt_of_le (show 3^0*3^19 < 2^31 by norm_num)
            (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega)
      have := ThreeOriginalPrices.price 0 r F (j-29-r) n 7424 hn (by norm_num) kk
      simp only [pow_zero, one_mul] at this
      omega
    have hB : 4*(2^j*n) = 2^(31+r+(j-29-r))*n := by
      rw [show 31+r+(j-29-r) = j+2 by omega]; ring
    obtain ⟨d, hd⟩ : ∃ d, ThreeSourceNormalForms.D (j+1) n = d := ⟨_, rfl⟩
    rw [hd] at hrow lt ⊢
    have rD : TriplingNineStackedThree.residueRank d ≤ 128*d := by
      have e : d = 244 + 288*(d / 288) := by omega
      rw [e, TriplingNineStackedThree.residueRank_224]
      split_ifs <;> omega
    rw [rb]
    omega
  exact ThreeAlignedDefect.aligned_transfer hp h j n (by omega) hk hc hg

end CollatzConjecture.ThreeAlignedResidueRank
