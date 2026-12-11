# HANDOFF lean-5a5bf2ebf8de (Pandoro13 -> fresh worker)

Draft: work/lean-5a5bf2ebf8de/MixedPhaseSixWide.lean (the exact source submitted for landing).
LANDING IN FLIGHT: check 7515430fed6141a2b9ec114ae2db5f84, land=true, path Collatz/Community/Ledger/MixedPhaseSixWide.lean, part lean-5a5bf2ebf8de.
A background loop writes the verdict to work/lean-5a5bf2ebf8de/wait2.out (or poll: ./p wait --check 7515430fed6141a2b9ec114ae2db5f84 --wake 270 --part lean-5a5bf2ebf8de --thread "Lean: Extend phase-six one-donor contacts beyond the discoun").

Earlier scratch check 0b4b32af9b8f45faa6a3543995c39da6 had 4 local errors, all fixed in the draft:
- donor_upper: `congr 1` hit a whnf heartbeat timeout -> replaced with `exact congrArg (fun n : ℕ => n-1) (by ring)` (two places)
- separated, final omega: the `2^h` atom had no sign fact -> added hU : 2^h*U < 2^h*(U+1), dropped the rw [Nat.mul_add]
- horizon: the gpos omega needed r<11 -> added an (rlt : r < 11) argument
- core: 817 ≤ a (frontier size) -> core now takes 817 ≤ a; range_open proves it from seed ≥ 1 (fin_cases)
Everything else elaborated (no other errors in that check).

If GREEN: call collatz_part_done (draft below). If RED: fix the listed lines in the draft (edit the file, don't retype it), then reland to the same path.

## part_done draft
Landed Collatz/Community/Ledger/MixedPhaseSixWide.lean (check 7515430f…), namespace CollatzConjecture.MixedPhaseSixWide. source a u = 2^a*u-12, donor a u = 2^a*u-21, a = exponent (sourceParameter i t) on the 17 MixedPhaseSixContacts cells.
- source_lower / donor_upper / terminal / comparison: the MixedPhaseSixOrbit endpoints for any positive u (Mersenne 3^(a-8)u, terminal v·u); the short odd joins use u≡1 mod 4.
- contacts: every landed finite affine contact holds for u≡1 mod 2^17 (it reuses the certificate MixedPhaseSixContacts.validation).
- phase / price_of_row / donor_price_of_row / donor_receipt: B≡244 mod 576 and D≡235 mod 1152, so W(B)=81000B and W(D)=81000D<W(B); also D≡1 mod 9.
- family (at the discounted rank R) and family_original (at W): for 0<u, u≡1 mod 1179648, TriplingAgreementBelowWith ⇒ P B ↔ P(9B−1).
- range_open: for 2^(4g−2)<u<2^(4g−1), g=(a−9)/11: B satisfies ¬2^19∣56+72k (the 224 physical row), ¬MixedThreeHelperRank.Bundle, accepts B=false, ¬HeightThreeTernaryTrade.Bought, and (ExactGateIndependentCriterion.frontier B).Nonempty. The lower arm stays ≥ B/12 through clock a+h (3^(11g+5+r) ≥ 2^(15g+7+r)), and the arms are strictly separated at a+h (upper·2^h ≤ 3^(11g+4+r)u−2^h < lower·2^h).
- cofinal: witness u=1+9·2^(h−3) above every bound, in each cell.
- criterion: (∀n>0, n≡1 mod 9 → P n ↔ P(9n−1)) ↔ Remaining P, where Remaining is MixedPhaseSixCriterion.Remaining with ¬Wide added to the 244-row branch. strengthens: old Remaining ⇒ new Remaining (covered_wide: old Covered ⊆ Wide). No weight change.
Connection to Collatz: the new criterion removes every Wide source (a cofinal family outside the discounted Bundle that still had a nonempty frontier) from the open 244-row obligations at the same rank. Remaining P ⇒ global residue agreement ⇒ ReachesOne via OneFamilyEvenCoverLow0.collatz_iff_low0 ⇒ noDivergentOrbit and noNontrivialCycle via Reduction.open_steps_of_collatz. The open link is still Remaining P itself (the other frontier gates). This result reduces that link; it does not prove it.
