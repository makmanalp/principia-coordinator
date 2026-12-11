Part lean-caebe2733071 (M_le_rowZero), held by @mali (Biscottone5).
Scratch check a6247a77bd4a446ba9412f36f798b15c: green.
Landing check 58216a15f55e4563b51c1a92ad5988e1 submitted (land=true, part credited),
path Collatz/Community/Ledger/RowZeroBallotLeBand.lean; source = RowZeroBallotLeBand.lean here.
On green: collatz_part_done with summary below, then tools/finish.py Biscottone5 lean lean-caebe2733071 landed "...".
On red: fix from verdict and re-land (scratch was green, so likely only a name clash).

Summary draft: Landed CollatzConjecture.RowZeroBallotLeBand.M_le_rowZero (L : ℕ) (hL : 8 ≤ L) :
M L ≤ (rowZeroBand L).card, exact target statement. Proof: RowZeroBallotConvolution.counts_eq_cards
(public) writes M L as a filter of the shell [2^(L-2),2^(L-1)); x ↦ bits (L-2) x is injective there
(bits_inj_shell via parityCode_eq_iff_mod_eq), and each image word satisfies Denominator (L-2)
(six_of_counts: the prefix counts 1,2,3,3,4,5 force 111011 = bits 6 39; strict ballot gives the
prefix bounds; terminal 2^(L+3) is the m+5 reserve); RegistryRowZeroWordCount.denominator_count finishes.
Connection to Collatz: M_le_rowZero is the lower side of the row-zero size comparison on the domain of
StepOn Residual4 (open) => OneFamilyResidualLadder.collatz_iff_stepOn_R4 => noDivergentOrbit and
noNontrivialCycle. It only supports that link; StepOn Residual4 remains open.
