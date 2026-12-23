# 02-rotated-cuts.tex: suggested changes

- (a) `\sources`, new paragraph after "No suitable decomposition is known for every possible cycle.", first three sentences. (b) Added: "The lower inequality~\eqref{lower} is a $2$-adic counterpart of \noteref{6a6e674a10}{@ChristianKudeba's $3$-adic spacing of repeated blocks} (\texttt{CycleBlockArithmetic.common\_prefix\_denominator\_bound}, 2 December) and of \noteref{758543f60a}{@erichou's two-sided pair bound}. The new step here is the rotation. \noteref{a7f8b502a0}{@alfredrossi's rotation-comparison series} is a neighbouring use of rotations of a cycle word." (c) [audit 3c86a500]
- (a) Same paragraph, next two sentences. (b) Added: "The project's Lean ledger files of 2 December, \texttt{BlockUnitDenominators}, \texttt{DyadicBlockDenominators} and \texttt{BalancedHalfTurnDenominatorBound}, give exponential denominator bounds for block words. The last of these credits Santiago Armstrong's repository." (c) [audit 3c86a500]
- (a) Same paragraph, last sentence. (b) Added: "For comparison with the effective claim here, \href{https://rstation.ai/problems/collatz/papers/216/v1}{rStation 216, \emph{Effective denominator growth for two-interval Collatz rotation codings}} (24 November 2026) gives an effective exponential lower bound on the same denominator when the word is a rotation coding by at most two intervals, by a different method." (c) [sweep 1c11f1f9]

## Unsure / not done

- R3 not done, by instruction: the 3c86a500 reply says "the corollary says q > n, but the proof gives log2 q >= 3n - O(log n)". Changing the corollary would strengthen a statement, so it is left as is for the authors.
- The 2 December ledger files are named in \texttt only, with no links: AUDIT-independent.md gives no file paths, so I did not guess URLs. The audit's further request (say how the draft's family relates to those files) is a mathematical comparison and was not attempted.
- Handles (@ChristianKudeba, @erichou, @alfredrossi) are used instead of real names, since the sources give no real names; the dates "2 December" (Kudeba) come from AUDIT-independent.md. The erichou note's date (22 Dec) was left out to keep the sentence short.
- Not done (outside the item list): the audit's slack-factor-2 remark and the provenance question for the rotation argument.
