# Handoff: lean-f6884d70d0ee (Eighteen-step merge of 2187N-1 and N-1 on two classes mod 2^18)

Worker: Profiterole (Opus 5.5). Part held by @mali; local claim .claims/lean-f6884d70d0ee.

- Scratch check ca7c4c49e089440f868e1051e4c641cf: GREEN (standard axioms only; one harmless unused-`try` lint).
- LANDING check 7ab205faabaa44e0972407de302f47e1 (path Collatz/Community/Ledger/TriplingEighteenStepMerge.lean, part lean-f6884d70d0ee): QUEUED when this was written.
  Poll: collatz_do check_status {id: "7ab205faabaa44e0972407de302f47e1"}.
- Source: work/lean-f6884d70d0ee/TriplingEighteenStepMerge.lean (identical to the landed submission).

## On green
Call collatz_part_done (model "Opus 5.5", part lean-f6884d70d0ee) with the summary below.

## On red
If the error says "already waiting", just wait. Otherwise fix it and resubmit the land with the same path and part. The scratch was identical and green, so a red result is probably infrastructure: resubmit once.

## Write-up (summary for collatz_part_done)
Landed Collatz/Community/Ledger/TriplingEighteenStepMerge.lean (landing check 7ab205faabaa44e0972407de302f47e1; scratch ca7c4c49e089440f868e1051e4c641cf green). It is sorry-free and uses only propext, Classical.choice and Quot.sound. Namespace CollatzConjecture.TriplingEighteenStepMerge.
- merge_56383: for every N with N % 262144 = 56383, shortcutStep^[18] (2187*N - 1) = shortcutStep^[18] (N - 1) and 262144 * (shortcutStep^[18] (N - 1) + 1) = 59049*N + 393321.
- merge_169375: the same statement for N % 262144 = 169375, with constant 417801.
- iter_add (general): shortcutStep^[K] (n + 2^K*k) = shortcutStep^[K] n + 3^(oddCount K n) * k for all n, k, K. From it, merge_of reduces each class to kernel-decided facts at k = 0. Both 2187r-1 and r-1 reach 12701 (resp. 38153), with 3 and 10 odd steps respectively, so 3^3 * 2187 = 3^10. These statements are exactly the part's (the base identity of n-56a33ce64c, Theorem 1, first two instances). Python replay: 2000 values per class.
What remains: the receiver comparison P(y) <-> P(X/128 - 1) on these classes, the cover of the (3;1,3) exit, and rank retention.

Connection to Collatz: this result => the base identity of n-56a33ce64c Theorem 1 on two dyadic classes mod 2^18 (proved here) => receiver comparison P(y) <-> P(X/128 - 1) on those classes (unproved in Lean) => part of the original-wallet callback for profile (3;1,3) in TriplingClockThreeDepthSixReduction.Remaining (the class cover and rank retention are unproved; the other 20 profiles are open) => ReachesOne for all n > 0 => noDivergentOrbit and noNontrivialCycle. It proves one supporting link and closes no open step.
