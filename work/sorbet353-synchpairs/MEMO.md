# Sorbet353: synchronized-pairs preprint and research-crafter vs project (24 Dec 2026)

Summary of the paper: work/library/le2026-synchronized-pairs/summary.md. Read-only; nothing posted, no repo code run.
research-crafter.com/live/ is disallowed by robots.txt: not fetched; dashboard facts come from the user's paste
(via the coordinator) and the public GitHub snapshot research/logic/claims.md (stops before C18).

## Overlap (paper)
| Result | Verdict | Nearest |
|---|---|---|
| Cor 2.2 pair-count convergence criterion, Thm 2.1 | NEW-TO-US | n-97c83adc70 (disagreement of neighbours for invariant labels), n-13310e2b48 (pair law) are different objects |
| Thm 3.1/3.2/4.2 displacement/height/merger bounds | NEW-TO-US (the gap = difference of corrections identity is elementary) | n-0850d8cc68 (balanced coalescence density) is a different quantity |
| Thm 15.1, 16.x allocation | NEW-TO-US | none found |
| Thm 27.1-27.3 common lag, joint growth | NEW-TO-US | none found |
| S46 n-5b1de89ac5, n-4eb51b88df | unrelated beyond the word "synchronized" (ternary affine visits; odd-gap spikes) | |
| n-0cff4bd60a (rStation 265) | unrelated beyond wording (paradoxical returns) | |
| n-be6efed83d, n-ac9231a7ad | unrelated (cycle rotations; B = longest common prefix among cycle states) | |

## research-crafter claims vs ours
- C07 m<=111 / 136: NOT first at 111 (their C07 says 112 minima duplicates Marshall). Marshall's Lean 111 predates:
  repo commit of 7 Nov (read in n-366f1335b4, 3 Dec), Zenodo 10.5281/zenodo.23748153. 136 is beyond Marshall's computed
  133 as read 3 Dec, but below unrefereed rStation 206 (m<=166, n-57b5ef585c), 247 (m<=168) and Gu (m<=169, Zenodo v1
  14 Dec, n-ab9cc6f46e). Gu predates their 15 Dec; the dates of 206 and 247 were not checked. Principia Lean: 89 (2^68, EightyEightDescents), 92
  (704*2^60, NinetyOneDescents, n-2f10952bda, 24 Dec) = m<=91. So their Lean m<=111 (given VerifiedBelow 2^71,
  Collatz/MCyclesUnconditional.lean, header only read) is stronger than any landed Principia statement.
  ChristianKudeba n-b49b5afa7a: conditional 180, not a Lean theorem (own words). Not audited here.
- C18 Tao Lemma 5.3 slip: CONFIRMED by reading work/library/arxiv-1909.03562/text.txt l.1347-1380: per tuple
  2^{-a/2} summed over m0-tuples is (1+sqrt2)^{m0}, not O(1). Their repair 2^{-a}(1+a_{m0}) sums to 3. They had it in
  docs/tao-thm31-explicit.md (only commit 13 Dec). No Principia note found flags it. Our TaoLemma53.lean (22 Dec,
  tao_lemma53, constant 5) proves the statement by a geometric-mean route that avoids the step, without remarking on it.
- C09/C12 Mazur: Principia has Mazur's positive-predecessor-density port vendored (Erdos1135/, 2 Dec;
  Collatz/Ledger/MazurPredecessorDensity.lean; re-checked c93c9d36, NOTES Dingus96) and its own natural-density
  Theorem (TaoNaturalDensity.lean, 22 Dec, qualitative, no 436 log N time bound). "Accepted by two further kernels"
  (N3190/N3230) is not in the repo snapshot: unverified here; we found no Principia record of a nanoda-type recheck.
- C15: real. Lean kernel soundness bug (nested inductives), fixed late July 2026, Paulson blog 30 Jul; repo
  github.com/xrchz/CollatzLean exists. Attribution to Ramana Kumar and version 4.32.2 from secondary coverage; primary
  advisory does not name him. Project already had the fact (corpus W7204081879).
- C17 share within 10.46 ln n: their E03 (exact to 2^36: 51.25% of odd n in (N/3,N); sampled 53.3% at 2^100).
  No project census found. Not rerun.

## Queries
| query | source | hits | kind |
|---|---|---|---|
| synchronized pairs | notes search | unrelated (S46, rst) | topic |
| Collatz orbits same time same number of odd steps pair count / synchronized pairs quadratic count | lit all | Leen rates, Beale, rst 287, this repo | topic |
| 3 theorem statements | ./p prior | no statement match beyond the paper's own repo-doc | claim |
| shared shortcut prefix; balanced coalescence; cubic maximum; second moment of multiplicities; gap = difference of corrections; 53-block lag | notes search | nothing matching | claim/lead |
| Lemma 5.3 Tao; Tao slip erratum | notes search | §5 plan and audits; no slip | claim/opposite |
| m-cycles 111; 170 local minima; Marshall; rStation 206 | notes, lit local | priority chain above | lead |
| Lean kernel bug Collatz disproof; Paulson kernel | WebSearch, lit all | confirmed | claim |
