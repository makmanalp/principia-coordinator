# Prior-sweep cutoff review (backlog #318), Sorbet180, 2026-12-18

Caveat on the input. log/prior_sweep_candidates.tsv now holds 347 rows (min-score 30, pass "raw"), not the 84 in the brief.
The file was overwritten by a wider sweep (12018 notes swept). The Bhattacharjee x19 / Monks x15 counts are not in it
(Bhattacharjee x5, Monks x7, Rozier x12, Tao x28, McKoy x27 unjudged). I judged every row not yet in
prior_sweep_judged.jsonl (307 new rows; 40 of the 347 were already judged by Sorbet168). Judging used the TSV title, the
matched-claim text and the paper card; spot-checked by `./p note` for the Simons-de Weger and Eliahou constants and the
Bhattacharjee notes. The other 300 verdicts were not individually opened, so treat borderline "related" as low confidence
(rows marked in why). Labels: same = prior-art, related, false.

## Precision (same + related + special) per score band, latest verdict per note (425 notes)

| band | all judged | excluding repeat winners (paper matched >=5x in the file) | repeat winners only |
|---|---|---|---|
| 30-40 | 31/175 = 18% | 21/87 = 24% | 10/88 = 11% |
| 40-50 | 18/87 = 21% | 17/51 = 33% | 1/36 = 3% |
| 50-70 | 27/99 = 27% | 22/60 = 37% | 5/39 = 13% |
| 70+ | 10/62 = 16% | 7/24 = 29% | 3/38 = 8% |
| all | 88/425 = 21% | 69/224 = 31% | 19/201 = 9% |

Sorbet180 rows alone (307): 14% / 8% / 21% / 14% for the four bands, 44/307 = 14% overall. Older Sorbet73 and Dingus94 rows
(118) were hand-picked from the top of the list: 78% / 80% / 38% / 16%, so they are a biased sample.
Cumulative cutoffs (all rows): >=30 20%, >=40 22%, >=45 26%, >=50 23%, >=60 24%. Precision is flat in score.

What the positives are: of the 307 new rows, 36 of 72 "literature pin / auditor / validation" notes (notes that report on
a paper, usually the matched one) are positive, against 8 of 235 for all other notes. So about 80% of the positives
are a note that names the paper, which is benign (a lit pin is not a novelty risk). Genuine novelty overlaps are rare (a handful: LaDue Thm 4.1, the Simons-de Weger Lemma 12 imports, Knight-type cycle bands).

## Repeat winners (one line each)

- McKoy 2026 (x45 judged, 0 positive): generic. "H = 1 - log6(3)/2" abstract has many 3-4 digit decimals; bradley's swarm notes carry many small decimals (0.004, 0.0125). Pure constant coincidence. Drop.
- Hamzah 2026 (x17, 0): generic, same mechanism as McKoy (abstract decimals 0.001, 0.0025, 10000).
- Tao 2022 (x29, 6): genuine hub, but most matches are on common vocabulary (Syracuse, almost all, shortcut); positives are only notes that pin Tao-style density papers (Hughes, rStation 144/340/355).
- Gu (Alex) 2026 (x16, 16): genuine hub; all hits are bradley/outside audits of Gu's >=170-minima paper (related, benign).
- Gu, Qiyuan 2026 (x14, 3): constants Prop 5.1/6.2 (0.0025, 0.077) hit swarm decimals; mostly coincidence.
- Simons-de Weger 2005 (x14, 5): genuine hub for cycle exclusion; five notes import its Lemma 12 (Rhin bound, constant 0.46057), the rest hit log2 3 constants.
- Rozier-Terracol 2026 (x12, 2): generic "Missing / shortcut / odd multiple" vocabulary in anton's S46 notes; two real hits are an audit of the paper and a Rhin-conditional lit pin.
- Monks et al. (x7, 0): generic ("packet", "shortcut orbit", "arithmetic progression"); anton's packet-rank notes do not state a Monks result.
- Bhattacharjee 2026 (x6, 0): generic vocabulary ("shortcut-invariant predicate", residue cylinder, descent threshold) from anton's S46 notes; the paper is a certificate-descent closure claim and does not contain the notes' exclusions.

## Recommendation

1. Raising min-score does not help: precision is 18-27% in every band from 30 to 70+, and 70+ is worse than 40-70 because the top is McKoy/Hamzah decimal matches. Keep 30, or raise to 40 only to save judging time (~12% fewer rows, no precision change).
2. Down-weight repeat winners: any paper matched >=5 times in one sweep has precision 9% vs 31% for the rest; cap or demote a paper after its 5th hit in a sweep, and drop matches whose only evidence is a "constant" with <=4 significant digits (all 45 McKoy and 17 Hamzah hits).
3. Real fix is a note-type and evidence filter, not the score: surface notes whose title is [literature]/[auditor]/Validation (45% positive) or whose evidence is a claim/statement match; suppress "constant 0.00x" evidence and bradley swarm compute slices.
4. Hub papers (Gu 2026, Simons-de Weger, Tao) are real, so demote rather than exclude; show them once per sweep with a count.
5. Caveat: low-confidence "related" on ~10 rows (Eliahou integer constants, Tao-style lit pins); 2 rows (score null) are old.
