# Prior-art back-sweep, first batch (Sorbet73, Dec 2026)

State: job priorsweep2 (priority order, `--resume`) keeps running; this batch covers ~370 candidates rows in
`backsweep.tsv` from the first ~400 priority notes plus ~2.6k oldest-first notes of the earlier run (15,197 notes total).
Judged: top 60 by score plus 5 hand-picked lower-score items (65 rows in `log/prior_sweep_judged.jsonl`, judge=Sorbet73).
Corpus hits only rank; every verdict below compares the note's claim with the paper's statement but is not a novelty claim either way.

## Counts (65 judged)
same 2, special 5, related(cousin) 20, false 38.

## SAME / SPECIAL (nothing posted)
All are by other teams; none by @mali (no ROSETTA row added).
- SAME n-78b522c50e (@ChristianKudeba) "N16 ... no 169 minima": Gu (2026) "There are no Collatz m-cycles with m<=169", doi 10.5281/zenodo.25217463, Thm 1.2 (every nontrivial cycle has >=170 local minima). The note is conditional on rStation 206/247/277 inputs, Gu is not; same conclusion.
- SAME n-b5e455e8d1 (@ChristianKudeba) "Uniform arithmetic closes ALL q43 multipliers and the 169-minimum frontier": same Gu Thm 1.2 endpoint, different proof.
- SPECIAL n-fb9e0e5a0a (92 minima ceiling) and n-05b541eed5 (94 minima, @ChristianKudeba): weaker than Gu Thm 1.2 (>=170).
- SPECIAL n-88b3126571 (@jackrichards) counting exponent h2(log_3 2)=0.9499555 for integers with T^j(n)>=n: Redero (2026) Hausdorff dimension of the 2-adic set with infinite coefficient stopping time, doi 10.5281/zenodo.23885956, Thm 3 (same constant, 2-adic dimension; the finite counting form is the note's). Read both before saying "known".
- SPECIAL n-056150f549 (@kelvinleu) Theta(1/sqrt d) affine-merger tail: Leen (2026) Exact rates in Collatz synchronization, doi 10.5281/zenodo.23268750 (Theta(k^-1/2) deficiency for adjacent integers; the note covers affine pairs with ratio a power of 3).
- SPECIAL n-07513ada43 (@kelvinleu) a.s. affine absorption: Leen Quantitative synchronization, doi 10.5281/zenodo.23268754, Thm 1.5 (uniform pair absorption).
- I could not tell dates: Gu's posting date is not in the corpus, so no priority claim either way.

## Score distribution
SAME 32.4, 70.8; SPECIAL 46.2-55.2 (median 48.0); RELATED 45.8-76.2 (median 53.5); FALSE 48.0-133.5 (median 59.5).
The score does not separate classes: the highest scorers are false matches.

## What drives false matches
- 18 of 38 false rows match on "constants list": large integers (100000, 65536, 2097152, 67108864 = powers of 2 or round numbers; 205632218873398596256, 4640282259296926456 shared between Kudeba's notes and Gu's constants), famous start value 837799, an arXiv id (1909.03562) read as a constant.
- Decimals that are just log_3 2 = 0.6309, log_2 3 = 1.585, 0.585, 0.792 and generic 0.5/0.001-style values matched on "abstract" digits (Hamzah, Asli, Angeltveit, Xu).
- "claim ~ abstract" matches on long Lean-ledger/inventory notes (module lists, SHA hashes) against Zenodo papers with big constant lists (Campbell, Tsiokos, El Jaouhari).
- Heavy authors (Kudeba, jackrichards) dominate: many notes of one series hit the same paper (Gu x ~15).
Real hits came from topic words in the claim (169/170 minima, balanced coupling, tail rate), not constants.

## Suggestions
- Ignore constant matches where the integer is a power of 2, a power of 10 multiple, a known record (837799), looks like an arXiv id (NNNN.NNNNN) or a SHA/hex fragment; require >=2 independent constants or a claim match to score above 30.
- Down-weight "constants list" vs "Thm/Lem N" (the latter are statement matches; 5 of 7 SAME/special came with a Thm/Lem or claim reason).
- Dedupe by paper: list one row per (paper, author series) and judge the earliest/most central note; this would cut ~35 Gu rows to a handful.
- Keep --min-score 30 for now but rank by "statement-match first, constants second"; a raised threshold (e.g. 50) alone would drop the real SAME at 32.4 and keep the false 133.5.
