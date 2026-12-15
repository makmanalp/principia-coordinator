# Result cards pilot (#227), Sorbet84, 15 Dec 2026

Files: schema.json, validate.py, cards.jsonl (50 cards), query.py, build_cards.py (hand-written, paraphrased card source).
All claims are paraphrases; no statement text is stored. Full text stays local.

## Scope and counts
- Papers: 20 of the top ~70 by PageRank that have local text (Tao, Duran x3, Simons-de Weger, Krasikov-Lagarias, Korec, Sinai, Bernstein-Lagarias, Kontorovich-Sinai, Kontorovich-Miller, Wirsching, Brox, Lagarias-Soundararajan, Thomas, Bocart, Leen x3, Garcia-Tal).
- Skipped, abstract-only or no usable text (44 of the top 70): Lagarias 1985, Terras, Crandall, Garner, Moller, Wirsching book, Lagarias-Weiss, Oliveira e Silva, Lagarias 1990, Eliahou, Barina, Applegate-Lagarias, and others. Terras, Moller, Lagarias 1990, Sander, Buttsworth have a library folder but an empty text.txt.
- Skipped as surveys (no own numbered results): Lagarias bibliographies (2003, 2006), Lagarias 2021 overview, Van Bendegem (philosophy). Replaced by Leen x3 and Garcia-Tal.
- 50 cards, 0 invalid (validator also rejects unknown fields, bad enums, duplicates; negative test done). 21 have project links.
- world_blind: yes 9, no 5, unknown 36. map: C 23, T 12, syracuse 9, generalized 4. kind: 34 theorems.
- Effort: roughly 25 tool calls and ~20 papers in one session; about 3 min of reading per paper, mostly from the INDEX statements plus 1-3 targeted rg lookups. Cost not metered here; my estimate is about $1.5 total (reading ~60k tokens of statements, ~10k tokens of card writing).

## Error modes seen
1. OCR garbage in INDEX statements: statements start mid-sentence (the extractor catches the text after the number, often a proof fragment, e.g. Bernstein-Lagarias "Theorem 3.1" is a proof tail; Sinai Thm 5.1 is a proof fragment). The headline claim had to be recovered from the abstract or an rg of the text. Cards from such papers got confidence 0.55-0.65.
2. Lemmas flood the statement list (Tao 24, Leen 58, mostly lemmas); picking "headline" results needs judgment, ~15% of time.
3. Empty or abstract-only text: 4 of the top-10 PageRank papers are unusable; the most-cited results (Terras, Lagarias 1985, Everett) cannot be carded from the local corpus.
4. Missing statements: Korec 1994 and Bocart have no extracted statements (Korec's is in the abstract and first page, Bocart has none: its result is a numerical observation).
5. Cited-through results: Kontorovich-Miller Thm 5.2/6.1 are quoted from other papers, easy to attribute wrongly; I marked it in the claim text.
6. Hypotheses hidden in OCR (Tao Prop 1.9 and 1.14 conditions) were summarised, not verified; world_blind is "unknown" for 72% of cards because no paper runs a world sweep.

## The five questions
1. All lower bounds on #{n<=x : orbit reaches a} with exponent: `query.py --quantifier lower_bound_count` returns Krasikov-Lagarias 0.84 (Thm 6.1) and Wirsching 0.48 (Thm 3), plus an unrelated cycle-minimum bound. Answered for the two in the corpus; incomplete because Applegate-Lagarias (0.81 etc.), Krasikov 1989 are abstract-only. The `--min-const` filter mixes exponents and thresholds: constants need a typed role.
2. Cycles with k local minima: `--text "local min|m-cycle|descents"` returns Brox finiteness, Simons-de Weger Thm 3 (a),(b),(c) with the m<=68 and 3.39e17 values, linked to n-7abdb27147 and n-9615b13a0c. Answered fully (4 cards).
3. Density statements about T^k on residue classes: `--text "residue|mod "` gives 8 cards, of which 3 are on target (Tao Prop 1.14, Duran Prop 2.2, Thomas mod 18); the rest are noise (a pure probability walk, group-order result). Partly answered: free-text search is crude, an `objects` vocabulary (e.g. "residue class mod 2^k") would help.
4. World-blind but cited as progress: `--world-blind yes --links` returns Tao Thm 1.3, Korec Thm 1, Brox Thm 1.1, Simons-de Weger Thm 3(a), each already linked to our notes. Answered, but only because I assigned `yes` from control 8 and Brox Sec. 4; 36 cards are `unknown`, so the query is a lower bound.
5. Statements matching n-838df1e130 (Leen block theorem): `--link-target n-838df1e130` returns 12 cards (Leen Corollaries 10.4/10.5, Thm 1.4/7.1/8.2, Duran Thm 4.1). Answered, with caveat: the links come from the note's own table plus ./p notes search; I did not re-read each note's statement against the card, so "same" means "the note cites this result" and not "identical statement".

## Recommendation
Scale up, with changes. The records are cheap (about 3 min/paper), schema-checked, and 3 of 5 real questions got useful answers; the other two were limited by corpus coverage and typing, not the schema.
Schema changes:
1. constants: add `role` enum (exponent, density, threshold, bound, rate, count, other) and make `value` numeric where possible, plus a separate `expr` string; otherwise `--min-const` mixes unrelated numbers.
2. Add `project_links[].basis` (verified_statement | note_cites | search_hit) so "same" is not over-read.
3. Add `statement_source` (abstract | text | cited_via) and `ocr_quality` to flag cards read from fragments.
4. Split quantifier "other" (21 of 50 cards): add `distributional` (limit laws, mixing), `structural` (permutation orders, exact identities), `rate`.
5. Add `world_blind` values `not_applicable` (pure probability) vs `unknown`.
6. Add a `normalised_map` for Syracuse vs T vs C.
Scale-up plan: first fix the corpus, since 44 of the top 70 papers are unusable (refetch PDFs: Terras, Lagarias 1985, Moller, Crandall, Garner), then card the next 30 and the 2026 preprints citing us. Phase 2 Lean stubs: statements in the pilot with clean quantifiers (Korec, Tao Thm 1.3, Brox, Simons-de Weger 3(a), KL Thm 6.1) are good candidates; the pair-coalescence cards need project defs.

---
# v2 pass (Sorbet86, 15 Dec 2026)

Files: schema.json (v2), migrate_v2.py (one-shot, kept for the record), build_cards.py (v1 source, 50 cards), build_cards_v2.py (43 new cards), validate.py, query.py (`--role`, `--basis`, `--statement-source`, `--ocr`).

## Corpus gaps
- Terras 1976, Moller 1978, Lagarias 1990, Sander 1990, Buttsworth-Matthews 1990: the open IMPAN (Acta Arithmetica) PDFs were already in the library but are image scans, so text.txt was empty. Fixed with a local Apple Vision OCR (own Swift script, scratch; fair quality, superscripts unreliable; each IMPAN PDF starts with the tail of a neighbouring paper). text.txt now filled; PDFs deleted; DOI in each summary.md.
- Applegate-Lagarias, Lower bounds for total stopping time: arXiv math/0103054 added as arxiv-math_0103054 (open version). The Semigroup paper (math/0411140) was already local.
- No legal text obtained (publisher OA copies exist for Crandall, Garner, Applegate-Lagarias I/II (AMS), Krasikov 1989 (Hindawi/Wiley), but the sites answer 403 to automated fetches; not routed around). Lagarias 1985 (paywalled Monthly, no open copy found by search), Eliahou 1993 (UNIGE repository record exists, PDF link not retrievable by script; ScienceDirect only). Those cards are statement_source=abstract.
- FTS rebuilt (1223 records).

## Counts
- 93 cards, 0 invalid, 51 papers (was 50 cards, 20 papers). statement_source: statements 61, fulltext 22, abstract 10. ocr_quality: good 71, fair 21, poor 1.
- Quantifier "other" is gone: distributional 11, structural 19, rate 6 (of the 50 migrated, 21 were "other"). world_blind: yes 17, no 11, unknown 64, not_applicable 1. Still 69% unknown.
- Project links: 31 cards linked, 37 links: verified_statement 12, note_cites 21, search_hit 4.

## Link verification (read note text against card)
11 links upgraded to verified_statement. Matches: Tao Prop 1.14 vs n-5d4cb4c34f (cited as explicit hypothesis, same); KL 0.84 vs n-57f55b759e and n-ef9e64f9df (quoted, same); Korec log_4 3 vs n-ef9e64f9df (quoted, same); Simons-de Weger no m-cycle for m<=68 vs n-7abdb27147 and n-9615b13a0c (same, with the note's "needs a verification floor" caveat). Over-reads found: Leen Quantitative synchronization Thm 1.2, 1.4, 1.5 were "same" with n-838df1e130 in the pilot; the note itself rates them "Cousin" (shifted starts vs the note's two-slope forms); corrected. Also: n-838df1e130 cites Leen "stochastic 3x+1 model" Prop 1.1 as "positive predecessor density", but Prop 1.1 is the conditional equivalence "assuming positive predecessor density, density-one hitting 1 iff Collatz"; the paper credits predecessor density to Mazur's unrefereed Lean development. Verified in the card as cousin.

## The five questions, rerun
1. Lower bounds on pi_a(x): `--quantifier lower_bound_count --role exponent` now returns the full ladder: Crandall ~0.057 (as computed by Sander), Sander 0.3 (OCR "3/10", check), Krasikov 1988 ~3/7 (abstract text garbled, conf 0.5), Wirsching 0.48, Applegate-Lagarias I 0.65, II 0.81, Krasikov-Lagarias 0.84, Allikvere 2026 0.9145 (unrefereed certificate). The typed role fixes the old mixing of exponents with thresholds. Mazur's 0.901 (mentioned in notes) is not carded.
2. Cycles with m local minima: 6 cards (Brox, Simons-de Weger 3(a)-(c), Simons 2008 for 3x+q, Gu 2026 m>=170), linked to n-7abdb27147 for the SdW ones. Gu's 170 is above the note's best (m<=112 under a floor, ledger text); a worker should compare their method with the ledger before citing it.
3. Density on residue classes: still crude; 2 hits for natural_density + residue text, 19 structural cards for "residue|mod" in total. An `objects` vocabulary would still help. Not improved.
4. World-blind and cited: `--world-blind yes --links` returns 6 (Tao 1.3, Simons-de Weger 3(a), Korec, Brox, Simons 2008, Duran balanced merging). Lower bound still: 64 cards unknown.
5. Statements matching n-838df1e130: 15 cards in total, but only 6 verified_statement-level links by `--basis verified_statement`; the rest are note_cites.

## What improved / remaining gaps
Improved: typed constants (role query works), link provenance (2 over-reads caught), no "other" quantifier, scans readable, quality flags let you filter OCR-derived cards (`--ocr good`).
Remaining: 6 library papers still abstract-only; world_blind mostly unknown; map convention recorded only as free text (map_note), not checked against each paper beyond the cards read; Redero cards cover unrefereed reductions and carry conf 0.5-0.6; ~25 min of reading per 10 papers, cost about $2.5 total (OCR step cheap; most spend on reading statements and writing 43 cards).
