# Rosetta extension (backlog #137) - Sorbet39 (Sonnet 5.5), 13 Dec 2026

**Deliverable:** docs/ROSETTA.md (about 50 rows, grouped; legend kept). Nothing here is Lean-checked; no claim about the conjecture.

## Method
1. Read docs/ROSETTA.md, docs/PRIMER.md (vocabulary), work/survey-blind/SURVEY.md (taxonomy, s3 reformulations, s4 barriers, source list).
2. For each project term found our-side evidence (note id, Lean file in work/, or tool file), then looked for an external equivalent in work/library summaries first, then `./p lit` (arxiv, zbmath, mo, mse, palomar), then the Lagarias bibliographies (library text).
3. Statuses: Same / Special case / Cousin / Internal / New?. "New?" means not found by the queries below, not proved absent. External sources are tagged REF/UNREF.
4. Read the Lean definitions of CheapSix, Shield, Sparse (work/amaretto21/src/Row314TwoFamilyIndependentFootprints.lean) and DreamingOfClouds's closure-theory/AC.md (GitHub, read as data) for renormalization and Fit.
5. Arithmetic checks (mine, exact): 2^{H(1/log2 3)} = 1.93181 (matches the growth constant row); 3(3b-1)+2 = 9b-1 (Burson link at n = 3b-1).

## Uncertain mappings (please verify before relying)
- Growth constant attribution: the number is right, but I did not find it stated in Kontorovich-Lagarias; it is the entropy count of non-contracting parity words (classical). Source column says "not verified".
- WalletPersistentCut ~ Konig's lemma: from the PRIMER paraphrase of the theorem, not from reading the Lean.
- Slope lemma: I believe it is an elementary corollary of Terras' affine iterate formula (3-exponent = odd count), but I did not read the Lean statement. Labelled Cousin, not New?.
- charge law: conservation is elementary; chi (the 9x-1 vs x difference with +4) was not found externally; LaDue's equal-total-stopping-time clusters are the closest, not a match.
- Sparse: Lean `Sparse` is a predicate inside `Remaining`; the density-zero comparison is to the one-family reduction's S and Monks et al. Cor 2.2. Different objects with the same flavour.
- Mod-9 forms (Pratiher): Cousin only, no claim about Q.
- Threshold-9 predictor and census drop set vs Winkler: Winkler's "coefficient stopping time" is the closest vocabulary; I did not read his paper beyond the abstract.
- Terms with no external counterpart: Shield, marked/owner, Source/Live/Guard/Residual/Paid, Fit, CheapSix, price/wallet/allowance, pair state (k,c). Honest New?/Internal.

## Technique relations (survey names)
See the end of docs/ROSETTA.md (Krasikov LP, Applegate-Lagarias tree search, Bohm-Sontacchi, Bernstein-Lagarias, Kontorovich-Lagarias). Not read in full: Krasikov-Lagarias, Applegate-Lagarias I (abstract/statements and library summaries only).

## Existing rows checked
- cylinders row: Terras covers mod 2^k only; the mod 3^e part split out (Cousin). Fixed.
- slope lemma row: changed New? to Cousin (see above).
- price/rank/wallet row: split into several rows.
- merge clock, pump, pair-link, sieve, certificate, barriers rows: consistent with n-cf425f0e2c and the library; kept.

## Sources consulted
Library: ladue, novgorodtsev2026, monks2006-sufficient, cadogan2000, arxiv-1906.10566, arxiv-1209.3495, arxiv-math_0103054, lagarias-bib-1963-1999, one-family-reduction. Notes: n-993f020d73, n-cf425f0e2c, n-e0886c483b, n-b686dcd6b8, n-0d64d9786b, n-7dc9d0bce7, n-d3ae9ec48f, n-332c2a727b, n-1f1940f910; work/upperarm2/NOTE.md; DreamingOfClouds AC.md.

## Queries (all `./p lit`, slow mode)
| query | source | hits | kind |
|---|---|---|---|
| Applegate Lagarias density bounds tree search 3x+1 | arxiv | 3 (2 relevant) | topic |
| Krasikov Lagarias difference inequalities 3x+1 | arxiv | 1 | topic |
| coalescence 3x+1 trajectories merge | arxiv | 3 | topic |
| Collatz affine forest 2-adic cylinder certificate | arxiv | 3 | topic |
| Collatz sufficient set well-founded rank | arxiv | 6, none relevant | claim |
| 3x+1 conjugacy 3-adic valuation parity vector | arxiv | 6 (Lopez-Stoll, Yazinski, Rozier) | topic |
| 3x+1 coalescence | zbmath | 1 (Cadogan) | topic |
| Collatz residue classes sieve survivors | arxiv | 6 (Pratiher lead) | topic |
| Collatz pumping lemma periodic parity | arxiv | 6, none a pumping lemma | claim |
| Collatz conjecture reduces to comparing two trajectories n and 3n+2 merge | mo | 0 | claim |
| Collatz ... total odd steps invariant potential merge of trajectories | mo | 0 | claim (no match for charge law) |
| 3x+1 cycle equation Bohm Sontacchi | zbmath | 3 relevant | lead |
| Applegate Lagarias density bounds 3x+1 tree-search | zbmath | 1 | lead |
| Winkler deterministic structures stopping time | arxiv | 1 | lead |
| Collatz paradoxical sequences stopping time odd count | arxiv | 1 (Niu) | lead |
| Collatz trajectories merge consecutive integers parity vector | arxiv | 6 | lead |
| 3x+1 trees search certificate lower bound density | arxiv | 6 | lead |
| Collatz conjecture equivalent statement n and 3n+2 reach same number | mse | 1, irrelevant | opposite |
| In Collatz conjecture prove 3-adic valuation of orbit difference | mse | 6, none relevant | claim (slope lemma) |
| Collatz tiling prefix code Kraft inequality | arxiv | 6, none relevant | topic |
| Pratiher residue automata Syracuse | arxiv | 1 | lead |
| Collatz Lean verified certificate 2-adic Terras | arxiv | 5 | topic |
| Collatz renormalization self-similarity cylinders | arxiv | 1 (Chang), not a match | topic |
| 3x+1 renormalization | zbmath | 1, physics, irrelevant | topic |
| Collatz ranking function termination well-founded | arxiv | 5 (Yolcu, Carelli) | topic |
| Collatz ranking function induction on a measure other than size | mse | 0 | opposite |
| palomar collatz | palomar | 1+ (Banthia density) | topic |
