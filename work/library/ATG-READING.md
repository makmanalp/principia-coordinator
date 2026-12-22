# ATG reading map (Sorbet276, 20 Dec 2026)

Purpose: literature behind anton's ATG/Hankel route (github.com/antoshashakov/collatz-atg; Theorem 1: shortcut-invariant nonconstant label => H_X(f) has full column rank over every field) and the Dingus165/166 workers. Keys are folders in work/library/. Each has a summary.md saying what was read (mostly abstracts and stated theorems, not proofs). Nothing here is a Collatz result; no source claims one. The ATG preprints and the Honeycutt brief contain no Collatz theorem (Honeycutt, line ~1070: openai/math has zero Collatz manuscripts).

## A. The ATG source and its commentary
- `openai-atg-2026`: ATG, Thm 1.1 (two-error bound Y = Z+G+L), Cor 1.2, Thm 2.1 (cut-rank lower bound under norm error + 2^q-divisible error, by minor expansion), sect 1.3 (field trace), Thm 16.4.
- `openai-atg-simultaneous-2026`: one comparison across tests and scales (ref list read only).
- `oa-doi-10-5281-zenodo-25407831`: Honeycutt brief (already held; summary rewritten). Pointer to his 2-adic Collatz preprint zenodo.24839626 (in corpus).
- Our own: work/atg-scout/A.md, note n-9ee44e45c1.

- `arxiv-2612.21913` Feng, expository ATG (21 Dec update, Sorbet286): Appendix B lists which statements are Lean-checked; sect. 16.5 Hankel example (full rank only under real Schanuel; rank-1 approximation tiny relative error), Table 21 "conditional rank calculation for finite Hankel matrices". AI-assisted, unreviewed.
- `arxiv-2612.00887` Askianakis: audit of the Alpoge-Claude RH Lean proof (not ATG); all five exports conditional on one weighted prime-power estimate in a human reconstruction (author's claim). Context for formal-vs-human status only.
- Not obtained: ResearchGate "Reading OpenAI's proof of the extended RH: an introduction to ATG" (no openly reachable page found).
- anton's conditional notes: n-ba1cbcd6d1 (cut on odd count, opposite estimate open), n-22a0d6c9e7 (nested thresholds; upper bound on finite observable missing). See work/lit-ai-proofs/REPORT.md.

## B. Lower-bound tools (what ATG and anton's rigidity theorem do)
- `arxiv-1603.03964` Vrana-Christandl: rate = minimum cut log-rank (the cut-rank fact under ATG Thm 2.1).
- `arxiv-1709.07851`, `arxiv-2601.21553`: universal spectral points / support functionals = quantum functionals (the P of ATG is such a functional).
- `arxiv-2412.07092` Bryant-Tupper: diversities, supplies the half-perimeter cost.
- `arxiv-2611.38525` Zhou: spectral geometry over arbitrary fields (long; abstract-level).
- `arxiv-1406.1587`, `allouche-peyriere-wen-wen-1998`: non-vanishing Hankel determinants of Thue-Morse (combinatorial proof, original proof).
- `arxiv-1711.10764` Merai-Winterhof: Nth linear complexity (= Hankel rank) of non-periodic automatic sequences is of order N.
- `arxiv-1605.08998` Vaddi-Rajan: explicit matrices with every n adjacent rows independent over every field (precedent for the field-independent window statement).

## C. Upper-bound / construction tools (what a rank DEFECT needs)
- `arxiv-1609.07476` Christandl-Vrana-Zuiddam: cheap decompositions of graph tensors (asymptotic rank upper bounds).
- `arxiv-2411.15789`: asymptotic rank is Zariski-closed, i.e. defect = vanishing of polynomials.
- `arxiv-2610.18914` Lu: interpolation construction valid over every field.
- Gap: ATG gives no upper-bound tool for Hankel windows of an arithmetic label; anton's README says the same ("constructive bound is open").

## D. Rank over varying fields (gcd of minors, Smith normal form)
- `arxiv-1704.03539` Miller-Stanton: Smith normal form of Hankel moment matrices over Z[b,lambda]; invariant factors give the rank mod every prime at once.
- `arxiv-2109.05415` Dwivedi-Grinberg: counts of Hankel matrices of each rank over F_q (null model); completions with fixed first k entries.
- `arxiv-math-0510583` Derksen: Skolem-Mahler-Lech in characteristic p, zero sets of recurrences are p-automatic (what a defect over F_p forces).
- `arxiv-2008.04518` Hofer: Hankel matrices of formal golden-ratio analogues, LU via continued fractions.

## E. Sequences, linear complexity, Diophantine side
- `arxiv-1503.02797` Bugeaud-Han-Wen-Yao: Hankel determinants -> Pade approximants -> irrationality exponent of f(1/b). Closest to anton's hankel-precision.md (real and divisible approximation).
- `arxiv-2008.12160` Allouche-Niederreiter-Han: perfect linear complexity profile = apwenian (full Hankel rank over F_2).
- `arxiv-1806.08729` Guo: Hankel determinants of the powers-of-2 indicator are 2-regular (k-kernel route).

## Three most promising for constructing a rank defect (honest ranking, all "could", none a method)
1. `arxiv-1503.02797` (+ `arxiv-2008.12160`): Kronecker/Pade dictionary. A Hankel rank defect IS a rational generating function (finite recurrence); the Diophantine side (f(1/b) approximation, irrationality exponent, nonvanishing determinants) is exactly where a defect would appear as an exceptionally good rational approximation of sum f(n) z^n. This is the natural frame for the real-and-divisible approximation test.
2. `arxiv-1704.03539` (+ `arxiv-2109.05415`): Smith normal form. A defect over varying fields is a statement that the gcd of maximal minors (invariant factors) is not 1; Miller-Stanton shows when this is computable in closed form. Use it for a field-by-field defect search at small X.
3. `arxiv-math-0510583` (+ `arxiv-1711.10764`): a defect over F_p is a linear recurrence; Derksen and Merai-Winterhof describe what such recurrences force (p-automatic zero sets; N-th linear complexity ~ N for automatic non-periodic sequences). This is an obstruction-flavoured use: it tells what a defect label must look like, and so where to look or where to rule out.
Not flagged: the TCS tensor papers (section B/C) are context for ATG's cost function, and no construction of a defect from them is apparent.
