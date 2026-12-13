# Literature memo: congruence sieves and checkers for class-tree arguments (Sorbet24)

Scope: (a) sieving progressions by finite families of affine progressions; (b) sound checkers; (c) Collatz residue-class sieves; (d) obstacles. Only titles, abstracts, and our own library summaries/text were read unless marked. Nothing here is a result of ours. Prior expectations: work/lit-sieve/A.md.

Headline: I found NO paper that does what the maintainer's sieve does (intersect a progression with a finite catalogue of affine forms with thresholds). Nothing found on growth rates of surviving classes in a class-tree sieve, and no impossibility theorem aimed at class-tree sieves. The nearest neighbours are below. Coverage diff against A.md at the end.

## Ranked references (up to 10)

1. Monks, "The sufficiency of arithmetic progressions for the 3x+1 conjecture", Proc. AMS 2006, doi:10.1090/s0002-9939-06-08567-4 (exa hit; also library monks2006-sufficient, Monks et al. arXiv:1204.3904). Serves (c). Any arithmetic progression a+dN is sufficient (every orbit meets it), and Thm 4.1 gives an explicit back-trace length into a+dN. Closest published statement to "a progression of buyers suffices". Proved (theorem statements only checked, not proofs).
2. Yolcu, Aaronson, Heule, "An automated approach to the Collatz conjecture", arXiv:2105.14697, J. Autom. Reasoning 67 (2023) doi:10.1007/s10817-022-09658-8 (library yolcu2021). Serves (b),(c),(d). SAT-based termination proofs for Collatz-like rewriting; text.txt line ~128 states that for one rewriting encoding no termination proof by natural matrix interpretations exists. That is an impossibility result for a restricted proof format (not for class sieves). Read: abstract and intro lines only.
3. Mian, Siddique, "Kernel-Checked Exclusions for the Erdos-Selfridge Odd Covering Problem", arXiv:2607.25628 (2026). Serves (b). Title and snippet say covering-system exclusions checked by a proof-assistant kernel (assistant not confirmed; abstract not read in full). The best lead for a sound, kernel-checked exclusion checker over congruence data. Check for Lean files. Unrefereed 2026 preprint.
4. formal-conjectures `FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean` (google-deepmind/formal-conjectures; `./p lit fc covering`). Serves (b). A Lean `CoveringSystem` definition (finite set of cosets of nonzero ideals, union covers the ring). A definition scaffold, not a checker; we would still need thresholds (our progressions start at a bound, so it is a "covering of an eventually-tail", not a full covering).
5. Hough, "Solution of the minimum modulus problem for covering systems", Annals 181 (2015), arXiv:1307.0874; Balister, Bollobas, Morris, Sahasrabudhe, Tiba, "Erdos covering problem: density of the uncovered set", Invent. Math. (2021), doi:10.1007/s00222-021-01087-5. Serves (a),(d). Quantitative theory of when finite families of progressions cover Z: minimum modulus <= 10^16 for distinct moduli; density of uncovered set. Relevant to how large a catalogue must be to cover a progression, but all with no thresholds. Proved (published).
6. Tavares, "Wirsching's Positive-Predecessor-Density Program", arXiv:2608.27617 (library arxiv-2608.27617); Wirsching, LNM 1681 (1998), zbl:0892.11002. Serves (c). 2-adic/3-adic predecessor counting; local; not re-read here.
7. Terras 1976 / Everett 1977 / Garner 1981, 1985 (see Lagarias bibliography 1963-1999, work/library/lagarias-bib-1963-1999/text.txt lines ~1219, 1472-1491). Serves (c). Stopping-time classes mod 2^k: Garner's "admissible pairs" description of residue classes. Standard source on residue-class sieves; the exact surviving-class growth rate is NOT quoted here (I did not find a verified figure; compute it ourselves).
8. Kurtz, Simon, "The undecidability of the generalized Collatz problem", TAMC 2007, doi:10.1007/978-3-540-72504-6_49 (zbl:1198.03043); Conway 1972 "Unpredictable iterations". Serves (d). Generalised Collatz maps (periodic affine pieces, arbitrary period) have undecidable halting from all inputs. Meaning: no uniform finite class-sieve decides all such maps. This does NOT bound the fixed 3x+1 map and says nothing about our sieve. Proved (published).
9. Boigelot et al., "On the use of weak automata for deciding linear arithmetic with integer and real variables" (Springer, 2001); Klaedtke, "Bounds on the automata size for Presburger arithmetic", ACM TOCL 2008, doi:10.1145/1342991.1342995. Serves (b). Base-2 automata give a decision procedure for Presburger statements, including "class mod 2^k meets affine progression with threshold" (which is Presburger). Obstacle: our maps involve 3^e, so exponentials; for a fixed e the statements are still linear. Complexity bounds are doubly exponential for full Presburger, but the fragment here is existential, one-quantifier-block.
10. Nashida, "Dimension-free barriers for matrix interpretations of the Collatz rewriting system..." (Zenodo, doi:10.5281/zenodo.23081491, 2026, unrefereed); rst:collatz_246 "Removing the stopping-time sieve classes..." (unrefereed, rstation.ai); Georgoulopoulos, "A Scalable FPGA Residue-Sieve Engine for Collatz Verification With a Machine-Checked Datapath", IEEE Access 2026, doi:10.1109/access.2026.3749972. Serves (c),(d),(b). Titles only: possible barrier results for matrix-interpretation proofs and a residue-sieve with a machine-checked datapath. Unread; read before citing.

## Formal checkers to model a sound checker on
- Lean: `CoveringSystem` in formal-conjectures (ref 4) plus Mian-Siddique (ref 3) for the kernel-checked workflow. Mathlib has `Nat.ModEq`, CRT, `ZMod`, and `omega`/`decide` for closed linear-arithmetic goals: a finite-catalogue emptiness check for "progression meets form" reduces to a linear Diophantine problem (gcd test plus threshold comparison) that `omega` handles when instantiated numerically.
- Presburger: no Lean/Coq/Isabelle verified Presburger-automata checker found by my queries (query "verified covering system Lean Coq Isabelle" returned only unrelated Coq items). Isabelle has verified Cooper quantifier elimination (Nipkow, from memory; not searched, treat as Hoped).
- ccchallenge: no formalisation listed for Kurtz-Simon, Yolcu-Aaronson-Heule, or Barbera "Residue classes and stopping time of the 3n+1 problem" (2025).

## Growth-rate and impossibility results for class-tree sieves
- Growth rate of surviving classes mod 2^k: not found in any hit. Winkler arXiv:1504.00212, 1709.03385 (stopping-time structure) and Ren arXiv:2304.11388 ("Collatz dynamics is partitioned by residue class regularly") are the nearest; not read for the count. Obstruction to expect: the number of classes mod 2^k with stopping time > k is positive-density-sub-exponential but still exponential in k (Terras density), which is standard heuristic, Hoped, not a quoted theorem.
- Impossibility: Yolcu et al. (matrix interpretations, restricted format), Kurtz-Simon and Conway (generalised maps). No theorem that a class-tree sieve for 3x+1 must fail.

## Pending: palomar / lts / axiom
Ran about 10 queries (table below). palomar (also with --msc 11B83): no hits on sieve/covering/Presburger queries. lts: only Green's problem 44 (sieve [N] by removing residue classes), Erdos 1189 parts (covering), the Wikipedia Collatz entry; no checker. axiom: no hits on all three queries. Nothing from these sources changes the ranking.

## Coverage diff against A.md
- Expected and found: Hough, Balister et al. (covering), Monks, Yolcu-Aaronson-Heule, Kurtz-Simon/Conway, Wirsching, Terras/Everett/Garner, Presburger automata (Boigelot, Klaedtke).
- Expected, not found: a verified Presburger or covering-system checker in Coq/Isabelle; a quoted growth rate for classes mod 2^k.
- Not expected, found: Mian-Siddique kernel-checked covering exclusions; formal-conjectures CoveringSystem.lean; Georgoulopoulos machine-checked residue-sieve datapath; Nashida barrier paper; Tavares on Wirsching.

## Queries (query, source, hits, kind)
| query | source | hits | kind |
|---|---|---|---|
| Collatz residue class stopping time sieve | all (local+remote) | ~40 | topic |
| covering system arithmetic progressions Collatz | all | ~12 | topic |
| Presburger arithmetic base 2 automata decision procedure | all | 7 | topic |
| verified covering system Lean Coq Isabelle | all | 10 (mostly irrelevant; fc CoveringSystem.lean, Mian) | topic |
| undecidability generalized Collatz problem Conway Kurtz Simon | all | 11 | claim |
| (no query for "sieve provably finishes"; opposite of the undecidability query not run separately) | - | - | gap |
| Yolcu Aaronson Heule automated approach Collatz | all | 8 | lead from brief |
| Wirsching 3-adic 2-adic tree 3n+1 | all | 6 | lead from brief |
| Hough minimum modulus covering systems | all | 6 | lead from results (covering) |
| Kernel-Checked Exclusions Erdos-Selfridge odd covering | cache/all | local hits only (output not fully read) | lead from results |
| FPGA Residue-Sieve; stopping-time sieve classes; Dimension-free barriers | cache | 1-2 each | lead from results |
| palomar: Collatz residue class sieve stopping time; covering system congruences; Presburger arithmetic decision procedure | palomar | 0, 0, 0 | topic |
| lts: same three | lts | 4, 4, 4 (none relevant beyond Green44, Erdos1189) | topic |
| axiom: same three | axiom | 0, 0, 0 | topic |
| palomar "3x+1" --msc 11B83 | palomar | 0 | topic |
Not run: s2 (no key), mse, oeis, Lagarias bibliographies searched only by local grep (Terras/Everett/Garner). Number of queries falls short of a third lead-from-results; coverage gaps are the mse/mo queries on Presburger/covering for Collatz-specific folklore.
