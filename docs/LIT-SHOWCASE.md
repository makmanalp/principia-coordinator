# Principia literature search: a short showcase

Real output from this repo on 17 Dec 2026, trimmed for width. `./p lit local` runs offline on the prebuilt index (~109k records, downloaded once, ~7 MB). `./p lit all` adds live sources.

## Offline, about 0.1 s a query

**Claimed proofs don't outrank the classics.**
```
$ ./p lit local "proof of the Collatz conjecture"
[corpus] Lagarias (1985) The 3x+1 Problem and its Generalizations. Amer. Math. Monthly | refereed
[corpus] Tao (2022) Almost all orbits of the Collatz map attain almost bounded values. Forum Math. Pi | refereed
[corpus] Terras (1976) A stopping time problem on the positive integers. Acta Arith. | refereed
[corpus] Solow (2023) Half an Induction Proof of the Collatz Conjecture. College Math. J. | refereed
```

**Stack filters to get only refereed papers, with weak matches dropped.**
```
$ ./p lit local "cycle length lower bound" --kind work --trust refereed --min-quality 0.6
[corpus] Eliahou (1993) The 3x+1 problem: new lower bounds on nontrivial cycle lengths. Discrete Math.
[corpus] Simons (2004) On the nonexistence of 2-cycles for the 3x+1 problem. Math. Comp.
[corpus] Halbeisen, Hungerbühler (1997) Optimal bounds for the length of rational Collatz cycles. Acta Arith.
[corpus] Rozier (2017) The 3x+1 problem: a lower bound hypothesis. Funct. Approx.
```

**Old names for the problem work too.**
```
$ ./p lit local "Kakutani problem" --trust refereed
[corpus] Möller (1978) Über Hasses Verallgemeinerung des Syracuse-Algorithmus (Kakutanis Problem). Acta Arith.
[corpus] Vielma, Guale (2019) A topological approach to the Ulam–Kakutani–Collatz conjecture.
```

**Lean statements: formal-conjectures, plus the Stacks Project joined with AxiomMath's Lean.**
```
$ ./p lit local "collatz conjecture" --kind formal --source fc
[fc] collatz_conjecture                    FormalConjectures/Wikipedia/CollatzConjecture.lean
[fc] collatz_conjecture_of_le_two_pow_71   FormalConjectures/Wikipedia/CollatzConjecture.lean
[fc] no_nontrivial_collatz_cycles          FormalConjectures/Wikipedia/CollatzConjecture.lean

$ ./p lit local "Erdos discrepancy" --kind formal
[fc] erdos_67                              FormalConjectures/ErdosProblems/67.lean

$ ./p lit local "pro-étale site Lean" --source stacks
[stacks] AlgebraicGeometry.ProEtale.SmallProetale.isSite
[stacks] AlgebraicGeometry.ProEtale.SmallProetale
```

**anton's approach atlas: find a step from a paraphrase.**
```
$ ./p lit local "two premise rule r and 3r give 6r+1" --source atlas
[atlas] D108  An earlier two-premise rule at the simultaneous cut   (sufficient condition)
[atlas] S46   Earlier two-premise calls at the simultaneous cut     (rated step)
```

**Project notes, by someone else, before a date.**
```
$ ./p lit local "least missing middle" --kind internal --not-author mali --before 2026-12-15
[notes] Find the missing step: e49 direct plus Middle fee65 window audit
[notes] Find the missing step: Test a different class of affordable helpers on the single outstanding Middle cell-15 progression
```

**Paste an id to look it up** (`arXiv:…`, a DOI, `lean:<Name>`, a Stacks tag, `n-<note id>`), or add `--json` for scripts:
```
$ ./p lit local arXiv:1909.03562
Almost all orbits of the Collatz map attain almost bounded values   (+ our memos that cite it)
```

## Prior-art first pass (beta)

```
$ ./p prior "at least x^0.84 of the integers up to x eventually reach 1"
[5.4] Krasikov, Lagarias (2003) Bounds for the 3x+1 problem using difference inequalities. Acta Arith.
```
Lists papers and project notes that share the claim's terms and constants. Use it as a starting point for a real search, not a verdict.

## Live sources, when you want them

```
$ ./p lit all "coalescence of Collatz trajectories" --brief
lit all: 22 sources, 22 answered in 9 s
more (local): corpus +1602, notes +964, atlas +292, ccc +130, work +78 …
[arxiv+zbmath+exa] Petojević, Tamura (2026) Coalescence of orbits, natural density of invariant sets … for Collatz-type maps
[openalex] Pirolo (2026) Distance-Dependent Trajectory Coupling and 2-Adic Polynomial Coalescence in the Collatz Graph
[corpus]   Burson (2020) On the Distribution of the First Point of Coalescence for some Collatz Trajectories
[ccc]      Novgorodtsev (2026) Exact Synchronized Coalescence Clocks … for a Positive-Density Family of Collatz Trajectories
[pa]       Collatz Explorer — ProofAtlas
```
One paper found by three sources shows as one line. The footer says what was searched and what was skipped.

**zbMATH by subject code (11B83 is Collatz/3x+1):**
```
$ ./p lit zbmath "stopping time" --msc 11B83
[zbmath] 2003 Applegate, Lagarias: Lower bounds for the total stopping time of 3x+1 iterates. Math. Comp.
[zbmath] 2010 Chamberland: A 3x+1 survey: number theory and dynamical systems
```

**Who cites a paper, newest first:**
```
$ ./p lit cites arXiv:1909.03562 --sort date
[cites] 2026 Mori: Representations of the Cuntz Algebra Associated with Certain qx+r Problems  arXiv:2612.16290
[cites] 2026 Sharma: A denominator-weighted thermodynamic formalism for the Collatz map  arXiv:2612.19161
```

---
Sources, licences and what ships: [docs/LIT-SOURCES.md](LIT-SOURCES.md). The ranking eval: [tests/eval/](../tests/eval/).
