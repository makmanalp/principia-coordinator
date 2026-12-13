# Affine/2-adic Collatz forest: library scout (Sorbet27, Sonnet, lit)

Scope: GitHub repos, arXiv, zbMATH, fc/axiom/tc/palomar. Third-party code read via README only; nothing installed or run. Licenses from GitHub API (blank = none declared, so ideas only). No Principia posts.
Headline: nothing on GitHub or arXiv implements a ready-made affine-form, residue-tree or coalescence framework. The useful pieces are Lean core's LRAT checker, Barina's sieves and verifier, and the sparse public Principia-contributor repos.

## Top 5

| # | Name | Link | What it does | Verdict | License | Why |
|---|---|---|---|---|---|---|
| 1 | Lean core `Std.Tactic.BVDecide` (LRAT checker and parser) | github.com/leanprover/lean4 `src/Std/Tactic/BVDecide/LRAT` | Verified LRAT checker (Actions, Checker, Parser) plus `bv_decide`, a SAT-to-kernel certificate pipeline | import (use as is) | Apache-2.0 | Already in the toolchain. The right route for finite residue-exclusion facts as SAT/LRAT, with no extra dependency. Cf. `hargoniX/Leanwuzla` (Apache-2.0, 22 stars). |
| 2 | xbarin02/collatz (Barina) | github.com/xbarin02/collatz | C/CUDA convergence verification (arXiv 2025, up to 2^71, cited in fc `collatz_conjecture_of_le_two_pow_71`) | borrow idea (code is MIT, so importable too) | MIT | Fast 128-bit iteration, early-exit via precomputed tables, sieve-then-verify structure. Reference for any C iteration kernel. Pushed 2026-10; maintained. |
| 3 | xbarin02/collatz-sieve | github.com/xbarin02/collatz-sieve | `*.map` convergence sieves: 16 low bits leave 1720 of 65536 classes (2.6%). Sieves are built from a few repeated 64-bit patterns | borrow idea | none declared | A concrete residue-class forest and its compressed representation (pattern table plus index). Model for sharded witness tables. Ideas only. |
| 4 | DreamingOfClouds/collatz-ray40-witness | github.com/DreamingOfClouds/collatz-ray40-witness | Principia contributor. Kernel-checked witness shards (72 files, about 0.5 MB each) for a 1.23M-leaf forest, with a landed checker, label table, `SHA256SUMS`, flat/fast variants | borrow idea (our own ecosystem) | none declared | The in-house model for sharded certificate tables: checker plus labels plus data shards, hash-pinned, with a flat label table about 2.4x faster than the first format. Read `flat/`, `fast/` and `factory/` before designing ours. |
| 5 | Brsanch/certbounds | github.com/Brsanch/certbounds | Content-addressed certificates (`*.lrat`, `.lrat.zst` release assets), a CI fail-closed checker, a Lean 4.29 comparator, mutant tests | borrow idea | "other" (check before reuse) | Pipeline pattern for generate-CNF, LRAT, verify, publish with hashes. Not Collatz. Useful template for large LRAT artefacts. |

## Everything else

| Name | Link | What | Verdict | License | Note |
|---|---|---|---|---|---|
| hikawa94/Collatz-Parity-Vector-Toolkit | github.com/hikawa94/Collatz-Parity-Vector-Toolkit | Python/PHP parity-vector DP counting by length and Hamming weight; accompanies Hikawa's PV papers | borrow idea | MIT | Closest to "parity vectors"; DP counts of PV classes. Python and PHP, not fast. |
| lba-brauer/collatz-automaton (arXiv 2506.21728, Brauer) | github.com/lba-brauer/collatz-automaton | Finite-state digitwise automaton for the Collatz map; visualisation | borrow idea | none | Digit-automaton framing for Z_2 cylinders. Unrefereed. Cf. Stérin-Woods arXiv 2007.06979 (base-conversion embedding). |
| Bernstein 1994 and Bernstein-Lagarias 1996 | zbMATH 0803.11019, 0876.11008 | The 2-adic conjugacy map Phi (a solenoidal homeomorphism). Gives the Z_2 cylinder tree as an exact conjugacy to the shift | borrow idea (theory) | n/a | Classical basis for 2-adic cylinder trees. Korec 1992 (0773.11016, cellular automata) is also relevant. |
| Barina-Maat, 3n+3^k problem | arXiv 2602.05732 | Generalised map; parity-vector/affine setting | borrow idea | n/a | Skim for affine-form conventions. |
| AxiomMath/CollatzPositiveDensity | github.com/AxiomMath/CollatzPositiveDensity | Lean 4: Mazur positive-density convergence; `Maps/Word.lean` (words/prefixes), `Seed/Zn.lean` | borrow idea | unchecked | Word-indexed branch maps in Lean. Palomar entries `anotb/collatz-density-*` are comparator-checked, but their statements are unreviewed. |
| google-deepmind/formal-conjectures `Wikipedia/CollatzConjecture.lean` | github.com/google-deepmind/formal-conjectures | Reference statements: `collatzStep`, `collatzShortcut`, cycle-length bound | import (statements only) | Apache-2.0 | Canonical statements to align against. |
| shuanat/collatz-lean4 | github.com/shuanat/collatz-lean4 | `ord_{2^t}(3)=2^{t-2}`, odd-step map, SEDT; candid status note that nothing is proved | borrow idea | MIT | The `ord` lemma may be reusable. Treat the rest as conditional. |
| IgnatiusPang/collatz-lean4-verified | github.com/IgnatiusPang/collatz-lean4-verified | 431 modules, Mathlib-free kernel certificates, no `native_decide`; cycle exclusion for small circuits | borrow idea | "other" | Hobby, AI-heavy: audit claims. Pure-kernel certificate style may help. |
| tombursey-oss/collatz-automaton-lean, EuclidProofs/collatz-lean4, ansari-sieve-identity | various | Claimed Lean Collatz proofs, counterfamily to a sieve identity | skip | MIT / none / Apache-2.0 | Unreviewed claims. |
| hargoniX/Leanwuzla | github.com/hargoniX/Leanwuzla | `bv_decide` to SMT-LIB | skip for now | Apache-2.0 | Only if we need SMT. |
| 12somyasahu/Collatz-GPU-Hunter, KevinV345/collatz-cuda-128bits, FLGZ-dev/CollatzCUDA | GitHub | Hobby GPU/CUDA brute-force searchers | skip | MIT / MIT / none | Barina's code is the quality reference. |
| RahulMalik22/collatz-mapora-engine | GitHub | Python residue-class "density" and NetworkX | skip | none | Unrefereed numerology. |
| KyleJHarper/collatz-sieve | GitHub | "Monotonic reduction of search space" | skip | Apache-2.0 | Unreviewed. |
| Covering systems (Filaseta-Ford et al. math/0507374; Hopper 1705.04372; Balister et al.) | arXiv | Theory of covering systems | skip (theory only) | n/a | No code found. Our forests are partitions or covers by classes, so no direct tool. |
| Mathlib `ZMod`, `PadicInt`, `Nat.ModEq`, `Nat.decEq` | leanprover-community/mathlib4 | Standard modules (loogle confirmed `ZMod`) | import | Apache-2.0 | Basic infrastructure. Mathlib has no 2-adic cylinder-tree or automata-over-Z_2 library (no hits). |
| gmpy2, numba, Rust `num-bigint` | n/a | Big-int iteration | not searched; our `./p`/stdlib policy | LGPL / BSD / MIT-Apache | Choose by speed need. Python `int` is likely enough below about 10^4 bits. |

## Not found (a result)
- Principia contributors: only DreamingOfClouds has a public repo. `gh search code` for "Ray40Witness", "Row314", "Collatz/Community/Ledger" found nothing on GitHub (code search is weak). `gh search repos "principia collatz"` returned only that repo.
- No repo or paper for the following: residue-class trees as an affine-form library, coalescence/contact search between two trajectories, graph/components over huge Collatz edge lists, a Presburger-automata Collatz tool. Graph components can use stdlib union-find; for this I did not search generic graph libraries.
- tc (Tau Ceti) returned only unrelated Perron-Frobenius "Collatz-Wielandt" hits (name clash).

## Suggested next
1. Read DreamingOfClouds `flat/`, `fast/` and `factory/` for the certificate format (high payoff, our ecosystem).
2. Read Barina's `collatz` source for the fast-iteration kernel and sieve table compression.
3. Prototype residue-exclusion as CNF, then check it with `bv_decide`/LRAT. Test the kernel time against a decide-table.

## Queries (query, source, hits, kind)
| query | source | hits | kind |
|---|---|---|---|
| collatz residue class / parity vector / verification gpu / principia collatz | `lit gh` | skipped (needs --repo) | topic |
| same plus collatz lean4, gpu, cuda, rust, sieve, automaton, lrat lean, bv_decide, covering systems | `gh search repos` | 1-9 each; none for 3x+1 stopping time sieve, covering system lean4, collatz 2-adic, collatz principia | topic |
| collatz witness, collatz lean shards | gh repos | 0 relevant | lead-from-results |
| Ray40Witness, Row314, Collatz/Community/Ledger | gh code | 0 relevant | lead-from-results |
| collatz 2-adic automaton, covering system residue classes, collatz stopping time sieve | arxiv | 5-6 each | topic |
| Barina convergence verification 3x+1; Collatz digitwise automaton | arxiv | 2 | lead-from-results |
| collatz | fc, axiom, tc, palomar | 6 each | topic |
| automata 3x+1 2-adic (MSC 11B83) | zbmath | 5 | topic |
| ZMod | loogle | 2 | topic |
| opposite queries ("collatz no known tool/negative") | not run (library-existence question) | n/a | n/a |
