# Two leads from the affine scout: Barina's kernels and Lean LRAT (Sorbet28, Sonnet, lit)

Read only; no third-party code run. Sources: xbarin02/collatz (MIT) `doc/ALGORITHM.md`, `src/worker/worker.c` via `gh api`; notes n-7abdb27147, n-db38625a48; `./p lit`. Part B (platform allowances) is evidence-based on those notes, not tested by me.

## 1. Barina's C/CUDA kernel: DON'T (nothing worth porting; micro-ideas only)

**What it does** (ALGORITHM.md, worker.c): per integer n, loop `n+1; a=ctz(n); n=n>>a*3^a; n-1; b=ctz(n); n>>=b`, with 3^a from a 41-entry table (`g_lut64`, worker.c:109-137), 64-bit fast path with overflow guard `L <= UINT64_MAX/3^a`, 128-bit fallback, and an optional 2^34 sieve (lookup of surviving residues, "esieve ... lut50.map") plus a 3^2 sieve. The only "table-driven k-step jump" is the (H,L) split (worker.c ~360-430): the low word L of the number is iterated with the LUT while the high part H is carried symbolically as `N = (H>>R0)*3^S + L`. That is a lazy affine form a + 3^k t, the same object we have, but with t treated as a single big-integer carried once, not as a family.

**Why little transfers.** His workload is "iterate one integer until it drops below its start", fully sequential, throughput-bound on 64-bit multiplies and ctz. Ours (forest.c: `advance`, `step`, `add`) advances every label by exactly ONE binary digit per level and must test form collisions (hash join) after EVERY level, because a leaf can occur at any depth. Batching k digits per jump (his main trick) would skip the collision test at intermediate depths. It is valid only if we first group labels by their k-bit digit block and compare per-block, which turns the 2^k-fold branching into 2^k-fold work, no saving. His sieves prune integers by residues; our tree prunes by the same idea already (CLASSES= cylinders).

**Specific things that do transfer, small:**
| Technique | Where in ours | Guess | Reasoning |
|---|---|---|---|
| Specialised 1-/2-word paths when the form fits (his 64-bit fast path with guard) | `NW=3` loops in `add`/`step` are generic; most labels at depth <=30 have constants well under 128 bits | 1.2-1.5x on arithmetic | removes loop and carry for the common case; hash/memory still dominates, so capped |
| `__builtin_ctz`/ctz batching | digit step needs only bit 0 of the constant; no ctz needed | ~1.0x | we move one bit at a time by design |
| 3^k via table `pw[k][NW]` | already done | 0 | |
| Memory layout (SoA, 32-byte `Lab` = 24 + c,k) | Lab is 32 B already, aligned | <=1.1x | prefetch (Dingus34's 1.5x) is the real lever and he already got it |
| Sieve maps compressed as repeated 64-bit patterns (collatz-sieve) | CLASSES file | 0 now | only matters if the cylinder lists become huge |
| CUDA | 192-bit hash join of ~1M labels per level | not worth it | irregular hash access, per-cylinder independence is better exploited by more CPU cores |

Effort: 1-2 days to add a 2-word specialisation behind `#if` with the Python twin as oracle. Buys at most about 1.3x total (guess, unmeasured). Combined with prefetch maybe 2x vs forest.c. Recommendation: **don't** study Barina further; if we want speed, profile forest2.c first (hash probes vs arithmetic) and do the 2-word fast path only if arithmetic is more than 40% of time. Risk: the overflow assert at 192 bits must stay.

## 2. Lean LRAT / bv_decide for residue certificates: DON'T for bv_decide; LATER for kernel-replayed LRAT

**Platform answer (evidence, not my test).**
- `bv_decide` is not usable: it adds a native-evaluation axiom (`Lean.ofReduceBool`, or a generated `*_native.bv_decide.ax_*` axiom in 2026 toolchains). n-7abdb27147 (explainers, 12 Dec) says so; n-db38625a48 (ChristianKudeba, p122) reports a trial on Lean 4.36 where even an 8-bit multiplication bound added `*_native.bv_decide.ax_*`. work/lit-cycles/MEMO.md line 39 agrees. native_decide is banned by the project's rule; every recent landing states "no native_decide". So bv_decide fails the same rule.
- Mathlib `Mathlib.Tactic.Sat.FromLRAT` replays LRAT into a kernel term (n-7abdb27147: usable to about 1e5 steps, **Hoped**, untested by us). 900 s and ~1 MB source also bound this: an LRAT proof is a literal table of clause ids and hints, so it is the same size class as the shard tables, not smaller.
- Prior art for the pattern: Szeider, "Streaming LRAT certificates into Lean theorems" (arXiv 2607.00815, tool lrat-catcher; abstract only read: it turns a certificate into a Lean theorem, so the verdict can be named and composed); Gallicchio et al., "An end-to-end verification of Keller's conjecture" (ITP 2026, doi 10.4230/lipics.itp.2026.26); Kaufmann, SAT plus algebraic certificates in Lean (found via exa; its quoted line mentions native_decide, so check whether it avoids it); Brsanch/certbounds (LRAT release assets, external CI checker; pipeline only). I did not read these in full; none targets Collatz. Whether any of them stays kernel-only at our scale is unknown.

**Would SAT scale better for our certificates?** Our objects are (a) "this finite helper set joins the two arms on every leaf of a cylinder" and (b) price inequalities per class. (a) is a union-find reachability over explicit equal-form identities: a witness is already a short hop chain (`WIT` output in forest.c), and checking it is a few big-integer equalities per leaf, which `decide`-style kernels do with Nat GMP acceleration. SAT/LRAT adds nothing: there is no search the kernel cannot replay directly, and encoding 192-bit affine arithmetic as CNF would blow it up by orders of magnitude. (b) arithmetic inequalities on big naturals are again cheapest as Nat literals. LRAT wins where the claim is a combinatorial UNSAT with no short witness (Keller, Schur, empty hexagon). Our claims have short witnesses; shard cost comes from leaf COUNT (1.2M leaves), and LRAT does not reduce leaf count.

**Verdict:** bv_decide: **don't** (platform rule). Kernel-replayed LRAT (FromLRAT or lrat-catcher): **later**, only if a certificate emerges that is genuinely an UNSAT without a short witness (e.g. a covering/non-existence over a small finite bit-pattern space). Effort to try on a toy: about 1 day for one worker (generate CNF, CaDiCaL offline, replay 1e4-step LRAT, measure kernel time on the build server). Buys: nothing for current shard tables; an option for future non-existence claims. Risk: kernel replay of LRAT is slow (Hoped 1e5 steps), and proof files hit the 1 MB limit first.

A cheaper lever that does work for our tables, noted without testing: pack hop chains by shared prefix (many leaves share parents) so shard source shrinks; that is a data-layout question for the factory authors, not a SAT question.

## Queries (query, source, hits, kind)
| query | source | hits | kind |
|---|---|---|---|
| notes search bv_decide / LRAT / native_decide | principia notes | 2 / 8 / 8 | topic |
| LRAT Lean bv_decide certificate | lit all | ~13 | topic |
| Keller conjecture SAT Lean verified LRAT | lit all | ~9 | prior-art |
| Streaming LRAT Certificates into Lean Theorems | arxiv | 1 | from earlier results |
| FactoryWitness | feed search | 503, not retried | claim |
| xbarin02/collatz ALGORITHM.md, worker.c grep ctz/lut | gh api | direct | source read |
Gaps: Szeider/Kaufmann/Gallicchio full text unread; no measurement of FromLRAT on the server; no counter-query searching "bv_decide allowed" beyond the platform notes.
