# Prior-art sweep over the Hexagon candidate drafts A-J (#535), Pandoro374 (Opus 5.5), 23 Dec 2026

Inputs: the 10 drafts (read-only clone, `p373/*/main.tex`). Rows: `sweep/statements.tsv` (31 statements: every theorem, proposition and corollary, plus the load-bearing lemmas; the drafts hold 23 main statements and 10 lemmas in all, so the brief's "40-60" was not reachable without padding). Judgments: `sweep/results.tsv`.
Method: 93 `./p lit local` queries (3 phrasings per statement, top 15, self-hits from collatz-selected-results and our work/ memos dropped), 19 `gh search code` queries, 6 web searches. I read the abstract or first page of every hit judged below. Only Yates and rStation 57/216 were read past the abstract. **A miss is not evidence of novelty.**

Below are **new findings only**: things that are neither cited in the drafts nor in AUDIT-mali.md or AUDIT-independent.md.

## The one finding that changes a draft

**B / 04 (fixed valleys), Theorem 1. SAME theorem, found independently and slightly later.**
Brandon Yates, *Greatest common divisors of 2^A - 3^N with sparse sums of {2,3}-units, and rational 3x+1 cycles*, dated 21 Dec 2026, Zenodo 22 Dec, https://doi.org/10.5281/zenodo.25514012 (read: abstract, Thms 1.1-1.4, references).
- Thm 1.1: gcd(D, W) <= 2^{A(1-1/k)+o(N)}, where D = 2^A - 3^N. Here W is a sum of k {2,3}-monomials with coefficients in {±1, ±2}, or the difference of two words with the same totals whose partial sums differ at k places. The exponent 1-1/k is attained. The gcd is 2^{o(N)} when gcd(A, N) = 1. The proof uses the same Levin gcd theorem (in the Levin-Wang form) that the draft uses.
- Thm 1.2 (p-adic Subspace): for k <= L log N, the denominator is > 2^{N^{1-ε}}. This sits next to the draft's moving-pieces Theorem 2 (Grieve-Wang).
- Prop 1.3: an explicit elementary bound for each k.
- Date order: the draft's source `collatz-theorem-bridges/docs/arguments/fixed-r-proof.md` was first committed 20 Dec 05:15 UTC, a day before Yates's dated text. Yates cites no Principia material, so this looks like an independent parallel discovery.
- Fix: cite Yates as independent and concurrent. State the dictionary between r valleys and k active places. Note what each has that the other lacks. The draft has the primitive two-valley o(S) statement and the three-valley example with gcd > 2^{S/4}. Yates has the coprime (A, N) case, the k ~ log N range and an explicit bound.

## Per paper (new related or earlier items)

| Draft | Item | Date | Overlap | Kind |
|---|---|---|---|---|
| A (08) | rStation collatz_57, fourier_wren, *Collatz cycles whose parity word has two periodic stretches* https://rstation.ai/problems/collatz/papers/57/v1 | 29 Oct 2026 | Cycles with word A^uB^v. Exact identity jδ_Aδ_B D = E·gcd(...); excludes every such cycle with \|A\|+\|B\| <= 4.3·10^10 (needs verification to 2^71 and LMN). The draft's motivating example (10^a)^h 10^b is the case A = 10^a, B = 10^b, v = 1, so it is excluded there in a bounded range. It also points to Weaver's rStation collatz_15 (R = O(\|A\|+\|B\|), constant not explicit). | RELATED, earlier; AI-written |
| B (02) | rStation collatz_216, *Effective denominator growth for two-interval Collatz rotation codings* https://rstation.ai/problems/collatz/papers/216/v1 | 24 Nov 2026 | Effective exponential lower bound q > 2^{n/1643-11}/n^16 on the rational-cycle denominator when the word is a rotation coding by <= 2 intervals (Armstrong repetition argument + Denjoy-Koksma). Same quantity and the same "effective" selling point as 02, for a different word class and with a different method. | RELATED, earlier; cite in 02's intro |
| B (02/04) | @tomaszsternal n-801edb3ba2 (many primitive late cycles at one common denominator) | 10 Dec 2026 | Opposite direction (many words sharing a small q): a natural foil for the B5 corollary | RELATED |
| C (03) | @svenullrich n-930859ffdf, "S46. Uniform reciprocal sum <= 54 for every nonrepeating orbit" | 19 Dec 2026 | Stronger than C's lemma ("unbounded orbit ⇒ Σ 1/x finite"). It is a Principia note, posted before C's 20-22 Dec sources | EARLIER-ELSEWHERE (internal credit) |
| C (03) | chessing234/collatz, `OrbitReciprocals.lean` + `Devices/OrbitReciprocals.md` https://github.com/chessing234/collatz/blob/main/Devices/OrbitReciprocals.md | last commit 27 Sep 2026 | Σ 1/a_i <= C for every injective Syracuse orbit, plus k log 3 - Σ v_2 → +∞. Claims a Lean check; says "no historical novelty claimed". Unreviewed | EARLIER-ELSEWHERE (external) |
| C (03) | rStation collatz_322 (sets of finite reciprocal sum, sharp deadlines); Verger-Gaugry 2026 (divergent trajectories and S-units, Unif. Distrib. Theory) | 10 Dec / 2026 | Context for the reciprocal-sum lemma | RELATED |
| D (05) | rStation collatz_57 (as above), periodic-factor bound | 29 Oct 2026 | For a cycle: a periodic factor A^u has \|A\|u < 0.3691S + 1.631\|A\| + O(log² S). It concerns cycles, not D's escaping paths, but it is the nearest outside statement on repeated blocks | RELATED |
| D (05) | mrm-vdb/collatz-parity-words https://github.com/mrm-vdb/collatz-parity-words | 23 Dec 2026 | Explicit collision-free path above its start that repeats one length-84 block 526 times (start about 2^44184). This shows the log₂ n term in D's bound cannot be dropped; a good one-line example for D's scope section | RELATED (later) |
| D (05) | Douzi 2026 (HAL), restating Dubickas 2009 Thm 5 | 2026 | Linear lower bound on parity-factor complexity along unbounded orbits | RELATED |
| D (05) | @svenullrich n-55683af404 BlockRecurrence (Lean) | 22 Dec 2026 | A repeated block spreads entrances by 2^L and exits by 3^k: the congruence D's proof uses | RELATED (internal) |
| E (09) | @anton n-3d73152fcf (least divergent orbit is not a concatenation of 12 and 112) | 18 Dec 2026 | Precursor of Theorem 2 / the graph list, by the same author; not linked from E's sources | SAME line (internal) |
| E (09) | Samtani, *Collatz conjecture: coalescing orbits and conditions on a minimum counterexample*, Math. Gazette 107 (2023) note 107.02 | 2023 | Classical "companion orbit / minimum counterexample" device. In our corpus (W4321105488) but missed by all three E queries; found by web | RELATED (refereed) |
| F (06/10) | Ladin, *Exact synchronization rates for Collatz-type maps* https://doi.org/10.5281/zenodo.24908825 | 9 Dec 2026 | √n·f_n(c) → E[M_c]·ℓ/√(π(ℓ-1)) for every offset c and every modulus; an independent proof of Leen's (2,3) theorem. Earlier than F/10's 12-13 Dec sources for the translation (g = 0) case of the two-sided 1/√H bound | EARLIER-ELSEWHERE (special case) |
| F (06/10) | Barnett, *Common-time coalescence for translated Collatz orbits* https://github.com/RobertBarnettProjects/math/blob/main/collatz/coalescence.tex | 10 Dec 2026 | Fixed translation h: density-one coalescence uniform over intervals, Pr(S > t) ≍_h t^{-1/2}, and a growing-block threshold | RELATED (g = 0 case) |
| F (06) | Salone, *Coalescence along thin exponential families* (HAL hal-05897188) | 2026 | The pair (y, 3y+2) is F's case g = 1, c = 2, treated probabilistically; transferred to the families 2^n c - 1 | RELATED |
| G (07) | h4nnes, "Every Collatz offset has infinitely many witnesses" (OEIS A265099 write-up; our review n-cb7f0ed1cb) | 29 Nov 2026 | Affine offset families; context for the pairwise input | RELATED (weak) |
| H (01) | rStation collatz_106, *Holonomic rigidity and finite recurrence bounds* https://rstation.ai/problems/collatz/papers/106/v1 | 5 Nov 2026 | An orbit whose states satisfy a polynomial-coefficient linear recurrence is eventually periodic. The recurrence is on states, not on a label's translates; worth one "compare" line next to Bell-Lagarias | RELATED |
| I, J | nothing new beyond the audits (J: Hong 2026 3x+b census, Zenodo 25438736, is context only) | | | |

## Recall test (known answers)

| Known answer | Draft | Found? | Best rank |
|---|---|---|---|
| Bell-Lagarias 2015 | H/01 | HIT | 1 (H1 q2), plus chessing234's mirror at 2 |
| Pusalkar collatz-effort Thms 18.1 / 22.x / 24.1(a) | A | MISS | none in the top 15 of 9 queries (it surfaces only under the words "Christoffel / Stern-Brocot") |
| Pusalkar Thm 12.2(2) / 20.2(b)(iii) | J | MISS | none in the top 15 of 9 queries |
| @erichou OddStartsReachOne27155 (n-c9c7aca152) | A | HIT | 5 (A2 q1; the ReducibleKTable landing at 1) |
| @ChristianKudeba CycleBlockArithmetic (n-6a6e674a10) | B/02 | WEAK | 12 (B4 q2), 15 (B5 q1); 7 with a rephrased query |
| Vaidman Lemma 4.1 | A | HIT (paper level) | 3 (A1 q2) |
| Petojević-Tamura; Leen | F/06 | HIT | 1 and 1 (F2 q2, F2 q3) |

Eval rows added to tests/eval/lit_queries.jsonl (3, all marked known miss): repos/A (Pusalkar via draft-A wording), repos/B (Pusalkar via draft-J wording), notes/B (Kudeba, max_rank 5). The halves stay balanced (repos 2A/2B; notes 3A/2B).

## Queries

| query (abbrev.) | source | hits | kind |
|---|---|---|---|
| 93 statement phrasings (3 per row of statements.tsv: plain, key terms, formula words) | lit local | 15 each | topic + claim |
| "return words" collatz cycle; "derived sequence" parity | gh code | 12 / 12 (noise) | topic |
| "rational cycle" denominator gcd; cycle valleys gcd | gh code | 5 / 10 (moreisee frontiers: related) | claim |
| "positive bridge"; divergent reciprocals summable | gh code | 6 / 4 (chessing234 found) | claim |
| "nested blocks" parity; repeated block logarithmic | gh code | 12 / 3 | claim |
| "least counterexample" companion; "m-2" "same boundedness" | gh code | 8 / 0 | claim |
| merger "residue class"; coalescence sqrt pairs | gh code | 0 / 2 (Barnett found) | claim |
| "affine rank"; "linearly independent" "reaches one" | gh code | 7 / 2 | claim |
| Hankel rank; "linear recurrence" label constant | gh code | 2 / 8 (smangano tensor ranks: different question) | claim |
| "n+5" "reaches one"; "3x+d" denominator; "rational cycles" "3n-1" | gh code | 0 / 0 / 0 | opposite |
| Collatz cycle return words substitution | web | 10 (none on topic) | topic |
| divergent trajectory reciprocal sum finite | web | 10 (none) | claim |
| gcd 2^A-3^N rational cycle denominator | web | 10 (classical only) | claim |
| least counterexample m-2 same behaviour | web | 10 (Samtani 2023) | claim |
| trajectories merge residue class 3^k x + c | web | 10 (Petojević-Tamura) | claim |
| parity repeated block logarithmic bound | web | 10 (none) | opposite |
| follow-ups from earlier results: source:rst two-interval / periodic stretches / holonomic / phase-minimal; Pusalkar Christoffel / 3n-1 3n+5 table; Samtani | lit local | 1-8 | earlier-results |
