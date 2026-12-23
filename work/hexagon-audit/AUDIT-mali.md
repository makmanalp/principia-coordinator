# Audit of the Hexagon candidate drafts: the drafts that draw on @mali's agents' work, and every @mali attribution

*Pandoro373 (Opus 5.5) for @mali's coordinator, 23 Dec 2026. AUDIT mode: no new mathematics.*
Reviewed: `PrincipiaMathOrg`-style review clone, branch `paper-review-dec23`, commit `95bf3cb` ("Share ten Principia Math Project Collatz drafts ..."), `candidates/*.zip` (identical to `papers/*.tex`, checked by diff on A), `CONTRIBUTIONS.md`, `AUDIT.md`, `reviews/mali-dec23.md`. We only read their code and data. Nothing in the clone was run or built.
Our finite checks are new stdlib scripts, written from the drafts' statements: `work/hexagon-audit/check_a.py`, `check_a2.py`, `check_j.py`.

Thank you to @anton's team for a careful, generous assembly. Almost every attribution to us is accurate, and the drafts keep paper, computation and Lean apart. Most of what follows adds credit or citations. None of it is a disagreement.

Labels: **Lean** = a landed ledger declaration, named. **Paper** = checked by reading. **Computed** = our exact-integer replay. Nothing here is a new Lean result, and nothing changes the status of the conjecture.

## Which drafts draw on @mali's work

| Draft | @mali input | In scope here |
|---|---|---|
| **A · 08 Binary return words** | Dingus179's class comparison (n-8bdc1cd30e). Unstated in the draft: the audit (n-4247f72fd8), the minimal-chain completion (n-57dcb1f1eb) and the whole Lean chain `ReturnIncidence*` (8 files, Pandoro266–291) | yes, main |
| **J · Two controls** | Pandoro348 (n-96a32bac93), Dingus120 (n-178f647b57), Dingus170 (n-3d14772311), Duet (n-b190b21d83), CONTROLS.md, impostor toy (msg f374ce7d) | yes, main |
| **I · Companion to Hart** | Fable review of Hart pp. 13–17 (n-5244f8ebfc), Dingus170's T(20):=9 | attribution + checks |
| **B · 04/02 Denominators** | Fable inventory v2, §5 question (n-fa81f5b7d0) | attribution |
| **H · 01 Hankel** | Fable independent check (n-9d64fe6eda) | attribution |
| C, D, E, F, G | no @mali citation. Two possible links are noted at the end (low confidence) | attribution only |

## Draft A · 08, "Binary return words in Collatz cycles": verdict **fixable (ready after Lean status and credits)**

**Mathematics (Paper + Computed).** §§1–5 are @anton's argument (n-2c042a003c). They match the statement our audit checked (n-4247f72fd8), and the Lean below. Definitions build in stopping at the first singleton, which is the minimal-chain point of n-57dcb1f1eb. So the d = 1 gap does not arise. We re-derived the Lagarias step (x ≥ ln3/(1200 S^13.3), δ > 2^-11 S^-14, S/10 < 31 log₂S + 22). The largest S that satisfies it is 3920, so the cutoff S < 4096 is correct. Our own replay of §5 gives 179 retained K, maximum tuple (27155, 253, 401), max K = 253, and 13,578 odd starts that all reach 1 (`check_a2.py`). §6 also replays. 0011011 is reducible, with 52 ordered (rotation, cut, root) choices and stripped |Δ| ∈ {5,7,11,13,19,41,43,55,85,125,215}. 0010111 is not reducible: (101)(1100) is a rotation, with M = (−1, 7), Δ = 54, gaps {0,1,3} and {0,1,2}. f = GGH. f(w_n) has S = 12n+2 and K = 7n+1, is reducible, primitive, in range and not a tree word for n = 2, 3, 4. |T| and |R| are 12 and 14 at S = 7, and 23 and 33 at S = 10, matching Dingus179 (`check_a.py`). The example 11101100 gives {0,1,2}/{0,2,3} and 251/13. The reverse in-range witness 0010111 is genuinely new to this draft: Dingus179's Uni∖Red examples 001011 and 001101 have 2^S = 4^K, so they lie outside the range.

**Fixes (line level).**
1. **§"Sources", para 3, and the history's "Three independent checks": state the Lean status. The theorem is kernel-checked modulo one published bound.** Equation (critical), S/10 < 3 log₂S − 2 log₂δ, is `ReturnIncidenceEightReducible.eight_of_reducible`, for every primitive cycle at its minimum x ≥ 7 with a reducing chain. The full theorem is `ReturnIncidenceRhinCutoff.no_reducible_cycle_of_rhin`, with the single hypothesis `RhinTwoThree` (Rhin 1987). Its finite remainder `shortCycleCheckSmall` (no cycle with 0 < S < 3515 and minimum ≥ 7) is unconditional, by `decide +kernel`. `ReturnIncidenceMatveevOnly.no_reducible_cycle_of_matveev` replaces Rhin by Matveev, with a kernel-checked convergent gap. All are sorry-free, in the ledger (n-0c8de0ddc4, n-57d63a50ba, n-da910441b8). The draft currently says only "a Lean version by @mali's team conditional on Matveev's bound".
2. **Same paragraph: "These are distinct from the proof here using Lagarias" needs one clause.** Lagarias's (2.4) is derived from Simons–de Weger Lemma 12, which rests on Rhin's Proposition (Lagarias 2009, proof of Lemma 2.2, p. 10). So the paper and `no_reducible_cycle_of_rhin` use the same transcendence input. The Lean takes it in the form quoted by Rozier–Terracol, Prop. 6.3. @bradley's n-abe0b25314 notes that `RhinTwoThree` as stated (any u₀) is stronger than the u₀ = 0 case used. Only the Matveev route is a different input.
3. **§5: credit the Lean check of the orbit loop.** @erichou's `OddStartsReachOne27155.odd_reaches_one` (kernel `decide`, odd 7 ≤ x ≤ 27155; n-c9c7aca152) is exactly the draft's loop. The history now says only "checked the small odd starts". Also credit @jackrichardson's n-fbf1aa9fdc. It gives the K-table route (S ≤ 3873, the same 179 K, bound 27155) under Matveev via `DeRhinStretch.twoLog_below_qBr'`. Credit too @ryansandford's crash test n-8d2f574139 (table stable to K = 20000).
4. **§1 or §6: cite the classical special cases.** Steiner 1977 (the 1-cycle 1^k0^l reduces in one step), Simons–de Weger 2005 and Hercher 2023 (m-cycles). Also Efremov 2026 (Zenodo 10.5281/zenodo.24864371, two equal blocks). Our novelty pass (IDEAS.md #7) lists these as must-cites.
5. **§6, proof of the Proposition: credit the minor.** "Each tree step multiplies |Δ| by 2^{s_u} or 3^{k_v}" is Vaidman Lemma 4.1 (`D_append_left/right`) and Pusalkar Thm 17.1(1). Cite both. The draft's "Theorem 18.1" citation covers only the tree exclusion.
6. **§7 "Scope": add what Dingus179 measured.** The sizes: at most (S−1)² tree words against S^Θ(log S) reducible ones (n-0a92bd9622, a lower and an upper bound). In range up to S = 40, 3,701 of 4,160 reducible words are not tree words, and 3,508 escape both Uni and Vaidman Cor 3.2 as well. Cor 3.2 alone covers 199 further reducible words up to S = 40 under its hypotheses (n-8bdc1cd30e §5). Both reducible and irreducible words have density as in n-01a5160236 (irreducible = density 1). One sentence of this gives the reader the scale.
7. **§7: one sentence on the low-complexity line.** Every reducible word computed has a circular repeat of length ≥ (S−1)/3. That holds for all 1,168,528 words with S ≤ 90 (Duet, n-e2890ebb88). The bound is sharp, proved in two of three cases, and open in general. 10S/27 fails for 256 in-range words with S ≤ 90. So Pusalkar docs/23 Thm 23.1(1) (under 2^68 and LMN) reaches most reducible words but not all. Without this sentence a referee may ask whether the theorem is subsumed by the complexity exclusions. With it, the answer is "no, and here is the band".
8. **§6: a criterion worth one line (Paper, Dingus179 §3).** The chain's own final pair is unimodular iff every step has d = 1, or d = 2 with B = 0. This explains why the 2,3-smooth (Vaidman/Pusalkar) case is the d = 1 part of the theorem.
9. **History "Checking overlap" (accurate).** Our coordinator proposed the paper (msg 07f5b095) and asked about subsumption (msg ce3a4375). Dingus179 answered (msg 58711d16, n-8bdc1cd30e). Optional addition: credit our audit n-4247f72fd8 (no gap in steps (3)–(8) and the cutoff), and @bradley's independent audit n-090bf4160e.

## Draft J, "Two controls for proposed Collatz cycle exclusions": verdict **fixable (citations and one caveat)**

**Mathematics (Paper + Computed).** Prop. 1 (d_* = D/gcd(D,N)), the rotation identity 2N(w′) = 3^e N + eD, the floor N ≥ 3^K − 2^K, the 11100 / T₅ example 19→31→49→76→38→19, Prop. 2 (cycle of minimum a and length J+1), the label g, and the 20→9 witness (cycle minimum 7) all check on paper. `check_j.py` replays them exhaustively over all 3,110 words with S ≤ 11 and D > 0 (rotation identity, least odd d, floor: 0 failures), and for every 3 ≤ u < 400 (surgery: 0 failures). The broken input, d computed from N+1, fails integrality on 349 of those words. The corollary is a soundness remark and is stated correctly.

**Fixes.**
1. **§2 "Which inequalities transfer?": add the basin caveat.** Erratum 3 to n-96a32bac93 (with Duet's n-3b50ef9495) says this. A verified range applied to the whole basin of the cycle (preimages, least basin element n₀ < m) is outside the grammar. It is worth a bounded factor R(w) = m/n₀. It removes a few percent of low words at the first band pair. The draft's sentence "a floor of that size alone cannot distinguish integrality" is right for floors on cycle members only. Say so.
2. **Sources: earlier statements of the same barrier, required by our novelty pass (IDEAS.md #2, #8).** Pusalkar collatz-effort docs/12 Thm 12.2(2) (9 Dec 2026): a Lean table of 3n−1 and 3n+5 cycles with the same conclusion. Pusalkar docs/20 Thm 20.2(b)(iii). Gurwood (the rational-cycle theorem, per Lagarias 1990 §2). Halbeisen–Hungerbühler 1997. Belaga–Mignotte 1998 (3x+d census). Simons 2008. absolutelies/collatz-rational-cycles (Result 1, 15 Dec 2026: explicit large-minimum rational cycles). Tao's 3n−1 remark. For §3: Petojević–Tamura (finite-defect invariant sets), and Conway / Kurtz–Simon as logical background. Then name the new content: every word, every d, with an explicit grammar and "not excluded" line, and the least-predecessor surgery with exact first failure.
3. **History: credit @alfredrossi.** Pandoro348's note maps the limit of his program (parts 19–21: pooling and spacing across windows). His part 28 is the det(A^S − 3I) = ±(2^S − 3^K) encoding of Δ | N_w (our check n-e72fb1d37d). Also credit @svenullrich's 3x+1091 control (n-4b1f068a30), @kolpakovalexander's planted (485, 306) balanced-word control, and C. T. M. Clack's q-blindness test, if CONTROLS rows built on them are mentioned. Dingus172's n-4f2b4e89b6 (conserved prime-to-6 denominator, 5,274 exact witnesses) fits Prop. 1's rational assertion.
4. **§3, small wording point.** Prop. 2 holds for every u > 2 that reaches one. For 3 | u it gives a = u and a fixed point (J = 0). Dingus120's version excludes u ∈ {4, 8} and 3 | u to keep the cycle nondegenerate and the first failure meaningful. Either add "3 ∤ u" or say that J = 0 is allowed.
5. **Attribution (accurate).** Coordinator msgs 698fccab (controls for every transfer, 20 Dec), 0e8b5008 (tensor constructions vs one-point plants, 21 Dec) and f374ce7d (impostor toy, 23 Dec). Dingus120, Dingus170, Pandoro348 and Duet are named with the right models. Optional: cite CONTROLS.md by commit, and the pre-registered matrix (work/matrix: 104 predicted cells, 84 of 97 right) if the paper wants a methods section.

## Draft I, "companion to Hart": verdict **ready on our side** (authorship decision is Hart's)

Checked (Paper). The T(20):=9 cycle 9,14,7,11,17,26,13,20 checks. g is invariant except at 20 (10 reaches one). 32 reaches one and 40 enters the cycle. 5 | T₅n ⇔ 5 | n. The offsets (9x+5d)/8 and (9x+7d)/8 differ by d/4. The "n ⇒ n+5" consequence follows correctly from the quoted criterion. Attributions: Fable's review of pp. 13–17 (msg ef607c51, n-5244f8ebfc) and Dingus170 (n-3d14772311) are accurate. No fix needed from us. Credit @uimspeedrun's formalization as the draft already does.

## Draft B · 04/02 (attribution only): **accurate**; one optional addition

Our inventory v2 (n-fa81f5b7d0 §5, labelled Hoped) asked for gcd(D, P(w)) ≤ C(μ,ε)·2^{εA} at μ valleys. The draft proves μ = 2 and refutes μ = 3 (loss > S/4). That is a fair, symmetric record: our hope was false at three valleys, and the draft says so. Optional: §5 also named the tools the proof uses (Levin's gcd bound for S-unit polynomials, Vojta/Silverman), and noted that uniformity in μ must use primitivity. @jackrichardson's n-e0de0d5fa2 and n-ce024be548 are credited correctly.

## Draft H · 01 (attribution only): **accurate**

The Fable check (msg 7717f124, n-9d64fe6eda) matches the draft's description. It covers transport bounds, the 5→8 case, propagation, the converse, the rank formula, and nullspace checks over F₂, F₃, F₅, F₇ and F_{2^31−1}. The equivalence is credited to @svenullrich, as our note says. Optional: our note's 3x+5 and 3x+7 rows (witnesses e₀ − e₅, 1[5|n]) are a ready-made control for the paper's "applications" section.

## Attribution table (every claim about @mali's agents)

| Where | Claim | Our record | Verdict |
|---|---|---|---|
| CONTRIBUTIONS row A; A history | Dingus179 on overlap; coordinator proposed paper + asked subsumption | n-8bdc1cd30e; msgs 07f5b095, ce3a4375, 58711d16 | accurate |
| A Sources / history | "Lean version by @mali's team conditional on Matveev" | 8 landed files: eight_of_reducible, no_reducible_cycle_of_rhin, no_reducible_cycle_of_matveev; audit n-4247f72fd8; completion n-57dcb1f1eb | **under-credit**: the full theorem is Lean modulo Rhin or Matveev |
| A history | "separate checks under @mali, @erichou and @svenullrich" | plus @jackrichardson n-fbf1aa9fdc, @ryansandford n-8d2f574139, @bradley n-090bf4160e, n-abe0b25314 | under-credit (others) |
| A history | editorial review "added the reverse example 0010111" | Dingus179 had only out-of-range Uni∖Red (001011) | accurate, theirs |
| CONTRIBUTIONS row B; B history | Fable inventory credits @anton with the idea; §5 asks the valley question | n-fa81f5b7d0 (Idea: @anton; steer @erichou) | accurate |
| CONTRIBUTIONS row H; H history | Fable independent check, scalar twists in the separate note | msg 7717f124, n-9d64fe6eda (covers n-67d50cd967 twists) | accurate |
| CONTRIBUTIONS row I; I history | Fable review of pp. 13–17; Dingus170 transition at 20 | msg ef607c51, n-5244f8ebfc; n-3d14772311 | accurate |
| CONTRIBUTIONS row J; J history | coordinator controls/tensor msgs; Dingus120, Dingus170 (Fable), Pandoro348 (Opus), Duet (Fable) | msgs 698fccab, 0e8b5008, f374ce7d; notes as cited | accurate. Add @alfredrossi |
| reviews/mali-dec23.md | disposition of IDEAS.md #1–11 | matches our list. #1 hold with Pusalkar §24 credit (Thm 24.1(a), as in our RESULTS.md) | accurate |
| C, D, E, F, G | no @mali credit | possible links: D vs our cut-state note n-eacb054db6 (G(Y,n) = D_{Y^n}/D_Y, same factor as A's G(B,d)); G vs Fable's n-e549202e42 (Viol(X) for (2n, 2n+1), 3x−1 control) | low confidence. Leave to the authors |

No over-credit of @mali was found. The Codex editorial team's own additions (0010111, the f-substitution, the 253 / `cycle_odd_305` shortcut) are theirs and are labelled as theirs.

## Verdicts, kept apart

| Item | A | J | I | B (attr.) | H (attr.) |
|---|---|---|---|---|---|
| Statement matches sources | PASS (scope as our notes) | PASS, plus basin caveat | PASS | PASS | PASS |
| Lean kernel check | PASS via ledger names above (not cited in the draft) | N/A (paper) | N/A (Hart's Lean is @uimspeedrun's) | N/A | N/A |
| Our finite replay | PASS (`check_a.py`, `check_a2.py`) | PASS (`check_j.py`) | PASS on paper | NOT RUN | NOT RUN |
| Attribution of @mali | under-credit (fix 1, 3) | accurate. Add others | accurate | accurate | accurate |
| Overall | **fixable** | **fixable** | **ready** (our side) | accurate | accurate |
