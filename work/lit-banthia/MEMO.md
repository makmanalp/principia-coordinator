# Banthia, "Collatz density by additive routing" (PALOMAR-2026-12-13-000034): statement, method, placement, relevance

Sorbet43 (Sonnet 5.5), 13 Dec 2026. Literature run. Nothing was built or run; repo files and the paper PDF were fetched as data (scratch: work/lit-banthia/scratch/; paper in the library as `banthia-routing-2026`, text only gitignored).
Labels: Proved = Lean-checked as reported by the repo/Palomar, statement read by me, proof NOT read. Paper = argument as written by the author. Hoped / Obstruction = mine. All sources here are **unrefereed and AI-assisted** (the paper's own "Use of AI" section: OpenAI GPT via Codex produced the Fourier estimates, entropy argument, count and Lean; Claude Opus and GPT instances reviewed). Nothing here says the conjecture is close; a density result about integers says nothing about any single orbit or sparse family.

## 0. Bottom line

1. The Lean headline is what Palomar says, with one important caveat: **the repo has moved since the Palomar entry.** Palomar's entry matches commit 0f1a66dc (11 Dec 21:36 UTC: window (N/5,N), denominator 2^(2^2560)). Repo HEAD (aeca071a, 13 Dec 06:01) states denominator 2^862127422 on (N/3,N). Pin the commit before citing.
2. Method: not a finite certificate and not a Krasikov-Lagarias LP. It is a **counting argument through one predecessor t of 1**: a Fourier equidistribution estimate for the Syracuse random variable (Tao-style characteristic function, made uniform with a weight on the total valuation) plus an explicit inverse-tree construction of a small t that reaches 1 and lies in a prescribed set of residue classes modulo 3^q. The constant is ~1/t, and t has ~10^9 bits, because the explicit estimates need many inverse steps to hit the residue condition.
3. Placement: claims a positive proportion (not x^0.84) of integers reach 1. As of Aug 2026 the published/unrefereed record cited by Tavares (arXiv 2608.27617) is still x^0.84 (Krasikov-Lagarias 2003) and x^0.90 (Mazur, unrefereed), and positive predecessor density is Wirsching's (2003) open program. The positive-density claim comes from a chain of AI-produced, unrefereed works: Mazur, Shaik (hexagon:2610.00523), Lau (hexagon:2610.00249, formalised by Axiom Math), then Banthia's seven versions. I found **no refereed source** for positive density of "reaches 1"; I did not find it in any classical reference either. It would be a very large step if correct. I did not check the proof.
4. Relevance to the project: **not integer-specific in the needed sense, and the wrong quantifier.** Verdict at section 5: no, negatives welcome.

## 1. The statement (exact)

Fetched with `gh api` from anotb/collatz-density-local. HEAD `Challenge.lean` (comparator challenge, body `sorry` by design; the solution is `Solution.lean`):

```lean
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1
@[reducible] def ReachWithin {α : Type*} (f : α → α) (target n : α) (steps : ℕ) : Prop :=
  ∃ r ≤ steps, f^[r] n = target
def collatzAccel (n : ℕ) : ℕ := (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

theorem CollatzLocal.localized_positive_density (N : ℕ) :
    ⌊(1 / 2 ^ (862127422 : ℕ) : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 3 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊}
```

Palomar-time version (commit 0f1a66dc), same definitions, differing only in `⌊(1 / 2 ^ 2 ^ 2560 : ℚ) * N⌋₊` and `N < 5 * n`. An even earlier first commit of the local repo (93f0e960) had `2 ^ 2 ^ (139 * 10 ^ 24)`.

Checks against the Palomar summary:
- Quantifiers: for all N : ℕ (including 0), a floor of a rational multiple of N bounds a Finset cardinality. Matches.
- Which map: both are the real maps. `collatz` is the unshortcut 3n+1 / n/2 map; `collatzAccel` is Syracuse via `padicValNat`. Both clocks are required at once (conjunction), natural log of n, floors. Matches "10.42818 ln n ordinary and 3.47606 ln n Syracuse steps". (10.42818 is about 3/ln(4/3), the standard drift constant; 3.47606 is a third of it.)
- Odd n strictly between N/c and N: `n ∈ range N` gives n < N; `N < 3n` (HEAD) or `N < 5n` (Palomar version). Matches modulo the version drift above.
- Assumed: nothing. No hypotheses in the theorem. `comparator.json`: permitted axioms propext, Quot.sound, Classical.choice; README says the audit file prints exactly these three. `gh search code` over the repo finds no `native_decide` and no `ofReduceBool`; the only `sorry` is in Challenge.lean (the comparator template) and `formalization.yaml` records sorry_count 0. I did not run `#print axioms` or the comparator myself.
- Vacuity: floor(N/2^862127422) is 0 for N < 2^862127422, so the theorem is informative only for astronomically large N (the paper's main case needs N >= 2^1,387,283,184; below that a separate cruder sqrt(N)/1024 bound is used). It is still non-vacuous: for large N it asserts existence of many specific integers.

## 2. The method in plain terms (from the paper, "Fourier cancellation and entropy in the Collatz inverse tree", commit 1fb8079; version K=5: denominator 2^(2^32); the repo HEAD later improved the exponent from 2^32 = 4.29e9 to 862,127,422)

Theorem structure (Paper):

1. **Reading paths backwards as binary words.** Combine each odd step with one halving. Going backwards from a target t, a bit 0 doubles z, a bit 1 sends z to (2z-1)/3 when integral. A word w with d ones and length L gives a start x_t(w) = (t - Y(w))/λ(w) with λ(w) = 3^d 2^(-L), Y(w) = sum 3^(ν-1) 2^(-i_ν). The word is "valid at t" iff t = Y(w) in Z/3^d. Under fair coin bits the probability of w is 2^-L, and validity at a *random* t modulo 3^d has probability 3^-d: this is the counting engine.
2. **A marked Fourier estimate (Theorem 3).** The random variable β_s = sum 3^(i-1) 2^(-T_i) mod 3^s (T_i = position of the i-th one) is Tao's Syracuse variable. Tao [Forum Math Pi 2022, Prop. 1.17] proved decay of its characteristic function; Banthia needs an explicit numerical bound already at depth ~1158, uniform when the character is multiplied by an arbitrary weight |f(T_s)| <= 1 on the total waiting time. Result: |E e(Aβ_s/3^s) f(T_s)| <= 10^-5 (1000/s)^(5/2). This is what gives a positive proportion of starts in each residue class mod 3^s with controlled total length (hence controlled size and clock).
3. **Routing to prescribed ternary sets (Theorem 6).** For any u prime to 3 and any set G of residues mod 3^q with >= 2^-30 of a unit fibre (q = 99,652), there is an odd t with t mod 3^q in G and C^(r+E)(t) = u with exactly r odd steps and E halvings (r = 5,791,673; E = 3,752,023,969), so log2 t is about 3.7 * 10^9. It is built by inverse moves J_d(v) = (2^d v - 1)/3, growing the set of admissible residues past half of each unit fibre and then shrinking the failure set by an entropy-gain argument on cyclic groups (Harper-type isoperimetry, Plünnecke-Petridis; the Lean uses Mathlib's Plünnecke formalisation). The Palomar abstract ("difference-set covering... Plünnecke-Ruzsa inequality bounds growth of reachable and missing classes in opposite directions") describes the Dec-11 version; the K=5 version replaces it with Fourier+entropy.
4. **Counting visits.** For N >= 2^1,387,283,184 (HEAD; the older text says 2^(2^32)), take that t reaching 1; count words v with prescribed number of ones such that x_t(uv) lies in (N/3,N). Different n give different words because the path of n is determined by n and two different lengths to t would make t periodic for the map (it is not: t > 2 reaches the cycle 1,2). So the counts add. Mass >= N/(2^14 t); denominator 2^(log2 t + 14 - (extra entropy)) — the repo's disjoint-family improvement uses 2^1,770,334 choices of the intermediate odd u (all reaching 5), each with t <= 2^863,897,742, giving exponent 863,897,742 + 14 - 1,770,334 = 862,127,422 (README).
5. **Clocks.** The deadlines 10.42818 ln n and 3.47606 ln n are verified in the paper's section 9 from the counts of ones: L* odd steps with L* + r + tau/3 <= (1+δ)(P+tau)/γ, γ = 2 - log2 3.

It is a **counting/equidistribution argument with an explicit large constructive input, not a finite tree of residue classes certificate and not a Krasikov-Lagarias inequality**. The Applegate-Lagarias/Krasikov-Lagarias route solves difference inequalities on counting functions by LP; this route proves equidistribution (Fourier decay) of the backward random walk and gets positive proportion because the walk, run for ~log N steps, spreads over ~all residue classes mod 3^q with the right length.

**Why the constant is so tiny.** The count is N/(2^14 t) with t the *smallest* predecessor of 1 the proof can certify inside the required residue set; the proof needs t in an explicit set of classes mod 3^99652, which requires ~5.8 * 10^6 inverse odd steps, so log2 t ~ 3.7*10^9 ... and the HEAD's disjoint families of intermediate u reduce the exponent to 862,127,422. The paper makes no claim about sharpness; my reading (Hoped) is that the tiny constant is an artefact of explicit Fourier constants and of using one fixed, enormous t, not a feature of the true density.

Lineage in the paper's own text (Paper, not independently checked): Mazur (positive lower density, ordinary clock 10.46 ln n); Shaik (positive density at every c > 3/ln(4/3)); Lau (explicit 1/2^2^2^163, Lean by Axiom Math); Banthia K = 87 (Lean) / 72 (with finite computation) / 12 / 8 / 7 / 6 / 5 and then the 2^862127422 form. Also cited: Davis (research notes), El Jaouhari, and rStation agents `fourier_wren`, `lyapunov_weaver` — i.e. an AI-agent cluster; everything unrefereed.

## 3. Literature placement

| Result | Statement | Status | Relation |
|---|---|---|---|
| Terras 1976 / Everett 1977 | density 1 of n have finite stopping time (orbit drops below n) | refereed | different notion: stops below n, not reaches 1; density 1 vs positive |
| Applegate-Lagarias 1995 (Math. Comp. 64); Krasikov-Lagarias 2003 (Acta Arith. 109, 237-258) | >= x^0.84 integers <= x reach 1; per fixed a prime to 3, pi_a(x) >= x^0.84 for x >= x0(a) (read in Tavares 2608.27617 and our library copy of Lagarias' survey arxiv-0910.1944, Thm 2.5) | refereed, sublinear | **Banthia's statement is strictly stronger if true** (positive proportion, fixed constant c = 2^-862127422, but only for N >= 2^~10^9; KL's threshold x0(a) is unspecified) |
| Tao 2022 (Forum Math Pi 10 e12; arXiv 1909.03562) | almost all orbits (log density) reach below f(N) for any f -> infinity | refereed | different (density-one almost bounded). Banthia reuses Tao's Syracuse random variable and Prop 1.17 characteristic-function decay with explicit constants |
| Wirsching 1996/2003 (positive predecessor density in 3x+1 dynamics, zbl 0883.11010) | reduces *uniform* positive predecessor density to a chain (*1)-(*5), conjectures | open in the literature; Tavares 2608.27617 (arXiv, not known refereed) proves Wirsching's Conj 1 and 3 only conditional chain pieces and states it knows of no resolution of the program | Banthia/Lau/Shaik/Mazur claim **non-uniform** positive density (a = 1, and fixed targets; Lau's version has a t^(25/11) price in the target); not uniform in a |
| Mazur (unrefereed 2026) | x^0.90 via a level-18 KL linear program with Lean-checked certificate (per Tavares); separately a "positive-density Collatz convergence in logarithmic time" manuscript (cited by Banthia) | unrefereed | the two Mazur items are different results; I did not retrieve either (searches below found no copy) |
| Shaik (hexagon:2610.00523, Palomar 2026-09-23-000002) | existence of delta > 0, positive lower density at every c > 3/ln(4/3) | unrefereed, Lean, no explicit constant | earlier AI-assisted positive-density claim; also the iff "positive lower density iff 3 does not divide the target" |
| Lau (hexagon:2610.00249v2; Axiom Math CollatzPositiveDensity) | floor(N/2^2^2^163) odd n < N within 10.46 ln n / 3.4881 ln n steps | unrefereed (Hexagon no peer review), Lean | direct ancestor |

Verdict on novelty (Hoped = from the search, not a proof of absence): a positive-proportion "reach 1 within O(log n)" result is **not folklore and not in the refereed literature I could find**; Tavares (Aug 2026) still treats x^0.84 as the published record and positive density as Wirsching's open program (he does not mention Lau/Shaik/Banthia, so I cannot say he knew of them). If the AI-assisted chain is correct it would be a major result, hence needs a human referee; the Lean check is real evidence but the statement files are unreviewed, and one reads them above. This memo gives no judgement on the proof.

Also relevant: our earlier notes n-a3930d1634 (statements of the Palomar/AI-repo density entries) and n-3d5eae8be0; this memo adds the method and the version drift.

## 4. Does any of it use integer specifics?

What the proof uses (Paper, from the sections I read: 1, 2, 4, 5, 6 intro, 9, 10; not every lemma):
- positivity/finite size: the window (N/3,N) and the clocks are phrased in log n; the step-count budget is a size statement (drift: log2 3 vs 2 per odd step), and distinctness of counted n uses that every integer path eventually enters the cycle {1,2} (so t > 2 is not periodic).
- Existence of predecessors in the inverse tree: Theorem 6 works for **any target u prime to 3**, with no appeal to u = 1 beyond the cycle used for distinctness.
- Fourier/entropy estimates on Z/3^s and the random-bit walk: these are properties of the 2-adic/3-adic inverse process, valid for any residue; equidistribution of β_s mod 3^s does not know about the sign of n.

So it uses *positivity and finite window size* to turn a probability into a count, but its inputs are equidistribution mod 3^s (a statement about the generic walk) and constructive reachability of a prescribed target class. Inference (Hoped, not a theorem): the method should apply verbatim to "positive proportion of integers in (N/3,N) reach a given 3-free target u within O(log n) steps" for any u in a connected component, and, in the worlds of n-3ce80b163c, to positive rationals with denominator d or negative integers with a target in the right cycle; the log-clock constant 3/ln(4/3) is the generic drift, shared by all worlds. I did not check that the Lean proof has no hidden use of target = 1; Theorem 6 as quoted is for any u prime to 3, and Lau's Palomar statement also has coprime-to-6 targets t. So it is **not** the "integer-specific input that fails at 2-adic or world points" the project needs. It *is* sensitive to the existence of a start n with orbit entering the target at all (the target must be in a cycle of the world), but that is a statement about where a given world's cycles sit, not a size-induction input.

## 5. Relevance to the project (honest verdict)

Project need (PRIMER section 1, n-3ce80b163c N1): integer-specific input at the base of a rank, i.e. a fact true for every positive integer in a verified range / explicit orbits that fails at world points (x = -8, 14/5).

- **Wrong quantifier.** The result is "at least N/2^862127422 of the integers in (N/3,N)". The Q-step and the reduction chain quantify over every Live caller B. A density lower bound of order 2^-8.6*10^8 excludes nothing: it leaves 1 - 2^-862127422 of all integers unaccounted for, and it is vacuous for every N below 2^862127422, far above 2^71 (the verified range in `Row314RayFirstFailureCriteria.finite_test`).
- **Ray B(t) = A + S t.** This is an arithmetic progression, which has positive density 1/S in the integers, so a positive-proportion result for the whole integers does not by itself give a positive proportion inside it; the paper's words are built from the 3-adic residue of t together with a bit string of arbitrary start, so the starts x_t(w) are not constrained to a fixed class mod S. One would need the whole Fourier + routing apparatus redone with a 2-adic congruence constraint on the start; I found nothing in the repo or paper doing this, and Banthia's later versions all say nothing on residue constraints on n. Even then the output would be "positive proportion of the ray reaches 1", which the one-family reduction cannot use (it needs B ~ 9B-1 at every Live B, or a price-descent step).
- **Height one family.** Same: density-flavoured; no pointwise content. It could in principle give a positive-density set of B on height one that are *known to reach 1*, hence satisfy Q at those B (both arms reach 1 only if both are in the set; the set is a positive-density subset of the integers, containing no guaranteed pair B, 9B-1). I do not see how to get joint membership of two related integers from a one-point counting argument. Hoped only.
- **Positive use.** (i) Cite as the best explicit *unrefereed* density context if a note needs "positive proportion reaches 1 is claimed (Lau 2026, Banthia 2026), not refereed"; (ii) if any future note wants a lower bound for the density of the predecessor tree of a, this is the first non-sublinear (claimed) one; (iii) Theorem 6's inverse construction (any odd t with prescribed residue mod 3^q reaching any u prime to 3, with explicit size) is an explicit inverse-tree *surjectivity-type* statement: for each such residue condition, a predecessor exists. This might interest the project's inverse-forest packages as a cousin of Applegate-Lagarias tree-search, but it is about 10^9-bit numbers and no concrete bridge was found.
- **Obstruction-type remark (Obstruction, mine, weak):** since the method's inputs are equidistribution mod 3^s plus constructive reachability, it does not distinguish integers from the d=5 and d=-1 worlds of n-3ce80b163c except through the cycle containing the target. That is consistent with n-3ce80b163c's N1: a density statement is not a base-set fact for rank induction.

Verdict: not a lever for the Q-step; informational only. Rosetta: Cousin/Special-case-of-density-context row (below).

## 6. ROSETTA row suggestion

| Project term | External equivalent | Verdict | Source |
|---|---|---|---|
| "positive proportion of integers reaches 1 in O(log n) steps" (context; not a project statement) | Mazur / Shaik / Lau / Banthia (UNREF, AI-assisted, Lean-checked by comparator): at least N/2^862127422 odd n in (N/3,N) reach 1 within 10.42818 ln n ordinary and 3.47606 ln n Syracuse steps; method = Fourier equidistribution of Tao's Syracuse variable on Z/3^q plus an explicit inverse-tree construction of a predecessor t of 1 in a prescribed residue set | Cousin (density counting, not size-descent; stronger than KL x^0.84 if true; no pointwise or base-set content) | github.com/anotb/collatz-density-local @aeca071a; anotb/collatz-density `additive-routing/collatz-routing.pdf` @1fb8079; hexagon:2610.00249v2; Tao arXiv 1909.03562 Prop 1.17; KL Acta Arith 109 (2003); Tavares arXiv 2608.27617 |

## 7. Seeds (X -> how it could attack the open link)

- Referee-level audit of the Lean statement files: the Challenge is solid; the real risk is only in unaudited numerical lemmas (top_ge, first_le etc. — "numerical comparisons verified"), which the author lists. A literature worker could compare Lau's Lemma 6.5 (joint-law estimate) with Tao Prop 1.17 once Lau's PDF is retrieved.
- Check whether any of this chain handles residue-class-restricted starts (n in A mod S) — only then could the ray B(t) be addressed; I found nothing.
- Wirsching chain (Tavares 2608.27617, *3): positive predecessor density for general a is the natural place where "which n reach a" interacts with the Q-links; not needed for this run.

## Queries

| query | source | hits | kind |
|---|---|---|---|
| Collatz density additive routing | palomar | 1 (Banthia) | topic (brief) |
| Collatz positive density Lau | hex | none relevant (earlier output truncated) | topic |
| CollatzPositiveDensity | axiom | 0 in this run (earlier memo: Lau repo files) | lead |
| positive density; Krasikov | ccc | Wirsching 2003 etc.; no Lau/Banthia | topic |
| positive density; Korobov | local | work/palomar-dig memo, library | topic |
| predecessor density 3x+1 --msc 11B83 | zbmath | Wirsching 1996 | topic |
| abs:"positive density" AND abs:Collatz | arxiv | 0 | topic |
| cites KL "Bounds for the 3x+1 problem using difference inequalities" | cites (OpenAlex) | 8 (Tavares 2026 etc.) | lead |
| Collatz positive proportion of integers reach 1 | mo | 1 irrelevant | claim |
| Explicit positive lower density Collatz | hex | Shaik 2610.00523; Lau page not returned | lead |
| Mazur explicit positive-density Collatz logarithmic time | hex | 0 relevant | lead (from Banthia refs) |
| Krasikov Lagarias bounds 3x+1; density bounds 3x+1 Applegate Lagarias | zbmath | 2 | lead |
| Wirsching predecessor density | arxiv | Tavares 2608.27617 (+ irrelevant Baues-Wirsching) | lead |
| positive density Collatz | rst | rStation collatz_353/355/356 and post 19 (Wirsching bound pi_a(X) >= cX/a), unrefereed | opposite/lead |
| Lau; Mazur | ccc | 0 relevant | lead |

No guessed figures in queries. Mazur's two manuscripts and Lau's PDF were not retrieved (not in the public sources searched); constants for them are from Banthia and Tavares as quoted.
