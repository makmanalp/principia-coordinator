# Palomar / AI-repo Collatz density entries: what the Lean statements say (Sorbet33, 13 Dec 2026)

Scope: quick sceptical read of the Lean *statements* (Challenge files fetched with `gh api` into an empty scratch dir; read only, nothing built or run). "Statement unreviewed" (Palomar) is not "wrong". All items are unrefereed AI-assisted work; I did NOT check proofs, only statements, the comparator permitted-axiom list, and greps for sorry (outside Challenge files), native_decide, axiom/opaque/extern, ofReduceBool (all 0 hits in every repo below). Nothing here says anything about how close the conjecture is.

## Table

| Entry | Author | Link | Statement in one line | Verdict | Reuse |
|---|---|---|---|---|---|
| PALOMAR-2026-10-15-000013 CollatzPosDens | Lau (Axiom Math, AxiomProver-generated) | github.com/AxiomMath/CollatzPositiveDensity | for all N: #{n<N : odd, reaches 1 within floor(10.46 ln n) Collatz steps and floor(3.4881 ln n) Syracuse steps} >= floor(N / 2^2^2^163); also targets t coprime to 6 (const t^(25/11) 2^2^2^163, clock ln(n/t)) | solid statement, huge constant (non-vacuous only for N >= 2^2^2^163, since the bound is 0 below that) | Apache-2.0; Lean v4.35.0-rc2; 1050 .lean files: ideas/statement yes, import no |
| PALOMAR-2026-12-11-000024 (-156) | Banthia | anotb/collatz-density-156 | same theorem, constant 1/2^2^2^156 (also ordinary-clock-only version) | solid (same definitions copied verbatim from Lau) | same; superseded by later ones |
| PALOMAR-2026-12-11-000043 (-116) | Banthia | anotb/collatz-density-116 | same, constant 1/2^2^2^116; plus two further theorems with 1/2^2^2^90 **under hypothesis `KorobovThm4Base2`** (explicit Korobov 1972 exponential-sum bound, stated as a Prop) | unconditional part solid; the 2^2^2^90 part is conditional and the hypothesis is a transcription of Korobov Thm 4, not checked by me (could be mis-transcribed) | same |
| PALOMAR-2026-12-12-000081 (-87) | Banthia | anotb/collatz-density-87 | same, constant 1/2^2^2^87, no hypotheses, 2 theorems (all n<N ordinary clock; odd n both clocks) | solid | same |
| PALOMAR-2026-12-13-000034 collatz-density-local | Banthia | anotb/collatz-density-local | Registry abstract: floor(N/2^(2^2560)) odd n in (N/5,N) reach 1 within 10.42818 ln n and 3.47606 ln n steps. HEAD of the repo (commit aeca071, 13 Dec 06:01, "strengthen the Collatz count with disjoint inverse families") states instead: floor(N/2^862127422) odd n<N with N<3n, same clocks | solid but **registry abstract and repo HEAD disagree** (constant 2^2^2560 vs 2^862127422; window (N/5,N) vs (N/3,N)); repo moved after submission, so pin the commit before citing | same; this is the strongest explicit constant seen (exponent 8.6e8 rather than 2^2^...) |
| PALOMAR-2026-09-23-000002 CollatzConvergencePositiveDensity | Shaik | shaikidris/CollatzConvergencePositiveDensity | exists delta>0 s.t. for every c > 3/ln(4/3) (~10.4286): lower natural density of {x>0 : reaches 1 within c ln x ordinary steps} >= delta (liminf of the counting ratio); also fixed targets t with 3 not dividing t, and the iff "positive lower density <-> 3 does not divide target" | solid, non-vacuous (liminf of a bounded sequence); delta existential (no explicit constant) | Apache-2.0; Lean v4.33.0; 1407 files; reuse of statement shape only |
| PALOMAR-2026-08-26-000005 FirstPassageLinearTransport | Shaik | shaikidris/FirstPassageLinearTransport-Palomar | for shortcut map, c > 2/ln(4/3), A > A_FP = 1/(2 kappa*), beta>0: natural density one of n with an iterate k < c ln n, orbit_k <= C (ln n)^A and all earlier iterates <= n^(1+beta); exceptional count <= C X (ln X)^(-gamma) | solid (hypotheses are on parameters only, not conclusion); polylog descent in natural density; already cited in project notes (n-7964736d04, n-7e038e9f70) | Apache-2.0; v4.33.0 |
| PALOMAR-2026-08-27-000018 CollatzEndpointTransport | Shaik | shaikidris/CollatzEndpointTransport-Palomar | if S has at most C N^(1-D) exceptions up to every N (D small) then its pullback through one log-block endpoint (n -> shortcut^[log2 n] n) has exceptions <= K(1+C^a) D^(-b) N^(1-transport*D): a density-transport lemma, conditional on an input set S (universal in S) | unclear usefulness; correct as a conditional lemma, not a convergence claim | statement only |
| PALOMAR-2026-12-13-000027 ouroboros-natural-density (Collatz half) | Hughes | mathdiscoveries/ouroboros-natural-density | for the raw map (and the shortcut map) and EVERY f : N -> R tending to infinity: |{n<=N : some iterate T^k n <= f n}| / N -> 1. i.e. natural-density-one "almost bounded", the Lean form of Tao 2019 but in natural not logarithmic density, no rate | solid statement, non-vacuous (f any slow-growing function; k>=0 so n counts only if n <= f n, which fails for large n). The abstract explicitly claims no priority for the Collatz half. If the proof is right it strengthens Tao (log density) to natural density; worth a real check | Apache-2.0; v4.35.0; 4 theorem targets |
| PALOMAR-2026-11-26-000008 Ouroboros Conjecture (Hughes) | Hughes | mathdiscoveries/the-ouroboros-conjecture | last-digit decimal maps f_b, not the 3x+1 map | out of scope (different maps) | no |

Axiom lists: comparator permitted_axioms are propext, Quot.sound, Classical.choice in the Lau, Banthia (all four), Hughes and both Shaik repos checked. Shaik's CollatzConvergence repo lists its own permitted_axioms block (same three, not re-read in full). No claim on `#print axioms` output beyond the files (not run).

## What the density statements are, versus known results

- Terras 1976: density 1 of n have a finite stopping time (orbit drops below n). Lau/Banthia/Shaik-convergence are about reaching **1** (not just dropping below n), with a positive (not density-1) proportion and a log-time clock. These are not comparable to Terras; they are positive-density versions of "reaches 1", a different (and, if right, new) type of statement. Reach-1 counts known before: Krasikov-Lagarias X^0.84 (and later X^0.86 with computation, Applegate-Lagarias; from memory, not re-verified this run). Positive density of reach-1 would be a power-to-density jump; the source paper is Lau, hexagon:2610.00249 (Hexagon preprint, no peer review) refining a Mazur preprint. Constants are astronomical: 1/2^2^2^163 down to 1/2^2^2^87, and (Banthia HEAD) 1/2^862127422. Every N below the threshold gives bound 0, so these theorems say nothing for any N one could ever compute.
- Tao 2019/2022 (arXiv:1909.03562, Forum Math Pi): almost all orbits (logarithmic density) reach below f(N), any f->infinity. Hughes's statement is the natural-density, same-form version. Shaik's polylog result is natural density with a specific polylog ceiling (A > A_FP), weaker bound than arbitrary f but with a rate. Neither Hughes nor Shaik claims convergence of every orbit; all hypotheses are parameter ranges.
- None of these implies Collatz, nor any bound for a density-zero family (the project's sparse addresses): density statements say nothing about specific sparse sets.

## Vacuity / misstatement checks

- No hypothesis that assumes the conclusion in any unconditional theorem. Banthia -116 has a conditional pair (Korobov hypothesis as an explicit def Prop); it is honest about it, no effect on the unconditional ones.
- Maps are the right ones (Collatz n/2 or 3n+1; Syracuse via padicValNat). Natural-number subtraction/division not an issue: n/2 only on evens, (3n+1)/2^v exact.
- Possible quirks: (a) `Real.log n` with n=0: `range N` includes 0 and 1; 0 is even and ReachWithin collatz 1 0 fails; Odd n excludes it in the two-clock theorems; n=1 trivially counts: immaterial. (b) In Lau/Banthia the bound floor(c N) = 0 for N < 2^2^2^k, so the statement is only informative for N beyond any computable size. (c) Banthia-local registry-vs-HEAD mismatch (see table).
- Shaik-convergence uses Mathlib `liminf` on a bounded real sequence (values in [0,1]), so no junk-value problem.

## Reuse by our ledger (CollatzConjecture namespace on Principia)

- Licences: every repo is Apache-2.0 (Banthia keeps Axiom's licence with NOTICE and attribution/). Reuse of statements and ideas with attribution is legal. Copying files requires keeping the licence and NOTICE.
- Technically: Lean v4.33.0 to v4.35.0-rc2 with matching Mathlib, 1000 to 1600 files each, and our build server allows 900 s per check with limited file counts (docs/LEAN-GOTCHAS.md; server Lean version not stated there). Importing is not realistic; at most re-state a small shared definition (collatz, ReachWithin, collatzAccel) and cite. No theorem here is a lemma our current rows need.

## Conclusions

1. Eight Collatz-map entries on Palomar (Lau 1, Banthia 4, Shaik 3, Hughes 1); statements are well-formed, unconditional (except the labelled Korobov pair), no sorry/native_decide/axiom in the repos; "statement unreviewed" stands, but I found no vacuity or mis-statement.
2. Lau/Banthia: positive density of "reach 1 in log time", constants 1/2^2^2^87 (and 1/2^862127422 at Banthia HEAD, which differs from the registry abstract 2^(2^2560): pin the commit); informative only for astronomical N; not comparable to Terras, a different type of claim than anything refereed we know.
3. Hughes: Lean-checked natural-density-one "almost bounded" for the raw 3x+1 map with arbitrary f->infinity, i.e. Tao's theorem in natural density, no priority claimed by the author. If the proof holds it is the most notable item here; no human has refereed it. Shaik: polylog descent in natural density plus positive lower density at every clock c > 3/ln(4/3) (the iff for multiples of 3 is a neat sanity check).
4. Nothing speaks to density-zero families, sparse addresses or any single orbit; none is reusable as an import. Cite as "unrefereed, Lean-checked, statement read".
5. Open check for a stronger run: read Hughes's proof chain (4-stage Markov/Fourier argument) and compare with Tao's logarithmic-to-natural-density obstruction; confirm Banthia's HEAD constant by building outside our server (not done).

## Queries

| query | source | hits | kind |
|---|---|---|---|
| collatz --msc 11B83 | palomar | 5 Banthia/Lau/Shaik | topic |
| Collatz; 3x+1; Collatz density | palomar | 8, 7, 8 | topic |
| Terras stopping time | palomar | 0 | claim |
| Tao almost all | palomar | 4 irrelevant | opposite |
| Polylogarithmic Descent; Shaik Collatz | palomar | 3 Shaik | lead (from Hughes README) |
| almost all orbits natural density; Syracuse; 3x+1 problem | palomar | Hughes, Shaik; Banthia; 0 | claim/opposite |
| Collatz | tc | 8, all Collatz-Wielandt (matrix), irrelevant | topic |
| Collatz | axiom | 8 (Lau repo files) | topic |
| Collatz density --ext lean (owner anotb) | gh | 3 | lead |
| positive lower density Collatz | hex | 0 relevant | topic |
| Collatz | lts | 4 (open; none Lean density) | topic |
| notes search (Banthia, Hughes, Shaik) | notes | n-3d5eae8be0; n-7964736d04, n-7e038e9f70 cite Shaik | novelty |
