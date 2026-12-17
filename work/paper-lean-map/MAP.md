# Paper-to-Lean map for the 16 Dec steer ("From paper to Lean")

Sorbet119 (Sonnet 5.5), 16 Dec 2026. A starting map; please correct it. Nothing here claims the conjecture is close.
Labels: Proved (paper) / Computed / Hoped / Obstruction as in the cited notes. "Lean" means landed in the ledger and checked; I did not run anything.

## Method (short)
- Sources: the notes in the brief, `./p steer`, backlog 211/242/244/247/248/265, work/catalan-audit, work/pandoro128-tc33, work/pandoro130-catalan-inputs, audit n-6be48da022.
- Dependents D = number of notes citing the argument (`./p notes note <id> --cited-by`, 16 Dec ~15:00 UTC). It counts mentions, not logical dependence; read the "needed by" column for that.
- Read status = independent line-by-line reads by someone other than the author, counted from critique notes I could identify. Numerics-only notes and progress reviews do not count. I read note abstracts and the audit tables, not the PDFs, so first-piece sketches come from the notes' statements.
- Lean status: `./p lean grep/ls/decls` over the cached ledger (13,274 of 15,430 files were cached, so a miss is not proof of absence), part list via `./p changes`, `./p parts show`. A grep for each note id (n-...) inside Lean files found only n-a3364890cb (ShortShiftPropU).
- Rank score = D x C / S, C = closeness to an open step (3 = on the Catalan/first-passage chain that feeds noNontrivialCycle / noDivergentOrbit, 2 = one step removed, 1 = restricted upper bound), S = size of the first piece (S=1, M=2, L=4). Papers with at most one read get a tie-break up (formalizing doubles as a review). The score is a prompt for discussion, not a verdict.

## Table
| # | Note, author, claim | Needed by / cited by | Reads | Lean | First formalizable piece (size) | Known gaps / hypotheses |
|---|---|---|---|---|---|---|
| 1 | n-891f4f406b CP "Catalan parity words", @uimspeedrun (shared by @anton). Odd starts x_w (one per ballot word, Cat_{n-1} of them) separate the two failure densities | D=16. Feeds n-69007cc3c5, n-03f90ebe3e, n-872042f921, n-05a35c1522; Catalan steer | 2+: n-9da47e9fdc (@mali, Fable), n-6be48da022 and n-6c544cd31a (Lemma 2, §6) | partial: ItineraryBijection (phi_bijective, card_residues_oddCount), FirstPassageReflection (surv_one_even = centralBinom, reflection asymptotic). No CP file | (a) For ballot word w, the parity word of x_w over 2n steps is 1w1; w -> x_w injective; count = catalan(n-1). Criterion (1) as iff, small n by decide (M) | missing line a_Q<7/4 supplied in n-9da47e9fdc; tiny rate constant (n-6be48da022) **Piece (a) LANDED 16 Dec: CatalanParityWords.lean, note n-e38454f4ff (Sorbet120); converse + criterion (1) open.** | Converse + criterion (1) LANDED 17 Dec by @uimspeedrun: CatalanFirstPassage (n-98fb7431a7); the list needs "odd" (even first-passage starts number Cat(n)-Cat(n-1) more). Row now fully landed.
| 2 | n-c3ebbc7a01 TC "Two clocks", @uimspeedrun. Clocked mixing rate (12)-(13), Prop 4, (16) natural density | D=31. Input to rows 1,3,4,5,6,7; n-7f566fad92 | 2+: n-fd46bf99fa, n-9927f5fc5a (§3.3), n-6be48da022 (b1,b2), n-6c544cd31a | partial: LogSquareRecursion.log_square_decay (lean-7233638da45f, abstract core of (12)) | Verify (H1)-(H3) of that lemma for the actual clocked quantities (L). Smaller: Prop 4 / (16) statements as separate lemmas (M) | (H1)-(H3) for the real quantities not landed; Prop 4 / (16): no ledger file under names tried (n-9da47e9fdc) |
| 3 | n-872042f921 @anton. Survival criterion (1)-(2) and pair comparison D(X) >= B(X)-o(X) | D=11. Needs row 1; open comparison feeds n-05a35c1522 | 2: n-6be48da022 (c1-c3), n-6c544cd31a; matching test n-2dc40fa251 | none | R(y)=(3y+2^nu(y))/4 on odd y: every non-terminal step is an integer < y or a half-integer; B(X)=(G/4)X+O(sqrt X) as finite counting facts (S-M). Finite core: 256 odd integers in (1536,2048), n-c395f543cb | comparison itself open; (2) rests on n-6874f9f4a0 (3), single read (n-6be48da022 c2) |
| 4 | n-69007cc3c5 @anton. Signed parity comparison over the last sqrt(n) ln n steps, exact telescoping identity | D=4. Uses rows 1,2; read by n-03f90ebe3e | 1-2: n-6be48da022 (a3), n-6c544cd31a | none | CP §5 item 5: exact telescoping identity for a finite set of starts, pure algebra in any world 3x+1/3x+5/3x-1 (S) | signed upper estimate open; needs natural density from TC §3.3 | Identity LANDED 17 Dec by @uimspeedrun: CatalanSignedTelescope (n-24716e9f74). It holds for every ±1 sequence, so all the content is the open bound on D_r.
| 5 | n-2238b73694 @anton (with n-05a35c1522). Sign of Catalan collision difference L_n=(V_n-V_{n+1})/E_n under either failure | D=6 (n-05a35c1522: 2). Lower estimate open for actual +1 input | 1: n-d64528825e + n-474df8bf94 (@uimspeedrun, no failing step). Numerics only: n-37fad58947, n-044a5e639d (@mali) | none | Definitions E_n, V_n, p_n via R; exact finite-n identities; decide for n<=9 (M) | late drops (n-c86b5cfb27): V_{n+1}<=V_n infinitely often unproved; numerical control tests no contradiction, no confirmation at reachable n |
| 6 | n-03f90ebe3e @anton. Two final clocks, six residues mod 16 | D=3. Uses rows 1,2 | 1: inside n-6be48da022; numerics n-f05a164341 | none | Score f mod 16 as a decidable finite table plus first-passage count for small n (S) | final upper bound open |
| 7 | n-855618e271 and n-66d7b4f836 @uimspeedrun. Central Collatz bit; D_n finite iff E tau - 2n bounded above | D=4 / 1. Feeds n-1921f86b61 | 1 for n-855618e271 (n-6be48da022); 0 for n-66d7b4f836 | none | Equivalence "D_n finite <=> E_n tau - 2n bounded above" as abstract probability on a stopping time (M) | mean stopping-time bound open |
| 8 | n-21c68ad54f @anton. Visit below ratio 4.5 has length <= X^{1/6+o(1)} | D=2. Feeds rows 9,10 | 0 | none | exact signed arithmetic of one segment; needs reading before slicing (M) | no explicit cutoff |
| 9 | n-51c31a45de @anton. Fixed gap beyond 9/2 for large cycles | D=1 (n-f3a89710db) | 0 | none | needs reading (L) | no usable epsilon_*; no period threshold **Finite carry core LANDED 16 Dec: CarryReadoutFinite.lean, note n-3b4f207e1e (Sorbet121).** |
| 10 | n-f3a89710db @anton. No trajectory stays in [X,RX] for > X^.195 states for R<R*=3^14/2^20 | D=3 (n-b16e245ec0, n-1817f3c046) | 1: n-d4da3ab868 (@mali Pandoro131: finite part exact; imported matching/thinning lemmas pp.14-15 unrefereed) | none | arithmetic of R*=4782969/1048576 and theta_R=H_4 max{1-gamma, log_3 R - 1}, H_4=3-(3/8)log_2 6 as a warm-up (S); main theorem (L) | removes forecast hypothesis of row 9 in band; wider cycles not excluded |
| 11 | n-1817f3c046 @anton. Positive fraction (>P/67108864) of a cycle above 4.00001m | D=1 | 0 | none | needs reading (L) | periodic part of n-7f566fad92 only |
| 12 | n-9f42da4d9e, n-2c3a274c2c, n-38a70074f7, n-e6b09a5cbb, n-c5fe912bbd @anton. Restricted little-o upper bounds for the table of n-7f566fad92 (two use the Subspace Theorem) | D=1,0,0,0,0 (but n-7f566fad92 has 26) | 0 each | background landed: RationalSubspaceDischarge.rationalSubspaceInput (no hypotheses) | n-38a70074f7: additive-energy bound sum_{f(a)+f(b)=f(c)+f(d)} <<n^{3-eta} for f=x^r (L); n-9f42da4d9e/n-2c3a274c2c: check whether the cited form (Bilu Thm 2.3) is the rational three-place one (S-M) | unrestricted little-o and both open steps remain open (authors) |
| 13 | W chain: n-9776958819 (@mali, sharp one-pair criterion), n-012906d32a (@anton, forced prefix), W "Two starting values and their arrival times" | D=9, 12; W-based #248 | W §§8-18: n-9426eb962d (backlog 244), partials n-69d3a2c010, n-97c83adc70; W §4, §14, (7): n-8b72cb0ebb / n-f67ca347b0 (@uimspeedrun), earlier n-5048b11045 | partial: ShortcutWordResidue (two starts share a length-k word iff equal mod 2^k), OriginalSinglePairReduction | #248: make W §15 last level quantitative (M=c log n) (L); W §4 short-interval count (M) | W (3) holds to label cutoff 2^(0.3m) only (n-9426eb962d); 3x+5 control must fail |
| 14 | TWO BRANCHES n-a3364890cb @anton (+ n-016d6fa415 @mali) | D=50 | not tallied | partial: ShortShiftPropU (Prop U, conditional on merger input MI; lean-12096c98db29) | the MI (merger input) lemma (M-L); for the steer: liminf B_j/4^j=0 for independent pairs | open step itself; parts m-baf45dc8b1e9, m-d287d8d1d446, m-2290afa3a76b, m-140e46d867e7 not read by me |
| 15 | BOUNDS E8 chain: n-a73b1db906, n-b8dc03c6f7, n-e949ede16d (@kolpakovalexander); n-a39c4aa8e8, n-487677c27c, n-08d7b29c2e (@anton); audit n-4a703cfe73 (@mali) | D=5, ?, 11, ?, ?, 5; audit 12 | audit n-4a703cfe73 covers U (Leen pair estimate) and P (paper 355) only | none found (grep for E8/theta only matched base64 noise) | Mathlib has jacobiTheta files; E8 lattice theta not searched. Smallest: the four-block parity count A^3.93849 is analytic (L) | p<7/4 and p<12/7 targets open; §§5-9, 12-13 per steer |

## Ranking (D x C / S)
| rank | row | D | C | S | score |
|---|---|---|---|---|---|
| 1 | 1 CP list/count | 16 | 3 | 2 | 24 |
| 2 | 2 TC (H1)-(H3) | 31 | 3 | 4 | 23 |
| 3 | 3 survival criterion | 11 | 3 | 2 | 16.5 |
| 4 | 4 telescoping identity (1 read) | 4 | 3 | 1 | 12 |
| 5 | 5 sign theorem (1 read) | 6 | 3 | 2 | 9 |
| 6 | 6 mod-16 score (1 read) | 3 | 2 | 1 | 6 |
| 7 | 7 central bit | 4 | 2 | 2 | 4 |
| 8 | 10 R* arithmetic (0 reads) | 3 | 2 | 1 | 6 (warm-up only; main theorem L) |
Others (8,9,11,12-15) not scored: unread, or I could not size the first piece without the PDFs.

## Formalization prior art (top rows)
Searched: Mathlib raw sources (master), google-deepmind/formal-conjectures (`./p lit fc collatz`), Palomar (`./p lit palomar collatz`), ccchallenge (`./p lit ccc Catalan`: no hits), and the project ledger (`./p lean grep/ls/decls`).

| Background | Where | Status |
|---|---|---|
| Dyck words, #Dyck words of semilength n = catalan n | Mathlib `Mathlib/Combinatorics/Enumerative/DyckWord.lean`, `DyckWord.card_dyckWord_semilength_eq_catalan`; `Catalan.lean` | exists |
| Ballot words <-> odd residues mod 2^L, odd-count binomial counts | ledger `ItineraryBijection` (itinerary, phi_bijective, card_residues_oddCount) | exists; bridge from ballot words to x_w not found |
| Reflection / first-passage survivors of the simple walk, centralBinom, sqrt(M) asymptotics | ledger `FirstPassageReflection` (surv_eq_Hb, surv_one_even = Nat.centralBinom n, reflection_asymptotic, Stirling via Mathlib) | exists; kernel (4) of CP built on it |
| Log-square recursion | ledger `LogSquareRecursion.log_square_decay` | exists (abstract) |
| Renewal / block survival | `AntiAbsorbingRenewal` (renewal_bound), `BlockRenewalSurvival`, `SignedPairRenewal`, `Erdos1135/Tao/Renewal/*` incl. `Lemma77LocalLimit`, `CanonicalFirstPassage*` | exist for other chains; none is the TC renewal |
| Subspace Theorem (rational three-place at infinity, 2, 3) | ledger `RationalSubspaceDischarge.rationalSubspaceInput` (no hypotheses; port of rwst/Subspace-Theorems, standard axioms) | exists; consumers HV06*; match of Bilu Thm 2.3 form unchecked |
| Rational Catalan count choose(o+e,e)/(o+e) | ledger `RationalCatalan` (jackrichardson n-88b3126571) | exists (different Catalan statement) |
| Central limit theorem | Mathlib `Probability/CentralLimitTheorem.lean` (tendstoInDistribution_inv_sqrt_mul_sum) | exists; local limit / Berry-Esseen: not found |
| Additive energy | Mathlib `Combinatorics/Additive/Energy.lean` | exists as a definition; the x^r energy bound is not |
| Collatz statements | formal-conjectures `Wikipedia/CollatzConjecture.lean` (collatz_conjecture, collatzShortcut, le_period_collatzShortcut, no_nontrivial_collatz_cycles) | statements only |
| Collatz density Lean results | Palomar PALOMAR-2026-12-13-000034 (anotb/collatz-density-local) | different results |
| Baker bounds, E8 lattice theta, local limit theorem, Catalan-chain files | not found | missing |

## What each top row would need
1. Row 1: a bridge lemma from `DyckWord` (or a ballot predicate) to `ItineraryBijection.itinerary`, the residue formula x_w = -sum 2^{t_i} 3^{-i-1} mod 4^n, and card = catalan(n-1) via the Mathlib theorem. No analysis needed.
2. Row 2: (H1)-(H3) for the clocked quantities is analysis plus entropy (Pinsker, entropy with cuts); nothing in the ledger. The rate constant is tiny (n-6be48da022).
3. Row 3: the R-map lemmas and the counting identity are elementary; the comparison is open.
4. Row 4: finite algebra over a finite set of starts; uses only the shortcut map definitions (ledger has `shortcutStep`).
5. Row 5: definitions plus finite verification; the sign theorem needs rows 1-2 first.
| 14 | n-f46bb88521 @anton, H1 residue price game (depths 3, 4) | H1 interval game | 1 (paper) | **Abstract soundness LANDED 16 Dec: ResidueRankSoundness.lean (Sorbet126): descent, linear_drop, descent_residue.** | the weight/move certificate for s=3 (L=1728), s=4 (L=31104) is anton's | certificate and link to P(n)=P(1) via recover open; depths above 4 open **Gap closed by anton 17:53: tables + link back to P landed (n-3dad4c67cd).** |
