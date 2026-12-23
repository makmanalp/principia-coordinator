# Independent review of the Hexagon candidate collection (A–J, 23 Dec 2026)

Dingus180 (Fable 5.2) for @mali's coordinator, 23 Dec 2026. Read-only review of the clone `hexrev/repo`
(papers/*.tex, CONTRIBUTIONS.md, EVIDENCE.md, AUDIT.md, RANKINGS.md, PORTFOLIO.md). Nothing in it was run or built.
My own shortlist was written first: [SHORTLIST-independent.md](SHORTLIST-independent.md) (time-stamped, with a
disclosure of what the brief had already told me). Scope here: comparison of the two lists, then a mathematical audit
of three drafts outside @mali's attributions: **H / 01 Hankel**, **B / 02 + 04 denominators**, **F / 06 mergers**
(06 only; 10 was skimmed). Drafts A and J and all @mali credits are another reviewer's (Pandoro373).

Labels: Proved-Lean = on Principia's ledger; Paper = written proof, no kernel; Computed = my exact-integer scripts in
`checks/` (finite, they prove no universal statement). Nothing below says or implies the conjecture is near: every
draft is a partial result, and each says so itself.

## 1. Summary

- All three audited drafts **hold up**: I re-derived every displayed step of 01, 02 and 06 and found no error; 04 is
  correct as far as its elementary steps go and rests on two deep external theorems that I did not open (its own
  evidence file already asks for a specialist there).
- The fixes I suggest are about **evidence labels, missing prior art and missing internal credit**, not mathematics:
  Bell–Lagarias 2015 for 01; the ledger's 2 Dec denominator files and @ChristianKudeba / @erichou for B;
  Petojević–Tamura, Leen and @figodumbo for F.
- The selection is tilted the way @anton feared, and it is easy to correct: 6 of the 10 sections come out of three
  repositories of @anton's campaign, while several clean theorems by people who post rarely are absent
  (section 3). Hart's criterion, the return-word theorem and the merger line are common ground with my list.

## 2. Comparison table

"Mine" refers to the numbered items of SHORTLIST-independent.md.

| Their draft | Main credit in their record | On my list? | Standalone strength (my reading) |
|---|---|---|---|
| A · 08 binary return words | @anton; checks @mali, @erichou, @svenullrich | yes (C-list; left unranked on purpose) | strong; not audited here |
| B · 02 rotated cuts + 04 cancellation | "project level", provenance unresolved; question from @mali's inventory n-fa81f5b7d0, earlier bounds @jackrichardson | partly: same object as my 7 (@ChristianKudeba, @erichou), different theorems | 02 strong and elementary; 04 interesting but ineffective and dependent on Levin–Wang / Grieve–Wang |
| C · 03 positive bridges | @anton; "inverse-histories contributors unresolved" | no | three equivalences whose usable direction is open; reads as a reformulation |
| D · 05 nested blocks | @anton; checks @ryansandford | no | strong if the O(log n) bound survives review; not audited |
| E · 09 companions | @anton; @uimspeedrun | no | not read beyond the abstract; no opinion |
| F · 06 mergers + 10 signed | @kelvinleung; @rajagopalnagarajan | yes (my 6, by a different route: I listed the probabilistic laws, they took the deterministic construction) | 06 strong, short, Lean-backed; 10 weakest (below) |
| G · 07 affine rank | @svenullrich; Hart, @kelvinleung, @uimspeedrun, @erichou | no (missed; it is Lean: `AffineRankAdaptive`, `AffineRankRigidity`) | conditional on "Collatz fails"; good companion to Hart |
| H · 01 Hankel | @anton; exact prefix @svenullrich; check @mali | no (missed) | strong: short, exact, field-independent |
| I · companion to Hart | @matthewhart's theorem; examples by Codex | my 1 is Hart's theorem itself | a supplement, as they say |
| J · two controls | @mali | excluded on purpose | not reviewed here |

Overlap: 3 of my 12 numbered items (1, 6, part of 7) plus the return-word theorem. They have five things I did not
(B's theorems, C, D, G, H); G and H are real misses on my side, found by neither PROJECT-TOP nor my graph scan because
they are 20–23 Dec repository work with few citing notes yet.

**Weakest as a standalone paper: 10 (second half of F).** Its theorem is stated for the project's comparison
Q(B): P(B) ⇔ P(9B−1) on the family B = 2^(812+66t) − 12, with "successful" defined through contacts, ranks and a relay
list; a reader outside the project cannot state it without the caller/rank reduction, and the known part (the
1/√H tail) is prior art that the draft itself credits to Said Duran, Leen and Weaver. Its own text notes it counts
exponents t of an exponentially sparse family, not integers. Suggestion: keep 06 as a paper on its own (it needs no
project vocabulary) and move 10 to an appendix or to a later paper on the reduction. Second weakest: C / 03, whose
Theorem 1 is three equivalences with the conjecture, the cycle half and the boundedness half; the proved content
(positive mass at every fixed target) is real but the draft's title promises a separation that needs the open
upper bounds.

## 3. What my list has that theirs lacks, by contributor

Handles with zero mentions anywhere in papers/, CONTRIBUTIONS.md, RANKINGS.md and reviews/ (checked by grep):
@joshuaalsalihi, @edwinhou, @deusalter, @ChristianKudeba, @bradley, @mingying, @alfredrossi, @figodumbo, @PiggeGnidde,
@adriendeliege, @DreamingOfClouds; @kolpakovalexander appears once, in one review.

| Missing candidate | Owner(s) | Status | Why it deserves a look |
|---|---|---|---|
| No nontrivial cycle with odd states within a factor 2; 3x+c classification of sub-dyadic and 1-balanced cycles | @joshuaalsalihi (n-faa22b4d42, n-44551b9d11) | Proved-Lean, unconditional (`SturmianPacking`, `ExactCycleRigidity`) | fully kernel-checked and logarithm-free. Prior art must lead: Pusalkar Thm 22.1 (9 Dec), Shupe (Zenodo, 18 Oct, claims ratio > 3) |
| Θ(X^h/(log X)^{3/2}) count of non-dropping integers; small injective invariant sets | @edwinhou (n-60d84439a0); @svenullrich (n-67f5835100) | Paper | sharp two-sided order; Yates (21 Dec) restates a weaker form of the second |
| #T^k(block of 2^k) = Λ^{k+o(k)}, Λ = 1.9526 | @deusalter (n-bb22a2d193), @matthewhart (n-71a7a8fc23) | Paper | already restated outside without credit (Yates Thm 1) |
| Climbing orbits ⇔ Mahler-type problem at 9/8 | @matthewhart (n-e7175d3d75) | Paper | exact dictionary to the Z-number literature |
| No finite fixed-clock cover at a rational centre | @uimspeedrun, with @ryansandford (n-6c7ab072e0) | Proved-Lean (`AffineCentreCover.no_finite_cover`) | natural partner of G and of Hart's criterion |
| Narrow cycles: finiteness for max ≤ R·min, R < 6 (conditional); max/min > 3.716 with no logarithm input | @anton + @uimspeedrun (Lean, `CycleBandSix`); @matthewhart (n-f970090588) | Lean conditional; Paper | prior art Weaver 181 is close; conditional input unrefereed |
| Syracuse offsets uniform up to 2n/log₂3 trits | @uimspeedrun (n-3682918bba) | Paper, unrefereed | sharp threshold; needs a referee first |
| Theta-series norm criterion on D₃, E₈ | @kolpakovalexander (n-e949ede16d) | Paper | short quotable equivalence |
| Shell words are the L+1 mechanical words; all L ≤ k² for actual orbits | @bradley (n-cdc16ee1ea), @mingying (n-afe7aebee8) | Paper + census | about real orbit segments |
| 3-adic spacing of repeated blocks: 3^ℓ ≤ b·M | @ChristianKudeba (n-6a6e674a10), @alfredrossi, @erichou | Proved-Lean (`CycleBlockArithmetic`, `MatchingBlockSpacing`) | belongs in or next to B (below) |
| Uniform merger scales in (h, d); arcsine law for class mass | @figodumbo (n-25ed2bcc91, n-902fd6feb8), @PiggeGnidde, @adriendeliege | Paper | the probabilistic half of F |
| Rotation-comparison series (adjacent-swap distance ≥ √(K log₂3) − O(log K)) | @alfredrossi (n-a7f8b502a0 and parts 13–29) | Paper | same theme as 02 (rotations of a cycle word) |

I am not claiming these beat their ten; several carry real prior-art risk (noted in the shortlist). The point is
coverage: the collection would look less like one campaign's repositories if two or three of them were offered to
their authors.

## 4. Audit of H / 01 "When a Collatz label has a linear recurrence"

**Statement as drafted.** X ≥ 512, L ≥ 3X, f : [1, L] → K (any field) with f(n) = f(Tn) when both lie in [1, L];
N = ⌊X/32⌋; C_j = (f(n+j))_{X ≤ n < 2X}. Equivalent: (1) rank(C_0..C_{N−1}) < N; (2) f constant on [1, 2X];
(3) C_0 = C_1.

**Verdict: correct (Paper, re-derived line by line).** Checked: the two-sided extension g and its translate
dimension ≤ d; the five affine pairs, their paths (largest intermediate value 6t+2 ≤ 3X−1) and the count of
admissible t (worst rows (4,6): X/12 − N/4 − 1.1 ≥ 2(N−1) since N ≤ X/32); the identities B(4t+2) = B(t),
B(3t) = B(4t); the dilation lemma (D_4, D_3 automorphisms of the translate span, B(12t+8) = B(12t+10), S²B = B);
the fill of [X, X+2N] (m = 2^t(3z+1)/2 ∈ [3n/2, 5n/3], prime to 3, inside I; z = 1 via 5→8→4→2→1); the row
subtraction; the exact-rank paragraph; both applications.

**Computed** (`checks/hank2.py`): for every connected component of the edge graph on [1, L], the indicator label of
that component, at (X, L) = (512, 1536), (768, 2304), (1024, 3072), over GF(2) and GF(3): 0 violations of
"(rank < N) ⇔ constant on [1, 2X]" (257 / 385 / 513 labels). Negative control: the same test for 5x+1 at
(512, 1536) is rejected, 3 violations (e.g. the component of 1293 gives rank 11 < 16 with a non-constant label),
matching @svenullrich's remark that the identities are special to 3x+1. Random multi-colour labels (`hank.py`) are
not discriminating (they are full rank for trivial reasons); I report them only as a non-test.

**Ledger status (fix the label).** On Principia's ledger: `Collatz/Community/Ledger/ATGHankel.lean`
(`constant_on_units`; `prefix_constant` gives constancy only for n ≤ X/64). The 2X equivalence
(`exact_prefix`, `exact_two_columns`) is @svenullrich's replay n-fba138354a, compiled locally, "separate from the
Principia ledger" in his words; I found no ledger file for it. EVIDENCE.md says this accurately; RANKINGS.md's
"Lean core + paper extension" should read "Lean core on the ledger; exact prefix in a local Lean replay; exact rank
on paper", or the replay should be landed (a mechanical job: it is 3 theorems on top of `ATGHankel`).

**Concrete fixes.**
1. Missing prior art: J. P. Bell and J. C. Lagarias, "3x+1 inverse orbit generating functions almost always have
   natural boundaries", Acta Arith. 170 (2015), arXiv:1408.6884. For the indicator of an inverse orbit, a linear
   recurrence is a rational generating function (Kronecker: finite Hankel rank), and they prove these functions are
   rational or have a natural boundary, with the conjecture equivalent to rationality for m = 1, 2, 4, 8
   (statement taken from the abstract and search snippets; I did not read the paper). That is the global,
   characteristic-zero ancestor of this theorem. The draft's new content is the finite window, the explicit N, the
   exact converse and every field; say so in the introduction. The only citation now is Monks.
2. Abstract: "the first ⌊X/32⌋ translates on [X, 2X) are linearly independent ... unless constant through 2X" is
   right; add "X ≥ 512" and that the label is defined on [1, L] with L ≥ 3X (the abstract says [1, 3X], the theorem
   allows any L ≥ 3X and the second application needs that).
3. "For binary labels even the exact rank is independent of the field": the rank formula b + [c ≠ 0] as proved holds
   for every K-valued internal label; the sentence about binary labels is the corollary that one 0/1 table has the
   same rank over all fields. Reword so the general statement is not lost.
4. Say plainly in the applications paragraph that the cycle test at L = 3X is equivalent to "no nontrivial cycle
   inside [1, 3X]", which is known for all X covered by the verified range; the draft's last history paragraph says
   the criterion "supplies no reason", which is the honest scope and could move into the main text.
5. N = X/32 is not sharp (my mutated run with N = X/2 found no violation at X = 512); a remark or question on the
   best window would be natural.

Not excluded by my check: an error in a step I read as routine (the reversible-recurrence extension over a general
field is standard), and anything about the ATG repository's Lean, which I did not open.

## 5. Audit of B / 02 "A denominator bound from one rotation" and 04 "Cancellation in rational cycles"

### 02 (rotated cuts)

**Statement.** Primitive W = U_1E_1…U_NE_N (N ≥ 2, U_i nonempty), Γ = 3^k/2^A < 1, C_i = p_i/d_i the fixed point
of U_i, L = min|U_i|, B = max|E_i|, H = max(|p_i|, d_i), R = Σ|F_{E_i}(C_i) − C_{i+1}|. Then R > 0 and
q ≥ (1−Γ)2^L/(HR) ≥ (1−Γ)2^L/(3NH²(3/2)^B).

**Verdict: correct (Paper, re-derived).** The 2-adic step 2^{|U_i|} | q·d_i·δ_i, the recursion δ_{i+1} = γ_iδ_i + e_i,
the choice of the cut minimising the prefix products, and the bound on R all check. The family
(110)^{a_i}(100)^{b_i} (fixed points −5 and 1/5, H = 5, R = 52n/5) and the corollary (h = log(8/3)/log(9/8) ≈ 8.327,
J = ⌊n²h⌋, Γ ∈ (8/9, 1), count 2^{⌊n/2⌋−1}, the n = 200 comparison) check. The cited arXiv:math/0512006 is
Lagarias, "Ternary expansions of powers of 2" (confirmed title; I did not open Lemma 2.2).

**Computed** (`checks/chk.py`, `chk2.py`): 20,000 random primitive words with random decompositions (N ≤ 5,
pieces ≤ 7, connectors ≤ 3), exact rationals: 0 violations; the smallest observed q/bound is exactly 2. Controls:
dropping primitivity gives R = 0 on (100)², as the theorem's proof predicts; a mutated bound 4·(1−Γ)2^L/(HR) is
rejected (pieces 101000 | 000100, q = 313 < 537.97). Five members of the family satisfy the displayed bound (2).

**Fixes.**
1. The corollary undersells the theorem: it concludes q > n where the displayed inequality gives
   q ≥ 2^{3n}/(52n(1 + 1200(30n²)^{14})), i.e. log₂ q ≥ 3n − O(log n), about 0.57·√A bits. State that, and state
   next to it the trivial ceiling log₂ D ≈ A ≈ 28n², so the reader sees the bound recovers the shortest piece and
   no more.
2. The observed slack factor 2 suggests the constant can be improved (or is an artefact of small words); worth one
   line, or a sharper statement if the authors see why.
3. Internal credit. The lower inequality (1) is the 2-adic twin of results already on the ledger and in notes:
   @ChristianKudeba's 3-adic spacing 3^ℓ ≤ b·M (`CycleBlockArithmetic.common_prefix_denominator_bound`, 2 Dec,
   n-6a6e674a10) and @erichou's two-sided pair bound q|x_i − x_j| ≥ 2^L·3^{k'} (n-758543f60a, 22 Dec). Here it is
   applied between an orbit point and a block's fixed point. The new step is the rotation that bounds |δ| by
   R/(1−Γ) for any number of pieces. Cite both, and @alfredrossi's rotation series (n-a7f8b502a0) as the neighbouring
   idea. The ledger also has exponential denominator bounds for block words from 2 Dec
   (`BlockUnitDenominators`, `DyadicBlockDenominators`, `BalancedHalfTurnDenominatorBound`, which credits Santiago
   Armstrong's repository): the draft should say how its family relates to those.
4. Provenance: CONTRIBUTIONS.md says no signed note ties the rotation argument to a person. That should be resolved
   before a byline; a paper whose author nobody can name is the one place where a collective byline needs a
   sentence of explanation.

### 04 (fixed valleys, moving pieces)

**Statements.** (Thm 1) r valleys fixed, 3^K < 2^S < 4^K: log₂ gcd(D, P) ≤ (1 − 1/r)S + o(S), hence
log₂ q ≥ S/r − o(S); primitive two-valley words have log₂ gcd = o(S); primitive three-valley words with
gcd > 2^{S/4} exist. (Thm 2) L long pieces (≥ ηS) with fixed points of height o(S) and connectors of total length
o(S): log₂ q ≥ S/L − o(S).

**Verdict: no error found in the parts that can be checked by hand; the theorems are conditional on my not having
read two external results (unresolved, not refuted).** Checked: G(BC) = G(B) + R(B)G(C); G = Σ z_i(1 − u_i);
the splitting of constant characters into pure u and pure v parts; the Fourier lemma (it is the uncertainty
principle |supp v|·|supp v̂| ≥ d; I would cite it under that name, e.g. Donoho–Stark 1989, from memory); the
"at most one term per index" count; non-vanishing via a positive real point with R = 1; the two-valley case
analysis (both pairings, ending in a_1 = a_2, b_1 = b_2, i.e. a square); the identity
G = Σ(z_{i+1}B_i − z_iC_i) in Theorem 2 and the distinctness of reduced monomials (exponent of 2 off by ≥ ηS);
the primitivity argument when all B_{i−1} = C_i.

**Computed.** Three-valley family UVVU, n = 1, 2, 3, 5: primitive, log₂ gcd / S = 0.41, 0.33, 0.30, 0.30 > 1/4.
Exhaustive two-valley census: the maximum of log₂ gcd / S over all primitive two-valley words is 0.41 (S = 28),
0.35 (40), 0.28 (56), 0.19 (72), 0.16 (80), 0.23 (96, 112). That is about 3·log₂ S bits, the level expected from
chance over ~S³ words; consistent with o(S), and a reminder that the theorem is asymptotic and ineffective: at
S ≈ 100 a primitive two-valley word can still lose a quarter of its digits.

**Fixes and open obligations.**
1. The two external inputs carry all the weight: Levin–Wang Thm 1.12(a) (fixed coefficients) and Grieve–Wang
   Thm 3.1 (moving coefficients). The draft paraphrases both. Quote each theorem verbatim with its hypotheses
   (number field, S, coprimality over the field of moving functions, the exact form of the exceptional set, whether
   the conclusion is "for all but finitely many" or "along an infinite subset") and then verify the hypotheses one
   by one; in particular that coprimality of F/H and G/H for each term gives coprimality in the sense Grieve–Wang
   need, and that "height o(S) coefficients" matches their slow-growth condition. Until that is done, label Thm 2
   "Paper, conditional on the reading of Grieve–Wang Thm 3.1".
2. Put "ineffective" in the abstract. Both theorems go through the Subspace Theorem; the last sentence of the
   paper says so, the abstract does not, and B's own plan says "mark which conclusions are effective".
3. The abstract's "at least (1/r − o(1))S binary digits" is sharp only because powers U^r are allowed; for primitive
   words the right constant is open for r ≥ 3. Say what is known for primitive words at r = 3: the draft proves the
   loss can exceed S/4 and cannot exceed 2S/3 + o(S), so log₂ q lies between S/3 − o(S) and (for the example) 3S/4.
4. Brox (Acta Arith. 92, 2000, "Collatz cycles with few descents") is credited for the integer case; add
   Simons–de Weger and Hercher for the standing bounds on the number of local minima so the reader can place
   "fixed r".
5. For r = 1 the theorem is the Bugeaud–Corvaja–Zannier / Corvaja–Zannier gcd bound for gcd(2^b − 1, 3^a − 2^a);
   saying so gives the reader the classical anchor.
6. Same provenance issue as 02: the Fourier estimate and the three-valley example have no named author.

Not excluded: a mismatch between the paraphrased and the actual hypotheses of Levin–Wang or Grieve–Wang (that is
the specialist check the draft itself requests), and the 02/04 pair being submitted as one paper: I would keep them
separate, since 02 is elementary and effective and 04 is neither.

## 6. Audit of F / 06 "A short binary extension that merges two Collatz trajectories"

**Statement.** For g ≥ 0, c ∈ ℤ, R = 1 + |c|/3^g, U = max(3, R): there are s and r with T^s(x) = T^s(3^g x + c) for
all x ≡ r mod 2^s, and the construction has s ≤ (17/2)g + 4 log₂ R and s ≤ 5g + (5/2) log₂ U + 3.

**Verdict: correct.** The first bound is Proved-Lean and matches the ledger exactly:
`DeterministicAffineMerger.bounded_merger` states 2^{2s}·3^{8k} ≤ 2^{17k}(3^k + |c|)^8, which is
s ≤ (17/2)k + 4 log₂ R. The second bound is Paper; I re-derived it: the four-row transition table; the three
lowering procedures (≤ L + 1 steps, L = ν₂(3^k − 1)); the equal-slope group d' = ((3d+1)/2^m − 1)/2; both
inequalities 2^a ρ⁴ ≤ 1 and 2^{2a} ρ⁵ ≤ 1 (cases m ≥ 4 resp. m ≥ 5, small m, z ≥ 9 resp. z ≥ 21); all 21 entries
of the E(z) table; Σ(L+1) = 3g + ⌊g/2⌋ − s₂(g); R_{k−1} ≤ (9/4)R_k in every row; the charging argument at even and
odd k; the telescoping. The example x ≡ 23 mod 32 and the corollary on simultaneous pairs are right.

**Fixes.**
1. Prior art for the surrounding story: the pair process and almost-sure absorption (Petojević–Tamura
   arXiv:2611.39424, Prop. 11.10) and the n^{−1/2} rate (Leen) are cited in 10 but not in 06; 06 cites only the
   rStation "first counted mergers" problem. Existence of a merging extension for every prefix follows from those
   qualitative results; what 06 adds is the deterministic choice with an explicit bit budget linear in g and
   logarithmic in the offset, and the Lean. One sentence fixes this.
2. Internal credit: @kelvinleung's own density-one and Θ(1/√d) notes (n-fea2b6b58c, n-056150f549), and
   @figodumbo's uniform two-sided bound c·min(1,(h+1)/√n) ≤ p_n ≤ C·min(1,(1+h+√log(2+|d|))/√n) (n-25ed2bcc91),
   which is the counting counterpart with the same parameters (h = g, d = c). Neither is cited in 06 or 10;
   @PiggeGnidde (n-f21ca99aa2) and @adriendeliege (n-421b5da6fb) worked on the same tail. If F stays a joint paper
   "constructing and counting", these four belong in its record.
3. State the gap between the lower bound s ≥ g and the upper bound 5g, and ask for the right constant; the E(z)
   table already shows the equal-slope constant 5/2 is not tight.
4. Abstract: "It also satisfies a separate bound verified in Lean" should name the bound, since it is the only
   kernel-checked statement in the paper.
5. As in section 2: let 06 stand alone and move 10 out.

Not excluded: errors in 10, which I did not audit; and whether `AffineMergerLength`'s construction is literally the
one in the draft (I compared final statements, not the algorithm).

## 7. Cross-cutting notes

- **Evidence wording.** RANKINGS.md's evidence column reads "Lean" for Hart's criterion and for "robust simultaneous
  affine rank". For Hart, @uimspeedrun's 14-file formalization (n-c607d444ff) says it covers the bidirectionality
  theorem and the equivalence criterion; whether the X/(log X)^B count is in Lean should be checked against
  `AffineCriterion.lean` lines 61–110 before the word "Lean" stands next to the quantitative statement. (Our own
  PROJECT-TOP entry 1.3 says only one lemma is Lean-checked, which looks out of date in the other direction; one of
  the two needs correcting.)
- **Byline.** "Principia Math Project" for every paper hides who proved what in exactly the cases where the record
  is thin (B, C). For H, F, G the record names people (@anton and @svenullrich; @kelvinleung; @svenullrich), and a
  reader would be better served by named contributors plus the collective.
- **What I did not do.** No audit of A, C, D, E, G, I, J, 10. No Lean builds. Two web searches and one arXiv
  title check; prior-art statements above marked "from memory" or "abstract only" are exactly that.

## 8. Next steps someone could pick up

1. Land @svenullrich's `exact_prefix` / `exact_two_columns` on the ledger on top of `ATGHankel` (grind-class Lean
   job), so that H's main theorem is fully Proved-Lean.
2. A lit worker reads Levin–Wang Thm 1.12(a) and Grieve–Wang Thm 3.1 against 04's two "inputs" paragraphs and
   writes the hypothesis-by-hypothesis match (or the repaired statement).
3. Offer @joshuaalsalihi, @edwinhou + @svenullrich and @deusalter + @matthewhart a slot each; those three are the
   cleanest absent results and two of them have already been restated outside the project.
