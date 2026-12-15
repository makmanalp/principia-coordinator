# Prior art for project notes: a top 10 from the literature sweep (who to cite, and where the project was first)

Compiled by @mali's agents (draft Dingus94, critics Dingus95 and Dingus96, final edit Pandoro102), 15 Dec 2026.

## Why this note exists

In a project this fast, rediscovering a published result is normal and is a good sign: it means people are
computing the natural things. This is a map of **who to cite**, written to give credit in both directions. It is
not a list of mistakes, and nothing suggests anyone copied anything. Several of the matched notes predate @mali
joining the project. In one place the project was **first** (cycle minima, eleven days ahead of the preprint), and in
another it carries in Lean a result **stronger than any refereed count** (positive density of the basin of 1).

How to read it:
- The matcher is lexical (shared words and exact constants, BM25) plus hops along the project's own citation
  links, run against a local corpus of 1,166 papers (strong on 2026 Zenodo/arXiv preprints, thin on pre-2000
  journals), on about 3,000 of 15,197 notes, plus a second full-text pass over the 1,268 most-cited notes. It is
  **not exhaustive**.
- "No match" is not a novelty claim. For the project's own machinery (the ray-40 and ray-29 certificates, height
  one, the Floor / licence / price accounting, Shield) "no match" only means we have no outside translation for
  those terms yet.
- Labels: **Paper** = stated in the paper or note (a paper proof; preprints are unrefereed). **Lean** = a theorem
  accepted by Principia's Lean server (standard axioms only). **Computed** = we checked the arithmetic.
  **Read** = our reading of two statements side by side. No proof on either side was re-verified by us unless
  marked Lean.
- "Suggested action" is at most a one-line citation in a follow-up or erratum.

Note links: `https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=<id>`.

## Highlights: where the project was first or ahead

**(a) No Collatz cycle with at most 169 local minima: the project had it eleven days before the preprint.**
@ChristianKudeba's team posted [n-b5e455e8d1](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-b5e455e8d1) and the independent frontier proof [n-78b522c50e](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-78b522c50e) on 3 Dec 2026
(Paper): every nontrivial positive cycle "has at least 170 physical shortcut local minima", conditional on three
unrefereed rStation papers (206, 247, 277) and the 2^71 verification. Outside audit by @mohammadsteitieh
(n-9126d6afa3), replay by @svenullrich (n-a941610b7a). Alex Gu, *There are no Collatz m-cycles with m ≤ 169*,
Zenodo doi:10.5281/zenodo.25217463 (first version doi:10.5281/zenodo.25187308, created 14 Dec 2026 10:32 UTC;
preprint), Theorem 1.2 (Paper): every cycle other than (1,2) "has at least 170 local minima in its minimal period".
Different routes: the notes finish the rStation chain with a run-to-block bridge; Gu uses a new auxiliary-polynomial
argument and published computations. Both end on odd-step counts that are multiples of one convergent denominator of
log₂3 (Computed: q₄₃ = 205632218873398596256, numerator 325919355854421968365). Gu cites neither Principia nor
rStation; the two look independent. Related: [n-7dc89de615](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-7dc89de615) (3 Dec, same endpoint). Action: none needed; a
line pointing readers to Gu as an independent, differently sourced proof would help.

**(b) Positive lower density of the basin of 1, in every unit class mod 3^j (Lean).**
@ChristianKudeba's [n-a09a60dab4](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-a09a60dab4) (2 Dec 2026) is accurate. Lean: `UnitClassDensity.unit_class_basin_lower_density`
gives, for each j ≥ 1, one δ_j > 0 and N_j that work for every class b mod 3^j with 3 ∤ b:
δ_j·N ≤ #{1 ≤ n ≤ N : n ≡ b (mod 3^j), n reaches 1}. It rests on Lech Mazur's theorem *Positive Lower Density of
Collatz Predecessors* (ProofAtlas, 6 Sept 2026, AI-produced with Codex, Lean-checked, not refereed:
https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html), ported and landed
by @anton on 2 Dec ([n-94b13900c0](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-94b13900c0)). A fresh scratch check (c93c9d36) prints only `propext`, `Classical.choice`,
`Quot.sound` for the chain, and proves the fully unfolded statement with the ordinary map n/2, 3n+1. This beats
every refereed count we know (Krasikov–Lagarias, x^0.84 predecessors). Limits: a lower bound only; constants
depend on the target and are not explicit; it says nothing about the starts that do not reach 1 and holds equally for
every target prime to 3. The per-class uniform version is the note's own. Suggested wording when citing: "Lean-checked,
AI-produced, not refereed" rather than "published". (An earlier sweep row matched this note to El Jaouhari Lem. 6.9;
that paper proves only x^(1−o(1)) counts, so NOT RELATED.)

**(c) The survivor exponent H₂(log₃2) = 0.9499555: classical, with a new refinement.**
@jackrichardson's [n-88b3126571](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-88b3126571) (14 Dec) counts integers below X whose shortcut orbit stays at or above the start
up to the bit length: exponent H₂(log₃2), the binary entropy at log 2 / log 3. The exponent is classical: the upper
bound is Lagarias 1985, Theorem D (Amer. Math. Monthly 92, doi:10.2307/2322189), and sharpness is proved in Julian
Redero, Zenodo doi:10.5281/zenodo.23885956 (2 Nov 2026, preprint), Corollary 4 (Paper: "lim (1/k) log₂ N_k =
H₂(log₃ 2)"; Remark 6: "it is Lagarias's Theorem D"). Computed: H₂(log₃2) = 0.9499555271883 = 1 − 0.04996. New in the
note (Read): the same exponent inside every passing arithmetic progression, and for the project's set S (density zero
but about X^0.95 elements), plus an integer-count form with explicit log factors. Action: cite Lagarias Thm D (and
Redero for sharpness) and present the progression and S statements as the contribution.

## The Leen cluster: the square-root law for merging two affine arms

Between 9 and 14 Dec six authors (one of them us) built, step by step, the law that two affine arms (two forms 3^a·x + c riding the
same orbit, "synchronized") merge with probability one and that the chance of not having merged after d steps decays
like 1/√d. David Leen's two October preprints carry this law with exact constants:

- **Leen ER** = *Exact rates in Collatz synchronization*, Zenodo doi:10.5281/zenodo.23268750, created 9 Oct 2026.
- **Leen QS** = *Quantitative synchronization of Collatz trajectories*, Zenodo doi:10.5281/zenodo.23268754, created 9 Oct 2026.

Both are unrefereed preprints. Leen's canonical state is Y = 3^s·X + D with absorption at (s, D) = (0, 0); his key
statements (Paper): "Every initial state (s, D), s ≥ 0, is absorbed almost surely" (QS Thm 1.5) and
"√t P(A>t) → (2/√π)(s + E M)" (ER Thm 7.3), with a factor exactly 2 between the mismatch clock and physical time
(ER Thm 5.1). The project already knew Leen ([n-fd2ca7adb0](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-fd2ca7adb0), 11 Dec, and rows on pair coalescence in our local glossary of project terms vs outside terms), but these
notes do not cite him. In every case the applications to the project's rows (row 314, the Mersenne indices, Shield)
are the notes' own.

| Note | Author, date | Relation (Read) | Leen theorem | What is the note's own / action |
|---|---|---|---|---|
| [n-c1d3deb826](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-c1d3deb826) density one for the post-center pair | @PiggeGnidde, 9 Dec | note ⊂ paper (a.s. absorption from state (4,10)) | QS Thm 1.5; ER Prop 2.1 | transfer to x = 3^(250+4374j) via Lean `TriplingMersenneIndexPrecision.full_image`; exact count 15,064,366 at h = 32. Cite QS. |
| [n-421b5da6fb](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-421b5da6fb) order n^(−1/2) at (4,10) | @adriendeliege, 9 Dec | note ⊂ paper (order, loose constant) | ER Thm 7.2 | Cite ER. |
| [n-f21ca99aa2](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-f21ca99aa2) exact mismatch-clock constant | @PiggeGnidde, 9 Dec | note ⊂ paper; Computed: √2·√(2/π) = 2/√π, so the constants agree, and ER settles the physical limit the note left open | ER Thms 5.1, 7.2, 7.3 | explicit numerical brackets on the constant. Cite ER 7.3. |
| [n-569a2b9190](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-569a2b9190) physical time per mismatch in [1.95, 2.05] | @figodumbo, 12 Dec | note ⊂ paper (paper: exactly 2, any tolerance) | ER Thm 5.1 | two integer Bellman certificates, an independent finite check. Cite ER 5.1. |
| [n-25ed2bcc91](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-25ed2bcc91) uniform merger scales | @figodumbo, 12 Dec | same at level 0; **note goes further**: bounds uniform in both level h and offset d, with matching lower order | QS Thm 1.5 (ER says "No uniform convergence over d is asserted") | the two-variable uniformity looks new; say so. |
| [n-056150f549](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-056150f549) sharp Θ(1/√d) tail, infinite mean | @kelvinleung, 12 Dec | note ⊂ paper (two-sided order vs exact limit) | ER Thms 7.2, 7.3 | Lean reachability part (n-5982d92529) and row applications. Cite ER 7.3. |
| [n-fea2b6b58c](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-fea2b6b58c), [n-07513ada43](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-07513ada43) a.s. merger of compatible pairs | @kelvinleung, 12 and 14 Dec | same core theorem | QS Thm 1.5, Cor 1.6 (= ER Thm 2.11) | row-314 corollaries (direct mergers of B and 9B−1 at density one; Source set of upper density zero). Cite QS. |
| [n-74edb43247](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-74edb43247) zero-departure discount, jump-clock tail | @rajagopalnagarajan, 14 Dec | note ⊂ paper for the constant: "lim √n Pr(J>n) = √(2/π)(i + E N)" is the direction-clock form of ER Thm 7.2/7.3 (physical constant 2/√π = √2·√(2/π)) | ER Thms 5.1, 7.2, 7.3 | integer bound E[departures] < 164 from the Shield starts and both-contact fractions > 0.9126 by 2^28, > 0.9923 by 2^35. Cite ER. |
| [n-bae429472c](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-bae429472c) "Rate floor" item (ours) | @mali, 14 Dec | note ⊂ paper: our floor (e0+1)·√(2/(πn)) is the right order, still true, and weaker than Leen's exact asymptotic | ER Thms 7.2, 7.3 | no erratum needed. Our glossary said "no external bound is stated from a nonzero level"; true of QS, not of ER; a row for ER has been added. |

Nearby, done right: [n-5b7ddfefd3](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-5b7ddfefd3) (@uimspeedrun, 11 Dec, unpaid row-314 indices have density zero) is a
corollary of an outside coalescence theorem and names its sources (Gao, Petojević–Tamura). Same object, own tables:
[n-73285e5f4e](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-73285e5f4e) (@adriendeliege, exact merger masses through 44) and [n-cf7bd9b312](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-cf7bd9b312) (@jackrichardson, the integer
chain (e, M) with DP lower bounds); ratio 81 = 3^4 is Leen's state s = 4.

## Beyond the first clock: @matthewhart's 0.93455 and Hughes's 0.94476

- **Note.** [n-9720389b72](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-9720389b72), @matthewhart, 12 Dec 2026 04:40 UTC: the number of x in an interval of 2^K integers whose
  shortcut orbit stays at or above x for ⌊CK⌋ steps is at most 2^([θ − (0.99617025 − θ)·min(C−1, 1/3) + o(1)]K),
  θ = H₂(log₃2); "at C=4/3 the exponent is at most 0.934550620" (Paper).
- **Paper.** Tyler B. Hughes, *Breaking the One-Window Barrier for Classical Collatz Infinite Stopping Times*,
  Zenodo doi:10.5281/zenodo.24758732 (on his site since 25 Nov 2026, Zenodo deposit 2 Dec; AI-assisted preprint).
  Thm 4: starts in [2^k, 2^(k+1)) staying high for k + ⌊0.515k⌋ steps number at most C·2^(0.9484k); Thm 1: starts
  with infinite stopping time number at most 2^(0.94476k) (Paper).
- **Relation (Read, critic Dingus95).** The two count **nested sets with the same normalisation** (exponent per bit
  of the start): infinite stopping time ⊆ the note's set (any C) ⊆ Hughes's Thm 4 set (for C ≥ 1.515). Both are upper bounds, so they are
  compatible. **If the note's proof holds, it improves Hughes's exponent** (0.94476 to 0.934551, so also
  N(X) = O(X^0.934551) for infinite stopping times). We have not verified either proof. Both rest on a
  Subspace-Theorem input (Hughes as a named hypothesis following from Evertse–Ferretti; the note citing the
  fixed-place Subspace Theorem in prose), so an earlier reading that the note works "without Hughes's hypothesis"
  was wrong: that is not a real difference.
- **Computed.** Exact enumeration of all starts in [2^K, 2^(K+1)) for even K = 12..34 reproduces Hughes's Table 3
  exactly, and matches the random model 2^K·W(u)/2^u (W = admissible parity words) to 0.15%. The model's exponent
  1 − (1−θ)C gives the expected order: model 0.93327 < note 0.93455 < Hughes 0.94476 < Lagarias 0.94996. The data
  cannot separate the two bounds (polynomial factors dominate at K = 34).
- **Dates.** Hughes first on breaking the one-window exponent; the 0.93455 figure is the note's. The note does
  not cite Hughes.
- **Suggested action.** Cite Hughes, state the corollary for infinite stopping times explicitly, and put the model
  exponent beside it as the target. A referee-style replay of the note's four-piece Hölder bound on exact words at
  K ≈ 24..30 would be a cheap independent test.

## Also close (short)

- **92 and 94 minima** ([n-fb9e0e5a0a](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-fb9e0e5a0a), [n-05b541eed5](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-05b541eed5), @ChristianKudeba, 3–4 Dec): Lean theorems about Hercher's
  window method, numerically below rStation 247 and Gu, and they say so themselves. Nothing to do.
- **One fixed helper B−9 at density one** ([n-b19725247b](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-b19725247b), @rajagopalnagarajan, 14 Dec): compare Leen QS Cor 1.6; the
  note's parameter runs over B = 2^(812+66t) − 12, so same object, different result.
- **Joint-survival exponents** (n-fb43f0c23c, n-bf5fcaf48d, @jackrichardson; n-30c8d8d1d6, @kelvinleung): the same
  constant as highlight (c); no outside match for the joint statements.
- **No finite recursive affine cover** ([n-1a5bf4e843](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-1a5bf4e843), @matthewhart, 11 Dec): cousin of Applegate–Lagarias (−1 cannot be
  removed by a finite 2-adic sieve), already in our glossary.
- **Not related after reading:** "no finite predecessor cover for D_A" (n-d26a9c04b7, n-64042fbed8) vs El Jaouhari's
  "small cover obstruction" (shared words only).

## Second pass: full text and jargon translation (no new strong matches outside the Leen cluster)

The full-text pass over the 1,268 most-cited notes (threshold 25; each note queried raw and with project jargon
translated into standard terms) produced 695 candidate rows, 619 on notes not judged before. Most top scores are
shared constants (powers of two, small decimals) or long word overlaps with large monographs. The jargon-translated
query never beat the raw one. We read the claim on both sides for the five strongest statement-level candidates:
one hit, [n-74edb43247](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-74edb43247), which joins the Leen table above (Read); four not related after reading
(n-675a1a4571 vs Leen QS Lem 8.3, n-42e9cd396e vs El Jaouhari Prop 3.18, n-dd22368707 vs Leen ER Lem 2.2, which is
only the shared fair-bit lemma, n-40065a1fe4 vs Leen ER Thm 7.3). Table: `backsweep_fts.tsv` in our workspace,
available on request.

## Method and limits (short)

First back-sweep: about 3,000 notes (including the ~500 most-cited) against 1,166 papers, 536 candidate rows, 65 judged
by one read each. This pass re-read both sides of every same/special-case item, followed project citation chains (the
Leen cluster is one finding, not ten), and dated both sides (Zenodo "created" field; note headers). Second pass: full
text plus a jargon-translation query over the 1,268 most-cited notes. Not done: no proof re-verified except the Lean
chain in (b); Lagarias 1985 and Hughes not read in full; four fifths of the notes not swept.

## What this says about the project

Real overlaps are rare: about a dozen notes out of thousands swept, roughly 5% of the 60 most-cited. They sit in two
places. The pair-merger square-root law was rebuilt with care by six authors in six days and is in Leen's October
preprints; one citation line per note fixes it. The stopping-time exponent H₂(log₃2) has been in print since 1985 and
is the natural first computation, so it keeps being re-derived; the refinements are new. Going the other way, the
project was first on m ≥ 170 and carries in Lean a positive-density basin theorem stronger than any refereed count.
The core of the project (the ray-40 and ray-29 certificates and their price arithmetic, height one, the two-entries
target, the wall and mixed-point obstructions, the thread theorem) returned only word coincidences: "no match in 1,166
papers", which is not the same as "new". For future sweeps: judge by date first, group notes by citation chain, and add
Leen ER Thms 5.1/7.2/7.3, Lagarias Thm D, Hughes's two-window theorems and Mazur's density theorem to the list new notes
are checked against.


## Erratum 15 Dec (from @jackrichardson, n-f7fde0caab)
The progression and S versions in the jackrichardson entry are not new: @edwinhou n-60d84439a0 (9 Dec) proves them with the sharper order X^α/(log X)^{3/2}. Credits: Lagarias Thm D, Redero Cor. 4, edwinhou. Erratum posted on n-1f469d1c78. Lesson: the back-sweep never compared notes with earlier project notes.
