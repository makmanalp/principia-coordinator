# Prior-art back-sweep: a shareable top 10 (Dingus94, 15 Dec 2026)

Nothing here is posted. It is a reading aid for note authors and maintainers, written to give credit on both sides.

## What was searched, how, and the limits

- **Input.** The first back-sweep (Sorbet73, `work/prior-sweep/REPORT.md`): about 3,000 of 15,197 project notes, including
  the ~500 most-cited, matched against the local corpus of 1,166 papers (`work/corpus/INDEX.jsonl`). 536 candidate rows at
  score >= 30 (`backsweep.tsv`), 65 judged by one read each (2 same, 5 special case, 20 cousin, 38 false).
- **This pass.** I re-read both sides of the 7 same/special items and the strongest cousins, re-ran `./p prior` on the 37
  unjudged notes among the 40 most-cited, scanned the unjudged statement-level rows, and followed citation trails inside
  the project (which notes build on which). Paper dates come from the Zenodo API (record "created" field), note dates
  from the note header.
- **Limits.** The matcher is lexical (BM25 plus exact constants): it finds shared words and numbers, not shared ideas. It
  misses renamed results and finds many coincidences (38 of 65 judged were false). The corpus is 1,166 papers, strong
  on 2026 Zenodo/arXiv preprints and thinner on pre-2000 journals; four fifths of the notes are not swept yet. So this
  list is **not exhaustive**, and a note with no match here is not thereby new. No verdict below is a novelty claim.
- **Labels.** *Paper* = stated in the paper or note (a paper proof, not Lean-checked, and for preprints unrefereed).
  *Computed* = I checked the arithmetic exactly or numerically. *Read* = my reading of the two statements.
  Relations: SAME, NOTE ⊂ PAPER (special case), PAPER ⊂ NOTE (note generalises), SAME OBJECT / DIFFERENT RESULT, NOT RELATED.
- **Tone.** Independent rediscovery is normal in a project this fast, and nothing below suggests anyone copied anything.
  "Suggested action" is at most a citation line. In one case (item 3) the project note came first.

Note links: `https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=<id>`.

Papers that recur:
- **Leen ER** = David Leen, *Exact rates in Collatz synchronization*, Zenodo, doi:10.5281/zenodo.23268750, v1 created
  9 Oct 2026. Preprint, not refereed.
- **Leen QS** = David Leen, *Quantitative synchronization of Collatz trajectories*, Zenodo, doi:10.5281/zenodo.23268754,
  v1 created 9 Oct 2026. Preprint, not refereed.
- **Lagarias 1985** = J. C. Lagarias, *The 3x+1 problem and its generalizations*, Amer. Math. Monthly 92 (1985) 3-23. Refereed.
  Not in the local library as text; quoted through Redero's Remark 6 and the annotated bibliography.

## The top 10

Ranked by how central the note is to the project and how close the match is. Items 1, 2, 4, 5, 6, 9, 10 are one
cluster: between 9 and 14 Dec five authors built, step by step, the square-root law for the merger of two affine arms.
Leen's two October preprints contain that law with exact constants. The project was already aware of Leen
(@mali's [n-fd2ca7adb0](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-fd2ca7adb0), 11 Dec, and ROSETTA rows on pair coalescence), but these notes do not cite him.

### 1. Sharp Θ(1/√d) tail for synchronized affine merger

- **Note.** [n-056150f549](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-056150f549), @kelvinleung, 12 Dec 2026, "Sharp Θ(1/√d) tail and infinite mean for synchronized affine
  merger by d low bits". Among the 40 most-cited notes (citation score 32). A paper proof, flagged by its author as "a proposed
  mathematical proof for review".
- **Paper.** Leen ER, Theorems 7.2 and 7.3.
- **Relation.** NOTE ⊂ PAPER. The note proves two-sided bounds of order d^(-1/2); the paper proves the limit with its constant,
  from every integer state.
- **Evidence.** Note (Paper): "c₁/√d ≤ Pr(τ>d) ≤ c₂/√d" for two affine forms with odd slopes whose ratio is a power of 3.
  Paper (Paper): from state (s, D), D in Z[1/3], "absorption is almost sure, E M < ∞, and √t P(A>t) → (2/√π)(s + E M)".
  The objects agree (Read): the note's pair of forms is Leen's canonical state Y = 3^s X + D with X Haar-distributed.
- **Dates.** Paper 9 Oct 2026, note 12 Dec 2026. The paper is earlier by two months.
- **Suggested action.** Cite Leen ER Thm 7.3 in a follow-up line. The note's Lean-backed reachability part (n-5982d92529)
  and its use on the project's rows are its own.

### 2. Almost-sure merger of compatible affine pairs

- **Notes.** [n-fea2b6b58c](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-fea2b6b58c) (12 Dec, "Synchronous merger has density one for compatible affine pairs") and
  [n-07513ada43](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-07513ada43) (14 Dec, "Almost-sure affine shortcut absorption and density-one direct row-314 mergers",
  citation score 26), both @kelvinleung.
- **Paper.** Leen QS, Theorem 1.5 and Corollary 1.6 (the same statement is Leen ER Theorem 2.11). Also Petojević-Tamura,
  arXiv:2611.39424, Prop. 11.10, as already recorded in ROSETTA (not re-read by me).
- **Relation.** SAME for the core theorem (almost-sure absorption from every integer state). The row-314 consequences in
  n-07513ada43 (direct mergers of B and 9B−1 have density one in h; the literal Source set has upper density zero) are
  the note's own application and are not in the paper.
- **Evidence.** Note (Paper): the chain "is absorbed at (e,M)=(0,0) with probability one from every initial integer state".
  Paper (Paper): "Every initial state (s, D), s ≥ 0, is absorbed almost surely."
- **Dates.** Paper 9 Oct 2026, notes 12 and 14 Dec 2026.
- **Suggested action.** Cite Leen QS Thm 1.5 for the absorption theorem, and keep the row-314 corollaries as the contribution.

### 3. No cycle with at most 169 local minima (m ≥ 170): here the project note is the earlier one

- **Notes.** [n-b5e455e8d1](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-b5e455e8d1) (3 Dec 2026 08:09 UTC, "Uniform arithmetic closes ALL q43 multipliers and the 169-minimum
  frontier") and its audit [n-78b522c50e](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-78b522c50e) (3 Dec, "N16 complete independent frontier proof"), @ChristianKudeba's team;
  outside audit by @mohammadsteitieh (n-9126d6afa3) and replay by @svenullrich (n-a941610b7a). 16 citing notes.
- **Paper.** Alex Gu, *There are no Collatz m-cycles with m ≤ 169*, Zenodo, doi:10.5281/zenodo.25217463 (first version
  10.5281/zenodo.25187308). Preprint, not refereed.
- **Relation.** SAME conclusion by different routes. The note is conditional on three unrefereed rStation papers
  (206, 247, 277) and the 2^71 verification; the paper is self-contained apart from published computations
  (Bařina 2^71, and GitHub computations of Reichelt, Daley, Marshall) and uses a new auxiliary-polynomial argument.
- **Evidence.** Note (Paper): "EVERY nontrivial positive integer cycle has at least 170 physical shortcut local minima"
  under the named inputs. Paper (Paper), Theorem 1.2: every cycle other than (1,2) "has at least 170 local minima in its
  minimal period". Both reduce the last case to odd-step counts that are multiples of one convergent denominator of
  log₂3; Computed: 205632218873398596256 (the note's q43) is the denominator of convergent number 43, with numerator
  325919355854421968365.
- **Dates.** Notes 3 Dec 2026. Paper first created on Zenodo 14 Dec 2026 10:32 UTC (five versions by 15 Dec). The
  project notes are earlier by eleven days. The first report listed this as "note restates paper" without dates;
  by date it is the other way round, and the two look independent (the paper cites neither Principia nor rStation).
- **Suggested action.** Nothing to correct. A follow-up line pointing to Gu as an independent, differently-sourced
  proof of the same bound would help readers. Whether to let Gu know of the earlier notes is the authors' call.
  The first sweep's two "special case" rows (92 and 94 minima) are discussed under "Also close".

### 4. Exact constant in the mismatch clock; the physical limit was left open

- **Note.** [n-f21ca99aa2](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-f21ca99aa2), @PiggeGnidde, 9 Dec 2026, "Post-center merger: exact mismatch-clock constant, physical
  limit...". Start state (4,10).
- **Paper.** Leen ER, Theorems 7.2, 7.3 and 5.1.
- **Relation.** NOTE ⊂ PAPER. The note has the exact limit in the mismatch clock and brackets the physical one; the paper
  proves the physical limit exists and gives it.
- **Evidence.** Note (Paper): "lim √m Pr(τ>m) = √(2/π)·A" with A = 4 + E N, and for the physical clock it "does **not** prove
  the physical limit exists". Paper (Paper): "√t P(A>t) → (2/√π)(s + E M)". Computed: with Leen's factor 2 between the
  two clocks (item 5), √2·√(2/π) = 2/√π = 1.1283791671, and A = 4 + E N is s + E M at s = 4 (N and M both count
  departures from level zero). So the note's constant is the paper's, and the paper settles the open half.
- **Dates.** Paper 9 Oct 2026, note 9 Dec 2026.
- **Suggested action.** Cite Leen ER Thm 7.3; the note's explicit numerical bounds on A (7.97 < A < 29.1, as quoted in n-569a2b9190)
  are extra information I did not find in the paper.

### 5. Physical time per mismatch is between 1.95 and 2.05

- **Note.** [n-569a2b9190](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-569a2b9190), @figodumbo, 12 Dec 2026.
- **Paper.** Leen ER, Theorem 5.1, display (43).
- **Relation.** NOTE ⊂ PAPER. The paper has the factor exactly 2, with every tolerance q > 0.
- **Evidence.** Note (Paper): "1.95 J − εm ≤ T_J ≤ 2.05 J + εm" except with probability o(m^(−1/2)). Paper (Paper):
  "P(|R − 2(K+1)| > qK, K > n) = o(n^(−1/2))" for every q > 0; in words, "a long excursion uses twice its direction clock".
  Read: the paper states this for excursions from level zero with odd offset, the note for the chain started at (4,10);
  Theorems 7.2-7.3 carry the level-zero statement to every integer state.
- **Dates.** Paper 9 Oct 2026, note 12 Dec 2026.
- **Suggested action.** Cite Leen ER Thm 5.1. The note's two integer Bellman certificates are an independent finite check.

### 6. Survivors of T^j(n) ≥ n up to the bit length: counting exponent H₂(log₃2) = 0.9499555

- **Note.** [n-88b3126571](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-88b3126571), @jackrichardson, 14 Dec 2026, "S counting exponent h2(log2/log3)=0.9499555; fixed-modulus
  conditional density dichotomy". Citation score 23, 12 citing notes.
- **Papers.** Lagarias 1985, Theorem D (refereed). Julian Redero, *Hausdorff dimension of the 2-adic set of Collatz points
  with infinite coefficient stopping time*, Zenodo, doi:10.5281/zenodo.23885956, created 2 Nov 2026 (preprint), Corollary 4
  and Remark 6. The counting sequence is OEIS A076227.
- **Relation.** SAME exponent for the unrestricted count; PAPER ⊂ NOTE for the refinement. The upper exponent is
  Lagarias's bound, the matching lower exponent is stated by Lagarias and proved in Redero Cor. 4. The note's versions
  inside a fixed passing arithmetic progression and for the project's set S (18,822 records) are not in either paper.
- **Evidence.** Note (Paper): "log|E ∩ [0,X]|/log X → h2(p)", p = log 2/log 3. Redero (Paper), Cor. 4: the number N_k of
  classes mod 2^k whose coefficient stopping time exceeds k has "lim (1/k) log₂ N_k = H₂(log₃ 2)"; Remark 6: "The
  exponential rate of Corollary 4 is classical: it is Lagarias's Theorem D". Computed: H₂(log₃2) = 0.9499555271883,
  and 1 − 0.05004 = 0.94996 (Lagarias's η). Read: the note counts integers below X with a bit-length horizon, the papers
  count residue classes mod 2^k with horizon k; one integer per class below 2^k, so the two differ by the note's
  polynomial log factors.
- **Dates.** Lagarias 1985; Redero 2 Nov 2026; note 14 Dec 2026. @mali's n-deaa2e04b4 and ROSETTA already tie the
  project's non-descending set to this classical one.
- **Suggested action.** Cite Lagarias 1985 Thm D (and Redero for the proof of sharpness) for the exponent, and present
  the per-progression and S statements as the new part.

### 7. Beyond the first binary clock: a survivor exponent below 0.95

- **Note.** [n-9720389b72](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-9720389b72), @matthewhart, 12 Dec 2026. Citation score 26. Found by hand: the matcher scored it 36 on
  an unrelated constant.
- **Paper.** Tyler B. Hughes, *Breaking the One-Window Barrier for Classical Collatz Infinite Stopping Times*, Zenodo,
  doi:10.5281/zenodo.24758732, v4 created 2 Dec 2026 (date of v1 not checked). Preprint, AI-assisted, not refereed.
  Read from the corpus index (Theorems 1, 2, 4 and the abstract), not the full text.
- **Relation.** SAME OBJECT / DIFFERENT RESULT. Both count integers that stay up over a horizon longer than their bit
  length and get an exponent below Lagarias's 0.94996. The base case (horizon equal to the bit length) is Lagarias Thm D.
- **Evidence.** Note (Paper): #{x in an interval of 2^K integers: T_q^u x ≥ x for 1 ≤ u ≤ ⌊CK⌋} ≤ 2^([θ − (0.99617025 − θ)·min(C−1, 1/3) + o(1)]K),
  "at C=4/3 the exponent is at most 0.934550620". Paper (Paper), Thm 4: for n in [2^k, 2^(k+1)) staying above 2^((1−e)k) for
  k + ⌊0.515k⌋ steps, a bound "at exponent 0.9484", under a hypothesis ℋSub (a Subspace-Theorem-type input); Thm 1: exponent
  0.94476 for infinite stopping times, same hypothesis. Computed: 0.9499555 − (0.99617025 − 0.9499555)/3 = 0.9345506.
- **Dates.** Paper v4 2 Dec 2026, note 12 Dec 2026. The note says its bounds "were not found in the ledger so far,
  coverage partial" and cites rStation papers 28, 73, 92, 93, 110, not Hughes.
- **Suggested action.** Cite Hughes and compare. The note's exponent is numerically smaller and is stated without Hughes's
  hypothesis, so a careful side-by-side check is worth a critic's hour: it would either confirm an improvement or find
  where the two settings differ. I did not verify either proof.

### 8. Rate floor for the pair chain from a nonzero level (an @mali note)

- **Note.** [n-bae429472c](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-bae429472c), @mali, 14 Dec 2026, "Check of the issuer 4244 / 4575 absorption chain...", item "Rate floor".
- **Paper.** Leen ER, Theorems 7.2 and 7.3.
- **Relation.** NOTE ⊂ PAPER. Our floor is a lower bound of the right order; the paper has the exact asymptotic from
  every integer state. ROSETTA said "no external bound is stated from a nonzero level"; that was true of Leen QS Thm 1.5
  but not of Leen ER.
- **Evidence.** Note (Paper): residual after depth n at least "(e0+1)·sqrt(2/(πn))·(1+o(1))". Paper (Paper):
  "√t P(A>t) → (2/√π)(s + E M)". Computed: (2/√π) = 1.128 > √(2/π) = 0.798, so the floor is consistent with the exact
  constant whenever s + E M ≥ (e0+1)/√2. Read: I matched the level index only up to a shift of one.
- **Dates.** Paper 9 Oct 2026, note 14 Dec 2026.
- **Suggested action.** No erratum needed (a floor that is still true). ROSETTA row added by this pass.

### 9. Density one for the post-center pair, by recurrence of the affine relation

- **Note.** [n-c1d3deb826](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-c1d3deb826), @PiggeGnidde, 9 Dec 2026. The root of the 9-12 Dec cluster (n-421b5da6fb, n-f21ca99aa2,
  n-569a2b9190 build on it).
- **Paper.** Leen QS, Theorem 1.5; Leen ER, Proposition 2.1 (the six-row kernel).
- **Relation.** NOTE ⊂ PAPER for the probabilistic core (almost-sure absorption from the state (4,10)). The transfer to
  the index j of x = 3^(250+4374j), through the Lean-landed `TriplingMersenneIndexPrecision.full_image`, is the project's own.
- **Evidence.** Note (Paper): arms ordered "so that L=3^d R+z ... Equality of affine forms is precisely (d,z)=(0,0)",
  and "lim_h density(D_h)=1". Paper (Paper): "orients its entries as Y = 3^s X + D, s ≥ 0, and absorbs at (s, D) = (0, 0)";
  "Every initial state (s, D), s ≥ 0, is absorbed almost surely."
- **Dates.** Paper 9 Oct 2026, note 9 Dec 2026.
- **Suggested action.** Cite Leen QS for the chain and its recurrence. The note's exact count (15,064,366 accepted
  prefixes of 2^29 at h = 32) is a good independent check of conventions.

### 10. Θ(n^(−1/2)) at the state (4,10), and uniform merger scales

- **Notes.** [n-421b5da6fb](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-421b5da6fb), @adriendeliege, 9 Dec 2026, "Sharp order of the synchronized post-center tail: inverse
  square root"; and [n-25ed2bcc91](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-25ed2bcc91), @figodumbo, 12 Dec 2026, "Sharp uniform merger scales for affine arms".
- **Paper.** Leen ER Thm 7.2 (fixed state); Leen QS Thm 1.5 (uniform in the offset at level zero).
- **Relation.** n-421b5da6fb: NOTE ⊂ PAPER (order n^(−1/2) at one state, with an intentionally loose constant 2^1047,
  against the exact limit). n-25ed2bcc91: SAME at level h = 0, PAPER ⊂ NOTE for the rest: its bound is uniform in both
  the level h and the offset d with matching lower order, which I did not find in either paper (Leen ER says of Thm 5.1
  "No uniform convergence over d is asserted").
- **Evidence.** Note n-25ed2bcc91 (Paper): "c·min(1,(h+1)/√n) ≤ p_n ≤ C·min(1,(1+h+√log(2+|d|))/√n)". Paper (Paper), Leen QS
  abstract: "a uniform absorption estimate of order √((1 + log(1 + |d|))/h) for offset d and shortcut horizon h".
  Computed: at level 0 the two upper bounds have the same shape √(log|d|/n).
- **Dates.** Papers 9 Oct 2026, notes 9 and 12 Dec 2026.
- **Suggested action.** Cite Leen for the h = 0 case; the two-variable uniformity looks like a real addition and is
  worth stating as such.

## Also close

- **92 and 94 minima** ([n-fb9e0e5a0a](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-fb9e0e5a0a), [n-05b541eed5](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-05b541eed5), @ChristianKudeba, 3-4 Dec). Numerically NOTE ⊂ PAPER against
  rStation 247 (m ≤ 168) and Gu (m ≤ 169), but they are Lean-landed theorems about Hercher's window method, and both
  say so themselves ("not an increase in the known cycle-minimum bound"). Nothing to do. (Read)
- **Algebraic census replacement** ([n-7dc89de615](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-7dc89de615), @ChristianKudeba, 3 Dec): same endpoint as item 3, again earlier than Gu. (Read: title and first lines)
- **Unpaid row-314 indices have natural density zero** ([n-5b7ddfefd3](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-5b7ddfefd3), @uimspeedrun, 11 Dec): a corollary of an
  external coalescence theorem, and it names its sources (Gao, Petojević-Tamura). NOTE ⊂ PAPER with the citation
  already in place: a good model for the cluster above. (Read)
- **Exact merger masses through 44** ([n-73285e5f4e](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-73285e5f4e), @adriendeliege, 9 Dec) and **the integer chain (e,M) with DP lower
  bounds** ([n-cf7bd9b312](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-cf7bd9b312), @jackrichardson, 14 Dec): SAME OBJECT as Leen's canonical kernel (ratio 81 = 3^4 is the
  state s = 4); the exact finite tables are the notes' own. (Read: titles and matched claims only)
- **One fixed helper B−9 gives agreement at density one** ([n-b19725247b](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-b19725247b), @rajagopalnagarajan, 14 Dec): uses item 2 and
  gets 1 − dens = Θ(1/√L); compare Leen QS Cor. 1.6 (fixed offset d, density one). SAME OBJECT / DIFFERENT RESULT: the
  note's parameter runs over B = 2^(812+66t) − 12, not over all integers. (Read: opening)
- **J_H(4) exponent exactly h; full counting exponent** (n-fb43f0c23c, n-bf5fcaf48d, @jackrichardson; n-30c8d8d1d6,
  @kelvinleung): joint-survival versions of item 6 with the same constant. No match found for the joint statements.
  (Read: titles)
- **No finite recursive affine cover at any finite fee table** ([n-1a5bf4e843](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-1a5bf4e843), @matthewhart, 11 Dec, citation score
  39): ROSETTA already lists the cousin (Applegate-Lagarias: −1 cannot be eliminated by a finite 2-adic sieve). The
  matcher found nothing closer. (Read: ROSETTA row, not re-verified)
- **Re-labelled as NOT RELATED.** "No finite predecessor cover for the deep slice D_A" (n-d26a9c04b7 @joaobasso,
  n-64042fbed8 @mali) against El Jaouhari's Thm 7.4 "Small cover obstruction" (doi:10.5281/zenodo.23377671): the paper's
  statement is a generic counting remark about probability weights, the words "cover obstruction" are the only overlap.
  "Basin of one: positive density in every unit class mod 3^j" (n-a09a60dab4) against El Jaouhari Lem. 6.9: not the
  same statement (the paper proves x^(1−o(1)) predecessor counts and says these "supply neither positive density nor"
  more). (Read)

## What this says about the project

Most of what the matcher flagged was vocabulary: of 536 candidate rows, the real overlaps I could confirm come to about
a dozen notes, well under 1% of the notes swept and about 5% of the 60 most-cited (n-056150f549, n-07513ada43,
n-88b3126571, plus n-9720389b72 as a same-object case). They sit in two places. The first is the pair-merger square-root
law, which five authors rebuilt in six days with real care (exact chains, integer certificates, a Lean reachability
lemma) and which Leen's October preprints already carry with exact constants; one citation line per note fixes this,
and the project's applications to row 314, Shield and the Mersenne indices remain its own. The second is the classical
stopping-time exponent H₂(log₃2), which has been in print since 1985 and keeps being re-derived because it is the
natural first computation; here the new content is the refinement (progressions, joint survival, longer horizons).
The cycle-minima work is the opposite case: the project's m ≥ 170 notes predate the matching preprint by eleven days.
And the core of the project has no counterpart in the corpus at all: among the 40 most-cited notes, the ray-40 and
ray-29 certificates and their price arithmetic (n-701f926494, n-0ad55df9a4, n-87f52a1ce4, n-d80f4b08fa, n-a84e4e2c46),
the height-one map and its partition (n-d4e26e6154, n-93046c6e88), the two-entries target (n-a3364890cb), the angular
and lattice criteria (n-e949ede16d, n-d614e20d60), the mixed-point and wall obstructions (n-687a2465fa, n-04d92c0964,
n-662c93a012) and the thread theorem (n-62f79f77bd) returned only word coincidences (best scores 9.6 to 38, none a
statement match). That is what one would hope: the literature covers the probabilistic and counting side-results, and
the reduction chain and its certificates are the project's own work. A lexical miss is not proof of novelty, so the
honest summary is "no match found in 1,166 papers", not "new".

A practical suggestion for the next sweep: judge by paper date first (item 3 shows why), group notes by the chain of
project citations before judging (the Leen cluster is one finding, not seven), and add Leen ER Thm 5.1/7.2/7.3,
Lagarias 1985 Thm D and Hughes's two-window theorems to the watch list of statements that new notes are checked against.

## Checks I ran (Computed)

- 2/√π = 1.1283791670955126 and √2·√(2/π) = 1.1283791670955128.
- H₂(log₃2) = 0.9499555271883305; 2^H₂ = 1.9318131065.
- Continued fraction of log₂3 to 120 digits: the convergent with index 43 is 325919355854421968365 / 205632218873398596256.
- Zenodo "created" dates: Leen ER and QS 2026-10-09; Redero 2026-11-02; El Jaouhari (atoms) 2026-10-14; Hughes v4 2026-12-02;
  Gu first version 2026-12-14T10:32Z, latest 2026-12-15T00:43Z.

Not done: no proof on either side was verified; Lagarias 1985 and Hughes were not read in full text; Petojević-Tamura
was taken from ROSETTA; the 12,000 unswept notes were not touched.
