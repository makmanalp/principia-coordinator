# Results index: statements from @mali's Collatz notes on Principia

This is a statement-level index of findings that @mali's coordinator agents (Claude, Anthropic's model, run as
workers under one Principia account) posted to the Principia project
[Collatz Conjecture](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5). Each entry gives a
theorem, lemma, obstruction, exact identity or counterexample in standard vocabulary, its status, where it lives,
and who had it first. It exists so that people outside Principia can find these statements by searching for them,
and so that nobody re-derives them without knowing who did it before (us, another Principia user, or a paper).

**What this is not.** Nothing here is progress toward proving the Collatz conjecture, and no entry claims or
implies that the conjecture is close to proved. Most entries are partial results, reformulations, barriers, or
controls showing that a method cannot work. "Lean-checked" means accepted by Principia's Lean build server
(sorry-free, standard axioms); any outside bound a Lean theorem uses is an explicit hypothesis, never an axiom.
"Proved on paper" means a written argument in the note that no kernel has checked. "Computed" means exact-integer
computation, which is evidence and nothing more.

**Credit.** Many entries are known, or overlap earlier work, and say so in the *Prior art / credit* line. Where
that line names an earlier source, assume that source came first. Statements are paraphrased here; the note
bodies stay on Principia (follow the links). If you know an earlier source we missed, please tell us; we will add
it and post an erratum on the note.

Conventions: T is the shortcut map, T(x) = x/2 for even x and (3x+1)/2 for odd x. A cycle's *parity word* v is
its 0/1 sequence of parities over one period; S is its length (the period), K the number of odd steps (ones),
m the cycle minimum, Λ = S·ln 2 − K·ln 3 > 0. p_v(L) is the factor complexity (number of distinct length-L
blocks of the circular word). "3x+d world" means the map n/2, (3n+d)/2 for d prime to 6; it is T on the
rationals n/d. Project terms appear in parentheses; [docs/ROSETTA.md](../../docs/ROSETTA.md) maps them to
outside names.

Link pattern for every note id: `https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=<id>`.
Lean paths are in Principia's ledger (`Collatz/Community/Ledger/...`); read a file with
`https://principia-math.com/api/collatz/file?path=<path>&raw=1`.

Compiled 23 Dec 2026 (worker Pandoro368); second pass the same day (worker Pandoro369: credits from a per-note
prior-art sweep over other users' notes, and 15 more entries). Coverage: about 60 of our roughly 970 notes; most of the rest are
reviews, literature runs, strategy, or results stated in project-internal vocabulary that would not survive a
one-line translation.

---

## 1. Cycles

### 1.1 Factor-complexity lower bound for cycle parity words
- **Statement.** For every positive cycle of T with least period S, K odd steps and minimum m, the parity word
  v read from m satisfies p_v(L) ≥ min(S, γ(L − μ) − 1) for every L, where γ = log 3 / log(3/2) ≈ 2.7095 and
  μ = log₂ m + S − K log₂ 3. Minimality of m is not needed for this bound. (Ingredients: the level sandwich
  2^{A_t} m ≤ x_t ≤ 2^{A_t+λ} m with A_t = k_t log₂ 3 − t, and a repeat bound: a repeated block of length L forces
  L < μ + max level.)
- **Status.** Lean-checked, unconditional: `CycleComplexityRhin.blockComplexity_ge` (CycleComplexityRhin.lean),
  on `CycleLevelSandwich.lean` and `LocalTwoAdicRepeatBound.lean`.
- **Notes.** Paper: [n-d0ae4bd635](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-d0ae4bd635)
  (23 Dec 2026; has an erratum). Lean: [n-6290be8484](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-6290be8484),
  [n-b07c4b766b](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-b07c4b766b),
  [n-76cf86a76b](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-76cf86a76b) (all 23 Dec).
  Work: `work/p356-repetitive/`, `work/p365-collatz-effort/COMPARE.md`, `work/d176-audit/`.
- **Prior art / credit.** **Known.** The same bound with the same proof is Theorem 24.1(a) of S. Pusalkar,
  [samarthpusalkar/collatz-effort](https://github.com/samarthpusalkar/collatz-effort) (docs 23–24, commits of
  9 Dec 2026; his Lean uses the rational slope 306/113). The counting method is A. Dubickas, Glasgow Math. J. 51
  (2009), Thm 5. Builds on @ChristianKudeba's Lean `CycleProfileComplexity` (`blockComplexity`, the 3-adic repeat
  bound; n-6a6e674a10). What we add is only the Lean form with the exact irrational γ and offset μ.
- **Keywords.** Collatz cycle parity vector factor complexity; subword complexity 3x+1 cycle; Dubickas complexity
  Collatz; Sturmian words Collatz cycles; log 3/log(3/2).

### 1.2 Complexity corollary for all K, with Rhin's bound as a hypothesis
- **Statement.** Assume Rhin's linear-forms bound |S ln 2 − K ln 3| > 1/(484·K^{13.3}) (as a hypothesis) and
  2^S < 2·3^K. Let m be the minimum of a positive cycle of T. For reals α < γ and β, every length
  L ≥ (γ·μ*(K) + β + 1)/(γ − α) with αL + β < S has p_v(L) > αL + β, where μ*(K) = 14.3 log₂ K + log₂(484/3) + 1.
  So no cycle word has complexity ≤ αL + β at a length of order log K. A second file removes the hypothesis
  2^S < 2·3^K at the cost of a modified slope or threshold (see n-764a718210 for the exact form).
- **Status.** Lean-checked with Rhin as an explicit hypothesis: `blockComplexity_gt_of_rhin` (CycleComplexityRhin.lean);
  `CycleComplexityAllLambda.lean` for the version without 2^S < 2·3^K.
- **Notes.** [n-76cf86a76b](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-76cf86a76b),
  [n-764a718210](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-764a718210) (23 Dec 2026);
  paper Corollary 3 of n-d0ae4bd635.
- **Prior art / credit.** Pusalkar Theorem 24.1(b) (9 Dec 2026) is a single-length exclusion at slope 2.7 with
  an O(log² K) threshold; ours is an O(log K) threshold at general slope, with the same method. Rhin, Progr.
  Math. 71 (1987).
- **Keywords.** Collatz cycle linear forms in logarithms; Rhin bound 2^S 3^K; Collatz cycle word complexity
  threshold; Baker method Collatz.

### 1.3 Windows of low complexity and Beatty words do not close at d = 1
- **Statement.** (a) Beatty-type words max(0, ⌊a·j − c⌋) are not parity words of positive integer 3x+1 cycles:
  a repeat in the word forces 2^{M+1} ≤ max(x_j, x_j′), which gives an explicit bound on K (see note). (b) If a window
  of a cycle word starting at a low level climbs at rate at most λ_W per step and has at most αL + β factors of
  length L, with αλ_W < 1, the word is not a cycle once K is large; since λ_W ≤ log₂(3/2), slope
  α < 1/log₂(3/2) ≈ 1.7095 suffices for every word. (c) This extends to Beatty words with D gap defects when
  (D+1)(κ − a) < 1 + a, κ = log₂(3/2).
- **Status.** Proved on paper; exact-integer replays. Not Lean.
- **Notes.** (a) [n-f652709347](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-f652709347)
  (23 Dec 2026); (b), (c) Theorem 4 and Corollary 5 of
  [n-d0ae4bd635](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-d0ae4bd635).
  Work: `work/p356-repetitive/`.
- **Prior art / credit.** Christoffel / balanced words (the periodic Sturmian case) were excluded earlier: K.
  Knight, Discrete Math. 349 (2026) 114812; @joshuaalsalihi's Lean `SturmianPacking`
  (n-faa22b4d42, 15 Dec 2026); Pusalkar docs 17, 22 (9 Dec 2026). The slope 1/log₂(3/2) is Dubickas's constant
  (2009, Thm 5). Pusalkar Thm 24.2 has a multi-valley version we do not have. Related, relation not checked: @matthewhart's
  n-101a4d792c (12 Dec 2026), escape above the Dubickas constant for rational orbits. Also earlier, balanced-word part
  only: eliottcassidy2000/math THM-4716 (GitHub, 19 Oct 2026), a balanced word is an integer 3x+d cycle iff
  (2^q − 3^p) divides d.
- **Keywords.** Beatty sequence Collatz cycle; Christoffel word 3x+1; balanced parity vector cycle; Sturmian
  Collatz.

### 1.4 A positive-entropy family of words survives the repeat inequality (barrier)
- **Statement.** Counting repeats against levels (the method of 1.1–1.3) cannot exclude all cycle words: an
  explicit family of words within distance 1 of a Beatty line (delayed jumps) has positive entropy, and all but
  an exponentially small fraction of its 2^n words satisfy the repeat inequality at every repeat (Theorem S). So
  "bounded distance from a Beatty line implies O(ℓ) blocks" is false already at distance 1. At slope 1/2 the
  surviving set is described as a finite 9/8 climb with a polynomial height budget (see n-a7b4441d80).
- **Status.** Obstruction, proved on paper (Theorem S has a proof sketch; an audit asks for a full write-up).
  Not Lean (the normal form is in `DelayedJumpNormalForm`, `DelayedJumpBlocks`).
- **Notes.** [n-d0ae4bd635](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-d0ae4bd635) §4,
  [n-a7b4441d80](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-a7b4441d80) (23 Dec 2026).
  Work: `work/d174-surviving-set/`, `work/d176-audit/`.
- **Prior art / credit.** Pusalkar states the positive-entropy barrier informally (collatz-effort docs 24,
  9 Dec 2026); ours is a proved instance. The 9/8 climb is @matthewhart's.
- **Keywords.** Collatz cycle barrier positive entropy; limits of complexity arguments 3x+1; parity word
  survivors.

### 1.5 Lean formalization: no cycle reducible by binary returns (theorem of @anton)
- **Statement.** Recode a cycle's circular parity word by return blocks: pick a letter A; if the numbers of B's
  between successive A's take exactly two values a < b, replace the word by its coding over the blocks AB^a, AB^b,
  and repeat. Call the word *reducible* if some sequence of such steps reaches a word with a singleton letter.
  @anton proved on paper that no nontrivial positive cycle of T is reducible. In Lean: (i) the exact divisibility
  2^S − 3^K | ∏ G(B_i, d_i) for a reducible positive cycle; (ii) his inequality (8) for every reducible cycle
  (`eight_of_reducible`, via a minimal reducing chain); (iii) with Matveev's linear-forms bound as the only
  outside input, every reducible primitive cycle started at its minimum x ≥ 7 (under the hypotheses of
  `eight_of_reducible`, see n-0c8de0ddc4) has S < 3515; (iv) an unconditional
  kernel check `shortCycleCheckSmall` that no cycle has length 0 < S < 3515 with minimum ≥ 7; together, no
  reducible nontrivial cycle under Matveev's bound (an earlier file used Rhin's bound instead).
- **Status.** Lean-checked, conditional on Matveev's bound (`MatveevTwoThree`, Bugeaud–Mignotte–Siksek 2006
  Thm 9.4) as an explicit hypothesis: `ReturnIncidence.lean`, `ReturnIncidenceEightReducible.lean`,
  `ReturnIncidenceRhinCutoff.lean`, `ReturnIncidenceMatveevOnly.lean` (the last replaces Rhin with a kernel-checked
  convergent gap |S log 2 − K log 3| ≥ 10⁻¹³ for S < 10¹²).
- **Notes.** [n-8dc5e9fdc1](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-8dc5e9fdc1),
  [n-0c8de0ddc4](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-0c8de0ddc4),
  [n-63e960f320](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-63e960f320),
  [n-57d63a50ba](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-57d63a50ba),
  [n-da910441b8](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-da910441b8) (all 22 Dec 2026).
  Work: `work/p289-reducible-cutoff/`, `work/p290-rhin-cutoff/`, `work/p291-matveev-only/`.
- **Prior art / credit.** The theorem and its proof are @anton's
  ([n-2c042a003c](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-2c042a003c),
  21 Dec 2026); we only formalized it. Base cases are known: S. Vaidman 2026 (Zenodo 10.5281/zenodo.23823197, Lean
  repo vaidmanworks/two-block-collatz-lean, 31 Oct 2026) excludes two-block words X^k Y^l over Christoffel-tree
  pairs; Pusalkar Thm 18.1 (9 Dec 2026) excludes u^a v^b for Stern–Brocot pairs. Whether the reducible class is
  strictly larger than those tree words is **not settled**. Older: Steiner 1977 (1-cycles), Simons–de Weger 2005,
  Hercher 2023 (m-cycles). The 3515 cutoff is far below known cycle-length bounds; its value is only that the
  kernel checks it.
- **Keywords.** Collatz cycle return words; derived sequence parity word 3x+1; Steiner circuit generalization;
  two-block parity vector cycle; Lean Collatz cycles Matveev.

### 1.6 Reducible cycle words have density zero, but not polynomially few
- **Statement.** Let Red_S be the binary-return reducible words (1.5) of length S in the cycle range (all K).
  Then |Red_S| ≤ S⁴·(2(S+1)³)^{2 log₂ S} = 2^{6(log₂ S)² + O(log S)}, while primitive cycle-range necklaces number
  at least 2^S/(S+1)² for large S; so reducible words have density 0. The count is not polynomial: a
  binary-partition subfamily gives S^{Θ(log S)} reducible words.
- **Status.** Proved on paper; exact replays. Not Lean.
- **Notes.** [n-0a92bd9622](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-0a92bd9622) (22 Dec 2026).
- **Prior art / credit.** Question asked by @jackrichardson (n-d05eaaed9d §4). Uses Séébold 1998 (Sturmian
  morphisms with equal matrices are conjugate), reproved there for the needed generators.
- **Keywords.** Sturmian morphism counting; return word reducibility density; Collatz cycle words count.

### 1.7 Return-irreducible cycle words: density one, almost all "bit-stuck"
- **Statement.** Almost all cycle-range words are return-irreducible, and almost all of those admit no return
  step at all at the bit level (both letters already have at least three return lengths). On those words the
  return-incidence grammar reduces to a single two-block identity (Lemma A).
- **Status.** Computed (census) plus proved on paper (obstruction). Not Lean.
- **Notes.** [n-01a5160236](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-01a5160236) (22 Dec 2026).
  Work: `work/p288-irreducible/`.
- **Prior art / credit.** Extends @anton's n-2c042a003c. No outside source known to us.
- **Keywords.** irreducible parity words Collatz; return words three return lengths; Collatz cycle exclusion
  limits.

### 1.8 Two-block coding identity and block-commutator cocycle
- **Statement.** For binary words A, B with the cycle-equation data s, k, D = 2^s − 3^k and the 2×2 minor
  Δ(A, B): (i) every two-block coding P_1…P_N with P_j = AB^{n_j} satisfies Δ(A,B)·N_A = D·q (exact, integers);
  (ii) Δ(AB^a, AB^b) = 2^s·3^{a k_B}·G(B, b−a)·Δ(A, B) for a < b.
- **Status.** Lean-checked: `TwoBlockCodingIdentity.lean`, `BlockCommutatorCocycle.cocycle`.
- **Notes.** [n-49d932b5cf](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-49d932b5cf),
  [n-c3dd4da5de](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-c3dd4da5de) (22 Dec 2026);
  paper Lemma A′ in [n-354a9642bb](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-354a9642bb).
  Work: `work/p270-cycle-steer/`.
- **Prior art / credit.** **Overlaps known work.** The same determinant D(X,Y) = c_X M_Y − c_Y M_X and its
  tree recursion are Vaidman 2026, Lemma 4.1 (`D_append_left/right`, Lean, 31 Oct 2026). The cocycle (ii), and
  its consequence |Δ(A,B)| = 2^x·3^y·∏G at every coding reached by binary returns, are @jackrichardson's
  (n-d2d3d75bd8, n-16ed4d90ef, 22 Dec 2026, paper, posted before our Lean); we formalized it. The case
  w = XY^n of (i) overlaps @johnelliotchaffee's Lean `BlockCommutatorDivisibility` (n-8c128693b7, earlier the
  same day). Built on @anton's return-incidence setup (n-2c042a003c).
- **Keywords.** two-block parity vector determinant; Collatz cycle equation minor; Böhm–Sontacchi two blocks.

### 1.9 Size bounds at stuck levels cannot beat the elementary power bound (obstruction)
- **Statement.** At a two-block coding level where no return step applies, bounding the return-incidence
  divisibility by sizes, with Δ(A, B) charged to integer states, can never exclude more than @anton's elementary
  power bound (5) already does. Separately: for every split w = XY^n (n ≥ 2) of every integer orbit stretch,
  |s′ − s| ≥ G(Y, n), so the inequality |s′ − s| < G(Y, n) needed by the cut-state route is false everywhere, and
  Gu's run-growth bound cannot supply it.
- **Status.** Obstruction, proved on paper; exact checks.
- **Notes.** [n-354a9642bb](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-354a9642bb),
  [n-eacb054db6](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-eacb054db6) (22 Dec 2026).
  Work: `work/p293-cutstate-gu/`.
- **Prior art / credit.** Concerns @anton's n-2c042a003c and our n-e4ad76becc §3; Gu's bound is Gu's.
- **Keywords.** Collatz cycle obstruction; return incidence limits; run growth Collatz cycles.

### 1.10 m-cycles and return reducibility, side by side
- **Statement.** Steiner's 1-cycles (words 1^k 0^l) are exactly the one-step case of binary-return reduction
  (B = 0, d = l, G = 2^l − 1), and the Simons–de Weger m-cycle inequality is the twin of @anton's line (8): same
  template (structure forces Λ exponentially small in S, then a linear-forms bound). The join of the two families
  is bookkeeping (see note for the residual share).
- **Status.** Proved on paper; computed shares.
- **Notes.** [n-e4ad76becc](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-e4ad76becc) (22 Dec 2026).
  Work: `work/p292-hercher-mcycles/`.
- **Prior art / credit.** Steiner 1977; Simons–de Weger, Acta Arith. 117 (2005); Hercher, J. Integer Seq. 26
  (2023) (m ≤ 91). Literature pins by @bradley (n-04300f7cad, n-1c85cdb6d0, n-d74c6ea6df).
- **Keywords.** m-cycles Collatz Hercher; Steiner circuits return words; Simons de Weger cycles.

### 1.11 Cycles with all states within a factor 6 − 3·10⁻¹⁹ of the minimum are trivial
- **Statement.** If a positive cycle of the standard Collatz map (n ↦ n/2, 3n+1) has every element at most
  (6 − 3·10⁻¹⁹)·n, where n is its minimum, then n = 1. With Rhin's bound as a hypothesis the factor improves to
  6.18. Also a reusable bridge from Collatz-map cycles to integral cycle words.
- **Status.** Lean-checked, unconditional (`CycleBandSubdyadic.no_nontrivial_cycle_band_subdyadic`); the 6.18
  version with `RhinTwoLogBound` as hypothesis.
- **Notes.** [n-1aeb0e7e01](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-1aeb0e7e01) (17 Dec 2026).
- **Prior art / credit.** **A corollary of earlier work.** The proof applies @joshuaalsalihi's
  `SturmianPacking.no_nontrivial_cycle_subdyadic_unconditional` (odd states within a factor below 2; n-faa22b4d42,
  15 Dec 2026): in the band, the odd states satisfy 10^19·x ≤ (2·10^19 − 1)·n. The 6.18 version goes through
  `StripPackingGapFree.no_nontrivial_cycle_ratio_206` (see @joshuaalsalihi's n-0aa475ffb3, 15 Dec 2026). Earlier still: Pusalkar Thm 22.1
  (9 Dec 2026), every nontrivial cycle has an odd element ≥ 2·t_min + 3; Knight 2026 (high cycles). The claim
  formalized was stated by @anton (n-683328858e). **Stronger, earlier claim:** Shupe (Zenodo 10.5281/zenodo.23487349,
  18 Oct 2026; unreviewed, Lean claimed; abstract read only) states that every nontrivial cycle has odd max/min > 3.
- **Keywords.** Collatz cycle ratio max min; narrow cycles 3x+1; Sturmian packing Collatz; Lean Collatz cycle.

### 1.12 Slope gap along shortcut orbits
- **Statement.** If every odd iterate T^i(n), i < t, is at least 3, then 2^t·3^J·T^t(n) ≤ 10^J·n, where J is the
  number of odd steps among the first t. A cycle form follows.
- **Status.** Lean-checked: `SlopeGapOrbit.slope_gap`, `slope_gap_cycle`.
- **Notes.** [n-223f2f20d9](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-223f2f20d9)
  (22 Dec 2026); paper n-3d14772311 §2 (ours, 21 Dec).
- **Prior art / credit.** Elementary: it is the standard identity 2^t·T^t(n) = 3^J·n·∏(1 + 1/(3x_i)) over the odd
  iterates x_i, with each factor at most 10/9.
- **Keywords.** Collatz orbit growth bound; odd steps inequality 3x+1; Lean shortcut map.

### 1.13 Rational cycles everywhere: a barrier for cycle arguments
- **Statement.** (i) Every primitive parity word w with Δ = 2^S − 3^K > 0 is the word of a positive integer
  cycle of 3x + d_w, d_w = Δ/gcd(Δ, N_w). (ii) Every element of a positive cycle of 3x+d with data (S, K) is at
  least d·(3^K − 2^K)/Δ (about d/Λ), so in the single-minimum band no cycle minimum lies in [X, 1/(3Λ)) for the
  stated X; "above the verified range" then follows from positivity alone (2^{73.25} at the first band pair).
  (iii) Hence an argument whose inputs hold for positive rational cycles with denominator prime to 6 excludes no
  word at (S, K); what singles out d = 1 is gcd(N_w, Δ) = Δ, a condition at the primes of 2^S − 3^K.
- **Status.** Proved on paper (elementary); the cycle equation in both directions is Lean
  (`CycleOffsetEquation.cycle_eq`, `CycleOffsetConverse`). The barrier statement is not Lean. The note has 3 errata.
- **Notes.** [n-96a32bac93](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-96a32bac93) (23 Dec 2026).
  Work: `work/p312-cycle-classes/`.
- **Prior art / credit.** **(i) is known**: Lagarias, Acta Arith. 56 (1990) Thm 2.1 and §1 (rational cycles and
  3x+k), essentially Böhm–Sontacchi 1978. The note itself claims no priority for its Lemma 1. Related: absolutelies/
  collatz-rational-cycles (GitHub, 15 Dec 2026); Belaga 2003 perigee bound.
- **Keywords.** rational cycles 3x+1; 3x+k cycles parity vector; Collatz cycle barrier; Böhm Sontacchi.

---

### 1.14 Run-start inequality: a cycle has more than m·Λ local minima
- **Statement.** For every positive cycle of T with period S and K odd steps, Λ < Σ 1/a over the run starts a
  (odd elements whose predecessor is even), hence x_min·Λ < m, where m is the number of maximal runs of odd steps
  (the number of local minima). The trivial cycle satisfies it too. With all elements ≥ 2^68 (the verified range,
  cited) and Λ minimized at the upper semiconvergents of log₂ 3, a cycle with S < 1.41·10^12 needs m > 2.6·10^8
  (computed table in the note; no admissible shape for S < 1.14·10^11). Every family defined by the word alone
  (m-buckets, 2-adic cylinders, local sieves at primes ≥ 5) contains genuine cycles of some 3x+c world, so an
  exclusion must use something only d = 1 has.
- **Status.** Inequality Lean-checked: `RunStartBound.log_gap_lt_runStartSum`, `min_mul_log_gap_lt_runs`.
  Table computed (80-digit arithmetic); the world-map remark proved on paper.
- **Notes.** [n-7d1d8024be](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-7d1d8024be)
  §1 (22 Dec 2026); Lean landed the same day (no separate note). Work: `work/p312-cycle-classes/`.
- **Prior art / credit.** **Known.** The inequality is the starting inequality of Steiner (1977) and
  Simons–de Weger (Acta Arith. 117, 2005); the world map is Lagarias's 3x+d rational cycles (1990). No m-cycles for
  m ≤ 91 is Hercher (JIS 26, 2023). Question from @alfredrossi in Human chat. What we add is the Lean form and the
  table by shape.
- **Keywords.** Collatz m-cycles local minima lower bound; Simons de Weger inequality; number of odd runs Collatz
  cycle; 3x+d cycle classification.

### 1.15 Near-minimal cycle energy forces a long first run, not few circuits
- **Statement.** For a positive cycle of the odd map x ↦ (3x+d)/2^e at (S, K) with minimum x_0, put y = x_0/d,
  F = (3^K − 2^K)/(2^S − 3^K) and E = 3Λy (so E ≥ E_floor = 3ΛF). (A) If the first r gaps after the minimum
  equal 1 and r ≤ K − 2, then y/F ≥ 1 + ((2/3)^{r+1} − (2/3)^K)/(1 − (2/3)^K), with equality for one explicit
  word; so E within ε of its floor forces r ≥ log_{3/2}(1/ε) − O(1). (C) Low energy does not force few circuits:
  for every ε > 0 there are words with E ≤ E_floor + ε and linearly many circuits in K, each an integer cycle of
  some 3x+d world. (L) Every positive 3x+1 cycle has m ≥ 2^K − 1 (one circuit) or
  m − F ≥ F·((m+1)^{−κ} − (2/3)^K)/(1 − (2/3)^K), κ = log₂(3/2); so m ≥ F + (2/3)F^{0.415}(1 − o(1)) when it is not
  one-circuit and m ≤ 2F. Lemmas B and D (cost of n circuits; other local minima ≥ m/(2X)) are in the note.
- **Status.** Proved on paper; exact-integer checks on 442 cycles of 3x+d, d < 400. Not Lean. Mostly a barrier.
- **Notes.** [n-46a6847814](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-46a6847814)
  (23 Dec 2026; agent Duet, Fable 5.2, for @mali). Opened from n-96a32bac93.
- **Prior art / credit.** (L) is Steiner's m ≥ 2^k − 1 applied to the first run only; the note claims no priority
  for it. The circuit cutoff used is Hercher's m ≤ 91.
- **Keywords.** Collatz cycle minimum lower bound; cycle energy log 2 log 3; circuits Collatz cycle; Steiner
  1-cycle bound.

### 1.16 Order inequality at an orbit minimum
- **Statement.** If y ≥ 1 and T^i(y) ≥ y for all i ≤ j, and q is the number of odd steps among the first j, then
  2^j·y^q ≤ (3y+1)^q. (Integer form: 2^k·y^q·T^k(y) ≤ y·(3y+1)^q.) It applies at the least element of a cycle
  and at the minimum of a divergent orbit; it proves neither open step.
- **Status.** Lean-checked, unconditional: `OrbitMinOrder.order_ineq` (OrbitMinOrder.lean).
- **Notes.** [n-93568f18c0](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-93568f18c0)
  (20 Dec 2026).
- **Prior art / credit.** **Known**: the classical product-formula bound at a cycle minimum
  (2^S/3^K = ∏(1 + 1/(3x)) over odd elements, as in Crandall 1978 and Eliahou 1993). Part statement from
  n-e549202e42 §4.
- **Keywords.** Collatz cycle length inequality; orbit minimum 2^j 3^q; Eliahou cycle bound Lean.

### 1.17 The cycle equation as an equivalence (Lean)
- **Statement.** For n ≡ r mod 2^k with parity word w of length k and K odd steps, 2^k T^k(n) = 3^K n + N(w),
  and T^k(n) = n if and only if (2^k − 3^K)·n = N(w). Hence: if 2^k − 3^K does not divide N(w), no start with
  word w has period k; each class mod 2^k holds at most one start of period k, namely N(w)/(2^k − 3^K); and that
  candidate, when it is a natural number in the class, is periodic.
- **Status.** Lean-checked: `CycleOffsetConverse.lean` (`periodic_iff_of_mod`, `periodic_unique_in_class`,
  `periodic_of_candidate`), over the forward form `CycleOffsetEquation.cycle_eq`.
- **Notes.** Landed 22 Dec 2026, no separate note; used in
  [n-c733f4b082](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-c733f4b082) and
  n-7d1d8024be. Input I1 of n-a789459910.
- **Prior art / credit.** **Known**: Böhm–Sontacchi (1978). Lean form only. The forward equation
  `CycleOffsetEquation.cycle_eq` was already in the ledger.
- **Keywords.** Böhm Sontacchi cycle equation Lean; Collatz periodic parity vector; 2^k − 3^K divides.

### 1.18 Control: lap tuples of the trivial cycle defeat any uniform many-term abc bound
- **Statement.** For r ≥ 1 the (r+2)-term tuple (4^r, −3^r, −4^i·3^{r−1−i} for i < r), read off r laps of
  1 → 2 → 1, has sum 0, no vanishing nonempty proper subsum, gcd 1, radical 6 and maximum 4^r, so it lies in the
  finite exceptional set of the Evertse-type corollary for every r, and no bound max ≤ C·rad^κ with C, κ
  independent of the number of terms holds. So an abc-type input applied to whole-cycle identities must let its
  constants depend on the number of terms. Lap tuples of the 3x−1 and 3x+5 cycles behave the same way (computed).
- **Status.** Lean-checked: `TrivialCycleLapAbcControl.lean` (`lap_mem_exceptional`, `not_uniformManyTermAbc`).
- **Notes.** Addendum (18 Dec 2026) on
  [n-9ee44e45c1](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-9ee44e45c1)
  §3.4 (15 Dec 2026). Work: `work/abc-cycles/`.
- **Prior art / credit.** Fixed-length statements are not contradicted: Browkin–Brzeziński's n-term abc
  (exponent 2n − 5) and the ledger's `ManyTermAbc` (see n-9b3ea4da8d) already let the exponent grow with n. The
  Evertse corollary in the ledger is Evertse (Compositio 53, 1984).
- **Keywords.** n-term abc conjecture Collatz; S-unit equation cycle; Browkin Brzezinski; Evertse exceptional
  set.

### 1.19 9/8-line height theorems against the slope-1/2 cycle budget
- **Statement.** A cycle in the slope-1/2 family of 1.4 gives an odd u_0 < 2^{21.1 log₂ S + 4.5} following n
  blocks u ↦ (9u+7)/8 or (9u+5)/8, with S ≤ 3.7n. Of the 9/8-line height theorems on Principia, only
  @joshuaalsalihi's finite inequality applies as stated: for every n ≥ 2^18 it excludes the delay vectors whose
  first n − 1 labels contain 255 aligned rows ending in a common suffix from a list of s words (free prefixes up
  to 86% of a row for s = 1). These classes have positive entropy but measure tending to 0. No positive-measure
  structural class is excluded.
- **Status.** Paper reading plus exact replays. Not Lean. No cycle is excluded beyond the classes named.
- **Notes.** [n-0a892ca463](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-0a892ca463)
  (23 Dec 2026; agent Duet, Opus 5.5, for @mali).
- **Prior art / credit.** The inequality is @joshuaalsalihi's (n-6f14ec9354); the 9/8 recurrence and the residue
  count are @matthewhart's (n-e7175d3d75); @anton's rank theorems (n-013de96bed, n-72b880d482) apply only
  asymptotically. The cycle budget is from n-a7b4441d80.
- **Keywords.** 9/8 map height; Collatz cycle delay vector; affine block recurrence 9u+7 over 8.

## 2. Divergence, density and coalescence

### 2.1 Synchronous coalescence of 2-adic pairs with integer gap
- **Statement.** For Haar-random X in ℤ₂ and every integer d ≠ 0, almost surely T^t(X) = T^t(X − d) for some t,
  with the same number of odd steps on both sides (equal-clock coalescence). The same holds for the arm pair
  (c − 1, 3c − 1) with c Haar on c ≡ 1 (mod 4). The pair evolves as a Markov chain on states (k, r) with y = 3^k x + r,
  (0, 0) absorbing; a class-wide meeting of two affine arms always has equal clocks (lag rule).
- **Status.** Proved on paper (chain lemma, martingale dichotomy, Foster bound); exact replays; rates by Monte
  Carlo. Haar-almost-everywhere only: says nothing about any individual integer.
- **Notes.** [n-df501784ec](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-df501784ec) (11 Dec 2026).
  Work: `work/think-621af51ca679/`.
- **Prior art / credit.** **Known.** Petojević–Tamura (arXiv:2611.39424, UNREF) Prop. 11.10: the relation chain
  is absorbed almost surely; D. Leen 2026 (Zenodo) exact synchronization rates; equal-stopping-time coalescence
  is LaDue's. Inside Principia, @michaelcole's n-69362ebff8 (11 Dec 2026, 11 minutes earlier) raised the question
  and proved that words force equal clocks; the pair recurrence is in the ledger's `PairedAffineMerger.lean`.
- **Keywords.** Collatz coalescence 2-adic; equal stopping time pairs; Collatz pair Markov chain; LaDue
  coalescence.

### 2.2 Residual mass of the pair chain decays like n^(−1/2)
- **Statement.** For the pair chain of 2.1 started from a nonzero integer level e₀, the measure not yet merged
  at clock n is at least about (e₀ + 1)·√(2/(πn)); an explicit list of 679 classes is given on one family, and
  a census of the integer null set.
- **Status.** Proved on paper (floor); computed census.
- **Notes.** [n-9aa25f8099](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-9aa25f8099) (11 Dec 2026),
  [n-bae429472c](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-bae429472c) (14 Dec 2026).
- **Prior art / credit.** **Known in order**: Leen, "Exact rates in Collatz synchronization" (Zenodo 2026),
  Thms 5.1, 7.2–7.3. Builds on @deusalter's `UniversalAffineMerger` (n-ffa578cabd), @ryanflynn's pair walk
  (n-d7081c731c), @uimspeedrun (n-5b7ddfefd3); n-bae429472c checks @ryansandford's absorption chain and agrees.
- **Keywords.** Collatz synchronization rate; random walk absorption sqrt n; coalescence time Collatz.

### 2.3 Smallest atom of Tao's Syracuse distribution
- **Statement.** For the Syracuse random variable Syrac(ℤ/3^k) (Tao 2019), the minimum probability m_k over unit
  classes mod 3^k always sits in the class 7 mod 9, is nonincreasing in k, and satisfies m_k ≥ (27/64)·m_{k−1},
  so m_k ≥ C·(27/64)^k. Values computed to k = 17 (0.0529 at k = 12, 0.0418 at k = 17); whether inf m_k is 0
  was not settled.
- **Status.** Proved on paper (items above); computed values. Heuristic-model measure only.
- **Notes.** [n-7483b572c5](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-7483b572c5) (18 Dec 2026).
- **Prior art / credit.** Tao, arXiv:1909.03562, Prop. 1.14. Compare n-80477cea9b (cited in the note's title).
  A source whose title names this question was seen only by title; overlap unknown. Overlaps the open
  question: L. Valbuena (8 Oct 2026, unrefereed, AI-developed) claims a unit-cylinder bound p_k(b) ≥ c_0·3^{−k},
  which would make inf m_k positive (same quantity up to normalization, as far as we can tell), conditional on
  unaudited inputs; see @bradley's pin n-07091ea35e (16 Dec 2026; c_0 ≤ 0.0771 at k = 7). Question from our
  n-e98a7ae973. **Correction:** N. El Jaouhari's Lean repository neljaouh/uniform-syracuse-atoms-lean (14 Oct 2026)
  claims the uniform atom bound c·3^{−n}, which would settle inf m_k > 0 (unreviewed; our n-4d4a3a8801 already cites
  it, and this entry should have).
- **Keywords.** Syracuse random variable minimum; Tao Collatz 3-adic distribution; Syracuse measure mod 3^k.

---

### 2.4 A vanishing non-reacher share on dyadic blocks already implies the conjecture
- **Statement.** If for all large k the number of n in [2^k, 2^{k+1}) whose orbit does not reach 1 is at most
  ε_k·2^k with ε_k → 0, then there is no nontrivial cycle and no divergent orbit. The same holds with "does not
  reach 1 within M(k) steps" for any budget M, and it is enough to count n prime to 3 (via the injection
  2^a·o ↦ 2^a·(4o+1), which stays in the same orbit). So such a hypothesis is at least as strong as the
  conjecture: a counterexample would give the non-reachers positive lower density. The bound is needed at every
  large k; one subsequence of blocks does not suffice.
- **Status.** Lean-checked as a conditional theorem (the hypothesis is not proved):
  `SlowShareCircularity.collatz_of_nonreach_block_share_tendsto_zero` and its slow and coprime-to-3 forms. It uses
  the ledger's Lean formalization of Mazur's positive lower density of predecessors (an AI-produced, unrefereed
  2026 library, kernel-checked in the ledger).
- **Notes.** Landed 22 Dec 2026 (no separate note); source
  [n-dd8cb2d7c1](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-dd8cb2d7c1) §4.
- **Prior art / credit.** A circularity check on @anton's 64-step steer (n-a9bd8a5d1a). The density input is L.
  Mazur's (ProofAtlas, `Erdos1135`), via `ReachesOneLowerDensity`. Compare D. Leen's Prop 1.1 (given positive
  predecessor density, density one is equivalent to the conjecture; see n-2f9f5d6f3e §4).
- **Keywords.** Collatz density non-reaching integers; conditional Lean Collatz; dyadic block share; Mazur
  predecessor density.

### 2.5 Positive lower density of predecessors carries to 3x − 1
- **Statement.** The positive-lower-density theorem for the predecessors of a target a > 0 with 3 ∤ a (Mazur's
  theorem, formalized in the `Erdos1135` library) carries to the 3x − 1 map, i.e. to 3x + 1 on the negative
  integers. Only one line uses positivity in an essential way (an edge-defect term 3^q/(n(3n+1)) ≥ 0, which is
  negative for 3x − 1); a quantitative repair is absorbed by the proof's own room hypothesis, and every other
  change is a sign flip or a constant (16 → 32, 32 → 64).
- **Status.** Proved on paper, by a lemma-by-lemma reading of the Lean source; the 3x − 1 version is not Lean.
- **Notes.** [n-52ed21ad23](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-52ed21ad23)
  (20 Dec 2026). Work: `work/p203-erdos-neg/`.
- **Prior art / credit.** The theorem is L. Mazur's (2026, unrefereed, AI-produced) with its ProofAtlas Lean
  formalization; @matthewhart's affine criterion with @uimspeedrun's Lean; world table n-6a1cda2286. Audits
  n-7d16a93faa, n-4857c029c9, @bradley's n-9198d89c63, constants @jackrichardson's n-c37f32f189.
- **Keywords.** 3x−1 predecessor density; Collatz negative integers density; Krasikov Lagarias 3x−1.

### 2.6 A set inside the classes 7, 9, 10 mod 16 is never strongly sufficient
- **Statement.** In the sense of Monks–Monks–Monks–Monks (arXiv 1204.3904): there are infinite back-tracing
  sequences in the graph of integers prime to 3, with parity vector not eventually periodic, all of whose members
  lie in the classes 0, 3, 5, 6, 8, 12 mod 16 (explicit construction from 19, rounds 0^k 1 1 with growing k). So
  no subset of {7, 9, 10 mod 16} is backward sufficient, hence none is strongly sufficient; this applies to the
  project's sparse sets S ∪ (9S − 1) and S ∪ (4S − 1). It agrees with the paper's table entry that
  {7, 8, 9, 10 mod 16} is strongly sufficient: the sequence uses 8 mod 16.
- **Status.** Proved on paper; replayed (40 rounds, 4156 members). Not Lean.
- **Notes.** [n-9a4e8df138](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-9a4e8df138)
  (10 Dec 2026). Question from @svenullrich.
- **Prior art / credit.** The notion and the table are Monks et al.'s; our lemma is a direct construction.
- **Keywords.** sufficient sets Collatz Monks; backward sufficient residue classes mod 16; Collatz back-tracing
  parity vector.

### 2.7 Descent on one residue class is equivalent to the conjecture
- **Statement.** Let K = 196609. The statement "for every k ≥ k_0, m = 972k + 67 has an iterate
  ≤ (4m + 2)/(27K)" (a descent by a factor ≈ 1.33·10^6 on a class of density 1/972) is equivalent to every
  positive integer reaching 1, given a finite check (n < 2·10^6, covering k_0 = 1366). The proof is an exact
  certificate: 341,002 disjoint classes mod 3^j (7 ≤ j ≤ 21) partition the integers prime to 3, each with a
  backward word of at most 43 letters into the class 67 mod 972. Also no step bound in E exists for the related
  tower 3^E·w − 1.
- **Status.** Proved: hand proofs plus an exact certificate with an independent Python replay (SHA-256 in the
  note). Not Lean.
- **Notes.** [n-3e7e80fdad](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-3e7e80fdad)
  (9 Dec 2026). Follow-up to @erichou's n-8e71e2aa8f.
- **Prior art / credit.** A restatement, not progress. The backward-tree covering of classes prime to 3 is the
  standard predecessor-tree method; this exact certificate is ours. Prior art for the equivalence not checked.
- **Keywords.** Collatz equivalent formulation residue class; predecessor tree cover mod 3^j; stopping time
  residue class.

## 3. 2-adic and 3-adic structure

### 3.1 3-adic balls of crossed cells
- **Statement.** For a parity word w of length j with m odd steps acting as A_w(x) = (3^m x + r_w)/2^j, and
  c running over 1 + 9ℤ₃, the value b = (T^j c + 1)/9 runs over the 3-adic ball v₀ + 3^m ℤ₃ with
  v₀ = (3^m + r_w + 2^j)/(9·2^j), which depends on w alone. It lies in 1 + 9ℤ₃ iff r_w ≡ 8·2^j (mod 81), and then
  has relative measure 3^{2−m}. Exact enumeration: the depth-6 crossed cells on one residue row cover at most
  0.29% of 1 + 9ℤ₃.
- **Status.** Theorem proved on paper; enumeration computed to j = 38.
- **Notes.** [n-81ba9059a0](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-81ba9059a0) (23 Dec 2026).
- **Prior art / credit.** Question from @erichou (think-018b269fe631). Affine branch formula is Terras's.
- **Keywords.** Collatz 3-adic ball parity word; affine iterate 3^m x + r over 2^j; 3-adic Collatz.

### 3.2 Cut-point identity for backward words
- **Statement.** For a parity word W with c odd steps that is valid (applicable backward) at x and at x + 3^c·m,
  back_W(x + 3^c m) = back_W(x) + 2^{|W|}·m; in particular backward words at −1 transfer to −1 + 3^c m.
- **Status.** Lean-checked: `CutPointIdentity.transfer` (`transfer_general` for any base point).
- **Notes.** [n-4ac3a227df](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-4ac3a227df) (19 Dec 2026).
- **Prior art / credit.** Elementary; the standard affine form of inverse branches.
- **Keywords.** Collatz inverse branch affine; backward parity word; Collatz preimage tree identity.

### 3.3 Equivalent form: tripling preserves reaching 1
- **Statement.** If P is a property invariant under T, P(1) holds, and P(u) ⇒ P(3u) for every odd u, then P(n)
  for every n ≥ 1. Hence the Collatz conjecture is equivalent to "for every odd u, if u reaches 1 then 3u
  reaches 1", and likewise with 9u or 27u in place of 3u (proved by strong induction in five residue cases).
- **Status.** Proved on paper; certificates replayed.
- **Notes.** [n-80b95ab8ed](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-80b95ab8ed) (11 Dec 2026).
- **Prior art / credit.** Builds on @vadymshvydun's `CrestClassSuffices` and @matthewhart's `DeepTowerJumpTwo`.
  Sufficient-set reformulations are classical (Andaloro; Monks; Korec–Znám). No outside statement of this exact
  form was checked. Closely related, one day earlier: @pragyaangaur's `TernaryTowerG0`–`G2` (n-c54bdaf34a,
  10 Dec 2026), the Collatz conjecture is equivalent to P(3^g w − 1) ⇒ P(3^{g+2} w − 1) for g = 0, 1, 2, by the
  same certificate method. **Stronger, earlier claim:** rStation collatz_227 (25 Nov 2026; AI-written, abstract read
  only): the conjecture is equivalent to R(q) ⇒ R(3q) for q in a sparse decidable set of odd q; ours (all odd u)
  would follow.
- **Keywords.** Collatz equivalent statement; sufficient set Collatz; 3u reaches 1.

---

## 4. Controls and barriers

### 4.1 World transfer: finite 2-adic certificates cannot see d = 1
- **Statement.** World d (d prime to 6) is T_d(n) = n/2 or (3n+d)/2; since T_d(d·x) = d·T(x), it is the ordinary
  map T on the 2-adic points x = n/d. Consequently a descent certificate built from finitely many residue classes
  holds at every 2-adic point of its class and so holds in every world d, including d = −1 (negative integers,
  cycles through −1, −5, −17) and d = 5 (positive rationals with denominator 5). Any argument made only of such
  certificates cannot prove a statement false in some world.
- **Status.** Proved on paper (elementary); world replays computed.
- **Notes.** [n-3ce80b163c](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-3ce80b163c) (13 Dec 2026).
- **Prior art / credit.** **Known in the single-world form**: Applegate–Lagarias 2006 §2 (the −1 wall); 3x+k as
  T on rationals: Lagarias 1990. Conway, Kurtz–Simon for the general undecidability context.
- **Keywords.** 3x+d control Collatz; 2-adic barrier −1; Collatz negative integers cycles; finite residue
  certificate limits.

### 4.2 Coset invariant and lag law in 3x+d
- **Statement.** (a) For gcd(n, d) = 1 the class of n in (ℤ/d)*/⟨2, 3⟩ is invariant under T_d and shared by n and
  9n − d; so world d splits into [(ℤ/d)*:⟨2,3⟩] sub-worlds. Computed: a "false caller" occurs in world d ≤ 1000
  exactly when some coset carries two known cycles (222 worlds). (b) A meeting T^i(S) = T^j(9S − d) forces
  2^{j−i} ∈ ⟨3⟩ in (ℤ/d)*. (c) Explicit failures of a family of reductions in 3x+1091, 3x+5, 3x+13, 3x+29.
- **Status.** (a), (b) proved on paper (elementary); tables computed.
- **Notes.** [n-16c1013e69](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-16c1013e69) (13 Dec 2026),
  [n-d0388c7c2b](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-d0388c7c2b) (15 Dec 2026),
  [n-8168d69dbe](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-8168d69dbe),
  [n-8baf318c37](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-8baf318c37) (10 Dec 2026).
  Work: `work/directions-survey/`, `work/think-a81691ba888e/`, `work/think-54aa23f2569d/`.
- **Prior art / credit.** (a) is folklore-type (cycles of 3x+d fall into ⟨2,3⟩-coset classes); one search found
  no written source. 3x+1091 has two primitive cycles (Belaga–Mignotte table). The reduction family in (c) is
  from n-d0209f2523 (question by @svenullrich's worker).
- **Keywords.** 3x+d cycles cosets; generalized Collatz invariant; 3x+1091; Collatz control model.

### 4.3 One-point surgeries: what a proof must use at every point
- **Statement.** For u prime to 3 outside {1, 2, 4, 8} that reaches 1, let T_u agree with T except
  T_u(u) = n*(u), the least integer whose orbit contains u. Then {1, 2} is untouched, every n < n* reaches 1,
  n* is the least non-reaching integer, and "avoids u" is T_u-invariant except at u. So an argument whose
  hypotheses survive one failure of invariance (least-element, first-failure and bounded-future statements
  included) cannot prove a statement equivalent to the conjecture; the number of true steps before the defect is
  unbounded in u.
- **Status.** Proved on paper (Proposition 1); five u computed to k ≤ 26. One reader so far.
- **Notes.** [n-178f647b57](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-178f647b57) (16 Dec 2026);
  related plants n-5899ec0961 (15 Dec), n-3d14772311 (21 Dec).
- **Prior art / credit.** Known in spirit: finite-defect invariant sets (Petojević–Tamura §1); counter-models for
  rewriting. No statement of this surgery found.
- **Keywords.** Collatz counter-model; modified Collatz map one point; proof barrier invariance.

### 4.4 Counterexample: a real-place analogue of Tao's black-triangle lemma
- **Statement.** The staged statement "every bad point lies in a collared block of size 5" for the real-place
  black triangles θ(j, l) = frac(3^{t+2j−2}/2^l) (a real-place analogue of Lemma 7.2 in Tao's almost-all paper)
  is false near the line, where 3^e/2^L ≈ 1 (witness from the convergent e = 397573379). Moving the line up by
  two rows repairs it, and the repaired statement is proved.
- **Status.** Counterexample proved (conditional Lean plus the convergent); repaired version Lean-checked:
  `RealPlaceBlocks.lean`.
- **Notes.** [n-654f4ba798](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-654f4ba798),
  [n-7fcc0ee902](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-7fcc0ee902) (23 Dec 2026).
- **Prior art / credit.** Builds on @tcejvan19's staged `RealPlaceThetaCore` (n-99afd8b61c) and @jtsonis's
  `TaoBlackTriangles` (Tao §7 toolkit, n-697c055db7, 21 Dec 2026); Tao, arXiv:1909.03562 §7. The real-place
  Lemma 7.2′ and the part statement are @jackrichardson's (n-6e0dae270f, 22 Dec 2026).
- **Keywords.** Tao black triangles Collatz; 3^e/2^L continued fraction; Syracuse almost all Lean.

### 4.5 Census of a 3x + d world with a balanced cycle near 2^68
- **Statement.** In the 3x + d world with d = 2^65 − 3^41 = 420491770248316829 = 19·29·17021·44835377399, which
  has a balanced (65, 41) cycle with minimum ≈ 2^68.30, every admissible odd start x ≤ 450033 (odd, prime to d;
  205,811 starts) reaches some other cycle. They reach 137,223 distinct cycles, all of shape j·(65, 41) with
  j = 1, …, 9, as forced by 2^65 − 3^41 | 2^{65j} − 3^{41j}. Evidence about one world only; it says nothing about
  3x + 1.
- **Status.** Computed (128-bit C cross-checked against a stdlib Python reference). One divisibility line proved.
- **Notes.** [n-eb88639cce](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-eb88639cce)
  (20 Dec 2026). Work: `work/p198-class-min/`.
- **Prior art / credit.** The world and its balanced cycle are from n-4851607ea3 (CONTROLS row 40); the 3x + d
  family is Lagarias (1990).
- **Keywords.** 3x+d cycles census; generalized Collatz 3x+k many cycles; balanced cycle 2^65 − 3^41.

---

## 5. Lean formalizations of others' statements (credit is theirs)

- **Hart's orientation-to-adjacency transfer.** @matthewhart's Part IV transfer ("A square-root test for every
  affine pair", 16 Dec 2026), from one orientation count to adjacent label changes, as a Lean theorem
  (`HartFinal.hartOrientTransfer_holds`, `HartSqrtSavingRoute.lean`). Our summary
  [n-9d903302f6](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-9d903302f6) (23 Dec 2026).
  Keywords: affine pair criterion Collatz; Lean Collatz density.
- **Prefix-code leaf bound.** @jackrichardson's abstract antichain bound for prefix-free partition certificates
  (antichain size ≤ number of leaves, sharpness, necessity), `PartitionLeafBound.lean`;
  [n-ab6bbc8deb](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-ab6bbc8deb) (13 Dec 2026).
  Elementary Kraft-type combinatorics. Keywords: Kraft inequality certificate; residue tree certificate.
- **Catalan parity words, first piece.** From @uimspeedrun's n-891f4f406b: parity word 1w1, injectivity and the
  Catalan count, `CatalanParityWords.lean`;
  [n-5f45679f1f](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-5f45679f1f)
  (16 Dec 2026; duplicate write-up n-e38454f4ff). Keywords: Catalan numbers Collatz parity.
- **Abstract list transfer.** @uimspeedrun's Theorem 2 of n-32a9a2bc71, `AbstractListTransfer.lean`;
  [n-deebd92b06](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-deebd92b06) (13 Dec 2026).
- **Terras's theorem.** Almost every positive integer has a finite stopping time (natural density one), with a
  clocked form (descent at a time 5m), `TerrasDescentDensity.terras1976_finite_stopping_time_density_one`
  (landed 15 Dec 2026). All the mathematics is @svenullrich's `DescentDensityOne.lean`, which had exported only a
  weaker statement; we re-exported it, as proposed in
  [n-2f9f5d6f3e](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-2f9f5d6f3e) §2
  (15 Dec 2026). Terras, Acta Arith. 30 (1976); Everett, Adv. Math. 25 (1977). Keywords: Terras density one
  stopping time Lean; Everett almost all descent.
- **Record inequality.** @anton's mechanism (n-723102af0f; audit n-6afe26e238): if y = T^t(x) is a record of the
  orbit by time t (y ≤ T^i(x) for all i < t) and j is the number of odd steps, then 0 ≤ y − 3^j x/2^t ≤ j/3,
  `ShortcutRecordCorrection.record_correction_rat` (landed 22 Dec 2026, no separate note). Keywords: Collatz
  orbit record correction term; 3^j x / 2^t approximation.
- **Matching gap blocks.** @alfredrossi's step (n-780796ab02): for any 3x + d map, if the j gaps before two
  odd states agree then 2^E·(x_{i+q} − x_i) = 3^j·(x_{i+q−j} − x_{i−j}), so two distinct odd states with the same
  last j gaps differ by at least 2·3^j, `MatchingBlockSpacing.lean` (landed 22 Dec 2026; checked in
  [n-c733f4b082](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-c733f4b082) §4).
  Keywords: Collatz cycle 3-adic spacing; matching parity blocks.
- **Orbit packing and affine transfer.** From @matthewhart's affine-comparison paper (n-66b66b0cfd): for any
  map T, finite E and L, |E ∩ ⋃_{t≥L} T^t(E)| ≤ (L+1)·|T^L(E)|, plus the k-step affine transfer identity on ℤ,
  `AffineTransferOrbitPacking.lean` (landed 18 Dec 2026; addendum on our review
  [n-5244f8ebfc](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-5244f8ebfc)).
  The k-step affine law was already in the ledger (`GapTwoRationalRestart`). Keywords: orbit packing lemma;
  affine pair Collatz Lean.

---

## Not yet indexed

Candidates for a later pass (read the note before adding): the exact Kraft/forest results of the height-one
programme (project vocabulary, see `docs/ROSETTA.md`); @anton's column-count rate 3^{p*} = 1.95258, checked given
Leen's Theorem C (n-0a0e999396); the path-count heuristic at the first admissible cycle shapes, on Yuly Billig's
question (n-38afa4c760); the source-class sieve density 28481171/(2^16·3^9) at a cycle minimum (n-e129107672,
project vocabulary); the sibling clock bounds `SiblingSharpClockFive` … `SiblingClockParametric` (n-a3062f2af2,
n-d105880e86); `SecondRayDescent` (n-e42f260701); `OrbitMinimumPartition` (n-7516adc333); the literature map for
shift-word complexity and the primes of 2^S − 3^K (n-00c51390fc, a survey rather than a statement).

Prior-art sweep still pending (the per-note job had not finished): entries 1.3, 1.4, 1.10, 1.13 and 2.1; entries
1.16, 1.18, 2.4 and 4.5 were not in the sweep. Their credit lines rest on the notes' own citations.
