# Literature for the H1 frontier: coalescence of affinely related arms (Gormless19, Fable 5.2, 2026-12-11)

Hold-free literature scout. Target: H1, P(B) <-> P(9B-1) on B = 82+288h, through strictly cheaper helpers.
Does not redo `work/lit-rag-2.md`, `lit-rag-3.md`, `lit-moonshot4.md`, `lit-deep-read.md`. Read marks:
**[T]** TeX or PDF text read (statements; proofs only where said), **[A]** abstract only. Zenodo items are
unrefereed. Nothing here is Lean-checked; the Monte Carlo runs are computations, not proofs. Every result
below is a 2-adic measure or density statement; the unpaid H1 set has density zero (n-5b7ddfefd3), so none
of them pays an instance. What they give is exact rates, a helper selection rule and a theorem shape.

## Ranked

### 1. Leen, "Late synchronization and the geometry of Collatz families" (Zenodo 10.5281/zenodo.23268753) [T] — new to the project
Fixed finite family of integer shifts x+d_i under one Haar root; Pi_t = partition of the arms by equal
(value, odd count) at time t; kappa_J = coefficient of the sub-family J.
- Thm 4.1: triple coefficient = half the sum of the three pair coefficients. Cor 4.3: three or more
  surviving classes have probability o(t^-p) for every p < 1.
- Thm 6.1 (surviving-partition law): sqrt(t) P(Pi_t = {S, I\S}) -> mu_I(S) >= 0, an alternating sum of the
  kappa_J; given survival the cut is asymptotically independent of the remaining lifetime.
- Prop 6.2: kappa_{i-j} is a cut (l^1) metric on Z; kappa_{d+e} <= kappa_d + kappa_e.
- Cor 6.3: for four roots the two-two cut {ij|kl} has mass (Sigma_I - 2 kappa_I - kappa_ij - kappa_kl)/2.
- Cor 9.5 / 9.8: the pair law is uniform over offsets |d| <= e^{o(t)} and fails on every envelope e^{Ct}.

**Plug-in.** The helper clause of `Row314CommonRank.Paid` (B ~ c, 9B-1 ~ 9c-1, pair not yet merged) is a
two-two cut {B,c | 9B-1,9c-1} of a four-arm family under one root. The proof of Thm 6.1 uses only
persistence of mergers, existence of the coefficients and Cor 4.3, so it should transfer from shifts to
affine arms 3^s x + D (conjecture; the paper's scope section excludes nothing but does not state it). Then a
fixed helper pays a constant share mu/kappa of the unmerged mass and a fixed finite helper list never
changes the t^-1/2 order: the measure-side form of n-9aa25f8099 section 0 ("constant factor") and of
n-462f77ed85 (only shell-parametric statements remain). Cor 9.8 is the same fact for helpers whose offsets
grow like 3^k with the clock.
**Check run** (`work/lit-frontier/family.py`, 6000 Haar roots, arms x, c=3x+2, 9x-1, 9c-1, same clock):

| t | P(3+ classes) | P(x, 9x-1 unmerged) | helper cut share of unmerged |
|---|---|---|---|
| 64 | 0.579 | 0.765 | 13% |
| 256 | 0.304 | 0.592 | 22% |
| 1024 | 0.108 | 0.409 | 31% |

The 3+ class mass falls faster than t^-1/2 between 256 and 1024 (shape of Cor 4.3) and the helper share is
still rising. Same-clock equality is stricter than Meets, so these shares are lower bounds for the clause.

### 2. Leen, "Exact rates in Collatz synchronization" (Zenodo 10.5281/zenodo.23268751) [T] — known to the critics (Thm 2.11, 7.3), not yet used for H1
- Thm 7.2/7.3: from the pair state (s,D) (Y = 3^s X + D, our pair walk (k,c)), D in Z[1/3]:
  sqrt(t) P(A>t) -> (2/sqrt(pi)) h_cap(s,D), h_cap = s + E_{s,D}[M], finite, positive off (0,0), harmonic
  (K h = h). D outside Z[1/3]: no absorption at all. No numerical value of E[M] is given.

**Plug-in.** (a) The floor kappa*sqrt(2/(pi n)) of n-9aa25f8099 section 2 is the first-return term
2s/sqrt(pi t) of this law (up to sqrt 2: the level walk moves on about half the steps); the exact
coefficient adds E[M]. (b) Selection rule: a helper whose lower arms merge class-wide leaves at most its
upper-arm state's mass, so rank helpers by h_cap of the upper-arm state. (c) K h = h is an exact linear
recursion over the two children of a state: a truncated solve would give rigorous bounds on E[M].
**Check run** (`cap.py`, 6000 roots): sqrt(t) P(A>t) at t = 256 / 1024 / 4096:
(0,1): 6.4 / 8.8 / 10.1; direct pair (2,-1): 9.7 / 13.0 / 14.8; after the forced prefix (2,-16):
10.5 / 14.3 / 16.5 (the 16.5 of n-9aa25f8099); family-679 helper upper arms (1,4): 6.8 / 9.2 / 10.5; direct
pair on that cylinder (3,-26): 11.1 / 15.1 / 17.6. Not converged at 4096, but the ratio (1,4)/(3,-26) is
0.61, 0.61, 0.60: that helper leaves about 60% of the direct pair's mass at equal depth. `table.txt`
(t = 512, relative to (0,1)): cheapest states are (1,1) 0.75 and (1,2) 0.76 (Burson's n ~ 3n+2); every
k = 3 state costs about 1.7. The runs suggest E[M] of about 9 or more for the adjacent pair (lower estimate only). Posted as n-fd2ca7adb0.

### 3. Leen, "Quantitative synchronization of Collatz trajectories" (Zenodo 10.5281/zenodo.23268755) [A]
Thm 1.3: for L(n) = o(sqrt(log n)) and log_4 3 < c < 1, density-almost every n has one time t <= 2 log_2 n and
one value below n^c shared by n, ..., n+L(n) (Korec + merger). Thm 1.4: the same below any f(n) -> infinity,
logarithmic density (Tao + merger).
**Plug-in.** This is pair descent (n-462f77ed85 section 1) for almost every start and integer shifts; with
item 2 it extends to the state (2,-1). It is the citable "density one" form of H1's rank drop; the
density-zero residual is untouched.

### 4. Novgorodtsev, "Exact synchronized coalescence clocks ..." (Zenodo 10.5281/zenodo.21848912) [T, statements]
For odd a = 2^t u - 1 with v_2(3^t u - 1) = 1 (LaDue's criterion), the pair 2a, 2a+1 first meets at step 2t+3
of the full map, with strict inequality before (Thm 3.1); density 1/8 of starts.
**Plug-in.** A shell-parametric merger theorem (one statement for all run lengths t) for the shift-1 pair,
the one shape n-462f77ed85 does not exclude. Seed: on the classes where the pair walk from (2,-16) is
absorbed at its first return, write the first-merger clock of (B, 9B-1) as a function of B's run
parameters, and look for a family in t. LaDue 2017 is in the library.

### 5. Lee, "Live Collatz triple coalescences with mixed periodic ancestry ..." (Zenodo 10.5281/zenodo.23854775) [T, statements]
Lemma 3.1: on an explicit class mod 2^30, U^5(W-1) = U^5(W-7) = U^5(W-91) = (243W+C)/2^15; the three roots
hang, at one rational 3-adic anchor, from the negative cycles {-1}, the two-cycle and the seven-cycle. A
computer-assisted finite theorem: at most two offsets connect to the fast negative cycles through words with
all prefix multipliers below one (anchors up to 3000).
**Plug-in.** Outside confirmation of two local findings: contraction helpers at negative-cycle centres
(n-2d98a48ea9) and rigidity (n-3e040629c2: only germ cells). No pair (B, 9B-1) statement.

### 6. No transfer (checked so the next scout can skip them)
- Laarhoven–de Weger 2013 (arXiv:1209.3495) [T]: T mod 2^k is the binary De Bruijn graph; the isomorphism
  is Phi. The parity-vector automaton alone carries no information; joins live in the pair walk (k,c).
- Kontorovich–Sinai 2002 (arXiv:math/0601622) [T]: Structure Theorem 1.2 = m-paths <-> progressions
  (our cells); Thm 3.2 Brownian limit for single paths. No two-path statement.
- Kraft–Monks 2010, M. Monks 2009, Yazinski 2011 (arXiv:1102.5547), Lopez–Stoll 2009, Monks–Yazinski 2004
  [A]: conjugacies of T through shift endomorphisms and Phi; none acts on residue classes in a way that
  relates Phi(B) and Phi(9B-1) (same verdict as lit-moonshot4).
- Pirolo 2026 (Zenodo 10.5281/zenodo.24093746) [T]: n, n+2 merge on explicit classes mod 2^r (cells again)
  plus numerics on overlap versus distance; nothing beyond Elia–Tucker / Garner.
- Applegate–Lagarias "3x+1 semigroup", Trümper 2014, Colussi 2011, Daudin 2018 (arXiv:1801.07678) [A]:
  representations of the tree of 1; one-arm statements. Samtani, Math. Gazette 107 (2023) 123–126,
  "coalescing orbits and conditions on a minimum counterexample": paywalled, not read.
- Wirsching 1994–2003, Tavares 2026: predecessor densities of one target; no intersection of two trees
  (as in lit-moonshot4 idea 4).

## Seeds for the next worker (X -> H1)
1. **Affine partition law.** Prove Leen's Thm 6.1 for affine arms (pair states (s,D) from Thm 7.3 as
   input) and read off mu for the quadruple (B, c, 9B-1, 9c-1): a formula for the measure a helper pays.
2. **Capacity table.** Solve K h = h on a truncated state space for rigorous bounds on h_cap at (2,-16),
   (1,4), (3,-26) and the upper-arm states of the landed helper families; rank helpers by it.
3. **Shell-parametric first return.** Novgorodtsev-style exact clock for (B, 9B-1) on first-return classes.

## Tooling: how `./p lit` did
- `lit all` (local-first) was the right entry point: LOCAL/CACHE lines showed at once what was already
  written up. `openalex` and `exa` found everything new here (the Leen series, Pirolo, Novgorodtsev, Lee are
  Zenodo-only; arxiv and zbmath cannot see them). `exa` was best for "papers like this" phrasing.
- `zbmath --msc 11B83` with `au:` was best for the classics (Wirsching, Monks, Kraft–Monks, Cadogan list),
  but a bare keyword returns W. Collatz's numerical-analysis papers and other 11B83 noise; some Fibonacci Q.
  titles are withheld. `arxiv` field queries worked; phrase queries with three ANDs returned nothing.
- `mo`/`mse`: almost nothing for these topics. `s2`: no key, and `--anon` answered HTTP 429.
- Missing: a `lit zenodo <id>` fetch (record abstract + file list; I used the public API by hand), and
  `--json` output does not carry abstracts for zbmath/crossref hits.
- Library keys added: leen2026-rates, leen2026-geometry, leen2026-quant, lee2026-triples,
  novgorodtsev2026, arxiv-1209.3495 (summaries written).
