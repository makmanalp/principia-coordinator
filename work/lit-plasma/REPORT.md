# Plasma AI release: ingest and cross-check (Sorbet335, 23 Dec 2026)

Source: github.com/plasma-ai/collatz (commit 356812b). Read as data; nothing run. Their statements are paraphrased;
"proved" below means their paper says so. **No proof of theirs was checked.** Verdicts are a first-pass reading
of statements, not a review.

## 1. Local copy and index
- Sparse shallow clone: `log/lit_cache/repos/plasma-ai-collatz/repo` (345 MB, gitignored). Put there, not under
  work/library, because library only ignores pdf/text.
- Library: `work/library/plasma2026-limit-laws/` (PDF from LFS, text, summary). `--only library` not rebuilt (nightly does).
- Index source `github`, hand-written into `log/lit_cache/ghdocs/plasma-ai/collatz/` (741 files, 9 MB): README,
  docs, paper/README, lean/README, frontiers, leads, standing, 28 hub `_index.md` (depth <= 3), all 57 paper TeX
  parts (each theorem prefixed "[Plasma AI Theorem N]"), and 636 ledger claims (open, tier >= 1, or L14157+).
  **Left out:** 6,854 ledger claims (tier 0, older than L14157) and almost all of the ~26.5k wiki markdown files,
  including 14.8k `_index.md`. Seed line added to work/lit/ghdocs-seeds.txt. `./p lit index --build --only github` done.
- **Caveat:** on their next push, `ghdocs.sync` will replace the hand-picked set with its default 80-file / 3 MB
  selection (and the git tree answer is truncated). If we want to keep it, ghdocs needs a per-repo skip/override
  (e.g. `queue()` leaving a manifest marked manual). Not changed.

## 2. Why ghpoll missed it
No query fault found. `collatz pushed:>=2026-12-22` returns it now. Our last poll was 17:52 UTC today (a day-by-day
backfill from 1 Nov, 611 repos, not listed); the repo's first stars are 20:41 UTC and the release push 20:53 UTC.
Inference: it was private until about 20:40 (GitHub does not expose the visibility change date reliably; its
events list shows earlier pushes and a PublicEvent dated at creation, which argues the other way, but the backfill
should then have found it). The next nightly run will pick it up. No fix needed for this case. Small general gap:
a repo made public **without** a new push keeps an old `pushed_at` and falls outside the window; an occasional
`--backfill` would cover it. A Twitter/X source is a separate question.

## 3. Cross-check (theirs vs ours)

### (a) W (19)/(9) Lean line and rStation 355
| theirs | ours | verdict |
|---|---|---|
| Thm 18.13 + Cor 18.14: x and y = 3^d x + I (d = O(sqrt log X), x in a class mod 3^l allowed): P(exactly one reaches 1) ~ 2 rho(1-rho) P, P = erf(L_{d,I} sqrt(gamma/log2 X)), gamma = 1 - log2(3)/2 | rStation 355 C1358 (n-858456e4b2, n-95c6ebbed3): x = 81t+2 vs 9x+2, count ~ sqrt(2d/pi) H(2,2) rho(1-rho) Y/sqrt(log Y) | **STRONGER** (contains it). Constants agree on my leading-order expansion with H(2,2) = L_{2,2} >= 2 (their gamma = our d/2). They cite C1358 by name and say their product law holds for all labels. |
| Thm 12.1 (coupling with a fair walk, restart uniform given stopped prefix; failure O_A(r^-A)) and Thm A(1) | W (19) (n-858456e4b2): E B_n(i) - E B_l(J), J a sum of rounded Gaussians, error (log M)^{1-A} | **RELATED**, possibly stronger for invariant marks: error is a power of the level, not of its log. Stopping level is random (not a deterministic l in [M,2M]), uniform start on [1,X], not W's X_n(i) family. |
| Lemma 10.6 (one-step averaging): norm of 2mu_w - mu_{w-1} - mu_{w+theta-1} <<_A w^-A | W (9) iterated, expectation form | **RELATED** (same smoothing mechanism, binomial one step). Not conditional on D_m, so it does not by itself give W (9) in the conditional L1 form that is our one hypothesis. Worth a specialist look: it may replace (9) for the uses that only need expectations (IteratedSmoothing uses only expectation form). |
| none found | GaussianFloorAtom, RoundedGaussianLaw, ConditionalSmoothing, IndependentFloorSum, TsumCalendarAtoms | elementary lemmas; no counterpart among their theorem environments (Lean or paper). |
| Thm 18.10 (expected departures from a tie L_{d,I}; they call it Leen's h for integer states) | H(h,c) capacity | RELATED; check Leen credit. |

### (b) work/results/RESULTS.md
| ours | theirs | verdict |
|---|---|---|
| 2.1 synchronous coalescence of pairs with integer gap (Haar a.e.) | Thm C | **STRONGER** (rate 1/sqrt m, erf limit, for integers in blocks) |
| 2.2 residual mass >= about (e0+1) sqrt(2/(pi n)) | Thm C, 18.10, 18.13 | **STRONGER** (two-sided and asymptotic erf(L/sqrt n), L >= 1, d) |
| 2.4 vanishing non-reacher share on dyadic blocks implies the conjecture | Cor 10.13 (conjecture iff liminf cumulative density of misses = 0), Thm B(2) | **STRONGER** (equivalence, weaker hypothesis); theirs is paper-only, ours Lean conditional |
| 2.3 smallest atom of Syracuse mod 3^k | Thm J is the two *largest* classes | complementary; no smallest-atom statement found |
| 2.5 predecessor density carries to 3x-1 | Thm B(1) | RELATED (positives, 3x+1 only) |
| 1.1 factor complexity of cycle words >= min(S, gamma(L-mu)-1) | Thm G(2), 49.4-49.7 | RELATED (asymptotic, all non-repeating segments; no explicit slope seen) |
| 1.3 Beatty/Christoffel-type words; 1.5-1.7 return reducibility | Thm H, 53.6-53.11; 49.7(a) no tail Sturmian | RELATED; different word families (Farey-neighbour concatenations) |
| 1.11 band 6 - eps cycles trivial (Lean) | Lemma 53.12 narrow rational cycles (odd sites within factor 2); they credit rStation paper 22 Thms 9, 11 for excluding narrow positive integer cycles | **SAME** content up to the band bookkeeping; add rStation 22 (lyapunov_weaver, cassian_mahler, fourier_wren) to our credit line after reading it |
| 4.x controls, 3.x structure, 1.2/1.8-1.10/1.12-1.19 | no match found by keyword | not compared closely |

### (c) anton's Hexagon drafts (statements.tsv)
| draft item | theirs | verdict |
|---|---|---|
| F4 density-one merging, F5 two-sided c/sqrt H pair survival | Thm C, 18.13 | **SAME (F4) / STRONGER (F5: asymptotic constant)**; flag before anton circulates F |
| F3 simultaneous mergers of several affine pairs | several-tracks theorem (n^{k(k-1)/4} limit) | RELATED |
| F1, F2 explicit residue class / log-length merging | none found | RELATED at most |
| B (denominators) | 53.9 (critical products q >= 2^{sqrt n}), 53.11 moments of gcd | RELATED, not the same hypotheses |
| C positive bridges | Thm E, ballot continuations | RELATED |
| D blocks before a repeat | Thm G(2)-(3), rising blocks | RELATED |
| G affine rank, H Hankel | Thm 1.14, 1.15 (linear independence); Hankel determinants only in natural-boundary section | RELATED / not found |
| A return words, E companions, I, J | none found (I/J: Thm I is a different barrier) | not found |

### (d) Tao 2022
| theirs | Tao | verdict |
|---|---|---|
| Thm A(2): landing law on finite sets converges in TV (natural density) | stabilisation of first-passage location (Prop. 1.11, logarithmic) | STRONGER in form (natural density, a limit) |
| Thm 1.17: entrance into [1,R] rate, TV ~ D(h) two-sided | Prop. 1.11 | STRONGER / RELATED (different sampling) |
| Thm A(3), 1.9: landing time CLT and local law | first passage time | STRONGER |
| Thm J: two largest Syrac(Z/3^n) classes with limits | Syracuse random variable, Prop. 1.14 (equidistribution) | new information, not a strengthening of 1.14 |

## 4. Lean directory (grep only; not built)
- 1,754 `.lean` files, about 691k lines; 1,707 under `Collatz/`, about 34,200 theorem/lemma declarations.
- With comments and strings stripped: **0** sorry, axiom, native_decide, ofReduceBool, implemented_by, unsafe,
  opaque in `Collatz/`. (The hits elsewhere are their audit code and its negative self-tests.) They ship an axiom audit.
- `Collatz/Paper/` (22 files) is **statements only**: `def ... : Prop`, 0 theorems; names such as
  Arrival.ExactDateLaw, Residues.TwoLargestClasses are not referenced by any proof. So the 800-page paper's
  headline theorems are not Lean-proved.
- Ledger (7,490 claims): tier 2 (Lean + fidelity audit) 2: L315 (conjecture iff G0, G1, G2 kills) and L715
  (positive density in log time); tier 1: 67; the rest tier 0. L526, L527, L528 (the three kills) are **open**.
  About 500 tier 0/1 claims also carry a Lean name.

## 5. The announced claims
- "One counterexample implies almost every n has a counterexample power": intro remark (uses Thm D(3) and
  Cor 10.13). It is a zero-one statement about visiting 1; it gives no information on whether a counterexample exists.
- They do not claim the conjecture is close; README and abstract say it is open.

## Queries
| query | source | hits | kind |
|---|---|---|---|
| plasma-ai collatz knowledge graph | lit local | no prior copy of the repo | novelty |
| permanent disagreement probability erf coalescence 2rho(1-rho) | lit local --source github | Cor 18.14, L14401 first | verification of index |
| collatz pushed:>=2026-12-22 | GitHub repo search | includes plasma-ai/collatz | poll check |
