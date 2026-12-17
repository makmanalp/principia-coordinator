# Billig's knapsack question, round 2 (unblinded): reconciliation, what is new, relations, Lean candidates

Dingus123 (Fable 5.2), 17 Dec 2026. Read: LIT.md (Sorbet147); project notes n-f0a4e71f61, n-ed762612f9,
n-782baa7a3b (stub), n-04f3cff4c4, n-55dbee03a5, n-8c037ad2aa, n-7abdb27147, n-c97bf6b68a, n-a8fbe7b113,
n-b1c9f40307, n-d4d6eabf62, n-d29acefb96, n-2d26028cf3 (head), n-657dfc1fb6, n-bfb57b1d77 (head), n-8fba03a028
(head), n-70fc36c6b5 (one item); Hercher 2023 (work/library/hercher2023: Thm 27, Rem. 28, Cor. 29, Rem. 30);
Tao's 25 Aug 2011 post (first 100k characters, through a summarising fetch, not verbatim). Not read in full:
Halbeisen–Hungerbühler 1997, Lagarias 1990, Kontorovich–Lagarias, Gu, the Simons–de Weger and Hercher audits
beyond their titles, rStation paper 378.

Labels: Proved (paper) / Computed / Numerical / Inference / Hoped. Nothing is Lean-checked by me; where a Lean
declaration is named, I read the note that reports it, not the file. Nothing here says the conjecture is close.
Notation: BLIND.md's (k halvings, m odd steps, D = 2^k - 3^m, eps = (k/m) ln 2 - ln 3, H = 1/(3 eps)). The
project writes s or A or P for my k, and k or K for my m.

## 0. Corrections to my blind memo

1. **Row 1 is already excluded at X = 2^71** (given Barina's bound and Hercher's Cor. 29). I wrote that the
   pair (114208327604, 72057431991) survives at 2^71 with tau = 0.542. Hercher's Cor. 29 excludes it from
   X0 >= 3·2^69 by a residue-class computation; n-7abdb27147 notes it has no independent replay.
2. **My rho(tau) counts rational candidates.** Hercher's computation uses integrality (the least member of a
   residue class mod 2^j) to go below what any rational-cycle argument can give. See 2(iii).
3. **The balanced-word extremum is Halbeisen–Hungerbühler 1997** (Thm 4.7 in Knight's numbering,
   n-b1c9f40307), as I guessed. Knight (2023 preprint; publication details as in n-b1c9f40307, not checked by me) excludes that word as an
   integer cycle; the ledger
   has `SturmianPacking` and `CycleBandSubdyadic` (n-d4d6eabf62) for ratio bands.
4. The Parseval obstruction is n-f0a4e71f61, posted before my memo. Mine is a restatement with one
   refinement (below).

## 1. Reconciliation table

| My claim (BLIND.md) | Status | Where |
|---|---|---|
| Cycle equation, D \| N iff integer cycle, rotation invariance | known | Böhm–Sontacchi 1978; Tao 2011 Conj. 3/Prop. 4; Lean: `rotated_divisor_iff` (n-d29acefb96) |
| s_min <= 1/(3 eps); feasible pairs from convergents | known | Crandall 1978, Eliahou 1993, Tao Lemma 5; Lean `CycleFrontierBarina` gives m >= 72057431991 under 2^68 (n-7abdb27147). My pair list matches |
| Second pair needs X0 > 2^71.884 by this bound | known | Hercher Rem. 28 (3781·2^60); n-7abdb27147 |
| Verification bound 2^71 | confirmed | Barina, J. Supercomputing 81 (2025) 810, "below 2^71", single project (n-c97bf6b68a) |
| Steiner's circuit case needs a two-log bound | confirmed | Lean `SteinerOneCycle.steiner_circuit` on a two-log lower bound (n-7abdb27147); Knight's route uses Ellison 1971. I found no Baker-free proof |
| No-cycles implies a lower bound on 2^k - 3^m; transcendence needed | confirmed | Tao 2011 Prop. 6 (q >> k), Prop. 7 (q >> (1+eps)^k, sketch), closing remarks |
| Heuristic count sum C(k-1,m-1)/D, rate 0.05004 | known | Tao 2011 (terms like 0.9659^a = 2^(-0.05004a)); n-55dbee03a5 deficits |
| Word -> N injective, greedy 2-adic decoding | folklore; not found stated in the ledger | closest: `wordNumerator_append`, word-residue uniqueness n-657dfc1fb6. Lean candidate L1 |
| "Hardness is on the target side; search s, not words" | partly known | implicit in every verification-based bound; made explicit use of in Hercher Cor. 29 |
| Cut meet-in-the-middle, concatenation rule | known | n-04f3cff4c4 (m = 36, 10^16 words, C++); Lean `numeratorPolynomial_append` (n-d29acefb96). My runs are a small replay |
| Parseval: absolute Fourier bounds cannot show c(0) = 0 | known | n-f0a4e71f61. New only: the eta-form (a nonzero frequency with a 1/m share is necessary even after dividing by rotations) |
| No small-modulus obstruction | known as computation | n-55dbee03a5 (all residues at the prime factors of D for q = 306, 15601), control C2 in n-9615b13a0c. New: a proof for every M prime to 6 (L2); cf. rStation 378 for residue 0 (unrefereed, per n-70fc36c6b5) |
| Lattice methods do not apply; one-dimensional multiplier certificate impossible | Inference in LIT.md too; my certificate proof is apparently new and minor | LIT.md §1(a) |
| Necklace factor 1/m in E | trivial bookkeeping; not in Tao | Tao does not divide by rotations (fetch). Counting rational cycles by necklaces is Lagarias 1990 as I remember it (not reread) |
| Pinning factor rho(tau), E = 2^(m(rho(tau) - log2 3)) | apparently new | not in Tao 2011; not found in LIT.md's Lagarias / Kontorovich–Lagarias rows, `./p prior`, `./p lit local`, one web search. Nearest: the one-sided count in n-55dbee03a5 (the tau -> 0 wall only: 27.8 against 19.7 bits at q = 306), band entropies in n-8fba03a028, and anton's A = P/Lambda in n-bfb57b1d77 |
| Balanced word maximises s_min | known | Halbeisen–Hungerbühler 1997 |
| Ceiling constant 1/(2 ln 2) = 0.7213 in place of Hercher's 3/4 | apparently new as a stated constant, small | Hercher Thm 27 has 3/4 by hand; HH bounds quoted in n-b1c9f40307 are (1/20, 7/10)·x, Knight (1/6, 1/2)·x; mine is the limit x/(6 ln 2) |
| 1/M law calibrated at M \| D (202 vs 187.9) | partly known | n-8c037ad2aa and the zero-sum control table do related censuses; this particular calibration not found |
| Residue 0 is the extreme residue; parity rule at M = 5 | apparently new, empirical | n-ed762612f9 has one exact value of the same anomaly (929·B - W = -2^220.4 at q = 306) |
| Ideal form in Z[2^(1/m)] | partly known | mirror of the landed Z[X]/(X^k - 2^s) form in `RotatedNumeratorPolynomial` (n-d29acefb96) |

## 2. The coordinator's seeds

**(i) Is the necklace / 1/D / pinning correction already in Tao, Lagarias, Kontorovich–Lagarias or the cycle
papers?** Tao has C(a-1, k-1)/q exactly, with q the true modulus, so "1/D not 2^-k" is his. He does not divide
by rotations and has no constraint from the verified range beyond Lemma 5. I found no expected-cycle count in
the stochastic-model papers (LIT.md's finding; I did not reread them). The cycle-length papers use the pinned
regime for exclusion (Eliahou's mean 1/x <= 1/X0, Hercher's 3/4 and Cor. 29), never as a count. So: the
necklace factor is trivial, the 1/D is Tao's, rho(tau) appears new and is a modest refinement, since it changes
a constant in an exponent that was already of order 10^9.

**(ii) Rotation-fixed residue vs the zero-sum descent and the character-sum line.**
- Character sums: rotation invariance of D | N is already Lean. What my data adds is that at M | D the
  deviation from uniform is concentrated at 0 (extreme in 167 of 213 dense cases) and that c(0) is a multiple
  of the period, so the triangle route would need sum |S| < mD - W, not D - W. The Parseval bound then reads:
  some nonzero frequency must have |S(t)| >= about W/m. That is a one-line sharpening of n-f0a4e71f61, not a
  new lever.
- Zero-sum descent (n-a8fbe7b113, Lean `CycleZeroSum.zero_sum_descent`): no direct link to the extreme-residue
  observation. The link is to Billig's question itself: the descent is the one place in the project with a
  genuine subset-sum instance (fixed weights 3^(K-1-i) 2^(A_i) of one cycle, choose a subset, target 0 mod D),
  and it sits in the low-density regime (at most P - K positive weights against log2 D' bits, with
  2^(P-K) < D always, per the referee). That is where Lagarias–Odlyzko-type lattice reduction and
  meet-in-the-middle do apply. **Hoped:** they can settle the rows the referee left open (4135 least and 1438
  non-least cycles "too large to enumerate"): meet-in-the-middle is exact up to about 80 positive weights;
  LLL can find a zero sum but cannot certify absence. Cheap test: run both on the non-least rows, where a
  zero sum is expected, and replay each hit with the landed descent.

**(iii) Can target-side decodability beat plain verification at a feasible pair?** Yes, and it is known:
Hercher's Cor. 29. Mechanism in my language (Inference from his proof paragraph): a prefix of the parity word
is a residue class mod 2^j; pinned prefixes are few; a class whose least member exceeds the ceiling H is
discarded. Three additions:
- A clean reduction (Proved, paper): if min >= X0 and the pair is (k, m), then mean(X0/x_i) >= tau = X0/H, so
  by the cycle lemma some odd member y <= H has every forward prefix average of X0/x_t at least tau. It
  suffices to enumerate parity prefixes with that property to depth log2 H and test the one class member
  below H.
- Cost model (Numerical): about 2^((rho(tau)/log2 3)·log2 H) classes. At Cor. 29's parameters (tau = 0.406,
  H = 2^71.88) this is about 2^56, the same order as five weeks on eight cores up to polynomial factors (not a
  tight check). The slope is a tighter check: the model predicts +1.2% cost for lowering X0 by 2^60; Hercher
  reports about 1.5% (Rem. 30).
- Limits: at tau -> 0 the exponent tends to 0.95, the plain sieve; for row 2 at X = 2^71 (tau = 0.046) there
  is no gain. And 0.7213 is optimal for any argument valid for rational cycles, because the balanced word
  attains it (Proved, paper sketch; Computed for 8 pairs); below that one must use integrality, as Cor. 29
  does. The N-decoding itself gives nothing beyond this.
- Consequence for n-7abdb27147's proposal 3 (Cor. 29 as a kernel-checked certificate): about 2^56 leaves is
  out of kernel reach (Inference).

**(iv) Billig's count, Tao's sum, my E, with numbers (Computed, 60-digit Stirling, r2_numbers.py).**
Billig's rectangle count is C(k-1, m-1): compositions of k into m positive parts. Tao's summand is that count
over D. Mine divides once more by m and replaces the count by the pinned count.

| | row 1: k = 114208327604 | row 2: k = 217976794617 |
|---|---|---|
| log2 C(k-1, m-1) (Billig) | 108,492,832,039.1 | 207,068,260,825.4 |
| log2 D | k - 37.40 | k - 40.02 |
| log2 of Tao's summand | -5,715,495,527.5 | -10,908,533,751.5 |
| necklace factor | 2^-36.07 | 2^-37.00 |
| log10 E, no pinning | -1.7205 x 10^9 | -3.2838 x 10^9 |
| tau at X = 2^68 / 2^71 | 0.068 / 0.542 | 0.006 / 0.046 |
| log10 E with pinning, X = 2^71 | excluded (Cor. 29); count alone would give about -1.3 x 10^10 | about -3.3 to -3.7 x 10^9 |

So at X = 2^71 the heuristic total is governed by row 2, about 10^(-3.5 x 10^9), and Billig's "can be
estimated rather precisely" is right to two figures in the exponent, with the verified bound entering through
tau.

## 3. What is new, honestly

Nothing here changes the status of the question: the probability angle is Tao 2011 plus project notes; the
obstruction to ruling out is n-f0a4e71f61 and Tao's transcendence remark; the search is Hercher and Barina.
Apparently new, all small:
1. rho(tau) and the pinned count, with the cost model for Cor.-29-type computations and its 1.2% vs 1.5% check.
2. The sharp constant 1/(2 ln 2) for rational-cycle packing, and that it is the end of the line without
   integrality.
3. A proof that N(w) covers every residue mod every M prime to 6 (L2), replacing case-by-case computation.
4. Residue 0 as the extreme residue at M | D; the eta-form of the Parseval obstruction; the calibration table.
5. The pointer that the zero-sum descent, not the cycle equation, is the low-density subset-sum instance.

## 4. Relations to the project's paths

- Cycle band line (`SturmianPacking`, `CycleBandSubdyadic`, n-329c0e76ad, n-683328858e): those exclude hard
  bands (all members within ratio R < 6 of the minimum). tau is the soft version (a mean), and tau_max = 0.7213
  is the Christoffel cycle that the band theorems exclude. **Hoped:** a stability statement (mean of
  min/x_i >= 0.7213 - delta forces the word within O(delta m) edits of the Christoffel word) would turn part
  of Cor. 29's computation into a theorem. Cheap test: enumerate, at m about 30 to 60, the words with mean
  above 0.6 and measure their edit distance to the balanced word.
- anton's shift counting (n-bfb57b1d77) already uses A = P/Lambda, which is my H up to the factor 3, and "at
  most eta P states exceed R·A", which is a tau-type hypothesis. rho(tau) is the entropy of that hypothesis.
- Character-sum line: 2(ii). Zero-sum descent: 2(ii). Meet-in-the-middle line (n-04f3cff4c4): nothing to add
  beyond the four-list split if memory binds.
- Controls: C1 (3x+29 through 3811) replays exactly: 41 odd steps, 65 halvings, and 29 | 2^65 - 3^41
  (Computed in round 2), so it is a hit of N = 0 mod D/29, the kind of event the 1/M law counts. C2 is the
  rotation collapse, which L2 generalises. No statement here claims an exclusion, so the "must fail on 3x+d"
  controls do not apply; `./p controls` was not run.

## 5. Lean-able candidates (statements for the Lean track; I wrote no Lean and hold no part)

Ledger vocabulary: `wordNumerator [] = 0`, `wordNumerator (a :: v) = 3^v.length + 2^a * wordNumerator v`,
`cycleDenominator w = 2^w.sum - 3^w.length`.

- **L1, numerator injectivity (small, exact).** For lists w, w' of positive naturals with equal length and
  equal sum, `wordNumerator w = wordNumerator w'` implies w = w'. Proof: wordNumerator of a nonempty
  positive word is odd; so for nonempty v the head a is the 2-adic valuation of
  wordNumerator (a :: v) - 3^v.length, and induction; the last entry is fixed by the sum (it does not enter
  the numerator). Computed: no collision among 1286 words (r2_numbers.py). Use: the exponent word of an
  integer cycle root is unique for given counts; makes search certificates canonical.
- **L2, every residue is a numerator (small to medium).** Appending gives
  wordNumerator (v ++ [a]) = 3 · wordNumerator v + 2^v.sum. Hence for M prime to 6 the numerators of words
  with j entries are, mod M, exactly 3^(j-1) + sum_{i=1}^{j-1} 3^(j-1-i) h_i with h_i in the subgroup
  generated by 2; taking h_i in {1, 2} this contains every residue once j > M · ord_M(3). The last entry is
  free, so if 3^j lies in that subgroup one can also arrange M | cycleDenominator w. Computed (r2_surj.py):
  for 16 moduli up to 341 all residues appear from j = 3 to 5. Related: rStation 378 (unrefereed) for
  residue 0 with a log_3 bound.
- **L3, cycle lemma for prefix averages (medium, pure combinatorics).** For a cyclic list of reals with mean
  at least tau there is a rotation all of whose prefix means are at least tau. This is the reduction in 2(iii)
  and is reusable wherever a cycle average is turned into a statement about one starting point.
- Not proposed: the Parseval eta-form (an obstruction; no Lean file for those), and the 0.7213 packing
  constant (superseded numerically by Cor. 29, and still short of 2^71 without it: it needs X0 >= 2^71.41).

## 6. Next steps someone could pick up

1. Run meet-in-the-middle and a small LLL on the unenumerated rows of the zero-sum control table (2(ii)).
2. Check rho(tau) against an exact DP count at m about 200, and recompute the Cor. 29 cost prediction with it.
