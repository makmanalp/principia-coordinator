# Lit scout: recent outside Collatz write-ups (WORKER Dope, 2026-12-09)

None of these claims a proof, and none contains a mechanism that gets past our 2-adic/3-adic barrier.
Three of them independently restate that barrier, and two contain small reusable ideas. All are self-published and unreviewed; Lean claims are from the authors' audit listings, not rebuilt.

## 1. Collatz Geometry, Parity, and Descent — **Ilakkuvaselvi Manoharan** (8 Dec 2026)
https://sci-layer.vercel.app/articles/collatz-geometry-parity-and-descent (31-page consolidation; the
substance is in the companion "Backward Collatz Fractal and the Problem of Descent" v4, source at
github.com/ilakkmanoharan/SciLayer, `content/articles/backward-collatz-fractal-descent/`).

**Claim.** (a) *Geometric rank criterion*: an everywhere-defined integer rank that eventually decreases
from every n > 1 implies convergence. The author
says this is equivalent to the conjecture (hitting time is such a rank): framing only.
(b) *Growing-precision certificates*: for a parity prefix of length k with S^k(x) = (Ax+C)/2^k and
A = 3^a < 2^k, the class mod 2^(k+e) descends iff its least member b > 1 satisfies
b > C/(2^k − A). Every actual descent has such a certificate at some precision (take the modulus above n).
Universal descent is equivalent to "no infinite surviving branch has bounded least representatives".
(c) Obstructions: a fixed modulus M cannot decide legality of arbitrarily deep inverse words
(x = 1 + c·3^r and y = 1 + c·3^(r+1) agree mod M, yet B = (4m−1)/3 is legal r times on x and r+1 times
on y); no fixed descent window (2^r − 1); and no fixed window for the least representative to grow
(n = 2^(2m) − 1 is the representative at every depth 2m..3m).
Lean 4.33.1 + Mathlib, standard axioms only: `classCertificateIff`, `precisionComplete`,
`boundedSurvivor`, `plateauSurvives`.

**Relatedness: high.** This is our certificate setting without the reduction to Q(B). Their (c) is our
barrier seen from two sides: the plateau family is the points tracking −1, and the 3-power example is the
3-adic twin of "deep slices m ≡ −1 mod 2^(A+2) have no finite predecessor cover". Their certificates
are complete but non-uniform: one per class, with unbounded precision, so they do not handle infinite
families any better than ours.

**Plausibility.** Correct and elementary (Terras 1976 stopping-time classes plus exact thresholds).
Nothing new mathematically; the value is the clean Lean statements.

**Testable idea.** State our deep-slice obstruction in their form: is "Step on S" equivalent to
unboundedness of least representatives along surviving branches of our certificate tree? If so, the
weighted rank only needs to beat a bound that grows with the representative (their §9 leaves exactly
this open), i.e. certificate depth indexed by log m, not a finite cover.

## 2. From Collatz Parity Fractals to a Lean-Verified 15-Block Minimum — **Ilakkuvaselvi Manoharan** (7 Dec 2026)
https://ilakk-manoharan.vercel.app/projects/lemmapilot/collatz-conjecture#parity-fractal-first-descent
(Lean: github.com/ilakkmanoharan/LemmaPilot, `activity/collatz-four-blocks`).

**Claim.** For the block family W = {11110, 11101, 11011, 10111} (each 32·T^5(x) = 81x + C), Lean
verifies that 53,348,784,896,091 is the least start whose first 15 aligned blocks lie in W (1,024
subtree certificates, 64 modules). An m-block word fixes the start mod 32^m and the
endpoint mod 81^m, and sorting words by start or by terminal residue gives the same order; at most
4X^(2/5) starts ≤ X stay in W forever; for a block repeated m times with D = 3^s − 2^p > 0,
2^(mp) divides Dx + C, so 2^(mp) ≤ Dx + C.

**Relatedness: medium-high.** The repeated-block divisibility is a quantitative "tracking cost": 110
repeated gives D = 1, C = 5, so a positive n can follow the −5 cycle for m periods only if n + 5 ≥ 2^(3m).
The order-preserving pairing of start mod 32^m with endpoint mod 81^m is a concrete, monotone structure
on Z_2 × Z_3.

**Plausibility.** The finite theorem is credible and narrow; the all-depth bound is open.

**Testable ideas.** (i) Put the tracking-cost inequality into the weighted rank: depth of tracking −1,
−5, −17 is at most log2(Dn + C)/p, which is uniform in n and could replace per-slice covers for A ≥ 5.
(ii) Check whether our Step map on S has an analogous order isomorphism between 2-adic input
cylinders and 3-adic terminal residues; if so the minimum search prunes monotonically as theirs does.

## 3. Collatz class explorer — authors not named ("Our Collatz Research", ResearchGate notes Collatz I–XI)
https://collatz-explorer.oakenhake21.chatgpt.site/

**What it offers.** An interactive, colour-coded status map of odd classes r mod 2^(L+1) with proof records. Methods: strict descent, forced extra
halvings, and "smaller-origin meetings", e.g. T^6(n) = T^12(m) with m < n for n = 47 + 64t, solved by
a divisibility condition mod 243 that splits t mod 81. Reported coverage: 97.65% of odd n > 1 by the
selected rules; of 772 unresolved classes (to precision 2^128), 751 gained sub-progressions and none
closed.

**Relatedness: medium.** Meetings are confluence certificates, the same kind of link as our
P(B) <-> P(9B−1), and they split on powers of 3 as well as 2. The "none closed" result is independent
empirical evidence for our barrier.

**Plausibility.** Honest bookkeeping (coverage is not convergence); no machine checking stated.

**Testable idea.** Try asymmetric-length meetings (6 vs 12 steps) as an extra certificate type on S;
cheap to enumerate.

## 4. The Collatz Parity Fractal and the First-Descent Barrier — **Ilakkuvaselvi Manoharan** (8 Dec 2026)
https://sci-layer.vercel.app/articles/collatz-fractal-energy-first-descent

An energy (log n) restatement of item 1 with scans to 10^6 and depth 24 (286,581 of 2^24 classes
survive). No Lean. **Relatedness: medium, redundant with item 1.** Correct; the density part is Terras.
No separate idea.

## 5. "Exact Precession in a Chaotic Ratchet" — **Darren Pettis** (@tauepsilon69, X article, 2 Dec 2026)
https://x.com/tauepsilon69/status/2128217719711703179

**Claim.** T on Z_2 is conjugate to the Bernoulli shift; log2 n obeys an exact cocycle with rotation
log2 3; drift −0.2075 bit/step; never-descending parity words have share ≤ 2^(−0.05J).
The author marks "no positive integer in the measure-zero exceptional set" as open.

**Relatedness: low.** **Plausibility:** the proved parts are Bernstein–Lagarias, Terras and Weyl
restated; the open step is the whole conjecture. An earlier paper in the same series is titled "Proof of
the Collatz Conjecture", so treat the series with caution. No testable part.

## Access notes
- x.com returned HTTP 402 to direct fetch; I read the article text through the public fxtwitter mirror
  API (first ~9 KB of 20 KB: abstract and §§1–4; §§5–7 not read).
- Item 1's PDF could not be text-extracted here (no PDF tools); I used the GitHub manuscripts, so the
  "four-point parity-count target" section and the K^(8/9) proof were not read.
- Explorer: about, proof-records (first 100 KB of ~940 KB) and meeting-search pages read; the
  interactive map itself and the ResearchGate notes were not.
