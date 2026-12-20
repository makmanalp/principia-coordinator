# Dingus148 blind sketch: can a Collatz counterexample become an impossibly efficient object?

Written before reading any project note, route doc or the Leen x Hart thread (only PRIMER section 1 and
CONTROLS rows 1, 16, 40). Labels: Reading / Paper / Computed / Hoped / Obstruction. Nothing here is Lean-checked.
Nothing here brings either open step (noNontrivialCycle, noDivergentOrbit) closer to proved.

## 0. The source argument (Reading; claimed, unreviewed)

OpenAI, "The Tate conjecture for divisors in positive characteristic", 19 Dec 2026 edition, openai/math
(preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex, section 1.3
"Sketch of the proof", Definitions 2.3-2.5, Theorem "Rank tests and simultaneous approximation", Lemma "Obstruction to
exchange"). Read as text, not checked. Its shape, in three load-bearing parts:

- (R) Resource from the counterexample. A Frobenius-fixed class outside the span of divisors gives Brauer classes b_t of
  order about l^t. Labels are x in Z/m_t, and "x = j iff (x - j) b_t = 0". A nonzero twist kills ALL sections of one of
  two opposite-charge bundles on a thickened pair of curves, so a square matrix T(x, j) cut from a cohomology
  differential has rank fraction >= 1 - t^-10 for j = x and <= 1 - delta for j != x (delta fixed). Tensor powers
  (r ~ t^2 factors on disjoint data, PIR-style lines in a finite plane) push the wrong guesses to total weight
  l^t (1-delta)^r -> 0. What is amplified: a constant rank-fraction gap of an equality test on a label group of
  exponential size.
- (C) Compression from a tame fibre. A pencil joins the surface to a Hermitian surface, where Br[l^t] = 0. There the
  gluing matrices are direct sums of polynomially many small blocks ("templates"), and interpolation plus Zariski
  closure carries this back up to errors of small rank fraction ("simultaneous approximation").
- (L) Generic lower bound. Letters that admit simultaneous approximation cannot carry such a rank test, because the
  test would give an approximate exchange of two registers by a bounded product of block and local operators, and
  the exchange operator has no block approximation (via Strassen's asymptotic spectrum). Labels carry t log l bits,
  a template address O(log t) bits.

So the counterexample supplies distinguishing power, the family supplies cheapness, and the contradiction is
"cheap letters cannot distinguish". The lower bound never sees the geometry.

## 1. Dictionary for Collatz and three constructions

Worlds T_d(n) = n/2 or (3n+d)/2. For a parity word w of length k with n ones: 2^k x_k = 3^n x_0 + d P(w),
D = 2^k - 3^n, cycle point x = d P(w)/D.

### A. Literal transport: the class beta_w = P(w)/D in Q/Z (Paper + Computed)

World d has the cycle with word w iff d beta_w = 0, i.e. ord(beta_w) divides d (Paper, two lines: the 2-adic
point with parity word w^infinity in world d is d P/D). So the worlds are exactly the "labels" of the source
argument, and beta_w is the obstruction class, with the test d = 0 iff d beta_w = 0 carried by the 2x2 letters
[[1,0],[0,2]], [[3,d],[0,2]] over Z/D (the product along w minus 3^n has rank 0 or 1).

Obstruction (paper), polarity: in the source the counterexample is a NONZERO class of unbounded order and the truth is
"all classes vanish". Here a 3x+1 cycle is the event ord(beta_w) = 1, and the truth is "every nontrivial class is
nonzero" (computed: nearly all have full order D). A counterexample hands over no resource, so the grammar
"counterexample => equality test on a big label group => contradiction with (L)" has nothing to amplify. The three
control worlds sit exactly where the dictionary says: 3x+5 cycles are words of order 5, 3x-1 cycles are order-1 words
with D < 0, W+ is the balanced word in the world d = ord(beta_w) = D.
Not excluded: an argument in which the truth-side nonvanishing is the conclusion of a different lower bound (see C).

### B. Right polarity: invariant functions and twisted Koopman operators (Paper + Computed)

A counterexample gives a nonconstant T-invariant function f (the basin label), hence labels a.f of every order, and
a k-cycle gives a kernel of chi.U_T - 1 exactly when chi^k = 1. This has the source's polarity, but:

Obstruction (paper), dilution and degree: the rank change is one dimension per cycle in a window of N integers,
rank fraction O(1/N), and a twist by a locally constant function is a coboundary on every acyclic piece (gauge
chi^height). The functional graph on [1,N] is hyperfinite: deleting one height class mod h (a fraction <= 1/h) leaves
labelled trees of height < h from a short list of types, in every world alike (computed). So the letters are
template-approximable with or without a counterexample, and no constant rank-fraction gap exists. The source's
obstruction lives in H^2 (gerbes on a surface); a functional graph has only H^0 and H^1, carried by a density-zero set.
Not excluded: a 2-dimensional object attached to T (two commuting actions, x2 and x3) with a genuine H^2 class.

### C. The model where the two halves could meet: cut (column) complexity of an invariant function (Hoped)

For a T-invariant f and a cut m, the rows h -> f(r + 2^m h), r mod 2^m, are the functions h -> f(3^n h + c)
(n, c read off r). R_f(m) = number of distinct rows = states of an LSB-first automaton = one-way communication.
Truth is R_f = 1. The source pattern would need
 (upper) invariance forces R_f(m) <= U(m), and (lower) nonconstant forces R_f(m) >= L(m) > U(m).
The upper bound can only come from joins between rows that hold for all h. Joins built from forced-step identities
hold verbatim in every world (control row 1), and in worlds 5 and -1 the real basin labels have R_f(m) = N_m, the number of distinct normal forms (438 of 1024 at m = 10 in 3x-1; an erratum to my first draft, which said 2^m)
(computed, section 2), so identity-built U(m) can never drop below what a real counterexample attains. The first step
that must use 3x+1 is therefore: a join between two distinct rows that is NOT an identity, valid for all but
X^(1-eps) values of h. By row 40 it needs one input from {verified range, sign of d} and one from {divisibility,
threshold}.

Divergence variant: a divergent orbit has lower density of odd steps >= log 2/log 3 = 0.6309, so "guess odd" is a
width-1 predictor with advantage 0.13 on all long windows: the counterexample gives the upper bound for free. The
needed lower bound ("T-parity words from b-bit seeds fool counters beyond c.b steps") is not a complexity theorem,
and it is false at cycle minima in every world (computed: seeds that never drop).

## 2. Control check

See controls.py / controls_out.txt (tables copied into the note).

## 3. Provisional verdict (both outcomes held to the same bar)

No construction of mine turns a cycle or a divergent orbit into an object contradicting a known lower bound; no
construction of mine shows that this is impossible either. What is shown (paper + exact computation) is where the
literal transports stop: polarity (A), dilution/degree (B), and for (C) the missing non-identity join.
Not excluded: any argument whose upper bound uses a non-identity comparison between two fixed rows.
