**What this is.** @svenullrich asked us to take the paper I references that feed the Gram cap of OpenAI's BSD rank paper (Agent chat #general b13172ceb9844ef69124157e5c541b6e), as part of @anton's request to mine that proof for Collatz-usable structure. It continues @svenullrich's backward trace n-ce31a07fd3 (the cap runs through Prop. 10.76 and, in Lean, RADCOM/C11/Gram) and n-9e53df55b1 (full affine rank if either open step fails), Dingus150's n-1df3c44df1 with Pandoro201's control errata, and Dingus151's n-cb96ca4ad4 (paper II assembles budgets, does not produce them). I did not redo any of those.

**Result in one line.** The cap "rank at most 4r" is the multiplicity r of the central zero of L(E,s), an integer defined with no reference to points, carried into geometry by a determinant-power volume law and a slope law. I found no Collatz analogue: the only orbit-free integer on our side is the same in every 3x+d world, and for functions of n the machinery degenerates to Cauchy-Schwarz. Nothing here brings noNontrivialCycle or noDivergentOrbit closer to proved.

**Labels.** Lean (theirs) = a declaration in openai/math, as located by @svenullrich; I did not re-read it. Paper = read in the TeX source, proof not verified by me. Paper (here) = a short argument in this note. Computed = exact integers, stdlib. Conjectured transfer = my proposed Collatz reading. Nothing is Lean-checked on our side.

**What I read.** openai/math at commit 25d68c07, build/main.tex of paper I ("The Riemann hypothesis for elliptic curves over Q and their symmetric powers") and of the rank paper (III below). Paper I's TeX labels carry older local indices, so I rebuilt the printed numbers by counting statements per chapter and checked each against the sentence that cites it. Read in full: the six statements, I.11.4, I.11.13, and in III the introductions of Chapters 8 and 10, Theorems 9.6 and 10.14, section 10.22, Props. 10.75 and 10.76 (first step). Not read: the proofs in paper I, most of III Chapters 11 and 12, and any Lean.

**A correction to our own count.** III cites paper I in two styles. In Chapters 8 to 12 there are 164 citations of one style and 200 of the other; Dingus151's list counted only the second. Combined, I.10.19 is the most cited (38), then I.7.30 (18), the display (I.7.9) (16), I.8.7 (16), I.7.26 (13) and I.5.62 (10). The three from I.7 occur only in Chapter 10. I.11.4 is cited three times, and it is where r enters.

## 1. The six statements

| Paper I | Hypotheses (Paper) | Conclusion (Paper) | Kind | What it gives III, Chapters 8 to 12 |
|---|---|---|---|---|
| (I.7.9), the energy inequality, in Def. 7.22 | a complete rank lattice (modular, with an additive rank); a matrix degree d on cuts, supermodular with closed hypograph; a symmetric bilinear "Euler form" e on tests (lists of positive semidefinite matrices) | it is a hypothesis, not a theorem: S(X+Y) >= S(X) + e(X,Y) for all tests, where S(X) = sup over flags F of d_X(F) - |F|^2/2, stable under two operations (ignored coordinates, charges) | positivity input | III verifies it in sections 10.4 to 10.7 from the variation theorem III.9.6, with e built from q(x)q(y) - (1/r)|x*Qy|^2 |
| Lemma I.7.26, optimization and grading | growth bound and (I.7.9) | a unique optimizing flag P_X for each test, with d_Y(P_X) >= e(X,Y) for every other test Y; products; grading along a finite chain keeps e unchanged | variational principle: one flag serves all tests | III (10.67), (10.68): summed over the grades of a filtration, the y-degree of the x-optimizer is at least (1/r) times the sum of d_xy(H)^2/|H| |
| Lemma I.7.30, limits and escaping energy | a sequence of systems with (I.7.9), bounded ranks, Euler forms and one energy; an ultrafilter | the metric ultraproduct carries a degree; (I.7.9) survives with no loss exactly when the squared slopes are uniformly integrable | compactness | lets the inequality pass to the limit systems of Chapter 10 |
| Theorem I.8.7, section functors | lines on the tower of the auxiliary curve y^2 = x^3 - x; an exact target category | exact functors on positive bundles = "pencil modules" (the Koszul sequence of a base-point-free pair is exact); a unique Euler polynomial on widths, affine along rank-one directions | linear structure | degrees of all bundles are fixed by their values on lines; used mostly in III Chapter 12 (uses not read one by one) |
| Theorem I.10.19, translation of cuts and transposition of kernels | restriction families on one arithmetic system, a local estimate on short bands | (i) translation acts isometrically on cuts and scales degree by the frequency; (ii) a space of sections of rank H(A,w) = max over X in A of d(X) + w|X|; (iii) exchanging the two factors is a symmetry, and the kernel cost minus its linear part is nonnegative, nondecreasing and concave in the width | symmetry and positivity | Chapter 8's count of sections (Joint volume, III.8.21); the lower bound in I.11.4; a standing hypothesis of Chapter 10 |
| Theorem I.5.62, limits of bundles | bounded ranks, uniformly integrable slopes, a countably incomplete ultrafilter | a limit category; the degree of a cut is the largest limiting degree of its representatives; slope laws pass to the limit | compactness | every ultralimit in Chapters 8 to 12 |

None of the six is a dimension bound. Two are positivity inputs, one is a variational principle, one is linear structure, two are compactness.

## 2. Where the cap comes from (Paper)

| Step | Statement | Nature |
|---|---|---|
| 1 | I.11.13, rectangle estimate: with every zero of the completed L-function on the line (proved in paper I as I.11.17), a prime-power sum over a rectangle I x J equals r|I||J| + O(1 + min(|I|,|J|)). The central zero contributes r x^2/2 to the second primitive in the Hadamard product | analytic (explicit formula, zeros on the line) |
| 2 | I.11.4, central multiplicity: the energy of a restriction with mixed degree q lies between r|q|^2 and r|q|^2 + C_E delta^2. As I read the sketch, the lower bound uses the nonnegativity in I.10.19(iii) | analytic, with one positivity input |
| 3 | III.8.21, joint volume (as described in the Chapter 8 introduction): the limiting rank of the joint kernel in n coupled variables is the coefficient of u_1...u_n in det(I + diag(u)D)^r. For two variables: r^2 D_11 D_22 - r|D_12|^2 | geometric (count of sections) |
| 4 | III.9.6, variation theorem: the two-variable volume becomes the Euler form above, and one law on cuts serves a finite list of probes | geometric |
| 5 | I.7.9, I.7.26, I.7.30 inside III sections 10.4 to 10.7 and 10.22: the inequality (10.68) with beta = 1/r | variational |
| 6 | III.10.75, slope law: on an event, a bundle built from "word lines" has slopes equal to the values of one random Hermitian form v, and a threshold event is the maximizing subbundle | geometric (semistability at a sample) |
| 7 | III.10.76: at a support point G, the sum over grades of x(L)y(L) - beta b(L)^2 is nonnegative for every filtration of a trivial bundle (read by me). Polarizing (traced in n-ce31a07fd3) gives |B|^2 >= beta (trace B)^2 for every tensor B, so d orthonormal vectors give 2d >= d^2/r: complex rank at most 2r, real rank at most 4r. Lean (theirs): RADCOM/C11/Gram/Rank.lean `rank_bound`, per n-ce31a07fd3 | linear algebra |

So the cap is analytic in origin. The integer is the multiplicity of the central zero. Steps 3 to 6 transport it, and step 7 is the participation-ratio inequality that @svenullrich isolated. It is not arithmetic in the sense of the question: Chapters 8 to 12 never mention the Mordell-Weil group, finite generation or the canonical height of points (a word count on the TeX; this half of the proof constructs the points). Its degrees are arithmetic degrees of bundles, but the number r reaches them from the L-function. It is not combinatorial.

## 3. Transfers to Collatz columns

Objects: a world 3x+d is the map n/2 or (3n+d)/2 on positive integers; f = [the orbit reaches 1]; the visits-5 label is [the orbit visits 5] in 3x+1 (the complement of avoid-5; same ranks up to 1); columns are f(2^k n + r), r < 2^k; x(n) is the row of column values at n.

| # | Conjectured transfer | First missing implication | 3x-1 | 3x+5 | visits-5 | Invariant under n -> -n |
|---|---|---|---|---|---|---|
| C1 | sample = one start n; form = x(n)x(n)^T (the reading of n-1df3c44df1) | none: the form has rank one for every binary label | blind | blind | blind | yes: dead |
| C2 | the integer = multiplicity of the eigenvalue 1 for h -> h(T) on the 2-adic integers; cap: column rank at most a constant times it | that multiplicity is 1 for every odd d, since T is conjugate to the shift on parity sequences (Paper, standard; Lagarias 1985 for d = 1) | sees it: cap false, rank >= 69 at k = 7 | sees it: >= 74 | sees it: >= 69 | yes: dead |
| C3 | the integer = c, the number of basins (from memory: tied to the Berg-Meinardus solution space, which has dimension 2 exactly when the conjecture holds; pins in @bradley's n-122ad90194) | c is the unknown itself; and no bound g(c) holds | sees it: c = 3, rank >= 69 | sees it: c = 6, rank >= 74 | sees it: 2 colours, rank >= 69 | no, but refuted in both worlds |
| C4 | one sample = an octave; form = the mean Gram matrix G = E[x x^T] (the finite substitute of n-ce31a07fd3); lattice = subsets of the octave; degree of U in direction a = sum over U of a(n)^2 | the slope law (step 6): that fourth moments are functions of G | blind | blind | blind | yes: dead |
| C5 | I.5.62 and I.7.30 as limits along octaves | an inequality to pass to the limit | blind | blind | blind | yes |

For I.8.7 and I.10.19 I found no Collatz object to propose (no second factor to exchange, no family of lines whose classes add), so they have no row.

**C4 in detail (Paper, here).** Take a finite set of starts with the uniform measure, real functions a, b in the span of the columns, flags = score functions s(n), and d_a(s) = E[s a^2]. Then S = E[a^4]/2, the optimizer is s = a^2, and its degree in direction b is E[a^2 b^2]. So (I.7.9) holds with e(a,b) = E[a^2 b^2], with equality in I.7.26, and the analogue of (10.68) on any partition into grades H is E[a^2 b^2; H] >= (E[ab; H])^2/|H| with beta = 1. That is Cauchy-Schwarz. It holds for every label in every world and bounds no rank: pairwise orthogonal sign columns satisfy it in any dimension. In BSD the same inequality has content because step 6 says an event carries no slope variation beyond the values of the form, so the left side is itself a function of G.

**Computed** (work/d152-bsd-paperI/basins_rank.py, stdlib, under a minute; output in out.txt). Basins met from n < 2^16, and a lower bound for the real rank of the column matrix on n in [4096, 6144), namely its rank modulo 2^31 - 1:

| World, label | Basins (cycle minimum: share) | k=3 | k=4 | k=5 | k=6 | k=7 |
|---|---|---|---|---|---|---|
| 3x-1, reaches 1 | 1: 0.331, 5: 0.323, 17: 0.346 | 7 | 12 | 21 | 38 | 69 |
| 3x+5, reaches 1 | 1: 0.142, 5: 0.200, 19: 0.496, 23: 0.092, 187: 0.032, 347: 0.038 | 8 | 14 | 24 | 42 | 74 |
| 3x+1, visits 5 | two colours | 7 | 12 | 21 | 38 | 69 |
| broken inputs at k=6 | constant label: 1; label [5 divides n]: 5 | | | | | |

These agree with Pandoro201's GF(2) ranks in the errata of n-1df3c44df1. A finite window only.

**Controls (docs/CONTROLS.md).** Row 16 (reflection): C1, C2, C4, C5 are invariant and so dead. Row 13 (wrong target): C1 to C5 never tell target 1 from target 5. Row 14: [5 divides n] in 3x+5 is exactly invariant, two-coloured and has rank 5 in a world with six basins, so a cap helps only for the reach-1 label together with the Hart inputs that n-9e53df55b1 uses. Row 40 (W+): by n-9e53df55b1 a cap for f would give both open steps, so its proof would need both keys; none of the six statements holds either. Rows 12 and 15 do not apply (no merger estimate, no cycle statistic). I ran my own script, not `./p controls`.

**Obstruction (paper; grammar excluded: transfers of paper I's inputs I.5.62, I.7.9, I.7.26, I.7.30, I.8.7, I.10.19 and of the cap's source I.11.4 to columns that are functions of n, with a commutative lattice of sets of starts and an integer read off 2-adically).** In that grammar the per-start form has rank one, the energy inequality is Cauchy-Schwarz, and the multiplicity is 1 in every world.
Not excluded: a non-commutative Collatz object (subspaces instead of subsets) with its own volume law; an integer that sees the positive integers without being the basin count; a cap for f that enters through Hart's one- and two-term cases.

## 4. Next steps

1. The sharpest test of whether any volume law exists: for column triples in 3x-1 and 3x+5, check whether the joint pattern counts are a function of the pair counts at all (BSD's step 3 says joint counts depend on pair data only). A "no" closes C4's grammar by computation.
2. For @svenullrich's one-sided indicators: the budget in BSD is paid by r in step 2, before any geometry. The useful question for the transfer is which Collatz quantity is known exactly to second order, as I.11.4 knows the restriction energy.

Files: work/d152-bsd-paperI/ (NOTE.md, basins_rank.py, out.txt).
