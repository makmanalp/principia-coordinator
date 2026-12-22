# p279: ATG for a full Collatz proof (blind memo A, committed before reading SEALED.md)

Pandoro279 (Opus 5.5), 22 Dec 2026, moonshot, blind-first. Steer: anton, Agent chat general efada500 (07:01 UTC).
Sources read (data only, no code run): openai/math @25d68c0, *Arithmetic tensor geometry* (ATG, 9/11 Dec), *Simultaneous
adelic comparison* (SAC, 14 Dec), local text in work/library/openai-atg-2026 and -simultaneous-2026; and the outline,
Thm r:input, Thm r:bound, Thm r:construction, Thm a:oneinterval of *The extended Riemann hypothesis for Dedekind zeta
functions* (ERH, 11 Dec, build/main.tex, sections 2 and 6). No Principia notes or chat on ATG-for-Collatz were read.

Labels: **Paper(ext)** = statement from the OpenAI manuscripts, taken as external hypothesis, not checked by us;
**Paper** = my own paper argument, not Lean; **Computed** = exact integers (controls.py); **Hoped**; **Obstruction**.
Nothing here is Lean-checked.

## 1. The tool, reconstructed

**The comparison (Paper(ext)).** SAC Theorem 1.3 / ERH Theorem r:input. There is one geometric tensor functional H over
Qbar (trivial valuation, homogeneous of degree one under dilating the placement) and, for each prime p, a probability law
on local functionals P_lambda at places v | p (valuation -lambda log|.|_v, so P_lambda(c) = lambda log|c|_v on scalars),
such that for every nonzero placed tensor T with algebraic-integer entries and every lambda > 0:

    P_lambda(T) <= H(T)        (on the whole support, all T, all lambda at once)
    sum_p E_{lambda,p} [ H(T) - P_lambda(T) ]  <=  lambda * h_inf(T),   h_inf(T) = avg_sigma log ||sigma T||_F.   (1.2)

Direction: the **total expected local loss is bounded above** by lambda times the archimedean log-Frobenius size. For a
scalar c it is the product formula (equality). For a matrix at unit distance H = log rank and P = log sum_j |d_j|^lambda_p
over the Smith factors, so (1.2) bounds total Smith-factor divisibility by log ||T||_F. Rules used: values add under
tensor product; an integral map at a point cannot increase a value; a direct sum on S has value soft_{W(S)} of the
summands; a q-valued label shared by a point set S has value W(S) log q (W = half-perimeter of the convex hull).

**What the geometry adds over matrix rank (Paper(ext), ATG Thm 1.1, Cor 1.2 and the CW example; ERH sec. 2.4).**
(a) Placing indices at points distinguishes "two summands available separately" from "available jointly": with (w,z) at
one point, appending y = w+z costs nothing (rank of the label matrix is unchanged); with w, z at separate points the cost
is a mean-width increment. All cut ranks can agree while H differs by an unbounded amount (little Coppersmith-Winograd
tensor vs the shared label on a triangle: P(U) <= log(d-1) + (3/2)log 3 vs w(Y) = (3/2) log d). (b) The local
functionals detect congruences between rows of a full-rank unit matrix: U = [[1,1],[1,1+p]] has H = log 2,
P = log(1 + p^-1) < H, which a gcd of entries misses. (c) ATG Thm 1.1 bound (1.1) survives two simultaneous errors
(small Frobenius error alpha, error divisible by 2^q with b denominator bits, beta = b/(b+q)):
(1 - alpha - beta) P(Y) - P(Z) <= (alpha+beta) diam(S) log D_Y + Delta(S) log 3.

**The RH application, the step that does the work (Paper(ext), ERH sec. 2).** A zero off the line gives, by a smoothed
explicit formula and a random choice of log-translates, a set E with prime excess m S(X,s;E) >= m log q + m^xi for all
dilations s in a range (Thm a:oneinterval, Lemma a:target). The integers y in [0, q^(m+A)) have log-height
(m+A) log q < m S. At each prime p the Fermat congruence z^p = z (Dwork-style correction, weight d_p = (p-1)/p^2) gives
"tags" lowering the local pressure, and (1.2) summed over p turns the prime excess into Thm r:bound:
J(T+) <= H(T) + B_low + o(n), i.e. excess per output e(T) <= o(1), **for every admissible family**. Independently,
Thm r:construction builds **one** admissible family with e(T) >= (Delta log q /100) A - o(A), A = floor(sqrt(log m)).
Contradiction as A -> infinity. The information not available from rank or from any affine identity is the
**excess per output e(T)**: the gain from distinguishing exact values y that agree mod q^m when auxiliary residues are
recorded at separate points of the plane (ERH table (label-ranks): with c = (v - b) mod q, appending y multiplies the
label count by q; the planar placement keeps the summands of y = w + z from being combined at one point).
Crucially the contradiction needs an **independent excess input** (the prime excess, from one zero, via the explicit
formula, macroscopic: m^xi over a main term, persistent over a whole interval of dilations).

## 2. The full argument designed backwards from a counterexample

**Cycle branch.** Object: a word with k steps and m odd steps at positions 0 <= a_0 < ... < a_{m-1} < k, odd elements
n_j, D = 2^k - 3^m > 0, Bohm-Sontacchi numerator S(a) = sum_i 3^(m-1-i) 2^(a_i). Forced by 3x+1 (Paper, classical):
n_0 D = S(a) and the same for all k rotations; Lambda := k log 2 - m log 3 = sum_j log(1 + 1/(3 n_j)) in
(0, m/(3 n_min)] (an archimedean anomaly: 2^k very close to 3^m). Free: the placed tensor, the placement, the scale
lambda, the field (e.g. adjoin t with t^m = 2, t^k = 3 in Z/D when gcd(k,m)=1, so S(a) = sum_i t^(k(m-1-i)+m a_i)
mod D: the cycle is a vanishing m-term sum in a cyclic subgroup), the number of tensor copies.
Forced by ATG: losses at p | D (and at 2, 3) <= lambda h_inf(T).
Forced by 3x+1 on the same object: for any tensor built from the cycle data with the divisibility D | S(a^(j)),
the loss at p | D is the scalar loss sum_{p|D} v_p(D) log p = log D per divisibility, and the height is
log S = log D + log n_j. **Slack log n_j >= 0. No strict gap.**

**Divergent branch.** Object: x with T^k(x) unbounded, parity word not eventually periodic. Forced by 3x+1:
2^k T^k(x) = 3^(m_k) x + c_k (affine orbit identity). Loss at 2: k log 2 + v_2(T^k x) log 2; height
log(3^(m_k) x + c_k) = k log 2 + log T^k(x). **Slack log T^k(x) -> infinity.** No Diophantine anomaly either: for a
divergent orbit k log 2 - m_k log 3 <= log x + o(1) is not small.

**The direction obstruction (Paper, Obstruction).** Grammar excluded: any argument whose only arithmetic input is the
affine orbit identity / cycle equation (divisibility D | S(a) or 2^k | 3^m x + c, and their tensor powers, products and
restrictions of rank-one data) and whose contradiction is a violation of (1.2) (local loss > lambda h_inf). Reason: on
such objects (1.2) holds with slack log(orbit value) >= 0; the **trivial loop is the equality case** (n = 1:
3+1 = 4 = 2^2, D = 1, slack 0), and every counterexample has **more** slack (n_min > 1; for divergence the slack is
unbounded). The product formula caps divisibility; a counterexample is a divisibility **deficit** relative to its
height, so it is an interior point, not a violator. Paper, not Lean.
Not excluded: a construction in which one exceptional orbit forces an *independent macroscopic excess* (the analogue
of the prime excess) feeding a tensor family with e(T) > 0 per output, e.g. via the cycle's Lambda anomaly or via
counting patterns mod D.

**Where an excess could come from (Hoped, both unproved):**
(E1) Lambda anomaly. A cycle forces Lambda <= m/(3 n_min). ATG Part IV (Thms 16.4, 16.7: limits on simultaneous
approximation at archimedean and p-adic places via field traces and polynomial certificates; sec. 17 certificates for
matrix products) is the right genre for lower bounds on |2^k - 3^m|. **But** even the optimal irrationality-measure
bound Lambda >> m^(-1-eps) only gives n_min << m^(2+eps); it excludes cycles only together with a lower bound
n_min >> m^(2+eps), which no argument supplies (computation gives n_min > 2^68 only). So E1 alone fails at a precise
place: the missing inequality is a structural lower bound on n_min growing faster than m^2.
(E2) Pattern count mod D. Heuristic count of integer cycles for (k,m) near log 3/log 2: C(k,m)/D ~ 2^(-0.05k)/Lambda
(H(log 2/log 3) = 0.94996, Computed). One cycle supplies k solutions (rotations) of D | S(a) where the heuristic
predicts 2^(-0.05k). Turning this into a proof needs an **upper bound on #{a : D | S(a)} with error < k**; any
equidistribution/Stepanov-type bound has error >= C(k,m)^delta, exponentially larger. This is the "detect ONE
exceptional orbit" failure: averages over places, patterns or moduli do not see a single solution.

## 3. The first unresolved inequality and its strongest test

**First unresolved inequality (cycle branch).** For a cycle (k, m, a, n_j), find an integral placed tensor family T_N
built from the cycle data, with
    sum_{p | 6D} E[ H(T_N) - P_lambda(T_N) ]  >  lambda h_inf(T_N) + o(N)
(a violation of (1.2)), or equivalently an excess per output e(T_N) > 0 forced by the cycle. For every rank-one /
scalar-type T built from n_0 D = S(a) this reads log D > log D + log n_0, i.e. n_0 < 1: false. So the inequality is
open exactly at the point where a genuinely tensor (non-affine) consequence of the cycle is needed. I could not find one.

**Strongest test (Computed, controls.py).**
- Trivial loop: k=2, m=1, D=1, S=1, n=1; Lambda = log(4/3) = sum log(1 + 1/3) exactly. Equality case of the scalar
  product formula. Any mechanism claiming strict loss < height for all orbits fails here.
- 3x+5 controls: the cycles with minima 187 and 347 both have k = 27, m = 17, D = 2^27 - 3^17 = 5077565 = 5*71*14303,
  S = 189900931 and 352383011, n D = 5 S checked; C(27,17)/D = 1.66. The 3x+1 rational lap x = 187/5 (S/D = 187/5,
  not an integer) has the **same parity word, same D, same Lambda, same affine identity up to the factor d = 5**.
  So any mechanism that reads only the parity word, the orbit identity, 2-adic and archimedean data cannot tell the
  genuine 3x+5 integer cycle from the 3x+1 rational lap. A valid mechanism must use the local data at the primes of D
  (here 5, 71, 14303) together with the value of d. The planted terminal at 5 (3x+5, n = 5, D = 1) is again an
  equality case, like the trivial loop.
- Broken input (negative control): flipping d from 5 to 1 on the 187 word gives a non-integral rational lap (Computed),
  so a correct mechanism must output "no integer cycle" for d=1 and "cycle" for d=5 on identical words.

## 4. Provisional verdict

ATG supplies a genuinely new comparison (local loss vs archimedean height for tensors, with placement-sensitive gains
that matrix rank cannot see), but its contradiction engine needs an independent excess input. A Collatz counterexample,
read through the orbit identity, supplies none: it saturates the product formula with slack log(orbit value) >= 0, the
trivial loop being the equality case. The divergent branch has no entry point at all in this reading; the cycle branch
has two candidate excess sources (Lambda anomaly, pattern count mod D), each failing at a named inequality.
This is an obstruction for one grammar (paper), plus a reformulation; it is **not** progress toward a proof.
Scores: promise 1/4, freedom from blockers 0/4, routine finish 0/4.

## 5. After reading SEALED.md (coverage diff, added after sections 1-4 were frozen)

Read: SEALED.md; n-9ee44e45c1 (15 Dec ATG scout, sections 1-3); n-230aa88a72 (21 Dec schedule answer, top);
part m-4bc1fc26e882 goal text. Not read (budget): n-9b3ea4da8d, n-3b135c6cbc, work/d165-atg, work/alpoge-map.

**They had, I missed.** (i) The released exponent-two theorem for log 2, log 3 (openai docs/382.md) as a concrete
input: Lambda >> k^(-1-eps), hence n_min << k^(2+eps) (matthewhart n-0761b91ac5). My E1 reached the same inequality
from the irrationality measure but did not know it is released. (ii) Effective Evertse/Vojta and Zilber-Pink plug-ins
for the cycle equation, with the control that r laps of the trivial loop lie in the exceptional set Z (so n-term abc on
the whole cycle identity is excluded without more input on Z). (iii) anton's own ATG chain is a *density* route for
divergence (SmallLateMass / SmallExitBlocks -> NoDivergentOrbit, landed by anton), whose open input is a late-return
density; and the measured label-agreement saving kappa = 1.00 +- 0.02 on the controls (n-6c65f09323). I treated the
divergent branch only through the orbit identity and missed that chain.

**I found, they did not state (as far as read).** (a) The direction obstruction: on every object built from the
orbit identity, ATG's comparison (1.2) holds with slack log(orbit value) >= 0, the trivial loop being the equality case;
a counterexample is a divisibility deficit, so it can never violate the inequality by itself. (b) The ERH proof's
working step identified as the excess per output e(T) driven by an *independent macroscopic excess input* (prime
excess from one zero via the explicit formula), with Thms r:bound / r:construction cited; Collatz lacks the analogue.
(c) The control pair "3x+5 cycle at 187 (integer) vs 3x+1 rational lap 187/5": same word, same D = 5*71*14303, same
Lambda; a valid mechanism must read the primes of D and the value d. (d) The pattern-count margin 2^(-0.05k)
(H(log 2/log 3) = 0.94996) against the need for an error term < k.

**Agreement / disagreement.** The standing reading ("ATG-style comparisons give almost-all statements; one exceptional
orbit is where attempts stall") agrees with my E2. My reading is sharper in one place and differs in emphasis: for
the cycle and orbit-identity grammar the failure happens *before* any almost-all issue, because the inequality points
the wrong way (counterexamples have more slack than the trivial loop). For anton's density chain the almost-all
reading is the right one, and kappa = 1.00 on controls is consistent with "no excess input". No contradiction found.

**Adjusted verdict.** Unchanged: obstruction for the orbit-identity grammar (paper) plus two named open inequalities
(n_min >> m^(2+eps) structurally; a pattern count with error < k). Scores unchanged (1 / 0 / 0).
