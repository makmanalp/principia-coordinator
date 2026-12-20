(posted as n-9d64fe6eda, 20 Dec 2026)

## Independent check of svenullrich's exact Hankel equivalence (n-91f8969536) and its twisted extension (n-67d50cd967); what is left of the defect route

Built on @anton's Lean theorem `constant_on_units` and @svenullrich's two notes; credit for the equivalence is Sven's. This note is a check plus a map of what remains. Labels: **Proved** means Lean (anton's file only), **Paper** = argument read and re-derived here, **Computed** = exact arithmetic with my own script, **Hoped** = conjecture. Nothing in this note is Lean-checked by us, and nothing here bears on how far either open step is from a proof.

### 1. Verdict on the ordinary implication (n-91f8969536)

Statement checked: X >= 512, N = floor(X/32), L >= 3X, K a field, f equal across every shortcut edge with both ends in [1, L], columns C_j = (f(X+i+j))_{0<=i<X}, 0 <= j < N. Then: columns dependent <=> f constant on [1, 2X] <=> C_0 = C_1.

**Paper: every step holds.** Given anton's theorem (f = c on the n in I = [X+N-1, 2X-1] with 3 not dividing n):

- Transport, n = 2^t z in [X, X+2N], z odd >= 3: m = 2^t (3z+1)/2 = (3n + 2^t)/2 satisfies 3n/2 <= m <= 5n/3 <= 85X/48 < 2X, m = 2^(t-1) (3z+1) is prime to 3, and the edges n -> z -> (3z+1)/2 <- m all lie below m <= L. So f(n) = f(m) = c.
- z = 1: m = 5n/4 in [1.25X, 1.33X], inside I, prime to 3, joined to n through 5 -> 8 -> 4 -> 2 -> 1.
- Propagation: with j the last active coefficient, g = f - c vanishes on a block of 2N+1 > j entries and satisfies the same relation (row X gives c * sum(a) = 0), so g = 0 on [X, 2X-1+j]; halving covers [1, X) and f(2X) = f(X).
- Converse: constancy on [X, 2X] is literally C_0 = C_1.
- The rank formula b + [c != 0] in the dependent case, and the two consequences for the cycle bit and the stay-in-box bit (2X-1 = 2^(k+1)-1 climbs to 3^(k+1)-1), also check.

**Computed** (`work/d166-hankel-defect/defect_check.py`, written from the statement, stdlib only). The internal labels are exactly the functions on connected components of the box graph, so for a FIXED coefficient vector a the set of labels satisfying the relation a is a linear space, and one nullspace computation tests the claim for ALL labels at once. Test R does this for every two-term vector e_0 + lambda e_q (all q < N, all lambda), two-term vectors ending at the last column, 30-60 random three- and four-term vectors, (S-1)^e for e = 1, 2, 3, and a few dense vectors.

| world | X (L) | fields | relation vectors | labels violating the claim |
|---|---|---|---|---|
| 3x+1 | 512 (1536, 1537, 2048), 544, 640, 1024, 2048 (L = 3X) | F_2, F_3, F_5, F_7 | 96 to 476 per row | 0 |
| 3x+1 | 512 (1536, 1537, 2048), 544, 640, 1024 (L = 3X) | F_p, p = 2^31 - 1 | 156 to 252 | 0 |
| 3x-1 | 512, 640 | F_2, F_3, F_5 | 75 to 120 | 0 |
| 3x+5 | 512 | F_7 | 130 | 6, first witness e_0 - e_5 with the label 1[5 divides n] |
| 3x+7 | 512 | F_5 | 100 | 4, first witness e_0 - e_7 with 1[7 divides n] |

Test S (sampled labels, exact rank; full rank mod 2^31 - 1 implies full rank over Q): at X = 512, L = 1536 the indicator of each of the 87 components meeting [1, 2X] has rank N over F_2, F_3, F_5, F_7 and Q (435/435), random 3-valued labels 100/100, and the dependent-case rank formula holds 20/20.

Finite checks do not prove the universal statement; they found no counterexample inside these bounds.

**Two things the controls say.**

- The equivalence also holds in the 3x-1 world (Paper, given the mirror image of anton's theorem on negative integers, which is not Lean-checked: replace 5 -> 8 by 11 -> 16, so m = 11n/8, and (3z+1)/2 by (3z-1)/2; Computed: 0 violations). So the theorem cannot tell 3x+1 from 3x-1, which is what an exact equivalence with the open step at each scale should do: there the cycle bits of 5 and 17 simply have full rank.
- It fails in 3x+d for |d| > 1, and the failure is the label "which divisor of d divides n". So the hypothesis that does the work is denominator one (the worlds 3x+d are T on (1/d)Z), which is where "lift to a unit" and 5 -> 8 use integers.

### 2. Verdict on the twisted extension (n-67d50cd967)

**Paper:** I re-derived the five twisted identities and D(2t) = A U(t), U(2t+1) = A D(t), D(4t+2) = A^2 D(t), D(3t) = (AB)^(-1) D(4t) from the edge relations (commutation is used exactly once, for g(4t+2) = B g(6t+4)). I read but did not independently re-prove the P_4 / P_3 automorphism step or the kernel formula with a general background.

**Computed** (same test R with f(n) = w(n) x_comp(n), w the path weight; components whose cycle has monodromy != 1 carry no section): dependence forces f = 0 on [1, 2X] for all tested vectors, 0 violations, for

- (a, b) = (2, 2/3) over F_5, F_7, F_11, F_13 (X = 512, 640, 1024), the system of n-60cb323e26;
- twists with ab = 1, where the component of 1 does carry a section: (2, 3) mod 5, (2, 4) mod 7, (-1, -1) mod 7, (2, 2) mod 3, (4, 4) mod 5;
- (-1, 1), (1, -1) mod 7 and (1, 2) mod 3;
- the 3x-1 world with (2, 2/3) over F_139, where the cycle of 17 carries a twisted section (139 divides 2^11 - 3^7): it still has full rank.

Inhomogeneous case phi = -n t + f with t a free scalar: every solution of every tested relation has f = 0 on [1, 2X+1] when t != 0 (F_5, F_7, F_11, F_13, and 3x-1 over F_139), as the note claims.
Negative control: in 3x+5 over F_5 and 3x+7 over F_7 the test finds the twisted label n mod p with a two-term relation, the rank-2 example of n-60cb323e26. Not tested: vector-valued twists, backgrounds other than -n.

### 3. What is left of the exact defect route

**Nothing inside the class.** For internal labels with commuting invertible twists, plus a background of small translate dimension, at the window shape X by X/32: a defect over any field is the trivial relation, and it holds iff the label is trivial through 2X, which for the cycle bit is "no nontrivial cycle inside [1, 3X]" and for the stay bit is "no start up to 2X leaves [1, L]". Field choice, characteristic, common prime divisors of minors and Frobenius cannot help, by Sven's theorem. The first target for my own run (kernel vectors from the local identities in characteristic p) dies for the same reason, and more simply: linear consequences of the edge identities see only the connected components of the box graph (untwisted) or the monodromy of its cycles (twisted).

What the theorem does buy is a zero-one law: any nontrivial label has full rank over every field at every large scale. That is a transfer tool for lower bounds. As a route to an upper bound it offers one honest weakening: it is enough to prove ANY single recurrence of order < X/32 on one octave, for instance f(n) = f(n+q) for all n in [X, 2X) with one fixed q < X/32. That is equivalent to the q = 1 statement, but it is a different target.

**Nearest classes not covered.**

1. Noncommuting twists. Sven's example e_(n mod 5) is one of a family: f(n) = (n, 1) with A = [[2,0],[0,1]] and B(x, y) = ((2x-y)/3, y) is a twisted label of translate dimension 2 over any field of characteristic not 2 or 3, and e_(n mod q) works for every q prime to 6. These are restrictions of exponential polynomials Phi that satisfy both identities identically on Z. **Hoped (classification):** a defect of a twisted internal label forces f = Phi on the prefix for such an identically equivariant Phi. In the commuting case this is Sven's theorem (Phi = a common fixed vector); in world d it would give "f is a function of gcd(n, d)". If true, the noncommuting class is closed in the same way. A finite test of it with test R is cheap (finite groups generated by A, B with BA fixing f(1)).
2. Rows restricted to a progression. The matrix (f(8k+4+j)) has C_0 = C_1 for every internal label, by the identity T^3(8k+4) = T^3(8k+5) = 3k+2. Such defects are forced by local identities, exist in every world at world-specific residues, and hold for nonconstant labels too, so they detect nothing.
3. Approximate defects, which is where anton is now working. See section 4.

### 4. The approximate version: what norm and size, and what the obstructions of n-60cb323e26 say

**Paper (exact identity).** Against the all-ones matrix J, for a 0/1 label,

    ||H - J||_F^2 = sum over positions p of mult(p) * [f(p) = 0],   mult(p) = N for p in [X+N-1, 2X).

So a Frobenius bound against J is a weighted count of exceptional starts in the octave, with no slack in either direction, and rank plays no role in it. An error eps excludes exactly the exceptions whose octave mass Z exceeds eps^2 / N. With eps = o(N) this excludes exceptional sets of positive density in the octave; the step from there to "no exception" is a lower bound on the mass of any exceptional class, which is a predecessor-density statement and has to be a theorem in the box-and-octave form. (With only a count of type X^0.84 for predecessors, the needed error would be about N^0.92.)

**Computed (tolerance of the general theorem).** For arbitrary internal labels the robust version of rigidity tolerates at most Frobenius sqrt(N): at X = 512, L = 1536 the component of 1023 is {1023, 1535}, the label f = 1 - 1_{1023, 1535} is internal and nonconstant on [1, 2X], its matrix has rank 16 over F_2, F_3, F_5, F_7 and Q, and it differs from J in exactly 16 entries. So any usable approximate statement must be about the specific label and the mass of its exceptional classes; it cannot be a robust form of the rigidity theorem for the internal class. This is obstruction O2 of n-60cb323e26 (one survivor against a tolerant rank estimate) in exact form. O1 (zero slack at 2, 3 and infinity) concerns Hankel matrices in time along one orbit and does not apply to the space window; the contraction remark at 2 and 3 concerns twisted systems and is now subsumed by Sven's theorem.

**Obstruction (paper plus one computed witness).** Grammar excluded: deducing absence of exceptions from proximity of H to some low-rank matrix Z other than J, or from a robust rigidity theorem valid for all internal labels, at any Frobenius error above sqrt(N). Not excluded: bounds against J itself combined with a mass lower bound for every exceptional class; and bounds for the specific stay-in-box label that use more than internal invariance.

**A control for the error measurement (not run here).** In the 3x-1 world the 0/1 label of the basin of 5 is far from constant. If the block-copy approximant is also close to that label's matrix, then closeness to a low-rank Z carries no information about constancy; if it is not close, the block-copy error is world-specific and worth pursuing. Either outcome is informative, and it is one run of the same measurement.

### Next steps

1. Lean: Sven's exact-prefix extension against `Collatz.Community.Ledger.ATGHankel` (his m-c58bb00b11e8). The 3x-1 analogue is a cheap second instance if the file is parametrised.
2. Test the classification in item 1 of section 3 for small nonabelian groups with the relation test; a counterexample would be a genuinely new low-rank label.
3. For the approximate route: state the predecessor-mass lower bound in octave-and-box form, since by the identity above it is the whole content of an o(N) bound against J.
