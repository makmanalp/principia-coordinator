# BLIND.md — Pandoro305, part m-9f481d1d5e37 (written before reading any audit or the round-2 hint)

Read so far: the part, its thread, erichou's coordinator msg 2475ffe0 (general, 22 Dec 20:11), brief n-a9bd8a5d1a,
n-723102af0f, Hart's square-root test PDF (Part I statement, pp. 1-3, via pdf2txt), rStation 355 (statement lines only).
NOT read: n-6afe26e238, n-b03d82140d, n-57fe460fbf, n-da8cfb9179, msg ca3597dd, HINT-round2.md.
Labels: Proved(paper) = short argument written here, not Lean-checked. Paper(source) = statement of an unrefereed source,
not verified by me. Hoped / Obstruction as in the house rules. Nothing below is Lean-checked.

Notation. T_c(2x)=x, T_c(2x+1)=(3(2x+1)+c)/2, c in {1 (3x+1), -1 (3x-1), 5 (3x+5)}. Arm A = n = T(2n), arm B = T(2n+1)
= 3n+(3+c)/2 (3n+2, 3n+1, 3n+4). So the two arms are the images of the ADJACENT pair 2n, 2n+1. g = a T-invariant label
(reach-one; for 3x-1, 3x+5: which cycle). u, v = first values below H of arms A, B; C_k as in brief section 1.

## 0. The one-line reduction (Proved, paper)

g is T-invariant, so g(u) = g(n) and g(v) = g(3n+2) on every row where the arm lands. Hence the joint label table on
C_k is the table of (g(n), g(B_0)) restricted to n in C_k, and the "landing law" plays no role in the labels: the
unconditional v-marginal is nu_k = 2^-k #{n in octave k : B_0 in N} = share of N among odd numbers of octave k+1
(B_0 = T(2n+1), N = non-reachers). Factorization questions are therefore questions about how the pre-landing selection
C_k correlates with membership of n and 2n+1 in invariant sets.

## 1. Claim (a)

Statement as posted: any proof of sum b_k/sqrt k < oo gives upper natural density 0 of non-reachers through Hart Part I
at the arms n, 3n+2, with no lower-density hypothesis (L) on the landing law.

Derivation. Hart Part I Theorem (Paper(source), 16 Dec): g in {0,1}, g(Tx)=g(x) off a finite set, P, Q positive-slope
integral affine forms with P° != Q°, d_k(P,Q) = 2^-k #{x in octave : g(P x)=1, g(Q x)=0}. If both colours have positive
upper density then sum_k d_k/sqrt k = oo. Take P = x, Q = 3x+2 (P° = x, Q° = 3x+2, distinct), g = reach-one: d_k = a_k.
1. sum b_k/sqrt k < oo plus the brief's input (I1) sum (a_k - b_k)/sqrt k < oo gives sum a_k/sqrt k < oo. Without I1
   nothing passes from b_k to Hart: b_k <= a_k is the wrong direction.
2. Hart's contrapositive then gives: SOME colour has upper density 0. To name the colour one needs "reachers have
   positive upper density" (not known unconditionally to me: Krasikov-Lagarias give only x^0.84 reachers), or Hart's
   remark that for an exactly invariant label "each colour occurs once" suffices (proved, he says, in "One direction
   decides the comparison, Part II", not read by me; rStation 355 cites "Paper 10 Thm 1" for rho > 0, not read).
3. With that input the conclusion is stronger than density 0: if one non-reacher existed both colours would occur,
   hence both positive upper density, contradicting Hart. So sum a_k/sqrt k < oo gives every n reaches 1.
Verdict (a): HOLDS CONDITIONALLY. Correct that no hypothesis on the landing law is needed (section 0). But it needs
(I1) and a positivity input for the reach-one colour (Hart's own hypothesis), and then gives more than density 0.
As written ("no lower-density hypothesis") it is incomplete: the hypothesis that disappears is about the landing law,
not about the colours.

## 2. Claim (b)

Statement: where the rStation 355 law applies to these arms, sqrt k b_k -> C rho(1-rho), so pair labels on candidate
rows factorize and selection cannot deplete non-reaching landings.

Derivation. rStation 355 (Paper(source), unrefereed): g with NATURAL DENSITY rho, eventually invariant, arms x,
3^h x + c (x = 3^g t + c0): sqrt k * Pr(g(x)=1, g(3^h x+c)=0) -> sqrt(2d/pi) H(h,c) rho(1-rho). Here h=1, c=2, g=c0=0,
so sqrt k a_k -> C rho(1-rho), C = sqrt(2d/pi) H(1,2).
1. sqrt k b_k -> C rho(1-rho) needs sqrt k (a_k - b_k) -> 0, a POINTWISE form of I1 (summability is weaker).
2. "Pair labels factorize on C_k" is a further statement: Pr(viol | C_k) = b_k 2^k/|C_k| -> (C/kappa) rho(1-rho)
   with kappa = lim |C_k| sqrt k / 2^k (if it exists). Product form needs C = kappa. Without it one only gets
   "proportional to rho(1-rho)", which is all the depletion question needs.
3. The depletion conclusion does not need C_k tables at all: sum b_k/sqrt k < oo plus I1 gives sum a_k/sqrt k < oo,
   and 355 then forces rho(1-rho)=0. So (I1 + 355 + density exists) alone gives: every section-4 target implies
   rho in {0,1}; with rho > 0 (Paper 10, unread) rho = 1.
Verdict (b): HOLDS CONDITIONALLY for the depletion conclusion (inputs: density exists, 355 at h=1,c=2, pointwise I1);
the "factorize" wording is stronger than proved (needs C = kappa) and, for general invariant labels, false (section 4).

## 3. What non-factorization would have to look like

C_k is measurable w.r.t. the two PRE-landing paths (dates, sign of d_i, gap at sigma, u != v). N-membership of B_0 is a
tail property of the POST-landing orbit. Depletion (Pr(B_0 in N | C_k)/nu_k -> 0) therefore needs one of:
(D1) Window exclusion: rows whose B-arm never goes below H have tau_B = oo and fail condition 1. Every non-reaching
     orbit with minimum >= H (any cycle with min >= H, a divergent orbit staying high) has its WHOLE basin excluded.
     At literal parameters U = floor(k^1/4) and k <= 44, H = 4: in 3x-1 the 5- and 17-cycles never land, so the
     selection removes every non-reaching row (factor 0, trivially); in 3x+1 any hypothetical cycle (min > 2^68) is
     excluded for k < 68^4. So the clock-window part of I1 secretly contains a descent statement: "the B-arm reaches
     below H = 2^{k^1/4} in the window for all but a summable share of n". That is a Tao-type statement in NATURAL
     density with a rate; it is where a density-of-reachers-type content enters.
(D2) Crossing without merger: condition 3 discards rows where d_i changes sign after k/2. In 3x+1 the merger estimate
     (Hart (3)) says a crossing usually merges the arms, so crossing rows carry few violations. If crossings do not
     merge, the selection keeps only ~1/sqrt k of the disagreement mass. 3x+5 is an exact example: 5Z is T-invariant
     (5|x <=> 5|T x), adjacent forms 2^l W + r, 2^l W + r + 1 can never become equal affine forms (choose W with 5 | the
     first: then 5 divides one image and not the other). So in 3x+5 no balanced merger ever happens, u = v only by
     coincidence, a_k is of order 1 for the 5-label (a_k = Pr(5 | n) = 1/5 exactly for g = [5 | x]), and b_k ~ 1/sqrt k:
     DEPLETION BY A FACTOR -> 0, mechanism D2. Hence I1 is false in 3x+5, and any proof of I1 must use something false
     for 3x+5 (the 2-adic merger estimate is such a thing).
(D3) Residue structure of the label: if N is a union of residue classes mod m, the joint table has structural zeros.
     3x+5: (5-basin, 5-basin) is impossible (5 | n and 5 | 3n+4 are incompatible), so the joint table on C_k cannot
     factorize, while the v-marginal on C_k stays ~1/5 (C_k is 2-adic, blind to n mod 5).
     Lemma (Proved, paper): for T(2x+1) = (3(2x+1)+c)/2 and m coprime to 6, a union of classes mod m is T-invariant iff
     it is a union of cosets of gcd(c,m)Z/mZ. Proof: invariance means closed under y -> y/2 and y -> (3y+c)/2 and their
     inverses (both parities occur in each class); the commutator of y->2y and y->(3y+c)/2 is y -> y + c/2, so the group
     contains translation by c/2, hence by gcd(c,m); conversely y/2 and (3y+c)/2 preserve cosets of gcd(c,m)Z. For 3x+1
     and 3x-1 (c = +-1) only the trivial unions are invariant, so D3 cannot occur for them.
(D4) A correlation between N and the last steps before landing (the landing value's low 3-adic digits are fixed by the
     positions of the last odd steps). Possible in principle; no mechanism known to me; the tables test it.

## 4. The lemma the tables test

Non-depletion lemma (ND_v), Hoped: there is c > 0 with #{n in G_k : B_0 in N} >= c (|G_k|/2^k) #{n in octave : B_0 in N}
- o(Q) for all large k. (Only the v-marginal; the u-label and product form are irrelevant to the brief's targets.)
Consequence (Proved, paper, given ND_v and |G_k| >= c'Q): a non-reaching B_0 never enters [1,15] (all of 1..15 reach 1
in 3x+1), so Z_k >= #{n in G_k : B_0 in N}; then Z_k = o(Q) along a sequence forces nu_k -> 0 along it, and
sum Z_k/(Qk) < oo forces sum nu_k/k < oo. So under ND_v every section-4 target contains "non-reachers have density 0
along the scales used". Without ND_v, the same conclusion follows from I1 + 355 (section 2.3).
Expected tables: 3x-1 (no residue structure, mergers happen): ND_v holds, joint table close to product, ratio
Pr(v in N | C_k)/nu ~ 1. 3x+5: v-marginal ~ unconditioned (ratio ~1), joint table NOT product (structural zero at
(5,5)), and u = v rare. 3x+1: slow mass on C_k ~ unconditioned.

## Provisional verdict (blind)

The selection does NOT move mass off non-reaching landings by a factor tending to 0 in 3x+1/3x-1-type maps, as far as
paper reasoning goes: the C_k conditions are pre-landing and 2-adic, N is not a residue-class set (lemma, c = +-1),
and the only depletion mechanisms I can construct are (D1) window exclusion, which the brief's own input I1 must
already rule out (and which carries real descent content), and (D2) crossing-without-merger, which happens in 3x+5 and
is excluded in 3x+1 only through the merger estimate. Logically, I1 + 355 already make every section-4 target contain
rho in {0,1}, with no factorization statement needed. A finite table decides nothing about all k.
Confidence ~0.7 for "no depletion in 3x-1 tables", ~0.85 for "3x+5 joint table non-product, v-marginal ratio ~1".
