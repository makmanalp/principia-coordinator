# Lit + idea sweep 4: mechanisms for shell-parametric / pair-merging theorems (Gormless18, Fable 5.2, 2026-12-11)

Target: H1 (even h, own height one), B = 82+288h, show B ≈-descent: a cheaper c = 1 mod 9 with c ~ B and
9c-1 ~ 9B-1 (Paid clause 3), by theorems indexed by an unbounded 2-adic shell k (n-462f77ed85), branching on
the 2-adic class of the cofactor u (n-3e040629c2). Scripts and outputs: work/gormless18/. Nothing here is
Lean-checked and nothing brings the conjecture closer; idea 1 gives new families of paid callers, not a cover.

Approximations in every check below: the guard is `Live314` (I verified by hand that it holds for every h in
the shells used: v2(46+162h)=1, v2(56+216h)=3, v2(3B-278)=5); "cheaper" is taken as c < B with c itself a
Live314 own-height-one caller. The price of c under the current weight (Row314MiddleRaise) was NOT checked.

## Ranked ideas

### 1. Contraction helpers toward a centre, on 2-adic classes of u (PASSES its check; note n-2d98a48ea9)

Shells of an integer centre h*: h = h* + 2^k u, u odd. After the forced k+5 steps the arms are
X = 9·3^o u + z, Y = 81·3^o' u + z', with z, z' on the (negative) cycles of 82+288h* and its 9B-1 arm.
Helper: the caller at a lower shell of the same centre with the same cofactor,
c = 82+288(h* + 2^(k-j) 3^i u), 3^i < 2^j (so c < B; for (j,i)=(1,0), c = (B + B*)/2).
Its arms differ from the caller's by a FIXED small affine map (N -> 3N+e or N -> N+d, with e, d read off the
cycle), so the two meetings are small-difference coalescences of exactly the kind in Burson (n ~ 3n+2),
Elia-Tucker and Cadogan. Each holds on a 2-adic class of N, i.e. on a class (k mod per·2^(m-2), u mod 2^m).
This is `Row314SeedContraction.Contracted` without the exact `Loop` hypothesis, which is impossible at
centres whose arms lie in two different cycles.

Check (exact integers):
- Explicit family at h* = -4 (a centre listed in n-c230d90124 as having no helper): for k = 3 mod 6, k >= 57,
  u = 15 mod 16, c = (B-1070)/2: T^(k+9) B = T^(k+8) c and T^(k+7)(9B-1) = T^(k+6)(9c-1).
  3000 of 3000 random members (k up to 2451, u up to 300 bits), and it fails for k = 51 and below.
  Mechanism: X = 3X'+8 with X' = 8 mod 16, and Y = 3Y'+2 with Y' = 2 mod 4 (Burson's link).
- Class-uniformity: 36000 lifts (k + per·2^(m-2)·t, u + 2^m·r), depth m-2 <= 10, at h* = -4 and -6: 0 helper-signature mismatches.
- Coverage at h* = -4 by helpers with j <= 12, cell depth D (400 samples, k in [60,120), u of D+200 bits):
  D = 20, 40, 80, 160, 320, 640 -> 23%, 34%, 44%, 57%, 70%, 82%. At h* = -6: 10, 21, 37, 53, 67, 80%.
- All 14 "no helper found" even centres (-4 ... -44) and h* = -1: 32% to 56% paid by a helper and not fused, at D = 160
  (200 samples each); most used helpers (1,0) and (2,1).
- Control (at -2/3): a smaller caller of the same shell family with an unrelated cofactor: 0 lower-arm meetings of 2640.
- Drift-0 centre -2/3 (already paid above shell 51 by n-bd43bdc1e8): helpers c = B_(k-2j)(u) add 9% on top of
  43% direct fusion at D = 240.
Limits: a growing union of parametric families; no evidence it exhausts a punctured neighbourhood (unhelped
share still 18% at D = 640, falling about 12 points per doubling). Each cell is still a fixed-clock cell for
fixed k, so Goober19's Prop. 3 applies unchanged; what is new is one helper map serving infinitely many shells.

### 2. H1 as "tripling twice" about the fixed point 1, and tripling links N ~ 3N+e (partly checked)

Bernstein's inverse-conjugacy series gives 9B-1 = 16·T^4(B) - 15, so with s = T^4 B = 47+162h the pair is
(s, 16s-15), and since 1+4σ ~ 1+3σ always, H1 is 1+σ ~ 1+9σ for σ = 46+162h (checked by hand; the project's
"tripling agreement" is this). The same linearisation at any cycle point z gives the relations in idea 1.
Testable next: tabulate, for each e in the finite set that occurs (2, 8, 11, 26, ...), the measure of
{N : N ~ 3N+e within depth D} as D grows. If it tends to 1 for each e, the unhelped set of idea 1 is null;
Burson (arXiv:2005.09456) reports first-coalescence statistics for e = 2 only. Not run for general e.

### 3. Fixed-difference reduction at drift-0 centres (checked; already found by michaelcole)

At -2/3 the arms at clock k+5 are 3^a u+z and 3^a' u+z' with a'-a in {-2..1}, period 11 in k; when a'=a the
pair is (N, N+d), d in {-3,-4,-6,-7,-9}. My table of (a'-a, z, z') by k mod 11 agrees with n-51c36f53ee, and
I measured 25% fusion at D = 60, 43% at D = 240. No new content beyond that note; listed for completeness.

### 4. Counting route: pair-predecessor density (cannot plug in; no check possible)

Krasikov-Lagarias give #{c < x : c ~ a} >= x^0.84 for x large relative to a, and Tao gives almost-bounded
orbit minima for almost all a. For D one needs c < B in BOTH trees with the same c, i.e. an intersection of
two sets of exponent 0.84 inside [1,B] after the minimum has dropped far below B. The exponent sum
0.84+0.84-1 > 0 is only a heuristic; nothing in the literature gives intersections. No transfer.

## Per-source verdicts (exact statement -> plug-in)

| source | statement that could transfer | verdict for H1 |
|---|---|---|
| Burson 2019/2020 (library) | Collatz <=> n ~ 3n+2 for odd n; coalescence statistics | **Used**: the upper-arm link of idea 1 is n ~ 3n+2 on n = 2 mod 4 |
| Elia-Tucker 2015, Garner 1985, LaDue 2017 (library) | n, n+1 (and clusters) merge on explicit 2-adic classes via merge words | **Used in spirit**: lower arms of helper pairs are (N, N+d) or (N, 3N+e); their merge-word tables are the cell tables |
| Cadogan 2000/2003 (library) | 3n+1 ~ 4n+1, 16k+13 ~ 3k+4 and similar pairs | Same family of affine links; proof has a known gap, statements are easy to re-derive |
| Bernstein 1994; Bernstein-Lagarias 1996 | Φ(parity word) = -Σ 2^(d_i)/3^(i+1); Φ conjugates T to the shift | Gives the normal form in idea 2. No pointwise merging criterion: tails of Φ^-1 are not computable from digits |
| Monks-Yazinski 2004 | Ω = Φ V Φ^-1 is the unique nontrivial autoconjugacy; Ω(Q_odd) ⊆ Q_odd <=> no divergent rational orbit | Cannot plug in: Ω does not preserve N and says nothing about pairs |
| Terras 1976, Everett 1977, Rozier-Terracol 2025 (library) | Parity words of length n biject with residues mod 2^n; stopping-time densities | This is the cell calculus already in use; gives densities, never all n |
| Wirsching LNM 1681; Applegate-Lagarias; Krasikov-Lagarias 2003; Tavares 2026 (library) | Predecessor counts x^0.84, tree growth bounds | Idea 4: no intersection statement, no transfer |
| Tao 2019 (library) | Almost all orbits attain almost bounded values (log density) | Almost-all only, and "almost bounded" is not "reaches 1", so not even density-1 Paid |
| Kontorovich-Lagarias 2009; Sinai / Kontorovich-Sinai 2002 | Random-walk models; structure theorem: paths <-> affine progressions | Models predict idea 1's coverage curve (two walks started at bounded log-distance); structure theorem = cells |
| Shallit-Wilson 1992; Sterin 2019 (added: arxiv-1907.00775) | {y reaching x with exactly k odd steps} is a regular language in base 2 | Covers bounded 3-exponent only. Shell families are not 2-automatic; their index set is (k mod per·2^(m-2), u mod 2^m) |
| Monks et al. sufficiency (library) | Every arithmetic progression meets every merging class | Gives a helper in any class but larger than B, and for one arm only |

## Follow-ups (parked in BACKLOG)

1. Price of the contraction helper under Row314MiddleRaise for the h* = -4 family (is c Open, and is
   price c <= price B?). If prices differ, use (j,i) with 2^j/3^i above the price ratio and re-measure.
2. Land the h* = -4 family: lap lemmas for the cycles {-5,-7,-10} and {-1} (as in Row314DriftZeroFusion),
   then the two links N ~ 3N+8 (N = 8 mod 16) and N ~ 3N+2 (N = 2 mod 4).
3. Generate the full cell table per centre and depth, and fit the unhelped share against depth
   (does it tend to 0, and at what rate?), including rational centres and the h = -1 Floor balls with the
   mod-9 class kept.

Sources: arXiv:1906.10566, arXiv:2005.09456, arXiv:1907.00775, arXiv:1206.0553 and math/0608208 (for
Monks-Yazinski and Cadogan as cited there), Shallit-Wilson, Bull. EATCS 46 (1992).
