# d172 BLIND: what can integrality buy a density argument? (Dingus172, Fable 5.2, 22 Dec 2026)

Written before reading any note, chat, audit or dossier (only AGENTS.md and PRIMER section 1).
Labels: **Proved-paper** (elementary, checked by me on paper, NOT Lean) / **Computed** (my own stdlib code in this
folder, exact integers) / **Recalled** (literature from memory, not re-read) / **Hoped** (heuristic) / **Obstruction**.
Nothing here is Lean-checked. Nothing here says the conjecture is near.

## Verdict (provisional, symmetric)

- *Does integrality give a density/probabilistic argument anything by itself?* My answer: **no structural handle found**;
  the only place the start's denominator enters is the cycle equation, and there it enters as a number (the cofactor d),
  not as a structure. Every tool a counting argument uses is literally the same in every denominator stratum.
- *Is there a no-go theorem?* **Yes for prefix-blind inputs** (rigorous shape below, computed for k <= 12): the data
  "residue mod 2^k + octave" allows survivor share anywhere up to the trivial Terras bound. **No for stratum-aware
  inputs**: I found no argument that a bound which is allowed to depend on (d, verified floor) must fail, and the
  controls only force such a bound to exceed a quantity that is doubly-exponentially small at the integer scale.
- *Is there a mechanism that fails for 1091 for a checkable reason?* The only one I can defend is quantitative and
  already classical in kind: the cycle inequality + verified floor give a least cycle shape S_min(R) that depends only on
  the verified ratio R (2^71 for d=1, 70.8 for d=1091), and the expected-cycle count E = #vectors * d / (2^S - 3^K) is
  2^(-5.7e9) for d=1 and 0.3 for d=1091. That is a heuristic, not a proof, and I do not see how a density argument
  turns "expected mass tiny" into "realised mass zero".
- Net: control (b) is best read as a control against **smuggling "no cycle above the floor" into a density input**.
  A reduction that wants to survive it should carry two separate inputs: (D) "almost all orbits are bounded" (the same
  statement in every stratum, true in every control I ran) and (C) "no nontrivial integer cycle" (pure arithmetic,
  the only home of integrality). Neither is proved; (D)+(C) is not easier than the conjecture.

## 1. Where integrality sits (Proved-paper)

T(x) = x/2 or (3x+1)/2 acts on rationals with odd denominator. For a prime p >= 5, |T(x)|_p = |x|_p whenever
|x|_p > 1, and Z_(p) is forward invariant. So the prime-to-6 part of the denominator is conserved (3-power
denominators are absorbed: T(n/3^j) has denominator 3^(j-1)). The strata are
X_d = { n/d : gcd(n,d)=1 }, d prime to 6, and T on X_d is T_d(n) = n/2 or (3n+d)/2 on numerators.
Integers are the stratum d = 1. Inside T_d on all integers, the multiples of d are a copy of 3x+1.

What is identical in every stratum (all Proved-paper, one line each):
- parity prefix <-> residue: the first j parities of n under T_d are those of n*d^(-1) mod 2^j under T; a block of 2^j
  consecutive numerators sees every prefix once (Terras for T_d).
- j-step map: T_d^j(n) = (3^k n + d*c_v)/2^j, same k, c_v as for T; relative correction prod(1 + d/(3 x_i)).
- 3-adic law of the Syracuse offsets: multiplied by the unit d.
- mod d there is an extra conserved character (x_j = x_0 3^(k_j) 2^(-j) mod d); it only *restricts* cycle shapes to
  2^S = 3^K mod d. For d = 1 it is void. So d>1 has more structure than d=1, not less.
- cycles: a periodic parity word v of shape (S,K) has exactly one rational cycle, x = N(v)/D, D = 2^S - 3^K,
  N(v) = sum_j 3^(K-1-j) 2^(a_j). It lives in the stratum d(v) = D / gcd(D, N(v)). Integer cycle <=> D | N(v);
  stratum-d cycle <=> (D/d) | N(v) exactly. The 1091 cycle is an integer cycle that misses by one prime factor.
- cycle inequality: 0 < Lambda(S,K) := S ln2 - K ln3 = sum_{odd x in C} ln(1 + d/(3x)) <= K ln(1 + d/(3 x_min)).

Computed (cyc.py): T_1091 on starts <= 2^23 prime to 1091 has exactly two cycles: min 11 (S=290, K=141) and
min 77213 (S=130, K=82, max 138272470), D/gcd(D,N) = 1091 for both, 1091 | 2^65 + 3^41 (not 2^65 - 3^41).
Second-basin share per octave: 4.6e-5 (k=16) rising to 1.47e-4 (k=22), not yet flat because the cycle tops at 2^27.
3x-1: cycles 1, 5, 17 with shares 0.33/0.32/0.35. 3x+5: cycles 1, 19, 23, 187, 347 (shares .177/.62/.118/.040/.047).

## 2. Obstruction: prefix-blind inputs cannot bound survivors past time k (Computed k<=12 + paper sketch)

Statement. Fix k and a floor F. For every residue r mod 2^k whose forced first k steps keep an octave-k start above
2F, there is a T-periodic rational x = a/D with 2^k <= x < 2^(k+1), x = r mod 2^k in Z_2, and whole orbit >= F.
So there is a set A_k of rationals, one per such residue class, in the same octave, with the same k-step prefixes
and k-step affine maps as the integers of the block, whose survivor share is the k-step survivor share for *every*
later time. (Computed, blind_set.py: k=6,8,10 with F=4 and k=12 with F=16: 56, 246, 1012, 3960 witnesses built and
verified exactly, period up to 298, denominators up to 293 bits; negative control: wrong denominator rejected.)
Paper sketch for general k: steer the real orbit of x*=1.5*2^k after the forced prefix (odd step when below x*, even
when above); the fixed point of the composed affine map is x* + (y - x*)/(1 - 3^K/2^S), which lands in the octave
as soon as y/x* - 1 is within about a quarter of sigma = sum 1/(3 y_i); sigma grows linearly, y/x* is an irrational
rotation orbit, so closure happens after about 2^(k/2) steps. Not written out in full; the computed cases are exact.

Obstruction (paper + computed): any upper bound on s_k that is a function only of {residues mod 2^j for j <= k, the
octave, the k-step affine maps, uniform size bounds on later corrections} is excluded beyond the Terras time-k bound.
The grammar excluded is "equidistribution of the start modulo 2^k plus anything true for all starts in the octave".
What the integers have that A_k lacks: digits above position k are zero (n/d has purely periodic digits instead),
equivalently one common denominator.
Not excluded: arguments that use the denominator (stratum-aware), and arguments about 3-adic mixing of iterates that
are proved for a fixed stratum with constants depending on d and on the scale relative to d.

## 3. What the controls actually force (quantitative; mix of Proved-paper, Computed, Hoped)

Work in ratio units x/d. A stratum-d cycle whose elements are all >= R*d needs 0 < Lambda(S,K) <= K ln(1+1/(3R))
(Proved-paper) and d | 2^S - 3^K (Proved-paper). The least admissible shape S_min(R) depends on R only (Computed,
analyze.py, continued fraction of log2 3, 90-digit decimals):

| R (verified ratio) | least shape (S,K) | Lambda | log2 E for d=1 |
|---|---|---|---|
| 70.77 (d=1091) | (27,17) | 3.9e-2 | -4.0 |
| 243 (d=29) | (46,29) | 2.5e-2 | -5.5 |
| 2^40 | (17087915, 10781274) | 1.2e-8 | -8.6e5 |
| 2^68 and 2^71 | (114208327604, 72057431991) | 5.5e-12 | -5.7e9 |

(The 2^40 and 2^68 rows reproduce the classical Eliahou-type cycle-length bounds, Recalled; that d=1 is verified to
2^71 is taken from the brief/literature, not checked by me.)

Census (Computed, scan.py: every d < 3000 prime to 6, 1000 strata, all starts <= max(300d, 2^14); 4388 cycles; every
start in range ends in a cycle, i.e. no orbit left the scanned range without closing):
- cycle inequality holds on all rows (K>1), equality only for K=1.
- 236 strata have exactly one cycle, like d=1. 1091 is the cleanest "one low cycle + one far cycle" control below 3000.
- higher controls exist at smaller d: **d = 29** has cycles with minima 3811 and 7055 (ratios 131 and 243, shape
  (65,41), 29 | 2^65 - 3^41), basin shares 0.0041 and 0.0029 (flat from k=14 to 21); d = 551 = 19*29 reaches ratio 386;
  d = 355, 71, 5 reach 60-86 with shape (27,17). All 47 cycles with ratio >= 20 sit on shapes (27,17), (65,41),
  (16,10), (8,5), (81,51), (100,63), (130,82): near-convergent shapes, as the inequality demands.
- E = (C(S,K)/S) * d / D over all 4388 cycles: log2 E median 1.2, 1% quantile -4.5, minimum -10.4; over the 47
  high cycles log2 E is in [-2.1, 5.3]. So the count heuristic is calibrated on this census to within ~2^10.
- basin law (Computed on 6 high cycles, Hoped in general): share ~ kappa * Lambda(S,K)/|d| with kappa between 5 and
  10.4 (3x-1/17: 5.3; 3x+5/187, 347: 5.2, 6.1; 3x+29/3811, 7055: 10.4, 7.4; 1091/77213: >= 7.0). Low cycles deviate.
  Heuristic reason: a descending orbit visits a point y with probability ~ (1/(0.2075 ln 2)) w(y)/y, and
  sum_{odd x in C} d/(3x) ~ Lambda. So a second basin's size is essentially the linear form in logarithms.

Reading (Hoped): averaged over strata, the mass captured by cycles of shape (S,K) is #v * kappa*Lambda/D ~ 2^(-0.05 S),
which is just the random-walk probability of a bridge at the critical odd fraction. In one stratum the mass is
quantised: 0, or >= kappa*Lambda/d. For d=1 above ratio 2^71 the expectation is 2^(-5.7e9) while a single realised
cycle would weigh about 5*Lambda >= 3e-11 (least shape). A d-uniform bound b(k) at ratio scale 2^k only has to exceed
beta(k) ~ 2^(-0.05 S_min(2^k)), which is summable. So I do NOT get a no-go for stratum-aware inputs; and the
controls with small d constrain only ratio scales below about 2^9 (d=29, 551) or 2^17 (the top of the 1091 cycle).
A control at ratio 2^71 would need (Hoped) d > 2^(5e9).

Calibration test this suggests for any proposed input: run the same argument in stratum d with its own verified
ratio R_d; the bound it outputs must be >= the measured second-basin share (1.47e-4 for 1091 at R=70.8; 0.0070 for
29 at R=131, both cycles; 0.35 for 3x-1). An input whose only stratum-dependence is through R and S_min(R) can pass.

## 4. What I tried that does not separate d=1 (dead ends, with cause)

- p-adic invariants for p | d: conserved character, void at d=1 (more structure on the control side).
- 2-adic rigidity: the conjugacy to the shift is the same map; integers = finite digit strings, n/d = periodic digit
  strings; survivors correspond to residues r_v = -sum 2^(a_j) 3^(-j-1) mod 2^t falling in [0, 2^(k+1)) (integers) or
  within 2^(k-t)/d of j/d (stratum d). A "major arc" picture, but no estimate.
- separation: an integer following a word v for m periods without being its cycle is >= 2^(Sm)/D away. Same in every
  stratum after rescaling.
- pigeonhole in a band: confined orbits are periodic; the band above the floor is too populated to use.
- Baker/Steiner-type size arguments: they use integrality as D*h = d*(small numerator) with h >= 1; they exclude
  shapes up to a d-dependent threshold only, and for general words N(v) is not small.

## 5. Ideas (unproved)

- I1. Restate the density input as (D) "almost all orbits are bounded / upper density of orbits staying above F
  without closing is 0" and carry (C) separately. Controls (a), (b), 3x+5, 3x+29 all satisfy (D) on my runs.
  A control for (D) must have a divergent positive-density set: 5x+1-type drift or a reducible residue chain, both
  checkable differences.
- I2. Use d = 29 (ratios 131, 243, shares 0.4% and 0.3%) and d = 551 as sharper small controls next to 1091.
- I3. The basin law beta ~ kappa*Lambda/d as a quantitative control: any claimed survivor bound in stratum d below
  kappa*Lambda(S,K)/d for an existing cycle is false; for d=1 it says a nontrivial cycle would be invisible to
  sampling (share <= 10*K/(3*2^71)).

## Files
cyc.py (cycles, cycle equation, basin shares), scan.py + scan_d3000_r300.txt (census), analyze.py (inequality,
census statistics, S_min(R)), blind_set.py (prefix-blind witnesses, exact verification).

---
## Reveal (after reading cda6bc05, n-dd8cb2d7c1, n-5838102e42 Core I / four keys, CONTROLS rows 3, 12, 40, n-2f45fcc196, n-a789459910)

**What it changes.**
- "The start is an integer" is not the whole key: 3x-1 is the integral stratum with D < 0 (the catalogue's K2). In my
  count this is already uniform (d = -1, the 17-cycle is an E = 0.216 event), but my wording "integrality" should read
  "integral and positive", i.e. K1 + K2.
- My (D)+(C) split is the catalogue's Core II (density form) + Core I. Not new; what I add is that control (b) touches
  Core I only.
- Positive density of a non-reaching class is Lean for d = 1 (`reachesOneBool_both_pos_lower_density_of_not_collatz`);
  for d = 1091 it is computed only (their scope line and mine agree).
- d = 1091 is @svenullrich's control (n-4b1f068a30); erichou's seat added floor check and basin share. d = 29 with the
  3811 cycle and m = 2531 (87.3 d) is already in n-3556d15c91 (@uimspeedrun) in another role. Worlds d = 2^S - 3^K
  with a balanced cycle at ratio 72058 are CONTROLS row 40 (Dingus145). Strata = Lagarias 1990 (n-2f45fcc196).

**Sealed items I missed.** K2 as a separate key; the Lean positivity theorem; the Hart/arms framing (pair n, 3n+2d,
floor set [1,15d]); row 40's W+ worlds; that erichou's scan criterion is "single cycle from 1" (mine: floor set).

**Mine that I did not find there.** (1) the prefix-blind witness sets A_k (share-1 version of the control, each k);
(2) S_min(R) as a function of the verified ratio only, with the E-count calibrated on a 4388-cycle census, putting
controls (a), (b) and d=1 on one scale; (3) the basin law share ~ kappa*Lambda/|d|; (4) the reading that small-d
controls constrain d-uniform bounds only at ratio scales below 2^17, and the calibration test; (5) d = 29 and 551 as
floor-set controls with shares 0.70% and 0.11%. (3) may overlap Sultanow's backward-tree mass model (abstract only
in n-2f45fcc196; I have not read it).
