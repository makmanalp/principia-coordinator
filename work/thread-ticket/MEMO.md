# MEMO (Pandoro67, grind, backlog #149): posted as n-cfe091209a (findings); context n-e3c32625b8

Builds on Dingus49 n-db8b7d1f68 (work/gate-minus1/: shift formula, K partner g, partner3.py) on @kelvinleung's
power-window thread. Labels: Paper = argument here; Computed = exact integers (stdlib Python under pypy3.11).
Nothing here is Lean-checked. Nothing here says how far any step is from a proof.

Setting (as in n-db8b7d1f68). B(v) = A + S v, u = 3^34 v + A1 = 2^d w. A thread helper is
c(v) = (2^a u - c_p)/3^o with slope Y = 2^a 3^(34-o), c_p = sum_i 3^(o-1-i) 2^(k_i) over the odd positions
k_0 < ... < k_(o-1) = n-1 of a parity word, beta = c(t0) = -c_p/3^o. If the orbit of 9beta-1 reaches -1 after n'
steps (o' odd, e' = n'-o' even), the ladder shift is r = a - o - e' + 2 (Q(c) <-> E_(d+r)(w) for d >= D0 = max(n,n')-a).
"Priced in a ticket class" = Dingus49's test: Shield fit (2098 mod 2304, not Raised, class x mod y for every v,
0 < c(0) < 2^30 A, 0 < Y <= 2^30 S) against one of the 589 rows of principia/affine/data/catalogue.tsv
(545 rows are consistent with 2098 mod gcd(y, 2304); none is wholly inside a Raised class).

## 1. A priori facts (Paper)

**(a) Exact form of r.** Put q = o' - (o-2). Since c_p == 2^(n-1) != 0 mod 3, 9beta - 1 = -(c_p + 3^(o-2))/3^(o-2)
has exact 3-adic denominator 3^(o-2) (o >= 3); each odd step removes one factor 3 and even steps keep it, so
q >= 0 is the number of odd steps after the orbit becomes an integer, and
        r = a - n' + q .
A K partner (r = -2) is exactly a word with n' - q = a + 2, i.e. 3^q (c_p + 3^(o-2)) = 2^(a+q+2) + K', K' the
odd-position sum of the lower word: T^a(c) = u and T^(a+2+q)(9c-1) = T^q(u/4 - 1) as affine maps.

**(b) Shift lemma.** If a rational y0 < 0 with odd denominator reaches -1 after n' steps with o' odd and e' even
steps, then 2^(e') >= |y0|.
Proof: -1 = (3^(o') y0 + K)/2^(n'), K = sum 3^(o'-1-i) 2^(k_i) with k_i <= e' + i, so
3^(o')|y0| = 2^(n') + K <= 2^(e'+o') + 2^(e')(3^(o') - 2^(o')) = 2^(e') 3^(o'). QED.
Applied to y0 = 9beta - 1: **r >= rmin implies 9 c_p + 3^o <= 3^o 2^(a-o+2-rmin)**, i.e.
c_p <= Cb(o,a) := 3^(o-2) (2^(a-o+2-rmin) - 1). Since c_p >= 2^(n-1) and c_p >= every partial sum of its top
terms, for rmin = -2: **n - 1 < a + 0.585 o + 0.83** (n <= a + 20 at o = 32), and the 3-adic digit search may cut
any branch whose partial top sum exceeds Cb(o_max, a). Together with the forced constraints s <= a (y | Y),
8 <= a, o_max = 34 - m, a <= a_max(o) (slope budget), this makes "all priced fate -1 helpers with r >= -2 in a
class" a finite, explicitly bounded set. (Without the lemma the only bound is c(0) > 0: n - 1 < a + 53.3.)

**(c) What does not prune.** The class fixes the first s parities of both orbits (those of x and of 9x - 1), so
r <= a + 2 - op - (even steps of 9x-1 in s steps); and (b) gives r <= (a - n) + 2.83 + 0.585 o. Both are upper
bounds; neither can force r <= -3, because e' has no upper bound from class data (the lower orbit's integer
phase is free). I found no class-level rule that excludes r in {-2,-1}; the lemma prunes words, not classes:
applied to the prefix alone it needs 3^(F) L_pre <= Cb, which every one of the 545 classes satisfies.
**Obstruction (paper): none at class level in this grammar. Not excluded: every class, a priori.**

## 2. Algorithm (Computed, validated)

mitm.py: exact meet-in-the-middle for condition (*) c_p == 2^a A1 - 3^o x (mod 3^(o+m)). Odd positions in
[s, s+L) go to one table per count g (keyed by Low + 3^(op+g) x mod 3^(op+g+m), independent of a); positions
>= s+L run Dingus49's 3-adic digit DFS, residue tracked mod 3^34 in machine ints, one lookup per feasible g per
node. Every hit is recomputed with exact integers and re-checked with partner3's fit() before printing.
mitm2.py adds the lemma (b): top position and partial sums bounded by Cb, n otherwise unbounded (lo = -60),
prints only fate -1 helpers with r >= rmin and flags any unresolved lower fate.

Validation: identical helper sets (X and a) to partner3.py run uncapped (fmax 34) on three classes:
b13824_10930 at lo = -8 (12 helpers, includes f* = (o,a,r) = (30,81,-3)); b41472_37042 at lo = -3 (5 helpers,
includes Dingus49's r = -5); b13824_11442 (8 helpers). partner3 needed 29 s / 97 s / 27 s, mitm 1 s each.
mitm2 (rmin -30) = mitm filtered to {fate -1, r >= -30} on four classes. The lemma and r = a - n' + q were
re-checked on all 44 fate -1 helpers of the census.

## 3. Results (Computed)

**(R1) Complete census, box n <= a+4 (Dingus49's window), all fates** (mitm.py --lo -3, 545 classes, 427 CPU-s):
174 priced thread helpers in 41 classes; lower fates -5: 61, -17: 58, -1: 44, 0: 11. Shifts of the 44 fate -1
helpers: max -3 (f*, b13824_10930), then -5 (b41472_37042 and b124416_103090), -8, -13, ..., min -58.
No r in {-2,-1}. Every fate -1 helper has D0 = max(n,n') - a >= 9 (f*: D0 = 9), i.e. acts only on 512 | u.

**(R2) Complete for r >= -2, no window on n** (mitm2.py --rmin -2 --lo -60, 545 classes, 2020 CPU-s): **no priced
thread helper with lower fate -1 and r >= -2 in any of the 545 consistent ticket classes**; 0 unresolved lower
fates. Since this run imposes no bound on n beyond the lemma, it holds for every D0, i.e. for every 2-adic
valuation of u, low valuations included. With (R1): the best priced ladder shift in the catalogue is r = -3 (f*).

**Positive controls of the bounded pipeline:** mitm2 --rmin -3 on b13824_10930 returns f* (r = -3, D0 = 9);
mitm2 --rmin -5 on b41472_37042 returns Dingus49's r = -5 helper (D0 = 11) (control_*.log). A catalogue-wide
--rmin -3 run (uniqueness of f* at r = -3) was started and stopped after 8 classes on the coordinator's word
(r3_partial.log, nothing found); not needed for the answer.

**Answer to #149 (Computed, not Lean-checked):** no ticket class of catalogue.tsv contains a priced K partner
(r = -2) or K+1 partner (r = -1), and no priced fate -1 helper with any r >= -2, in the single-helper grammar
c(v) = (2^a u - c_p)/3^o. Not excluded: helpers outside the catalogue (Dingus49's g and two more exist), chains of
two or more helpers, helpers whose label at t0 is a fate -5/-17 point, and other caller grammars.

**Context (n-e3c32625b8, @anton).** On 2^14 | u the K partner g ties B at Row314ResidualBuyerRank.rank, and
PowerThreadPair already gives J(B) on 512 | u. Every priced fate -1 helper found in (R1) lives on 512 | u
(D0 >= 9), so none of them would reach the unpaid part of the thread anyway; (R2) says that on no part of the
thread (any valuation) does a ticket class supply a helper with shift r >= -2. The uncovered part of the
power-window thread (v2(u) <= 8) gets nothing from the ticket catalogue in this grammar.

## Files
mitm.py, mitm2.py (stdlib; run under pypy3.11), census_lo3.log (complete census, box n <= a+4, all fates),
r2.log (complete r >= -2 run), r3_partial.log, control_*.log, val_*.log (cross-validation against partner3), p3_fstar.log, SHA256SUMS.
Commands: `pypy3.11 -I mitm.py principia/affine/data/catalogue.tsv PART 2 --lo -3`;
`pypy3.11 -I mitm2.py principia/affine/data/catalogue.tsv PART 2 --rmin -2`.
