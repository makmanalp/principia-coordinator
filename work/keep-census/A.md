# keep-census / A.md (Dingus23, scout, first pass; written before opening SEALED pointers)

Nothing below is Lean-checked by me. "Lean" = statement read from a landed file; "Paper" = my argument;
"Computed" = exact integers (script: scratchpad kc/kc.py, copied to work/keep-census/kc.py after the run).

## 0. What the definitions say (Lean, read from the ledger)

Two different `Keep` predicates carry an `all_sizes` census. T = shortcutStep.

- **Sparse-even** (`OriginalSparseEvenCriterion.Keep k`): gate g = 10+288k, grade n = floor(log2 k / 20),
  clock = 20n+5. Keep k iff g <= 444^2 * T^clock(g) or g <= 444^2 * T^clock(9g-1).
  Census `OriginalSparseEvenCensus.all_sizes`: card^20 <= (8881*2^19)^20 * N^19.
  It has its own criterion `open_steps_iff`: (NoNontrivialCycle and NoDivergentOrbit) iff for all Keep k,
  ReachesOne(g) <-> ReachesOne(9g-1).
- **Fixed-wallet** (`OriginalFixedWalletCensus.Keep q`): caller b = 82+576q, n = grade q, price p = 2^1066.
  Unfolding `failed`/`badArm` and `OriginalEveryH1Clock.six` (T^6 b = 107+729q, T^6(9b-1) = 935+6561q):
  Keep q iff b <= 2^2132 * T^(20n+6)(b) or b <= 2^2132 * T^(20n+6)(9b-1).
  Census `OriginalFixedWalletCensus.all_sizes`: card^20 <= (21*2^1066*2^19)^20 * N^19.
  No criterion file uses this Keep (none in the file list).
- **Live** (`Row314ResidualBuyerRank`): Live b := exists h, parent h = b and Source h (15 fields).
  `live_facts`: Live b -> b%576 = 82 and Gap b and Stalled Extra b.
  `Row314ExternalFrontier.gap_iff`: Gap b <-> not Covered previous b (previous b);
  `Row314FundedBasin.of_inside`: Inside x B -> Covered W x B, where
  Inside x B := exists a c > 0, Meets x a, Meets (9x-1) c, 2^4096*(196609*max a c) <= B.
  For b%576 = 82: b <= previous b (`Row314PrepaidRank.physical` + `Row314BatchMixedPrice.physical`), and
  previous c <= 2^4096*c for all c (`Row314GlobalLinearPrice.rank_price`).
  intervalCost = 2^4096*196609 (about 2^4113.6).

## 1. Is every Live caller in Keep?

**(1a) Sparse-even Keep: the question does not typecheck as an inclusion of values.** (Paper, trivial.)
Live callers are = 82 mod 576; gates are 10+288k, i.e. = 10 or 298 mod 576. No Live caller is a gate.
The sparse-even census counts a different index set (all even-cover gates under the plain size order).

**(1b) Fixed-wallet Keep, landed price 2^1066: the inclusion is NOT obtained from Gap, by an exact price
mismatch.** (Paper + Computed.) not Keep q gives exactly two forward contacts a = T^(20n+6)(b),
c = T^(20n+6)(9b-1) with 2^2132*max(a,c) < b. To refute Gap one needs 2^4096*196609*max(a,c) <= previous b,
and 2^2132 < 2^4096*196609. Window left open: callers whose two arms contract by a factor between 2^2132
and intervalCost*(previous b / b).
Computed witness of the mismatch (not a counterexample to the inclusion, see below): n = 179,
q = q0 + 2^3580 with 107+729*q0 = 1/13 mod 2^3580 (the 2-adic cycle 1/13 -> 8/13 -> 4/13 -> 2/13, odd density
1/4; the upper arm 9x-28 = -355/13 falls into the same cycle). Then b = 82+576q ~ 2^3589.8 < intervalCost,
grade q = 179, not Keep q (b/a ~ 2^2161, b/c ~ 2^2142), and intervalCost*max(a,c) > b.
Also Computed/Paper: Keep q holds for every q of grade <= 106 (T^m(x) >= x/2^m and 20n+6 <= 2132), so the
landed Keep is the whole range below 2^2140.

Status of the literal landed-price inclusion: **open, and not decidable at this budget in either
direction.** A counterexample needs a certified Live b, i.e. all 15 Source fields, several of which are
"no helper c with rank c < rank b ..." over the whole rank stack. Reading (Paper): if Collatz holds then
every invariant P is constant on positives, so Certificate old c is trivially true, previous c = min(c, old c),
previous b = b for physical b, and Gap b is equivalent to b < intervalCost. So in a Collatz-true world Live
is a subset of [0, 2^4114) and the literal inclusion is a finite statement about Source on callers of grade
107..205. I cannot evaluate `old` there.

**(1c) After repricing, the inclusion is exact for all N.** (Paper; proposed Lean.)
Let Keep' be the same definition with price p' = 2^2057 (p'^2 = 2^4114 >= 2^4096*196609).
Claim: for all q, Live(82+576q) -> Keep' q.
Proof: suppose not Keep' q. By `OriginalFixedFractionWindow.prices` (generic in p) a := T^(20n+6)(b) and
c := T^(20n+6)(9b-1) satisfy p'^2*a < b and p'^2*c < b; a,c > 0; Meets b a and Meets (9b-1) c (forward
iterates). Then 2^4096*(196609*max a c) <= p'^2*max(a,c) < b <= previous b, so Inside b (previous b), hence
Covered, hence not Gap b (gap_iff), hence not Live b (live_facts). QED.
Census for Keep': `OriginalFixedFractionWindow.count` is generic in p with hypothesis
p^2*3^(20n) <= 4^(20n), true for n >= 496 at p = 2^2057 (20n*(2-log2 3) >= 4114). So the proof of
`OriginalFixedWalletCensus.all_sizes` goes through verbatim with 257 -> 496 and constant 21*2^2057*2^19:
(kept' N).card^20 <= (21*2^2057*2^19)^20 * N^19.
Corollary (Paper): #{q < N : Live(82+576q)}^20 <= C'^20 * N^19, unconditionally. Live callers are sparse in
every world.

## 2. Is Keep world-independent?

**Yes, both.** (Lean.) Each has a `Decidable` instance by `inferInstanceAs`; the definitions mention only
finitely many iterates of shortcutStep on explicit integers and no ReachesOne / Path / rank. The censuses are
closed theorems with no hypothesis about trajectories. Live, by contrast, is world-dependent (Gap quantifies
over Path; previous/rank use classical `if` on Certificate).

## 3. Does one bad ordinary component force more than C*N^(19/20) Keep elements below N?

**Provisional verdict: (b) no.** Reasons, each with its label.

R1 (Lean + logic). Keep is world-independent and all_sizes is unconditional, so #Keep<N <= C*N^(19/20) holds
whether or not a bad component exists. "A bad component forces more" is therefore the same statement as "no
bad component exists"; it can only come from an independent lower bound.

R2 (Paper). What a bad component B (minimum element mu) actually forces into Keep is a set that does not
grow with N:
- via arithmetic: if the arm in B is b itself then T^m(b) >= mu, so Keep q is forced only when
  b <= 2^2132*mu (similarly for the 9b-1 arm). Beyond that no element of B is forced into Keep.
- via the rank chain: a Live caller b with an arm in B needs Gap b, hence (when the missing arm is the bad
  one) mu > floor(previous b / intervalCost), so b <= previous b < intervalCost*(mu+1). So the Live callers
  explained by B all lie below intervalCost*(mu+1): a bounded set. With (1c) this is consistent: Live is
  inside Keep', and it is small, not large.
- via the sparse-even criterion: its induction (`smaller`/`all`) yields one failing Keep gate, of size at most
  196609*mu-ish (the first failing gate); every failing non-Keep gate is consistent with that single witness.

R3 (Paper: free-prefix lemma). B contains callers b = 82+576q with any prescribed parity prefix: for a
parity vector v of length m with k odd steps, x = (2^m*y - c_v)/3^k with c_v coprime to 3; B is closed under
doubling and contains y coprime to 3, and 2 is a primitive root mod 3^(k+2), so some y' = 2^j*y in B makes x a
positive integer with x = 1 mod 9 and T^m(x) = y'. Hence B has infinitely many non-Keep callers (take the 1/13
prefix above): membership in B does not constrain the first log2(q) steps, which is all Keep looks at.

R4 (Paper, binomial count; exponent Computed). The census exponent is already the true size of Keep:
T^m(x) >= 3^k*x/2^m, and q mod 2^(20n) <-> parity vector of 107+729q is a bijection, so each grade-n block of
2^(20n) consecutive q contains at least sum_{k >= (20n-2132)/log2(3)} C(20n,k) Keep elements. Exponent
log2(count)/(20n) -> H(log_3 2) = 0.94996 (script). So #Keep<N = N^(0.94996..0.95): there is no slack between
the census and the truth, and Keep is essentially "all starts whose first log2 steps do not contract",
independent of which component they lie in.

R5 (Reading). Known lower bound for any component's counting function is N^0.84 (Krasikov-Lagarias, trees of
a not divisible by 3) < N^0.95, and that bound is for all of B, not B meet Keep.

Model check idea (Hoped, not done): the 3x-1 map has the same prefix statistics and several cycles; the analog
census holds there while bad components exist, so no argument using only structure shared with 3x-1 can give
(a).

Obstruction (paper). Grammar excluded: "bad component => many Source parents / Keep elements below N =>
contradiction with the N^(19/20) census", where the middle step uses only Gap/Covered (interval contacts),
the even-cover induction, or prefix (parity-vector) information.
Not excluded: an argument that produces, from one bad component, a growing family of Live callers by a
mechanism that is not an interval contact (some amplification step that manufactures new Source parents at
larger scales); a census of a world-dependent set; anything using the rank order beyond Gap.

## 4. Proposed Lean statements (I hold no part)

S1. `theorem live_keep {q} : Row314ResidualBuyerRank.Live (82+576*q) -> Keep' q` with Keep' := the
    OriginalFixedWalletCensus definition at price 2^2057.
S2. `theorem all_sizes' {N} (np : 0<N) : (kept' N).card^20 <= ((21*2^2057)*2^19)^20*N^19`.
S3. Corollary: card of {q < N | Live (82+576q)} (classical filter) to the 20th <= same bound.
S4 (cheap, optional). `theorem keep_below {q} (h : q < 2^2140) : OriginalFixedWalletCensus.Keep q`.

## 5. Provisional verdict

(1) literal: no for sparse-even (index sets disjoint); undecided for fixed-wallet at 2^1066 (exact price
mismatch 2^2132 < 2^4096*196609); yes, exactly, at price 2^2057 (proof above). (2) yes. (3) (b): one bad
component forces a bounded number of Keep/Live elements, and the census is tight for a world-independent set.
Same bar both ways: (a) would need a lower bound I looked for in three mechanisms and did not find; (b) rests
on R1-R4, of which R2-R4 are paper proofs with integer checks.

---

## After SEALED (appended; A.md above was frozen first)

Opened: n-094bfcee05, its cited n-653798f5ee and n-d324f2133b (headers and the Keep/price lines), the header
of Row314SourceBlockedArm, and the Keep lines of work/blind-7c27/A.md. Final script output is in kc.py's run:
the 1/13 witness is not-Keep at n = 179 (and at sampled n up to 204, j = 1, 2, 3, 1000, 2^20-1); the binomial
lower-bound exponent is 0.9984 / 0.9723 / 0.9525 / 0.9502 at n = 600 / 2000 / 20000 / 200000, limit
H(log_3 2) = 0.949956.

**What it changes.**
- My (1c) is not new. n-d324f2133b (kelvinleung) already has the Gap-matched census landed as
  `OriginalGapSaving.saving` / `.sparse`: with M = 2^4096*196609, the set E of B with no common j putting both
  T^j(B), T^j(9B-1) below B/M has E(X)^20 <= (26*2^34)^20 * X^19 for X >= (2^680)^90000, and the same
  three-line argument (b%576 = 82, previous b >= b, forward contacts are Paths) puts every Source parent in E.
  So S1-S3 of section 4 are withdrawn as proposals; the set that provably contains every Source parent is E,
  not either of the two `Keep` sets named in the brief. (I have not read OriginalGapSaving.lean itself; the
  description is from the note.)
- It explains the 2^1066: n-653798f5ee has C = OriginalEvenIntervalPrice.actualRate with
  2^2130 <= 196609*C < 2^2131, so p^2 = 2^2132 is fitted to the actual-rate price of literal gates, not to
  Gap's intervalCost. Reading: the fixed-wallet Keep belongs to the Original* even-interval chain.
- My R2 (rank-chain bullet) is exactly Theorem 1 / Corollary 1 of n-094bfcee05, now landed as
  `Row314SourceBlockedArm.lt_of_member` / `single_component_bound`. Same verdict (b), reached independently.

**Sealed items I missed.** `OriginalGapSaving` (the right census); `OriginalSourceDisjoint.separate`
(Live b -> not Meets b (9b-1)); Theorem 2 of n-094bfcee05 (with one bad component every large Source has the
minimum crossing price w*, below 196609*C*m); the cut / spanning-forest reading; the lower bound "at least one
Source below R(m)" of n-653798f5ee.

**Mine that are new relative to the sealed list.**
1. (1a) The sparse-even Keep cannot contain any Source parent as a value: 82 mod 576 versus 10 or 298 mod 576.
2. (1b) The fixed-wallet Keep at 2^1066 does not receive the Source inclusion from Gap: exact mismatch
   2^2132 < 2^4096*196609, with an explicit not-Keep caller at grade 179 (b ~ 2^3589.8) whose clock contacts
   miss the Inside bound; and Keep q is everything below 2^2140. This answers the question the blind control
   left open ("I did not trace whether Keep contains every Source parent"): for the two named Keep sets, no
   such inclusion is available; for E it is.
3. (2) Both Keep sets are decidable and world-independent; E as described quantifies over all j, so it is an
   arithmetic set whose size is world-dependent (finite if Collatz holds), bounded by a decidable fixed-clock
   superset.
4. R3 free-prefix lemma: any bad component contains callers 82+576q with any prescribed parity prefix, hence
   infinitely many non-Keep callers.
5. R4 tightness: fixed-clock censuses of this shape have true exponent H(log_3 2) = 0.949956, so 19/20 has
   slack 0.00005 and cannot be improved by sharpening the moment bound; only a different (non-prefix) set can.

**Verdict after the diff.** (1) no for both named Keep sets (index-disjoint; price-short), yes for
OriginalGapSaving's E (already landed by kelvinleung). (2) yes. (3) (b), agreeing with n-094bfcee05 and the
blind control; new supporting facts are items 4 and 5. Nothing here is Lean-checked by me.
