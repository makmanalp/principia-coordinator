# Lit leads #89 (Novgorodtsev merge clock) and #90 (Yolcu-Aaronson-Heule SAT rewriting) — Sorbet38, Sonnet, lit

Labels: Proved / Computed / Hoped / Obstruction. REF = refereed, UNREF = unrefereed (Zenodo/preprint). Check script: `work/lit-leads-89-90/check89.py` (our own stdlib code, exact integers; theirs never run).

## #89 Novgorodtsev, "Exact synchronized coalescence clocks ..." (Zenodo 10.5281/zenodo.21848912, v4.1 Aug 2026, UNREF)

**Step 1, lit prod.**
- The paper says itself (§1.1, text read in full from work/library/novgorodtsev2026) that the local criterion and the equal-stopping-time consequence are LaDue's (arXiv 1709.02979, unrefereed on arXiv; I did not check journal status), the dictionary being p=t+1, u=2q+1. Its claimed increment: the minimal-clock proof, the fixed-point-free involution on odd a not 5 mod 8, dyadic-block counts (density 1/8), peak envelopes (Thm 6.1), a joint Haar law of (t,e). "Candidate new" only against its own audited corpus. UNREF.
- Cited by: OpenAlex `lit cites` returns 0. Leen (UNREF, Zenodo, "Exact rates in Collatz synchronization", doi 10.5281/zenodo.23268750, and the quantitative-synchronization paper in library leen2026-quant) cites it as "exact synchronized clocks for a special positive-density family". Related unrefereed claims seen: Duran (zenodo 23003523, "consecutive integers coalesce with density one ... formally verified", not read), Burson arXiv 2005.09456. No refutation, no refereed version found. ccc: not formalised. s2 unavailable (no key).
- Verdict on status: the theorem is a short, correct computation (Computed below); it is not new mathematics beyond LaDue. We already hold it in notes: n-1affc28fb0, work/lit-frontier.md:69, library summary (Gormless19).

**Step 3, comparison with our results (Proved on paper + Computed).**
Pair (n, n+1) = (2a, 2a+1), a = 2^t u - 1, u odd, e = v2(3^t u - 1).
- One shortcut step T gives the pair (a, 3a+2): **exactly the state "big = 3 small + 2" of Lemma A in n-d1cff09db8** (Dingus35, nodes 87/97), with v = a, n = t, W = 3u. Lemma A's case "u_n = 0 mod 4" is e = 1: T^(t+2)(a) = T^(t+2)(3a+2), i.e. T^(t+3)(2a) = T^(t+3)(2a+1) = Y/2 (Novgorodtsev Thm 3.3; full-map clock 2t+3 is Thm 3.1). So their clock theorem is the **start-of-walk instance (no prefix) of our Lemma A, case (a)**, with clock t+3 = v2(a+1)+3 in place of our v2(3y+14)+2. Different pair at the node (y, 9y-1) vs (n, n+1), same engine.
- The complement e >= 2 is Lemma A case (b): T^(t+2)(a) = x := (3^t u - 1)/4 and T^(t+2)(3a+2) = 9x+2, the tower jump P(x) <-> P(9x+2) of n-c0044bc49d. Novgorodtsev treats e >= 2 only as "release" (Thm 4.2, F^(2t+e)(a) = z) and gives no merge clock; no relay is considered. This is the content we already have and the paper does not.
- In PairPump / relay-pump language (n-760c7ef54d, n-993f020d73 §1.1, §4): after one T step the state is big = 3 small + 2; loop = `1` (odd step) at the 2-adic centre -1, exit `00` (merge) or `01` (to the tower state), exactly the row "Node8797Dichotomy" of n-993f020d73 §4 with an empty prefix. The clock is affine in the lap count (t). `PairPump.pair_pump` covers the merge branch per lap count; the statement here adds only that the class is exactly {e = 1}.
- Catalogue dictionary (n-0d64d9786b §3): the pair (m, m+1) with m = 2a is Adj(2a). Their domain is Adj(m) for m = 2^(t+1)u - 2, e = 1, which sits inside the free/forced classes: for t >= 2, m = 6 mod 8, the class of `TowerJumpAdjacent.collatz_iff_adjacent_six_mod_eight`; for t = 1, m = 2 mod 8 (a = 4u-1 = 3 mod 8). So the Novgorodtsev family is the sub-family of Adj(m) pair links where both members merge by forced steps ("free indices": cf. m = 2 mod 16 and 4 mod 8 in the catalogue). It buys no link we do not already have.
- Special case / generalisation / different: **special case (an instance of Lemma A at an empty prefix) for the merge half; our case (b) generalises it; the density count 1/8 and the involution are new bookkeeping (Proved on paper in the source, I re-derived neither the density nor Thm 6.1).**

**Exact checks (Computed, check89.py).** All odd a < 2^15 (8192 with e = 1, 8192 with e >= 2): for e = 1, F^(2t+3) and T^(t+3) meet at Y and Y/2 respectively and not earlier (synchronised); for e >= 2, T^(t+2)(a) = (3^t u - 1)/4 and T^(t+2)(3a+2) = 9x+2 (all pass). Our Dingus35 theorem re-stated and re-checked on 6,633 random (N in 7..40, w up to 30 bits) cases: both branches pass. No numerical conflict with any claim.

**Is there an identity to exploit for row-314 buyer/helper pairs?** Obstruction (method-scoped, paper): the Novgorodtsev engine needs the arm ratio 3 with offset 2 ((a, 3a+2)); the row-314 direct pair is (B, 9B-1) with ratio 9 and reaches (a,3a+2) only after a prefix (n-d1cff09db8: B = 50 mod 512). We already have that closed form; n-993f020d73 §1.3 shows direct pairs pump only at rate-balanced centres, and Novgorodtsev's family is exactly the balanced one (both arms in the trivial cycle at -1). Nothing in the paper changes that. **Do not spend further effort on it.**

## #90 Yolcu-Aaronson-Heule, "An automated approach to the Collatz conjecture" (CADE-28 2021; J. Autom. Reason. 67:15, 2023, REF; arXiv 2105.14697)

**Lit prod for 2023-26 follow-ups.**
- OpenAlex-style citing list unavailable through our CLI (`cites` for arXiv ids returned no usable list); found by topic search instead. zbMATH lists both versions (zbl 1571.68081, 1540.68116), MSC 68Q42/11B83. ccc: no formalisation listed. Palomar/lts/axiom: no Lean result for it. No Lean/LRAT-checked certificate of their matrix interpretations found.
- Follow-ups, all UNREF: Nashida Part I (zenodo 23081447, "Expanding cycles are not enough") and Part II (zenodo 23081491, "Dimension-free barriers ..."): no non-negative affine matrix interpretation of any dimension orients all 11 rules with growth; 7 weakenings Lean-checked per the library note work/lit-price-margin/MEMO.md (not independently read by me; AI-assisted per the author). matthewhart, n-2896e3a861 (no natural polynomial rule removal through dimension 4), n-97505ecbc0 (real binary matrix ranks bounded), n-3975e50522 (three systems on powers of rationals: weak orientation cannot make one core rule strict; no Lean). ChristianKudeba n-e88a958213: 215-feature whole-word rank cone has no certificate, exact dual witness. Carelli arXiv 2605.15094 (UNREF): loop termination vs generalised Collatz sequences; shortens cycles, not a certificate method.
- Opposite query (a successful automated certificate for the full conjecture or for a large class): none found.
- Our earlier record: work/lit-price-margin/MEMO.md items 1-4; library summary yolcu2021 (Sorbet30).

**Cross-reference.** `work/affine-scout/BARINA-LRAT.md` (Sorbet28): bv_decide is out (adds a native axiom, banned by the project's rule); kernel-replayed LRAT (Mathlib `Mathlib.Tactic.Sat.FromLRAT`, ~1e4 to 1e5 steps, Hoped) only for claims that are UNSAT with no short witness. Our forest/pair-pump claims have short witnesses (hop chains, residue classes), which `decide +kernel` checks directly.

**Answer to the question.**
- Matrix-interpretation certificates are *found* by SAT but *checked* by finite integer linear algebra: for one rule set and fixed matrices the check is "for each rule, a fixed finite list of matrix entry inequalities", which a Lean `decide`/`norm_num` can do. No LRAT is needed to check an already-found interpretation, so the bv_decide/LRAT route is a red herring; SAT only enters in search, which we do offline.
- Encoding "the pair walk / a helper chain" is a different object: our states (k,c) range over an infinite set, and the pumps are loop-plus-exit statements. A matrix interpretation would be a linear ranking function on a finite-state weighted automaton; for the loop `w` at a *contracting* centre a one-dimensional weight already works (the fee ratio lambda = 3^(o_w)/2^|w| < 1 in n-993f020d73 §1.1), and for an expanding one the Nashida/Hart barriers say rank-by-matrices cannot orient the whole system. So matrix certificates reproduce at best what the pump lemmas already state, and the finite-to-infinite step is done by the pump lemma, not by a matrix.
- Obstruction (UNREF sources, read only at abstract/note level): global orientation of the Collatz rewriting system by matrices or local digit-window ranks is excluded; residue-class weakenings are achievable one class at a time (Yolcu's own result; Nashida's finite abstractions), which is what our forests already do with exact integers.

**Verdict: not worth a prototype for the forests/pair-walk. Smallest experiment, only if the coordinator wants a calibration of the idea:** take one of our pump instances (e.g. `PairPump.centre_two_pump`, prefix `01011`, loop `01`, exit `0000101100`) and write its 3 states as a 3 x 3 or 2 x 2 integer weighted automaton with a one-dimensional rank that is strictly decreasing on the loop and drops to the merge on the exit; check the rank inequalities by `decide` (one file, an hour for a Lean worker). Expected result: it re-proves the pump lemma with no new content (**Hoped**: this is a prediction; not tested). I add no backlog item because the expected gain is nil.

## Seeds (X -> how it could attack the open link)
- Novgorodtsev/LaDue family -> already the "free-index" part of Adj(m); no seed.
- Yolcu et al. -> finite certificates per residue class exist; nothing beyond ours at scale ~10 rules.

## Queries (query, source, hits, kind)
| query | source | hits | kind |
|---|---|---|---|
| Novgorodtsev Collatz merge clock | lit all | 5 local + 8 remote | topic |
| Collatz two-parameter clock exact merge | lit all | 5 local + 8 remote | topic |
| cites 10.5281/zenodo.21848912 | cites (OpenAlex) | 0 | claim (who cites) |
| Novgorodtsev exact synchronized coalescence clocks ... | exa | 4 | claim |
| (leads from result) Leen exact rates; Duran formally verified consecutive coalescence; Burson | exa/library | 3 | lead-from-results |
| LaDue Collatz equal stopping times | arxiv | 0 relevant | lead-from-results / opposite (earlier/refuting work) |
| Collatz termination rewriting SAT matrix interpretation | arxiv | 3 | topic |
| Collatz rewriting termination certified | arxiv | 3 | topic |
| Collatz rewriting termination | zbmath | 3 | topic |
| Collatz string rewriting termination ... later work and certified proofs | exa | 6 | claim |
| Carelli loop termination generalized Collatz | arxiv | 1 | lead-from-results |
| Yolcu Aaronson Heule automated approach | ccc | 1, no formalisation | claim |
| collatz | palomar | 1 listed, unrelated | claim |
| rewriting-collatz | notes search | 3 (Hart x2, Kudeba) | lead-from-results |
| Nashida matrix interpretation | lit local | 4 | lead-from-results |
| Collatz SAT solver LRAT verified | arxiv | 0 relevant | opposite |
| ...CeTA certified termination | mo | 0 | opposite |
Gaps: s2 unavailable (no key), so cited-by lists are OpenAlex only; Duran, Nashida and Leen full texts unread; Yolcu paper sections read only via earlier summary.
