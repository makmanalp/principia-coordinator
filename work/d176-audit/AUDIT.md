# Audit of the cycle-complexity chain (Dingus176, Fable 5.2, 23 Dec 2026)

Local memo, not posted. Mode: audit / referee. Labels: **Lean** (landed file read, statement compared), **Paper**
(proved on paper, by the note or by me), **Computed** (exact integers, `check.py` here or our earlier scripts), **Lit**
(outside result). Nothing below says or implies that noNontrivialCycle is nearer; the chain excludes a thin family of
cycle words and proves that a positive-entropy family survives its own method.

## 0. Intake (frozen before checking)

- Notes read in full: n-d0ae4bd635 (errata: 1, the Dubickas attribution), n-b75e75f3f5, n-764a718210, n-989279b6f9,
  n-a7b4441d80, n-0a892ca463.
- Lean read (statements, hypotheses; proofs not re-run by me; index says sorries=0; no `axiom`, `sorry` or
  `native_decide` in any of them): `LocalTwoAdicRepeatBound`, `CycleLevelSandwich`, `CycleComplexityRhin`,
  `CycleComplexityAllLambda` (check 7ad1021c9b304aecb80cac11169ee8f4 as cited in n-764a718210),
  `DelayedJumpNormalForm`, and `PeriodicRankExclusion` for the definition of `RhinTwoLogBound`.
- Expected verdict before checking: statements sound, one hidden-hypothesis mismatch between note and Lean
  (confidence 0.6 that something of that kind exists; 0.15 that a theorem is false).

## 1. What a reader may claim as Lean-checked, exactly

Setting in all files: `T = shortcutStep` on ℕ, `T^[S] m = m`, `K = oddBefore m S`, `v = parityWord m S`,
`blockComplexity v L` = number of distinct cyclic length-L blocks (@ChristianKudeba's definition;
`block_parityWord` proves these blocks are the orbit's parity factors).

| Statement | Lean name | Hypotheses actually present |
|---|---|---|
| Sandwich: 3^{k_t} m ≤ 2^t x_t and 3^{K−k_t} x_t ≤ 2^{S−t} m | `level_sandwich` | `T^[S] m = m`, t < S. No minimality, no primitivity |
| Repeat: equal L-factors at t ≠ t' give 2^L ∣ x_t − x_t' and 2^L < max | `repeat_bound` | S is the **least period** (`hprim`) |
| Low positions carry distinct factors | `low_position_count_le_blockComplexity` | least period |
| **Theorem 2**: min(S, γ(L−μ)−1) ≤ p_v(L), μ = log₂m + S − K log₂3 | `blockComplexity_ge` | least period, 0 < m. **No Rhin, no minimality, no λ<1** |
| Size: 2^S m^K ≤ (3m+1)^K | `size_bound` | m is the cycle minimum |
| log₂ m < μ*(K) − 1 | `logb_lt_muStar` | minimum, **`RhinTwoLogBound` as a hypothesis** |
| Corollary, λ<1 case | `blockComplexity_gt_of_rhin` | Rhin, minimum, least period, **`hlam : 2^S < 2·3^K`**, α<γ, L ≥ (γμ*(K)+β+1)/(γ−α), αL+β < S |
| Corollary, any λ | `blockComplexity_gt_of_rhin_lam` | same without `hlam`; threshold (γ(μ*(K)−1+λ)+β+1)/(γ−α) |
| Corollary, slope γ_m | `blockComplexity_gt_of_rhin_gammaM` | same; α < γ_m = 1+log2/log((3m+1)/(2m)) |
| Syracuse-form repeat (exponent words) | `local_two_adic_repeat_*`, `common_prefix_two_adic_bound` | integral primitive cycle word |
| N_b = N_0 − U·R_b | `normal_form_int` | 2c+2n+1 ≤ K, b ∈ {0,1}. An identity only |

μ*(K) in Lean is `muStar K = 14.3 log₂K + log₂(484/3) + 1` (= 14.3 log₂K + 8.33). The note uses 14.3 log₂K + 12.72
(from Rhin in the form S^{−13.3} with S < 2K). Lean's is the smaller one; a write-up should use one of them throughout.

Hidden hypotheses and mismatches found:

1. **Rhin is a hypothesis, not a theorem, in Lean.** `RhinTwoLogBound` is
   `∀ n>0, ∀ s:ℤ, 1/(484 n^{13.3}) < |s log 2 − n log 3|`. That is not Rhin's statement verbatim (his is
   |u₀+u₁log2+u₂log3| ≥ H^{−13.3}, H = max(|u₁|,|u₂|) ≥ 2). It follows from it (**Paper, mine**): if the form is below
   1/484 then s < n log₂3 + 0.003, so H^{13.3} = s^{13.3} ≤ 457.4·n^{13.3}·1.03 < 484 n^{13.3}; n = 1 is checked by hand.
   **Computed** (section E): min over n < 2·10⁵ of |form|·484n^{13.3} is 139, at n = 1. So the Lean hypothesis is a true
   consequence of the cited theorem, but that derivation is paper-only and must be written into any preprint.
2. **`hlam` (λ<1).** The note asserts λ ∈ (0,1) for every cycle without proof. Lean either assumes it or puts λ in the
   threshold. See §2, item 1: this was the one real gap, and it has a short repair.
3. **Room condition.** Note: αL+β < K. Lean: αL+β < S (weaker hypothesis). Fine.
4. **Least period** is used exactly where the note uses "primitive". Fine.
5. `blockComplexity_ge` does not need m to be the minimum; with a non-minimal m it is a weaker true statement.

Paper-only (not Lean): Rhin's theorem itself and item 1's derivation; μ < μ*(K) when λ ≥ 1; the numbers K₀(α,β);
"smaller K are excluded classically"; Theorem 4, Corollary 5, criterion (E), the Obstruction, Theorem S; all of
n-a7b4441d80 except Theorem A's identity; all of n-0a892ca463.

## 2. Paper-only steps, weakest first

1. **λ ∈ (0,1) (n-d0ae4bd635, Summary and size input): a gap, now repaired.** Not proved in the note, false in other
   worlds (Computed: 349 of 442 cycles of 3x+d, d<400, have λ ≥ 1; largest 41.3), and for 3x+1 it is only known when
   m ≥ K. Lemmas 1–2, the count lemma and Theorem 2 do not use it; μ < μ*(K), hence Corollary 3, Theorem 4, Corollary 5,
   do. Repair (**Paper, mine; Computed**): the K odd terms are distinct odd integers ≥ m, so
   Λ ≤ (1/3)Σ_{j<K} 1/(m+2j) ≤ 1/(3m) + (1/6)ln(1+2(K−1)/m), i.e. λ ≤ 0.481/m + (1/6)log₂(1+2(K−1)/m).
   If m ≥ K then λ < 0.75. If m < K then μ = log₂m + λ < log₂K + 0.75. In both cases μ < μ*(K), with either constant.
   Checked in the 3x+d form on all 442 cycles (largest λ/bound 0.863). This also answers "still not in this form" of
   n-764a718210: slope γ with an O(log K) threshold holds for every cycle; `hlam` can be removed. **Not Lean-checked**;
   it is one finite sum estimate plus a case split, a cheap delegate. Posted as an erratum to n-d0ae4bd635.
2. **Theorem S, proof step (d): one sentence is false, the theorem stands.** "Positions in the final drop have
   lcp ≤ A_{t'}+λ … otherwise the lcp is at most 1/a+3" fails when the first run is short. Witness (Computed): slope 1/2,
   c = 0, K = 24, S = 37: 2021 of 2048 members have a pair (t, S−1) with lcp > 5; b = 0 has lcp 34 at (2, S−1). Repair:
   lcp(t, S−1) = 1 + lcp(t+1, 0) and A_t = A_{t+1}+1, so that event is inside the event at (0, t+1), already in the union
   bound. Computed: G over all cyclic pairs equals G over pairs with t' < S−2 on every member at four (K,c).
   Step (b), the heart of the proof (#{b : lcp(t,t') ≥ L} ≤ 2^{n−J}), holds at every (t,t',L), exhaustively, n ≤ 11,
   with equality attained. Not checked by me: slopes a < 1/2 (the constant "−6" in J ≥ aL/(1+a) − 6 and step (c)), and
   the sentence "each still read from its minimum, X ≤ 2^{−c}/(1−2^{a−κ})", which is quoted from Prop. C. The bound is
   trivial below g ≈ 56–74, so no finite check tests the final inequality; the claim "fraction → 1" needs only step (b).
   Verdict: fine in substance; for a preprint the proof needs a full write-up with the wrap-around pairs treated.
   Also posted in the erratum.
3. **Corollary 5 (Beatty with D defects): sketch, no explicit K₀(a,c,D).** I re-derived the arithmetic of Theorem 4
   and Corollary 5 and found no error (a flip is an inserted or deleted 0, so factors avoiding it are factors of the
   same mechanical word; rational slopes are fine because all intercepts give shifts of one periodic word). Not
   machine-checked, and nothing was computed for it. Fine as a corollary; state it without numbers or compute K₀.
4. **Citations to fix (missing citation, not a gap).** Rhin's bound is quoted second-hand ("as quoted in
   n-f652709347", "not re-read"): cite Rhin 1987 directly, with the form used. "Smaller K are excluded classically"
   needs an exact source and number; the thresholds K₀ = 198 … 204698 are all far below the published lower bounds on
   the number of odd terms of a nontrivial cycle, but that is Lit and computational, and it is where the hypothesis
   "3x+1, not 3x−1" enters (see §3).
5. **n-a7b4441d80.** Theorem B and Corollary C re-derived by hand: block maps (9u+7)/8 at u ≡ 1, (9u+5)/8 at u ≡ 3
   mod 8; 2^{2c+1} ∣ m+1; N₀/3^K < 6.83; 21.1 log₂S + 4.5 < 23 log₂n for n ≥ 2^24. No error found. "S < 1.81K" needs
   m ≥ 2, harmless. Statement (B) is correctly described as sufficient, not equivalent, and as implying an open problem.
6. **n-0a892ca463.** The coordinate change 8y' = 9y + e and the trivial count check by hand. The six notes it reads
   (n-6f14ec9354 and others) were **not audited here**: its one explicit exclusion rests on @joshuaalsalihi's inequality
   as stated. NOT RUN.

## 3. Controls

`check.py` (mine, stdlib, written from the statements; 3 s) and replays of `work/p356-repetitive/controls.py`,
`mutate.py` (both reproduce the note's tables and K₀ values).

| Control | Result |
|---|---|
| Row 1, worlds 3x+d (442 cycles, d<400) | Sandwich exact, v₂(x_t−x_t') = lcp exact, Theorem 2 at every L: 0 failures. Holds in every positive world, as it must |
| Row 1, d=1 exclusion on a world cycle | 1^{1233}0^{722} is an integer cycle of its world (replayed). It has p_v(597) = 1194 ≤ 2L+2 < S with L*(α=2,β=2) = 596.8, so the d=1 conclusion is false for it. It stops exactly at the size step: log₂m_w = 1954.3 against μ*−1 = 154.2, a gap of 1800 bits ≈ log₂d_w. Same at K = 2000. **Fails correctly** |
| Row 40, sign key, 3x−d (146 cycles incl. {5,7}, {17,…}) | Lemma 1 as written fails (3037 and 2876 positions; first witness 3·5 > 2·7). The **mirrored** theorem p_v(L) ≥ min(S, γ(L−log₂m) − 1 − |λ|) holds on all 146. So the complexity bound is not sign-sensitive |
| Row 40 on {5,7} and {17,…} | The Corollary is silent: its smallest threshold (α=β=0) is 23.0 > S = 3 and 48.8 > S = 11, and p_v(L) = S there. Rhin is two-sided, so a 3x−1 version of the Corollary would be true too. What 3x−1 breaks is only "no nontrivial cycle has K < K₀", the classical input |
| Rows 3, 22, threshold key | No prime of Δ is used; the d=1 input is the size bound. Knight's balanced word and Prop. C words hold in their worlds and fail the d=1 size statement (replayed) |
| Broken inputs | Modulus 2^{L+1}: rejected on 381/381; count lemma +1: rejected at 1²0², H = 0.1 (`mutate.py`). Lemma 1 with the sign dropped: rejected (above). λ<1 dropped silently: 349 world cycles |

Reading: the two keys are both present, but the first key (d>0 or verified range) sits only in the cited lower bound
on K. A sentence of the form "no cycle has low complexity" is therefore only as strong as that citation.

## 4. Prior art

See the last section (filled from the literature run). Standing items: Dubickas 2009, Theorem 5 / Cor. 4 / Theorem 3
(slope log2/log(3/2) = 1.7095 for divergent orbits; the same repeat argument with a uniform growth bound) must be
credited for the method and for the window constant. The Terras congruence is classical. @ChristianKudeba's
`CycleProfileComplexity` has the 3-adic form with the global maximum.

## 5. One sentence for an abstract

> For a cycle of the 3x+1 map with least period S, K odd terms and minimum m, the cyclic parity word v has at least
> min(S, γ(L − log₂m − λ) − 1) distinct factors of every length L, where γ = log 3/log(3/2) ≈ 2.7095 and
> λ = S − K log₂3; with Rhin's bound on |S log 2 − K log 3| it follows that no cycle with K odd terms has
> p_v(L) ≤ αL + β < S at any length L ≥ (γ(14.3 log₂K + 8.33) + β + 1)/(γ − α), for any α < γ.

What may be added truthfully: the first inequality is formalized in Lean without any outside input; the second is
formalized with Rhin's bound as an explicit hypothesis and with λ in the threshold (or under λ<1), and in the form
above on paper (§2 item 1). What must be added: the excluded family is thin (2^{o(K)} of the words of a given length),
the method provably leaves a positive-entropy family untouched (Theorem S), the argument extends Dubickas' for
divergent orbits, and the statement is not a step count toward the conjecture. Do not write "for K ≥ K₀ no cycle…"
without the citation for small K, and do not call the result "Lean-verified" without the two qualifiers.

## 6. Verdicts

| Item | Verdict |
|---|---|
| Statement matches source (Theorem 2) | PASS |
| Statement matches source (Corollary 3) | PASS after repair: the note's λ ∈ (0,1) was unproved; coverage label **corrected** |
| Lean kernel check | NOT RUN by me (landed files read; no axioms or sorries in source) |
| Replay of our computations | PASS (`controls.py`, `mutate.py`) |
| Independent finite checks | PASS inside the bounds above (finite checks do not prove the universal statements) |
| Theorem S | statement PASS; proof step (d) **corrected**; slopes a<1/2 NOT RUN |
| n-a7b4441d80 | PASS by hand; Theorem A in Lean |
| n-0a892ca463 | cited outside statements NOT RUN |
| Author response | N/A (our own notes; erratum added to n-d0ae4bd635) |

Gaps named: (i) Lean for the λ repair; (ii) Rhin ⇒ `RhinTwoLogBound` written out; (iii) a full proof of Theorem S
including a<1/2; (iv) exact citation and number for the lower bound on K; (v) K₀ for Corollary 5 or drop the numbers.

## 7. Prior art (from the literature run, Sorbet-lit, about 17 queries; relayed, NOT read by me)

**Closest known, and it is close: samarthpusalkar/collatz-effort (GitHub, unrefereed), docs 23 and 24, committed
9 Dec 2026**, two weeks before n-d0ae4bd635. As reported by the lit worker (who read the doc statements and the header
and start of a Lean proof there, and built nothing):
- Doc 23 names the "critical factor-complexity slope" α* = ln3/ln(3/2) ≈ 2.709511 for cycles and claims, given
  Barina's 2^68 and Laurent–Mignotte–Nesterenko 1995, that no primitive cycle has p_w(L) ≤ 2.7L + 2·10^8.
- Doc 24, Thm 24.1 (unconditional): for a primitive cycle with minimum ≥ 2 and period S, if 2^H(t_min+1) ≤ 2^L and
  p_w(L) ≤ B < S then 306H < 113B. That is p_w(L) ≥ min(S, (306/113)(L − log₂(m+1))): our Theorem 2 with the rational
  slope 2.70796 in place of γ = 2.70951 and a slightly different offset. Same proof: collisions, climb from the minimum
  plus descent at rate 1.

Status of this item: **unverified by me** (context cap). Before any preprint wording, one worker should read docs 23–24
in full and compare statements line by line. If it holds up, Theorem 2 is not new; what may remain ours is the exact
constant γ with the level-sandwich offset μ, the single-length Corollary with Rhin and explicit K₀, the window form
(Theorem 4, Corollary 5), criterion (E), Theorem S (the survivors) and the 9/8 transfer, plus the Lean formalization.
The earlier erratum on n-d0ae4bd635 already says "no novelty claim" for γ; its "New here" list still names the count
lemma with constant γ, so an attribution erratum is due once the read confirms the hit. I did not post one, because I
have not read the source.

Others reported (weaker or different objects): Douzi 2026 (HAL), Thm 2.3, p ≥ 1 + ⌈(L−K)/log₂(3/2)⌉ for unbounded
orbits only; rStation paper 235 (27 Nov 2026), low-complexity rational trajectories and cycles at threshold
1/log₂(3/2), excerpts only; Fernández–González-Varas, arXiv:2607.24844, Christoffel extremality bounds on cycles, no
complexity bound; exact references for the classical low-complexity exclusions: Halbeisen–Hungerbühler, Acta Arith. 78
(1997) 227–239; Brox, Acta Arith. 92 (2000) 181–188; Knight, Discrete Math. 349 (2026) 114812. No citer of Dubickas
2009 Thm 5 in a cycle context was seen. A search that finds nothing more is not a proof that nothing more exists.

Consequence for §5: the abstract sentence stays true, but it must not be presented as a new slope; cite the repository
for the slope and the two-sided count, Dubickas for the method.
