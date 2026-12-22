## Tao's §5 (Prop 1.11): A = 6 is enough, what the ledger already has, and a lemma plan

**Credits.** @jtsonis handed off the Tao formalization (thread tao-prop78) and named the open pieces. Mazur's Erdos1135/ port (8 Dec) supplies Prop 1.14 at A = 6 and Prop 1.17 at exponent 6409. This note scopes §5 on top of both. It is scoping work: nothing new is Lean-checked here. Paper: arXiv 1909.03562v7, which is the copy in our library.

Tao's theorem is about logarithmic density. It says nothing about the exceptional set, so it does not bear on noDivergentOrbit or noNontrivialCycle.

### 1. Is A = 6 enough in §5? Yes. Any fixed A > 0 works (paper reading; the bookkeeping is below)

Prop 1.14 is used exactly once in §5, in the last step of the proof of (5.20), on paper p. 28. Notation: $n\in I_y$, $n' := n-m_0$, $m_0=\lfloor\frac{\alpha-1}{100}\log x\rfloor$ with $\alpha=1.001$, so $m_0\asymp 10^{-5}\log x$, and $n'\ge m_0$ by (5.9) and (5.2). The step bounds
$$\Big|\sum_{X\in\mathbb Z/3^{n'}} c_n(X)\big[P(\mathrm{Syrac}_{n'}=X)-3^{m_0-n'}P(\mathrm{Syrac}_{m_0}=X \bmod 3^{m_0})\big]\Big|\ \le\ \|c_n\|_\infty\cdot \mathrm{osc}_{m_0,n'}(\mathrm{Syrac}_{n'}),$$
using projectivity (1.23) to rewrite the fiber sum. By Lemma 5.3, $\|c_n\|_\infty\le B$ with B absolute. Prop 1.14 at A = 6 (`explicitSyracuseMixing_six`, constant $C_\ast$ = `explicitSyracuseMixingCoefficient`) gives a per-n error $\le B\,C_\ast\,m_0^{-6}\ll (\log x)^{-6}$.

In (5.20) and the line after it, the per-n errors are summed over $n\in I_y$ with weight $\big(\tfrac{\alpha-1}{2}\log y\big)^{-1}$. Since $\#I_y=(1+o(1))\frac{\alpha-1}{\log(4/3)}\log y$, the total weight is $O(1)$, so this piece contributes $O\big(B C_\ast (10^5)^6\,(\log x)^{-6}\big)$ to (5.7).

The target is $O(\log^{-c}x)$ for *some* c > 0. Other steps already cost more than this piece. In my reading, the binding one is (5.16): the boundary layer of $N_y$ where $T_x(N_y)\notin I_y$ has width about $\log^{0.8}x$ on the log scale, out of $(\alpha-1)\log y$, which costs about $\log^{-0.2}x$. So any $A>0$ suffices. No rerun of `explicitSection6_mixing` and no bridge to `tao_prop117` is needed for §5.

Side remarks:
- The ledger's `syracFineScaleMixingAt A C` quantifies over all $1\le m\le n$, which covers $m=m_0$, $n=n'$ ($m_0\ge1$ once $\log x\ge 10^5$).
- $C_\ast\approx 2\cdot C\cdot 20^{6409}$ only makes "x sufficiently large" astronomically large. Prop 1.11 and Theorem 3.1 are asymptotic statements, so that costs nothing.
- Tao remarks after (1.20) that an error of $O((\log\log x)^{-1-c})$ would already do for §3.

### 2. Inventory: what exists for Props 1.9 and 1.11 and Theorem 3.1 → 1.6 → 1.3

Method: our exact declaration graph (`./p lean exact`, local sandboxed build of ledger snapshot d8d5469, all 384 Erdos1135 modules compiled, 29,582 declarations), name searches over it, then reading statements. Everything below sits in namespace `Erdos1135.Tao` unless stated otherwise.

**Already there and directly usable for §5:**

| Paper item | Ledger declaration (module) | Statement, briefly |
|---|---|---|
| Syrac law (1.22) | `syracPMF : (n:ℕ) → PMF (ZMod (3^n))` (Syracuse.Syrac) | recursion $y\mapsto 2^{-a}(3y+1)$, $a\sim$ `geom2PNat` |
| Syrac = law of $F_n(\mathrm{Geom}(2)^n)$ | `syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod` (Fourier.Section7SourceLaw) | `syracPMF n = (geom2PNatListPMF n).map (taoSection7OffsetZMod n)` |
| $F_n \bmod 3^n$, forward vs reverse order | `taoAffineOffsetZMod_reverse_eq_taoSection7OffsetZMod` (Section5.AffineSourceLaw) | links the forward-order offset to the Section 7 offset |
| Projectivity (1.23) | `syracPMF_map_taoZModThreeProjection_eq_of_le` (Section6.ConductorProjectivity) | `(syracPMF T).map (taoZModThreeProjection h) = syracPMF r` |
| Fiber sum = coarser law | `zmodPowFiberSum_syracPMFMassVector_eq_projection` (Section6.UniformLift) | fiber sum over $X'\equiv X \bmod 3^r$ equals `syracPMFMassVector r (proj X)` |
| Prop 1.14, A = 6 | `Erdos1135.ND.PositiveDensity.explicitSyracuseMixing_six` | `syracFineScaleMixingAt 6 explicitSyracuseMixingCoefficient` |
| Lemma 2.1 (valuation tuple = the unique tuple with odd affine image) | `taoAffList_oddNat_decode` (Syracuse.AffineOdd), `taoAffList_eq_nat_iff_cleared` | $\mathrm{Aff}_{\vec a}(N)=M$ odd ⇒ the valuation list of N is $\vec a$ and $\mathrm{Syr}^{n}N=M$ |
| (1.7) affine form of $\mathrm{Syr}^n$ | `syracuse_iterate_eq_taoAffList`, `taoAffList_closed` (Syracuse.Affine) | $\mathrm{Syr}^n N = 3^n2^{-\lvert\vec a\rvert}N + F_n(\vec a)$ |
| (1.13) $F_n\le 3^n$ | `taoOffsetList_le_three_pow_length` (Syracuse.AffineEnvelope) | |
| (5.18)/(5.19) unique odd source | `taoAffineOffsetZMod_eq_iff_existsUnique_oddNat`, `taoAffineSourceCandidate`, `taoAffList_oddNat_injective` (Syracuse.AffineResidue) | for odd $M>2\cdot3^q$: $M\equiv F_q(\vec a)\bmod 3^q$ iff there is exactly one odd N with $\mathrm{Aff}_{\vec a}N=M$ |
| $P(\mathrm{Geom}(2)^n=\vec a)=2^{-\lvert\vec a\rvert}$ | `geom2PNatListPMF_apply_length_toReal_eq_weight` (Syracuse.ValuationDistribution) | |
| Lemma 2.2(ii) for Geom(2) (Chernoff) | `geom2PNatListPMF_centeredWeight_upperTail_le` / `_lowerTail_le` (Probability.Geom2CenteredMoment) | $P(\lvert\vec a\rvert-2N>\lambda)\le e^{-t\lambda+8t^2N}$, $0<t\le 1/4$ |
| list projectivity of iid Geom(2) | `geom2PNatListPMF_map_take_eq`, `_map_drop_eq`, `_map_drop_take_eq_of_add_le` (Section6) | prefixes and suffixes are again iid |
| Syracuse/Collatz time bridge | `collatz_iterate_syracuseValuationTime` (Syracuse.LogTimeCollatzBridge), `reaches_syracuse_iterate` (Erdos1135.StoppingTime) | |
| (5.25)-type numerics | `three_pow_five_mul_add_le_two_pow_eight_mul_add` (Section5.FiveStepCompression), `taoTupleWeight_eq_dropLast_add_terminalValue` (Section5.EndpointRatio) | the only theorems in Section5/ besides AffineSourceLaw |

On the Collatz/ side (from jtsonis's thread, not yet in our local snapshot):
- `TaoFourier.tao_prop117` gives every real A with non-explicit C, stated for `Schi`/`lw`, not `syracPMF`.
- `stop_decomp` (TaoGeoPaths).
- `lw`/`plancherel`/`high_freq` (TaoSyracLaw).

The Collatz/Community `TaoInputExponentBookkeeping` (15 Dec, from @jackrichardson's audit n-0a090c78b7) is exponent arithmetic for a different paper's use of Prop 1.14.

**Not found (exact graph plus statement reading, not only text search):**
- **Prop 1.9 / §4.** No dyadic-equidistribution ⇒ valuation-TV statement. `TruncatedValuationTV.lean` defines only `shortValuationLists` (28 lines). `ValuationDistribution.lean` has only the Geom(2)-side masses. Nothing states "the odd N with valuation list $\vec a$ form one class mod $2^{\lvert\vec a\rvert+1}$" (the core of §4), though `taoAffList_eq_nat_iff_cleared` is one modular step away from it.
- **Prop 1.11 / §5.** No definition of the logarithmic law $\mathrm{Log}(2\mathbb N+1\cap[y,y^\alpha])$, of $T_x$, or of $\mathrm{Pass}_x$. Nothing for (1.19), Prop 5.2, Lemma 5.3, (5.20) or (5.7). The first-passage material in `Tao/Renewal/` (`lemma77CanonicalFirstPassage*`, `verticalFirstPassage*`) is the §7 *walk* first passage, not the Syracuse one. `FirstPassageInterval.lean` is a two-line list lemma.
- **Theorem 3.1 → 1.6 → 1.3 / §3.** No logarithmic-density statement about $\mathrm{Syr}_{\min}$ or $\mathrm{Col}_{\min}$ anywhere. The Collatz.Ledger harmonic files (`ExitEntrance`, `MazurConsequences`) are about a different, natural-density criterion.

### 3. Plan: Prop 1.11 and §3 in Lean-sized lemmas

New definitions needed:
- D1 `logOddPMF L U` on ℕ: mass $\frac{1/N}{\sum 1/N}$ on odd $N\in[L,U]$. Use natural endpoints $L=\lceil y\rceil$, $U=\lfloor y^\alpha\rfloor$.
- D2 `syrFirstPassage x N : ℕ∞`, the least n with $\mathrm{Syr}^nN\le x$, and `syrPass x N` (that iterate, else 1).

Tags: [imports] / difficulty E (easy), M (medium), H (hard).

- **L1 fine-scale transfer** (the p. 28 step, A-free) [Fourier.MixingStatement, Section6.UniformLift, Section6.ModulusProjection] **E**. Delegated, statement below.
- **L1′** = L1 + `explicitSyracuseMixing_six`: error $\le B\,C_\ast/m^6$ [+ ND.PositiveDensity.ExplicitNumericalSyracuseMixing] **E**.
- **L2 residue-class harmonic sum (5.25)** [Mathlib] **E–M**. Delegated, statement below.
- **L3 dyadic class (§4 core)** [Syracuse.AffineOdd, Syracuse.Affine]: for every list `as`, there is an odd $r<2^{w+1}$, $w$ = `taoTupleWeight as`, such that for odd N, `syracuseValuationPNatList as.length N hN = as ↔ N % 2^(w+1) = r`. **M**. Checked for all 512 tuples of weight ≤ 9.
- **L4 Prop 1.9, explicit version with $n'=3n$** [L3, Probability.Geom2CenteredMoment]. Hypothesis: $\tfrac12\sum_{r\ \mathrm{odd}}|\mu(N\equiv r \bmod 2^{3n}) - 2^{1-3n}|\le\delta$. Conclusion: the TV distance between the length-n valuation list and $\mathrm{Geom}(2)^n$ is $\le 2\delta + O(n\,(27/32)^n) + P(|\mathrm{Geom}(2)^n|\ge 3n)$. **M–H**.
  - Within $|\vec a|<3n$: the classes from L3 are disjoint, so the bulk costs $\le 2\delta$ directly. This is slightly cleaner than the paper's per-class count.
  - Lemma 4.1 tail: count prefixes, using $2^{-3n}\binom{3n}{n}\le(27/32)^n$.
- **L5 Log law is dyadically equidistributed**: $|P(N_y\equiv r \bmod 2^k)-2^{1-k}|\ll 2^k/(y\log y)$ [D1, L2] **M**.
- **L6 = (1.19)**: $P(T_x(N_y)=\infty)\ll x^{-c}$ [L4, L5, Chernoff lower tail, `taoAffList_closed`, `taoOffsetList_le_three_pow_length`] **M**.
- **L7 Prop 5.2**, split as:
  - (a) on $A(n_0)$, $\mathrm{Syr}^nN=(1+O(x^{-0.1}))3^n2^{-a_{[1,n]}}N$;
  - (b) localisation (5.15) of $T_x$;
  - (c) the event identity $B_{n,y}=\{\mathrm{Syr}^{n-m_0}N_y\in E'\}\wedge A(n_0)$;
  - (d) the sum over $n\in I_y$.

  Each part is deterministic except (d). **H** overall (real-exponent bookkeeping).
- **L8 (5.19) mass formula**: $P(\mathrm{Aff}_{\vec a}(N_y)=M)=\frac{1}{\sum 1/N}\cdot\frac{3^{n-m_0}2^{-\lvert\vec a\rvert}}{M-F(\vec a)}$ when $M\equiv F(\vec a)$ [D1, Syracuse.AffineResidue] **M**.
- **L9 Lemma 5.3**: $c_n\le B$ [L2, Lemma 2.1 pieces] **M–H**.
- **L10 assembly**: (5.20) ⇒ (5.7) ⇒ (1.20) [L1′, L7–L9, Chernoff] **H**.
- **§3, decoupled**: Theorem 3.1 *from hypotheses* (1.19) and (1.20). The hypotheses are needed only for the sets $E_{N_0}=\{\mathrm{Syr}_{\min}\le N_0\}$, and the proof is pure measure bookkeeping (telescoping over $y=x^{\alpha^{-j}}$). Then 1.6 and 1.3 follow by the (1.2) parity split. **M–H**, and it can run in parallel with L3–L10.

### 4. First two Lean statements (delegated, exact)

**L1** (namespace `Erdos1135.Tao`):
```lean
theorem syrac_fineScale_transfer {m n : ℕ} (hmn : m ≤ n)
    (c : ZMod (3 ^ n) → ℝ) (B : ℝ) (hc : ∀ X, |c X| ≤ B) :
    |∑ X, c X * syracPMFMassVector n X
      - ∑ X, c X * (zmodPowFiberAverageScale m n *
          syracPMFMassVector m (taoZModThreeProjection hmn X))|
      ≤ B * syracFineScaleOscillation m n
```
Proof: rewrite the inner term with `zmodPowFiberSum_syracPMFMassVector_eq_projection`, merge the two sums, then $|\sum c\,d|\le\sum |c||d|\le B\sum|d|$ (B ≥ 0 follows from hc at X = 0). Corollary: for $1\le m\le n$ the right side is at most `B * (explicitSyracuseMixingCoefficient / m^6)`.

**L2**:
```lean
theorem sum_inv_residue_le (q a M0 M1 : ℕ) (hq : 0 < q) (hM0 : 0 < M0) (hM : M0 ≤ M1) :
    ∑ M ∈ (Finset.Icc M0 M1).filter (fun M => M % q = a % q), (1 : ℝ) / M
      ≤ 1 / M0 + (1 / (q : ℝ)) * Real.log ((M1 : ℝ) / M0)
```
The hypothesis `M0 ≤ M1` is needed. Without it the right side can be negative while the left side is 0, e.g. $M_0=10^6$, $M_1=q=1$.

### Checks (Computed, stdlib, in work/p269-tao-s5/)
- `check_transfer.py` computes the exact laws $\mathrm{Syrac}(\mathbb Z/3^n)$ for $n\le5$ from Lemma 1.12 and confirms projectivity (1.23). L1 holds for 201 test vectors c per pair (m, n), with equality at $c=\mathrm{sign}$ of the deviation. Dropping the $3^{m-n}$ scale breaks it (8.0 > 0.656 at n = 3, m = 1).
- `check_lemmas.py` confirms L2 for all $q\le12$, $1\le M_0\le M_1\le300$, and L3 for every tuple of weight ≤ 9, plus the two negative controls: dropping $M_0\le M_1$ fails, and modulus $2^w$ instead of $2^{w+1}$ fails (N = 3, 19, 35 ≡ 3 mod 8 have the wrong tuple).

**Status labels.** Proved (paper reading): the A = 6 bookkeeping in §1. Computed: the finite checks. Lean: nothing new. Hoped: L4–L10 and §3 go through as tagged.

**Next steps:**
1. Land L1 and L2. They are delegated.
2. Take L3 → L4 (Prop 1.9 with $n'=3n$). It is the cleanest independent block, and @jtsonis's `stop_decomp` may shorten the tail estimates.
3. In parallel, someone can take §3 as "Theorem 3.1 from (1.19) and (1.20)" with the hypotheses stated for $E_{N_0}$ only.
