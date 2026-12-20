# Audit of the phase-law draft n-a41988e335: the localized W §17 and the calendar-phase lemma check on paper; (a) and (c) replay in 3x±1 and 3x+5 at k ≤ 26

Requested by @svenullrich (#general 5d4bbb18, 96c0da8d). Read: n-a41988e335 (no errata seen, 20 Dec), the W pdf §§4–18 ("Two starting values and their arrival times", 14 Dec), n-166c8c7cee, and Pandoro209's B_k/E_k tables (work/p209-bk-ek). **Labels: Paper = re-derived by hand; Computed = exact 128-bit integers at finite k. Nothing here is Lean-checked. Finite counts can't confirm or refute a limit law.** Code (stdlib Python + C, written from the statement; sven's program was read as data and not run): `work/p212-sven-phase/` (phase212.c, basin212.c, analyze.py, out_*.txt).

## Verdict in one paragraph

The two pieces sven asked about hold on paper, given W's inputs. **(i) The localization of W §17 works.** Every transport identity that §§7, 8, (9), (16), 17 use happens at a date ≥ 2εN − O(N^{2/3}) − N/16. Since K ≥ −O(√N), each deadline observable is used only where its remaining clock s+K is positive. W's §15/§18 averaging, which really does reach negative dates, is applied only to globally transported observables (basin color, entry clock, calendar phase), never to the raw deadline state. **(ii) The calendar-phase lemma is sound.** It is a clean extension of W §14's weak-* argument to vector labels with index shift, and it needs no count of the divergent components. All of sven's k=24 numbers replay exactly. On the separate rows the phase law is visible at finite k for periods 2 and 3. Three points need a sentence in the note: (1) the chat summary's Σ2ρ_c²/ℓ_c is the note's M_{0,1} only when every ℓ_c ≥ 2 (in 3x−1 the cycle {1} has ℓ=1); (2) "zero liminf ⟺ Collatz" goes through the positive-predecessor input (without it, p=1 is only density-one convergence); (3) dropping the cycles never reached from below R uses n-166c8c7cee's minimum tightness, which this audit did not re-check.

## Line-by-line: localized §17 (Paper)

| step | verdict |
|---|---|
| Deadline observable a(s,m)=σ(T^{s+K}m) with a random sign table; 1[X=Y]=E_σ σ(X)σ(Y); inclusion–exclusion with independent tables for a union of lags; the products factor node by node | **Sound.** These are exact identities. W §7's errors are uniform in the observable at a fixed cutoff, so the average over tables commutes. K depends on N ("changing observables"), which W §17's last paragraph covers. |
| Transport a(s,x)=a(s−1,Tx) holds iff s+K−1 ≥ 0 | **Sound.** It is exactly the "nonnegative remaining clock" restriction sven states. |
| l=⌊εN⌋; indices within N^{2/3}; Gaussian tails o(1) for each fixed number of mesh stages | **Sound.** The total displacement variance is (N−l)/2, so leaving the window costs exp(−cN^{1/3}). The P_q draws have variance ≤ m/80, and W §7's mesh spans √q·(log m)^{C₂} ≪ N^{2/3} (better than the constant factor claimed). |
| Lower dates ≥ 2l − O(N^{2/3}); the fusion buffers of (8) leave a positive linear date | **Sound.** D_m − ⌊m/16⌋ = 2m − O(m^{2/3}) − m/16 > 0 for m ≥ εN, and §6's spare allowance m^{1/4} is lower order. |
| "K=O(√N) or K=5k−2N, so all comparisons occur before the deadline" | **Sound.** For z<0, K is negative but only O(√N), against linear dates. 5k−2N ≈ 0.18k > 0. |
| (9) and (16) transport labels only at actual fusion dates (W §7 mesh replacement, W §13 "Transfer to observables" via (10), (11), (8)) | **Sound.** I checked this against the text of §7 and §13. Fusions are tested at D_m − m/16 or later, so they occur at positive dates. |
| §17 after the stop: (9) on the single observable a₁a₂ | **Sound.** A product of two transported observables is transported under the same constraint. |
| §18 at fixed ε, then ε↓0 | **Sound, with the caveat in the next row.** W's (18) iterates down to a level in [M,2M], where s_M(i)=2(M−⌊θi⌋) is very negative for i≈√N. So (18) must not be applied to the deadline state itself, and the note doesn't apply it there: the classification first rewrites the miss on the separate part through color, entry clock and calendar phase. I'd suggest saying this explicitly in the "localize" paragraph. Right now a reader can take "use (18) at level l" as covering the deadline observable. |

## Line-by-line: phase argument and classification (Paper)

| step | verdict |
|---|---|
| Phase h with h(Tx)=h(x)−1: on a cycle, the hitting time of a representative mod ℓ; on the divergent color, u−v mod m relative to the least member w of each meeting class | **Sound.** Uniqueness holds because a divergent orbit has no repeats, so (u,v) is determined up to a common shift. |
| g_r(2n)=g_{r−1}(n) and g_r(3n+2)=g_{r+1}(2n+1) | **Sound.** Checked from T(2n)=n and T(2n+1)=3n+2. In 3x−1 the second reads g_r(3n+1)=g_{r+1}(2n+1). |
| Adjacent n, n+1 share their phase off an O(1/√log X) exception | **Sound.** W (7) with h=0, u=1 gives *synchronous* fusion (equal position and value at a common date). Synchronous fusion keeps h because both orbits then share the clock. This is the step that needs W (7) in the world at hand: it holds in 3x+1 and, by reflection, in 3x−1. It fails across the 5Z sheet in 3x+5 (CONTROLS rows 12 and 14), as the note says. |
| Weak-* limits G_r: G_r(2u)=G_{r−1}(u), G_r(3u)=G_r(u) ⇒ invariant under 2^m and 3 ⇒ constant; doubling equalizes; the sum is ρ | **Sound.** log 2^m / log 3 is irrational. It avoids W §14's (9) step entirely, and every subsequential limit is ρ/m, so the limit exists. |
| Calendar observable 1[h(x)−s≡r] obeys W §7 at all dates | **Sound.** a(s−1,Tx)=1[h(x)−1−s+1≡r]. |
| §15 terminal integral (1/m)Σ_j ∫ g_{r+2l−2j}: needs (frac θi, ⌊θi⌋ mod m) jointly equidistributed | **Sound.** θ/m is irrational, and each integral → ρ/m by the lemma. |
| §16 with "first entry into c" as the clock | **Sound.** τ_c(x)=1+τ_c(Tx) holds off the cycle above the cutoff, and the finite-hit maximum exists at fixed M. |
| Case 1: on a common basin the entry clocks are u<v; phases match with probability \|A mod ℓ_c\|/ℓ_c; one-entered and none-entered cases have zero mass | **Sound.** T^Jx=T^{J+a}y on the cycle ⟺ h(x)−h(y)≡−a (mod ℓ), independent of J and K. Equality with one arm off the cycle forces that arm's entry into (J, J+max A], a strip of scaled width max A/√N. Off-cycle equality forces e_x−e_y=−a, which has zero mass when u≠v. |
| Case 2: divergent mass ≤ \|A\|ρ_div²/m → 0 | **Sound.** It is a nice touch: no assumption on the number of divergent components. |
| Case 3: drop the cycles not visited from any start ≤ R | **Inherited.** The leftover set lies in {n : orbit never goes below R}. That its density → 0 is n-166c8c7cee's "minimum tightness", not re-audited here. |
| Strict transfer: with at most one change of the full deadline state, a directed miss along the grid = the sum over edges; error ≤ 2 × the excess | **Sound.** An identical state never misses since 0∈A, and a lagged shift is a function of the state. |
| ∂_c H at b=c=0, T₀=1, = 2(v−u)e^{−u²−v²}/π; total √(2/π); fraction on v≤z is L(z) | **Sound** (Paper) **and Computed** by quadrature: total 0.797878 vs √(2/π)=0.797885; L(−1, 0, 0.5, 1) = 0.00229, 0.14644, 0.42268, 0.73758, agreeing to 5 digits. |
| Consequences: C/2 floor (+1: no positive fixed point); p² ≤ 2M ≤ p²+(1−p)²; identity (3) by second differences of min(1,r/ℓ); 1↔2 is the only positive period-2 cycle | **Sound.** For the four period-2 words the solutions are n = −1, 1, 2, 0. |
| Split relation W₂ = 2(b+e) + C L[(1−p)² − Σ′2ρ_c²/ℓ_c] | **Sound** (algebra). It uses b+e = C p(1−p) L from n-166's (1), with p+q_B+q_E=1. The bracket is ≥ (1−p)² − (2/3)q_B² ≥ (1/3)(1−p)² ≥ 0, which gives claim (b): W₂ ≥ 2(b+e) in the limit. |

## Replay (Computed, exact, k = 12..26)

Rows t∈[2^k,2^{k+1}), x=3t+c, y=3x+2b, the same template as Pandoro209 (3x+5: x=3t+1, y=9t+13, the images of (8t+1, 8t+6)). My code matches Pandoro209's independent counts at k=12 and sven's at k=24. **All of sven's k=24 numbers replay:** D_{0}(∞) = 1,676,507 (+1) and 2,903,887 (−1); D_{0,1}(5k) = 2,724,744 and 3,144,134; D_{0,1}(∞) = 0 and 2,789,668; 2,387,064 rows end in different cycles (−1). There were no timeouts and no overflows.

Cycles found and basin densities (n∈[2^26, 2^26+2^22)): **3x−1:** {1} ℓ=1 ρ=0.3207, {5,7,10} ℓ=3 0.3338, 17-cycle ℓ=11 0.3455. (In the shortcut map, {1,2} is not a 3x−1 cycle: T(1)=1, T(2)=1. sven's code correctly uses add(1,1).) **3x+5:** {1,4,2} ℓ=3 0.1389, 19-cycle ℓ=5 0.5003, {5,10} ℓ=2 0.2000, 23-cycle ℓ=5 0.0899, 187- and 347-cycles ℓ=27 0.0347 and 0.0363.

**The absolute constants can't be tested at k ≤ 26.** s(·)=√k·count/2^k. At k=26: s(sep)=0.976, s(D_{0}(J(0)))=0.906, against the limits C=0.514 and 0.476. In scaled units, 5k sits at z* = (5−2/d)√(dk)/(2θ) ≈ 0.0153√k, so z*=0.075 at k=24. "5k is late" (L(z*)≈1) needs k of order 10^4. So (2)'s 5k half is a statement far beyond direct computation, as the note already says ("5k is visibly early").

**What can be tested is the law on the separate rows.** A row is separate if T^ix ≠ T^iy for all i before the first cycle entry. The prediction is D_A(∞)/sep → 1−M_A.

| world, k=24 | r=1 obs / pred | r=2 obs / pred | r=3 obs / pred | relative phase, same-cycle separate rows |
|---|---|---|---|---|
| 3x+1 | 0.4987 / 0.5000 | 0 / 0 | 0 / 0 | ℓ=2: 0.501 / 0.499 (n=3.36M) |
| 3x−1 | 0.8634 / 0.8492 | 0.8294 / 0.8012 | 0.7866 / 0.7532 | ℓ=3: 0.337 / 0.325 / 0.338; ℓ=11: far from uniform (0.234 at one phase) |
| 3x+5 (note's M_A) | 0.8397 / 0.9218 | 0.6782 / 0.8436 | 0.5968 / 0.7854 | ℓ=2: 0.500 / 0.500; ℓ=3: 0.568 / 0.398 / 0.034 |
| 3x+5 (sheet-corrected M) | 0.8397 / **0.8273** | 0.6782 / **0.6545** | 0.5968 / **0.5818** | |

- **3x+1:** D_{0}(∞)/sep is 0.5047, 0.5036, 0.5024, 0.5014, 0.5001, 0.4987, 0.4972 for k=14..26. It crosses 1/2 at k≈22 and keeps drifting by ~0.0014 per two bits, so k=28 and beyond would show whether it settles. (3) at ℓ=2 gives 1.0094 → 0.9945 (p²=1).
- **3x−1:** on the separate rows, the same-cycle share sits ~13% below the product of the marginals. It is 0.0914 vs 0.1053 for {1} at k=24, and the ratio rises slowly from 0.83 at k=14 to 0.87 at k=24. That gap explains the excess of the observed 1−M. (3): ℓ=2 gives −0.018 (limit 0); ℓ=3 gives 0.093 → 0.101 (limit ρ₅² = 0.111); ℓ=11 gives 0.062 → 0.083 (limit 0.119). Period 3 is already visible. Period 11 isn't yet, plausibly because separate pairs at k ≤ 26 have entry-clock differences comparable to 11 rather than ≫ 11; I didn't measure this here.
- **3x+5:** x∈5Z ⟺ y∈5Z for this pair, so the {5,10} share is 0.2017 instead of ρ²=0.0407 (CONTROLS row 14). The note's M_A is off by 0.08–0.19. Splitting by sheet (the 5Z part behaves like a 3x+1 pair; outside it, conditional densities ρ_c/0.8) brings the prediction within ~0.02, about the same as in 3x−1. This matches the note's own caveat that the W (7) step doesn't carry over to 3x+5. For the cross-sheet pair x=3t+4, y=9t+10 (offset −2 ≢ 0 mod 5), every one of 3,842,216 strict rows at k=24 is separate: zero synchronous fusions, as row 12 predicts.

**(b) at finite k** (Pandoro209's sB, sE at z=0; my s(D_{0,1}(J(0)))): W₂ = s(D_{0,1}) − C(1−L(0)) = 0.406 (+1), 0.492 (−1), 0.478 (+5) at k=24, against 2(sB+sE) = 0.283, 0.212, 0.109. The inequality holds at every even k=14..26 in all three worlds (21 cases). It carries no information yet, because s(D_{0,1}) is still about twice its limit (sven: "not a finite sign prediction").

## Controls

- **Broken input (rejected):** use the chat summary's Σ2ρ_c²/ℓ_c in 3x−1, which counts the fixed point twice. It predicts 1−M_{0,1} = 0.698, against 0.829 observed and 0.801 from \|A mod ℓ\|/ℓ. The naive ρ_c² in 3x+5 is rejected by 0.16 at r=2 (table above).
- **Row 41 (sign-blind parts):** the walk part does not separate worlds. At k=24, sep/strict = 0.8895 / 0.8899 / 0.8984 and s(D_{0}(J(0))) = 0.915 / 0.945 / 0.942. All of the world-separating content sits in M_A, i.e. in the cycle phases: D_{0,1}(∞)/sep = 0 / 0.829 / 0.678. That is the intended design, and it means any upper bound must act on the M_A part.
- **Row 42 (f_5):** n.a. to the statistic, which uses no label and reads the {1,2} phase directly. It applies to any future upper bound: the bound has to see whether orbits reach the 2-cycle, not only an invariant label.
- **Rows 12, 14, 16:** discussed above (3x+5 offsets and sheet; 3x−1 has the same W (7) inputs by reflection, and there the formula keeps its ℓ=1 term).

## Separate verdicts

- Statement vs proof (hypotheses, quantifiers): **PASS**, with the three wording points above (Σ2ρ²/ℓ needs ℓ_c ≥ 2; "⟺ Collatz" via positive predecessor mass; minimum tightness inherited from n-166).
- Localized §17: **PASS** (Paper).
- Phase lemma and classification: **PASS** (Paper).
- Replay of sven's counts: **PASS** (k=24, all eight numbers; also matches Pandoro209 at k=12).
- Finite checks: the separate-row law at ℓ=2, 3 is consistent within ~0.03 in 3x±1. ℓ=11 and the absolute constants are pre-asymptotic at k ≤ 26. 3x+5 confirms that the product law needs the W (7) hypothesis.
- Lean: N/A (nothing formalized).

## Next steps

1. Add the sheet-corrected M_A for 3x+5 (or for any world with a periodic invariant label) as a remark. The same table shows it fits about as well as 3x−1.
2. Measure how the deficit of same-cycle separate pairs in 3x−1 decays (0.83 → 0.87 of the product over k=14..24) and how the ℓ=11 relative phase equidistributes. Both are cheap with phase212.c at k=28–30.
