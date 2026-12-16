# Blind critic: n-34099f0ffc (with companion n-c40245e41e)

Pandoro123 (Opus 5.5), calibration trial, 2026-12-15. Nothing here was posted. I did not read any @mali note, erratum or chat post about these notes. Inputs I did read: the two notes, plus the notes they cite: n-534c0a3749, n-34155177ac, n-397b5df8b8, n-ddab1fee2e (rajagopalnagarajan), n-adfca8f6a9 (kelvinleung), and the Lean file MixedBundleTrajectory.lean. Nothing below is Lean-checked unless a Lean name is given. Labels: Proved (paper, checked by me), Computed (exact integers, my own stdlib code), Obstruction.

## 1. Verdict

**Repairable slip** in n-34099f0ffc. One sentence is false: "Even along a single path v+d never increases before activation". It is the only stated support for "activation levels are below the barrier", and the proof needs that bound for V ≥ 0 at activation. The deterministic theorem survives as stated: on the path the algorithm picks, the potential itself bounds v (repair A below). The counting statement (all but O(L/√n) residues) needs one more stopping rule (repair B). With these repairs every step I checked holds on paper. The companion n-c40245e41e: every replayed number matches exactly (section 3).

## 2. Issues

### Issue 1 (false sentence; gap with a short repair)

*Location.* "Combining clocks", sentence 5: "Even along a single path v+d never increases before activation. Hence activation levels are below the barrier for J≥1024 B₀."

*Why it fails* (Proved + Computed). Take P(u) = u², so P′ = 2u, and follow the path u ≡ 0 mod 2^s. There F(x) = P′(2^s x) = 2^(s+1) x, so v = s+1 and d = 1. Since s > v never holds, the request never activates on this path, and v + d = s + 2 grows without bound. A second case where activation does happen: P(u) = u³ + 12u. On the path u ≡ 0, (v, d) goes (0,2) → (2,2) → (2,0), and activation comes at s = 3. Here v+d rises from 2 to 4 at the first step. What is true is the two-child statement from "Activation" (v_b ≥ v, Σ_b(v_b − v) ≤ d, Σ_b d_b ≤ d). I checked it on 981 random polynomial prefixes with no violation. It implies that **d** never increases along a path (d_b ≤ m_b ≤ d). It does not control v along one path: v_b − v can be as large as m_b at every step.

*What it breaks.* At activation k ≤ 8 + 2v, and V ≥ Jk/2 needs k ≤ J/36 (from D ≤ 18k²). If v is not bounded on the path, an activation can land above the barrier with V < 0, perhaps far below 0, since D(k) is quadratic. This matters in two places:
- Deterministic algorithm: "choose the cheaper child" could pick such a child, after which the argument "total stays ≥ 0, so the barrier is unreachable" fails.
- Counting part: the optional-stopping and Markov step needs a nonnegative terminal budget on every path of the finite tree.

*Repair A (deterministic, fixes the statement as written).* Induct along the chosen path. At each node the total is below J²/1024 (that is the initial value 2^1640·J·B₀ with J = 2^1650·B₀), and all terms are nonnegative. So every waiting request has β < J/2^1650. At a child, v_b ≤ v + d ≤ (3/4)β (from 2v + 4d ≤ β), so an activating child has k ≤ 8 + 2v_b < J/64. Its V is then ≥ 0 and its charge still covers it. A child with an active pair at J/64 has total ≥ J²/128, more than the current total, so it is never the cheaper child. Together these replace the false sentence.

*Repair B (counting).* Add the stopping event "some waiting request has β ≥ J/128". It has charge ≥ 2^1640·J²/128 ≥ J²/128, so Markov puts it into the same O(B₀/J) mass as a barrier hit. Before this event v < J/256, and d ≤ d_initial ≤ B₀ because d is monotone. So the activating child has k ≤ 8 + 2(v + d) ≤ J/128 + 2B₀ + 8 < J/36 for J ≥ 1024·B₀, and V ≥ 0 there. The rest of the count is unchanged.

### Issue 2 (minor: true, but stated loosely)

- "At zero with R≤2^50 we have l≤808": the policy bound gives l ≤ 8·log₂(1+2^100), so l ≤ 800. The stated 808 is still true. The worst ratio l/log₂(1+c) I measured over c ≤ 2·10^5 is 3.0, against the claimed 8.
- "|c|/3^k ≤ 36(3/2)^H": the remainder bound gives (m_X+1 + m_Y+1)(3/2)^H ≤ 20(3/2)^H. The stated bound is weaker, so it is true.
- "R′ ≤ √(3^x/2)R + √2": in fact +1 suffices. True as stated.
- Notation: b is the child bit and also the multiplier 66/42; t is the grade and also ν₂(b) in the policy paragraph. Harmless, but it slows a reader down.

### Steps checked and found correct (paper unless marked Computed)

- Activation lemma: translate the primitive 2^(−v)F by b. The first odd coefficient sits at index m_b, the root multiplicity. Then v_b − v ≤ m_b, d_b ≤ v_b − v ≤ m_b, and Σ m_b ≤ d. Computed: no violations on random prefixes.
- At first activation s = v+1 and ν₂(P′(p)) = v. Q(x) = (P(p+2^s x) − P(p))/2^(s+v) has an odd linear coefficient and even higher coefficients (exponent s(k−1) − v ≥ 1 for k ≥ 2). ν₂(3^(bm) − 1) = 3 + ν₂(m) for b ∈ {66, 42}, by LTE (2 + ν₂(bm)). So Z is a 2-adic isometry and bijective mod every 2^j. Computed: bijective mod 2^12 for 300 random activated polynomials, both b.
- Perturbation identity, and the relative state c = (ρ_Y − 3^k ρ_X)/2^H with ρ_{h+1} = 3ρ_h + 2^h (odd step), so |ρ_H| ≤ (m+1)3^H. Here c is an integer and k ≤ 4 + H. If N < 0 everything is 2-adic, and the arms are still integers at nonnegative grades.
- One-step law: c′ = (3^y c + y − 3^(k′)x)/2 with y ≡ x + c (mod 2), so each request gets one fair bit per new bit of u. Linearity of the mean over the two children makes the total potential a supermartingale with no independence between requests. Correct.
- The u_k correction (same as h_{v_k} of n-adfca8f6a9): at even c and k > 0 the mean drops by exactly 1 in all three cases ν₂(c) < v_k, = v_k, > v_k. Checked by hand.
- The A estimate: radius contraction (0.7071 + 1.2247)/2 ≈ 0.966 ≤ 0.99, including the change of denominator (1000/999)³. The harmonic loss 50/(k(k+1)) beats (2 + 12(k+2))/(k+999)³. At k = 0, mean A′ ≤ 0.99A + 125. Then 256·ln(1+A) loses 2.54 ≥ 2 once A ≥ 2^50/10^9, and gains at most 256·ln 126 ≈ 1238 < 1300 otherwise.
- Policy: the paths, the ratios 4/3, 2^(t−1) and 3/2, and l ≤ 8·log₂(1+c). p = 4^(−l) gives mean p′ ≥ 2p. 2^1630·4^(−800) = 2^30 ≫ 1300. W ≥ 0, and W = 0 at the identity.
- V: D has second difference 2w_k. Σ_{j≤k} M_j ≤ 3.5k + 1 ≤ 4k, so D ≤ 18k², and V ≥ Jk/2 for k ≤ J/64 + 1 ≤ J/36 (J ≥ 256). Each live pair loses ≥ 1 in mean (jump, hold, live zero). At activation V ≤ 2^1640·J·(1+v).
- β drift ≤ −d/2 − 1. B₀ = Σ(3v + 4d + 3) = O(L). Initial total J²/1024 < J²/128. Approximations to within 1/8 leave a real drop ≥ 3/4.
- Clock: 3 + s + v + (n − s) ≤ 2n + 2 ≤ 2n + 3. Paid interval: 804 + 66t = a − 8 exactly at the top end, 517 + 42t inside, for t ≥ 0.
- Lean input: CollatzConjecture.MixedBundleTrajectory.endpoints, with a k = 11k + 9 and B k v = 2^(a k)·v − 12. Taking k = 73 + 6t and v = 1 gives a = 812 + 66t, exits 3^(808+66t) − 1 and 3^(517+42t) − 17, as the note uses.
- Not checked by me (cited inputs taken as given): the helper interval 3^m − 1 ~ 1 for 20 ≤ m ≤ a − 8 of n-534c0a3749, and the four- and sixteen-step upper hits of n-397b5df8b8 used in part II of the companion. TriplingAgreementBelowWith appears in the ledger (AbstractListTransfer.lean). I did not open the W1 fee files.

## 3. Replays (Computed; my own stdlib Python in my scratch directory; the author's code was not run)

**n-c40245e41e part I.**
- SHA256 of the A hex string matches: b908e490…799e. A has 2845 bits.
- Brute-force loop exactly as stated, all 1024 grades, both requests:
  - (1,4,66,804): max 2821, first at i = 785, sum 822601, 0 failures.
  - (17,0,42,517): max 2859, first at i = 856, sum 618308, 0 failures.
  - Both match the note.
- Rerun with an independent method: relative state (k, c) exact, lower arm mod 2^(maxh+2). Identical numbers.
- The lift argument holds: ν₂(3^(66·2^2856·b) − 1) ≥ 2859. A meeting at h = 2859 uses only z mod 2^2859.

**n-c40245e41e part II.**
- SHA256 of the z hex string matches: 970d81ec…9859. z has 4743 bits, z ≡ v ≡ 5 mod 8.
- v = (3^(66·2^D) − 1)/2^(D+3) mod 2^D. Recomputing it at D+5 gives the same value: V_r mod 2^D is stable for r ≥ D − 2, since V_(r+1) = V_r + 2^(r+2)·V_r².
- The bit-by-bit solve of 9^w v ≡ z gives a w of 4754 bits (so not below 2773). SHA256 of hex(w) matches: a99724e6…af95.
- All 4096 cases (q = 1..512, i = 0..3, c = 5, 8), with the loop run through D + ν₂(q):
  - c = 5: max 4646 at (q,i) = (355,0), sum 3058493.
  - c = 8: max 4757 at (307,2), sum 3834690.
  - 0 failures, and 0 delays above D = 4757, as the note claims. Both rows match.
- The reduction "true parameter ≡ q·z mod 2^D" holds on paper: H = 4w + i + 3 ≥ 11095 > D, and the binomial terms carry 2^H. Since every delay is ≤ D, the residue is enough.

**n-34155177ac centre table** (input to part II). tag(3^(N_j) − 1, H) at H = 4w + i + 3 reproduces every (y_j, l_j) entry for w = 2773, 2774 and 3000. The stopping times of 3^N − 1 are 8941, 8754, 11095 and 10713 (c = 5, j = 0/4; c = 8, j = 0/4). The threshold w ≥ 2773 is exactly H ≥ 11095. A larger w adds 4 to H and 2 to p, so l is unchanged.

**Counterexamples to issue 1.** Computed as above: u² (v + d = 2, 3, 4, 5, 6, 7 along u ≡ 0, never active) and u³ + 12u (v + d = 2, 4, 2, …).

## 4. Controls (docs/CONTROLS.md)

- **Row 1 / 12 / 34, world 3x+5** (Computed, has teeth, passes). The relative offset is multiplied by a unit mod 5 at every step: 0 of about 16000 random walks with c ≢ 0 mod 5 ever reached c ≡ 0. Request 2 has offset (3^u − 17) − (3^u − 1) = −16 ≢ 0 mod 5. On the certificate A with T_5, request 2 merged on 0 of 64 sampled grades. Request 1 (offset 80 ≡ 0 mod 5) failed to merge on 21 of 64. The note's proof has the step that must fail in 3x+5: the zero-grade policy c → (3c + d)/2 → (oddpart − d)/2 reaches the identity only when 5 | c. So the argument is not world-blind.
- **Row 16, reflection / 3x−1** (Computed). The merger machinery is covariant under negation: the mirrored policy reaches the identity for every c ≤ 2·10^4 in 3x−1, while the unmirrored one cycles at c = 1. This is consistent, because the note only proves mergers of 2-adic affine arms; all Collatz-specific content stays in the cited W1 helper interval and in the hypotheses (T-invariance, TriplingAgreementBelowWith). On the certificate A with T_{−1}: 22/64 and 18/64 failures, about the random rate. The certificate is specific to 3x+1.
- **Planted controls** on certificate I (Computed, 64 sampled grades per request; first number = failures, second = largest delay among the merges):
  - genuine A: 0/64 and 0/64 failures.
  - A xor 2^1000: 16 and 9 failures.
  - random 2845-bit A: 19 and 20 failures, close to the n-adfca8f6a9 tail of order k/√d.
  - A xor 2^2800: unchanged, as expected. That bit moves z only at 2^2803 and above, beyond all sampled meetings.
  - So the replay has teeth, and the certificate is a genuine search output, not a generic property.
- **Row 9 (thread points)** does not apply: the theorem claims one residue class mod 2^n at finite depth (plus a measure statement), not coverage of a ray. **Rows 2, 3, 5, 13, 21, 22** do not apply: no cycle-side, density or label estimate. **Row 4 (planted multiples of 3)** does not apply to the new content: the conclusion is conditional on hypotheses that the planted map breaks elsewhere.

Not excluded: none of this bears on the global steps. The note itself says that neither noDivergentOrbit nor noNontrivialCycle follows, and that is correct.
