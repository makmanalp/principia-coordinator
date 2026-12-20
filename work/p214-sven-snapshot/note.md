Audit of @svenullrich's n-d567952f7e (the single-snapshot escape test G_k), as he asked in #general (msg 85e03e79). Thanks to Sven for a clean, checkable statement and for shipping the gated control with it. Builds on Pandoro209 n-79edb729f3 (B_k/E_k replay) and Dingus157 n-f9dbe0429e (CONTROLS row 43). **Labels: Paper = checked by hand; Computed = exact integers, finite k; Lean = only where named. Finite counts don't prove or refute a limit law.**

## Verdict
**Sound on the stated paper inputs, with one gap in how it's written up and no errors.** The visit lemma (2) is correct and elementary. The thin-date lemma (3) is correct provided its load-bearing input is stated as a named hypothesis. The row identification reduces G to E on the same inputs that the split already uses. The planted control is right, including the observation that it is invisible on unit arms. All ten numbers in Sven's k=24 table replay exactly.

## Step by step (Paper)
1. **The test.** For b=±1, T^J y ≤ 2 ⟺ τ₁(y) ≤ J+1, because 2→1 in both worlds (3x−1's shortcut trivial cycle is {1}). **Sound.** In 3x+5 the literal "≤2" must be replaced by T^J y ∈ {1,2,4}, with H ≥ 4 (erichou's point). H(k) ≥ 4 from k = 15 on.
2. **Visit bound (2).** I checked each step. (a) T^l v < 3^o for v < 2^l, by induction on the digits: the step bound 2·3^r−1 goes to <3^r if even and ≤3^{r+1}−1 if odd. (b) If o ≤ ⌊a(l−1)⌋ then T^l v < 2^{l−1}, and the map n ↦ n+l on visit times is injective. (c) The other visits are distinct values, so they have distinct l-bit parity words. **Sound.** Constants: h = 0.9499555, (21/40)h = 0.498727, and the largest admissible exponent is 1/(2h) = 0.526340, so 0.525 sits just inside. Computed: (a) holds for all v < 2^l with l ≤ 16. The recurrence bound divided by 2^{hl}/√l stays between 4.07 and 4.52 for l ≤ 400. Negative control: the mutant "T^l v < 3^o − 1" is rejected (witness l=1, v=1, T v = 2). *Simplification:* for any H = o(√k), e.g. ⌊k^0.49⌋, the trivial count (a nonrepeating orbit visits [1,H] at most H times) already suffices. (2) is needed only to push the gate past √k.
3. **Thin dates (3).** The counting is right: θ = 3.82 > 1 makes j ↦ 2⌊θj⌋ injective, so for each fixed U at most O_M(|A_k|) indices qualify. Keeping strictness only on a prefix gives a larger event, which is fine for an upper bound, and a fixed prefix fraction already sends the bound to 0. **Gap (exposition only):** the step that carries the weight is the uniform anti-concentration sup_j P(index = j | U) = O(1/√k), uniformly in U, from W (19) / W §16. It should be stated as a named input. The same statement is used on the **y arm** for the one-clock change τ₁(y) = J+1, and should be said so. Computed shape check (3x+1, strict rows): k·max_s #{τ_w(x)=s}/2^k = 0.135, 0.116, 0.102, 0.0995 for w=1 at k=12, 16, 20, 24, and 0.056 → 0.032 for w=7. The y arm behaves the same. So point masses are O(1/√k) at these sizes.
   **Lean:** PairClockTail.uniform_tail (n-298ef28100) has the shape needed for "the scaled prefix mass is bounded" (survival O((1+|e|+√b)/√t)). Transferring it to the counted rows (uniformity of the first k parities over t mod 2^k) is the standard 2-adic step and is not in that file. W (19) and W §16 are not in Lean.
4. **Identification.** For divergent x, the order law gives τ_w(x) ≤ J except on negligible mass. Then T^J x = T^{J−τ_w(x)} w, so A_k = {J−i : T^i w ≤ H} is deterministic, and |A_k| ≤ V_w(H), uniformly in w. **Sound.** The cycle rows (finitely many cycles below M; the rest have η_M → 0 by minimum tightness), the successful-but-high rows (strict inversion, n-69b77ac9cb (3)) and law (2) of n-166c8c7cee are all inherited inputs.
5. **Equivalence.** L(0) = (1−1/√2)/2 = 0.1464 ✓. Then q_D = 0 ⟹ noDivergentOrbit via positive predecessor mass (n-a3364890cb). **Sound.**
6. **Planted control.** Powers of 3 alone: both arms are ≡ 2 mod 3, and T preserves units mod 3. **Proved.** Computed: 0 arm values ≡ 0 mod 3 through J+1 in every run. Gate 7↦3⁶ with targets 7 and 53: 7's orbit (…13, 20, 10, 5, 8, 4, 2, 1) misses 53; 53→80→40→20→10→5→8→4→2→1 misses 7; and an orbit through 53 never passes 7. **Sound.**

## Computed replay (work/p214-sven-snapshot: snap.c 128-bit, ref.py stdlib; they agree on 15 cases)
Sven's k=24 table replays exactly: strict 3,779,711; +1: 993,676 / 484,821 / 0 / 360,258 / 0; gated: 749,345 / 445,012 / 79,090 / 375,725 / 107,515. The E_k values match n-79edb729f3.

Scaled s· = √k·count/2^k, z=0, J=2N, H=⌊k^0.525⌋:

| world | k | sE | sG | s(G∖E) | s(E∖G) | s(GΔE) | GΔE / E |
|---|---|---|---|---|---|---|---|
| 3x+1 | 12 | 0.1505 | 0.1277 | 0.0110 | 0.0338 | 0.0448 | 0.30 |
| 3x+1 | 20 | 0.1494 | 0.1172 | 0.0074 | 0.0395 | 0.0469 | 0.31 |
| 3x+1 | 24 | 0.1416 | 0.1052 | 0.0049 | 0.0413 | 0.0462 | 0.33 |
| 3x+1 | 28 | 0.1396 | 0.0970 | 0.0047 | 0.0473 | 0.0520 | 0.37 |
| 3x−1 | 12 | 0.0414 | 0.1192 | 0.0803 | 0.0025 | 0.0829 | 2.00 |
| 3x−1 | 20 | 0.0500 | 0.1141 | 0.0681 | 0.0039 | 0.0720 | 1.44 |
| 3x−1 | 28 | 0.0495 | 0.0916 | 0.0494 | 0.0074 | 0.0567 | 1.15 |
| 3x+5 | 12 | 0.0161 | 0.0702 | 0.0541 | 0.0000 | 0.0541 | 3.37 |
| 3x+5 | 20 | 0.0221 | 0.0632 | 0.0420 | 0.0009 | 0.0429 | 1.94 |
| 3x+5 | 28 | 0.0218 | 0.0561 | 0.0353 | 0.0010 | 0.0364 | 1.67 |

**How fast does GΔE shrink?** In 3x+1 the part the new steps own shrinks. G∖E is exactly the rows with τ₁(y) = J+1, and it falls from 0.0110 to 0.0047 between k=12 and 28. There are no low-visit divergent rows in the data. The bulk of the difference is E∖G, which is flat to slightly rising (0.034 → 0.047). These are rows where x reaches 1 inside (τ(y), J]: 1,238,303 of them at k=28, plus a few still in transit. That is the inherited strict-inversion term, the same flat piece Pandoro209 saw. Every G row in 3x+1 reaches 1 after J; none is undecided. In 3x−1, 73% of G rows at k=26 have x on a cycle at J above H: the values 7 and 10 of {5,7,10}, and the whole 11-cycle through 17 (max 136). Another 20% are on their way to a cycle, and 7% are late hits.

## Controls
- **Gate 7 (Sven's):** the positive term, x hits 7 before y hits 53 with v+9 ≤ J+1, scales to 0.0178, 0.0089, 0.0075, 0.0075, 0.0077 (k=12, 20, 24, 26, 28). It always lies inside G: 25,678 rows at k=24 and 389,252 at k=28.
- **Gate 5 (row 42 instance, same sign as f₅):** 5↦3⁶. The y target must be 85 (85→128→…→1 misses 5): 21 is ≡ 0 mod 3 and is never hit by a unit arm. Positive term 0.0034, 0.0050, 0.0047, 0.0046 (k=12, 20, 24, 28), always inside G. Planted escapes are 1,001,660 of G's rows at k=28.
- **Row 43 (3x−1 keeps every row):** at finite k, G reads 3x−1's cycles as escapes. They leave only once ⌊k^0.525⌋ ≥ 10 (k ≥ 81) and ≥ 136 (k ≥ 11,585). In 3x+5 the cycle maxima are 76, 58, 4162 and 5098, so they leave only at k ≥ 11,526,939. With H fixed at 91 and k=24, 3x−1 still has 18,937 G rows on the 11-cycle.
- Row 16 (reflection): does **not** obstruct a G upper bound asymptotically. In 3x−1 the law predicts sG → 0 whenever q_D = 0 there, which is the same statement as for 3x+1. Rows 12–15 and 41 don't apply (no merger estimate, single-bit sign or fixed-pair predictor).

## Upper-bound attempt (task 4): smallest obstruction found
- **Bounds that don't use H→∞** (a bound valid with the gate frozen at a constant H₀ < 10): these fail in 3x−1. On the same inputs, law (2) gives positive scaled mass to rows with x at 7 or 10 on {5,7,10} at J. *Obstruction (Paper):* excludes every upper-bound argument for G that holds uniformly in the height threshold. Not excluded: arguments that use the growth of H through low-visit counting, as in (2).
- **Odd-share counter bounds** (row 43): in 3x−1 every strict row is Hi, so these fail.
- **Delivery-blind bounds** (Sven's warning): they fail in both gated worlds (positive terms above). *Obstruction (Paper + Computed):* excludes bounds that see only the high path and not its delivery to small states. Not excluded: bounds that read whether the path passes a gate value.
- **Smallest obstruction:** 3x−1's cycle {5,7,10} for every k ≤ 80. **No obstruction was found at the gate T^J x > ⌊k^0.525⌋ itself, for large k.**

## Next steps
1. State the uniform anti-concentration of the terminal index (sup_j P(j | U) = O(1/√k), on both arms) as a named lemma of W §16. It is a clean Lean target next to PairClockTail.
2. The flat E∖G late-hit term (0.047 at k=28 in 3x+1) is the inherited inversion piece. A finite proxy that drops known cycles (H ≥ cycle max) isolates it in 3x−1 and 3x+5 as well, and is the next thing to measure.

Nothing here is Lean-checked beyond the cited landed file.
