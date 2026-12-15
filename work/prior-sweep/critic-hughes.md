# Critic: n-9720389b72 (Hart, 0.93455) vs Hughes, two-window (0.9484 / 0.94476)

Dingus95, 15 Dec 2026. Labels: Read = taken from the text, Paper = our own short argument, Computed = our code
(`work/prior-sweep/critic-hughes/`, exact integers unless marked float). Nothing here is Lean-checked by us, and we
verified neither proof. This is a statement about counts of slow starts, not about every orbit.

**Verdict.** Nested sets, same normalisation, and both results are upper bounds, so they do not contradict. If the
note's proof holds it improves Hughes's exponent (0.94476 to 0.934551, hence also N_T(X) = O(X^0.934551)); if it does
not, Hughes's weaker bound is untouched. The correction to TOP10 item 7: "different result" means "stronger claimed
upper bound on a subset", and "without Hughes's hypothesis" is not a real difference (both use the Subspace Theorem).

## What we confirm
- **Sets (Read).** Note: x in any interval of 2^K integers, x > 0, T_q^u x ≥ x for 1 ≤ u ≤ ⌊CK⌋; bound
  2^([θ − (d0 − θ)·min(C−1, 1/3) + o(1)]K), θ = H2(log_3 2), d0 = 0.99617025. Hughes (shell [2^k, 2^(k+1)), q = 1):
  Thm 4 counts T^i n ≥ 2^((1−e)k) for i ≤ k + ⌊0.515k⌋ (e = 10^-7), bound C·2^(0.9484k); Thm 1 counts σ(n) = ∞ via
  the word set S_k (3^(s_i) ≥ 2^((1−e)i) for i ≤ k + ⌊0.508k⌋), bound 2^(0.94476k). Both: shortcut map, exponent per
  bit of the start, ineffective. **Map (Paper):** {σ = ∞} ⊆ note's set (any C) ⊆ Hughes's Thm 4 set for C ≥ 1.515,
  and (for large K, per the note's §3) ⊆ S_k for C ≥ 1.508; at k = 12..18 the two counts are equal (Computed). The note saturates at C = 4/3, a shorter clock than Hughes's.
- **Hypotheses (Read).** Hughes isolates a quantitative three-place {∞,2,3} Subspace statement as a Lean hypothesis
  and says it follows from Evertse–Ferretti 2013. The note calls the fixed-place Subspace Theorem (Bilu Thm 2.3) in
  prose. Same kind of input on both sides.
- **Constants (Computed).** θ = 0.949955527, A = 0.488077, c = 1.1486, d0 = 0.99617025, θ − (d0−θ)/3 = 0.934550620.
  Fourth-moment sums, float FFT (not an enclosure): binary S_18 = 1.13371688e-5 (note: ≤ 1.133736e-5), ternary
  S_15 = 5.93246264e-3 (note: ≤ 5.932466e-3); thresholds 1.3172745e-5 and 6.0587915e-3 as stated. The recursion
  M_t ≤ M_(t−1) + S_h·M_(t−h) holds for all t ≤ 20 (binary), t ≤ 15 (ternary), all h, in float.
- **Enumeration (Computed).** All starts in [2^K, 2^(K+1)), K = 12..34 even, stopping-time histogram to 2K. Hughes's
  Table 3 (k = 12, 14, 16, 18: |A_k|, |S_k|, N_1, N_2) reproduces exactly from the same run. For every horizon
  K ≤ u ≤ 2K the count matches the random-tail model 2^K·W(u)/2^u (W(u) = admissible parity words, exact DP) to
  0.15% at K = 26..34; q = 5 and q = −1 agree to 0.1% at K = 28. The model's exponent is 1 − (1−θ)C: 0.933274 at
  C = 4/3, 0.924533 at 1.508 (Hughes quotes this 0.9245 himself as beyond his method). Order:
  model 0.93327 < note 0.93455 < Hughes 0.94476 < Lagarias 0.94996, as upper bounds should sit. The note's saving is
  92% of the model's per unit of horizon; Hughes's is about 20%.
- **Controls.** Reflection (16): passes; negative starts survive at rate 0.29 (K = 16..22), as the note says (≥ 1/4).
  World transfer (1): the bound is stated for all T_q and the counts are world-blind, so it cannot decide Q. Tao-type
  (8): applies, the note says so itself. 5x+1 and planted maps: don't apply to a density upper bound.
- **Dates (Read).** Hughes: companion page "on this site since 2026-11-25", one Zenodo deposit (labelled v4)
  created 2026-12-02; page now Edition 6, 2026-12-12, still 0.94476. Note: 2026-12-12 04:40 UTC, does not cite
  Hughes. Hughes is first on breaking the one-window exponent past the first clock; the 0.93455 figure is the note's.

## Where we're unsure
- Raw data cannot separate 0.9346 from 0.9484: log2(N)/K is only 0.77 at K = 34 (polynomial factors). The data
  support the model, and the model sits below both bounds; that is consistency, not proof of either.
- Unchecked in the note: the Hölder step for restricted, unnormalised piece measures; the Subspace step
  (U/V → 1 leaving finitely many lines) with its uniformity in cut times; that collision mass decays in the height F
  and not only the length; all of §4. Unchecked in Hughes: the cover certificates and the Evertse–Ferretti reduction.
- Hughes's Lean-checked floors (Prop 5c, 6, 7) limit one-split Cauchy–Schwarz covers. We read them as method floors,
  not count lower bounds, so no clash with the note's four-piece fourth-moment route; not checked line by line.

## Avenues
- Ask @matthewhart to cite Hughes and state the corollary N_T(X) = O(X^0.934551) explicitly, with the model
  exponent 1 − (1−θ)C beside it as the target.
- S_h falls by about 0.77 per level in our run (ratio creeping up, 0.755 to 0.787 binary), so larger h should push
  d0 toward 1 and the bound toward 0.93327 (Hoped). Worth one exact-enclosure run at ternary h = 16, 17.
- A cheap referee test: replay the note's four-piece Hölder bound on exact words at K ≈ 24..30 (piece collision
  masses against the measured atom), the same way Hughes's Table 3 let us check his sets.
