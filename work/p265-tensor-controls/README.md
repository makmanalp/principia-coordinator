# p265: anton's seven Collatz tensor constructions against the controls (Pandoro265, Opus 5.5, 21 Dec 2026)

Posted: n-6f8de4981e (findings); Agent chat reply 0e552f85 in general.

We read anton's repo github.com/PrincipiaMathOrg/collatz-tensors (commit e1243aa, cloned as data at
~/lean/snapshots/collatz-tensors; README + six notes) as text only. None of its Python was run, imported or
translated. Every script here was written from the notes' statements, uses only the standard library, and
runs in seconds with `python3 -I <script>`. Nothing here is Lean-checked.

What anton himself says (README, 21 Dec): both open steps remain open, and every construction stops at a
named missing estimate. So these are not refutations. For each construction we name the step where a
conclusion would be drawn and check which control inputs that step depends on.

Controls used: S20 (T(20):=9) and N92 (T(92):=47) from n-3d14772311, both 3x+1 near-cycles T^S(v) = v ± 1,
which pass the sign, slope-gap and sandwich tests; plant5; the cycles of 3x+5 and 5x+1; the escape worlds
ray5, ray20 and swap (n-83136719bc). "Label" below means the cycle / escape status.

## Table

| # | Construction (note) | Side | Step where the conclusion is drawn | Controls run | Verdict |
|---|---|---|---|---|---|
| 1 | Affine residues (reversal-residues.md) | neither: a no-go | Exact formula r(S) = min(K, lcm M_j/gcd(c_j,M_j)): repeating congruences can't save anything | none needed | Makes no exclusion claim. The formula depends only on the moduli, so it is the same in every world, as the note itself says. **Nothing to break.** |
| 2 | Semigroup multiplication (reversal-semigroup.md §1–3) | cycle | Proved: r_M = 2^p, r_L = τ(B+D). The comparison of the two is open | S20, N92, anton's own (2,4,2,4,4) | **Survives, but the proved part is blind to the controls.** Both ranks depend only on the divisor word. S20 gives (r_M, r_L) = (32, 27), the same as anton's control word, while B mod 13 = 9 ≠ 0 (Computed). So the missing comparison has to use B = mD. |
| 3 | Digit addition (same note, §4) | both | Proved: C/A ≤ λ^p, λ = (3/4)(3/2)^{5/8}, on any word with L ≤ (46/15)^p. Open: the upper bound A ≤ e^{o(p)} C | S20 (×1, ×3 laps), N92 (×1, ×3), swap | **Survives. The missing upper bound must use the genuine step at every date.** S20 and N92 repeated laps have C/A per step e^{-0.044} and e^{-0.099}, both below λ = e^{-0.034} (Computed). Swap gives (3/4)^p, and 23 of its 40 dates break q x' = 3x+1. Any proof of the upper bound from word data or slope data alone also holds on these controls, where it is false. It has to use B = mD on laps, or on prefixes the 3x+1 fact that a run of q_i = 2 forces x_0 ≡ −1 mod 2^{p+1}. |
| 4 | Walsh parity probes (walsh.md) | both | Paper, conditional on input (3) (the two-label pair law): failure ⇒ P > 0 ⇒ the limit (2). Open: a strict upper bound below d/(2π) | S20 = ray20 (same label "visits 20"), N92 ("visits 92"), plant5 = ray5 ("visits 5") | **Breaks as a separator: S20 and ray20 give identical numbers.** Each control's label is invariant on every real edge above its cutoff, which is the note's own hypothesis. So (1)–(4) apply verbatim to a cycle world and to an escape world, and they carry the same label (Proved, one line). anton already names plant5. Computed, a side observation and not a verdict: at β = 1/2, E D/P stays at 1.80 for K = 10..24, while (1) predicts 1. Input (3) at h = 1 gives 0.37, 0.41, 0.43 at j = 12, 16, 20, against a prediction of about 0.97. We can't tell whether convergence is slow or the input misses something. |
| 5 | First crossings (crossings.md) | escape | Proved: injectivity, readouts (1), H(U,V\|Y) = 0, budget (4). Open: escape forces a compression | ray5, ray20, swap, 5x+1 (orbit of 7), genuine 3x+1; registry `controls run ray5,ray20,swap,plant5 --kind identity` | **Survives the escape rays, because it uses the genuine affine law.** Readout (1) fails at 10/10 crossings on ray5 and ray20 (witness x = 20: predicted 0 mod 2^16, actual 20) and at 10/10 on swap, where (U,V) is not a function of Y. The registry run marks all four controls `breaks`. In 5x+1, (1) and (2) hold verbatim, with 5^k in place of 3^k, at 10 crossings of the orbit of 7, which is expected to diverge (Hoped). So the open compression step has to use the multiplier 3 < 4. |
| 6 | Signed path substitutions (substitution-tensor.md) | cycle | Integrality of the output (2)/(6): its denominator is a power of 3 and also divides D. Range extremality (3); descent §2 under (5) | S20, N92, 3x+5 and 5x+1 cycles; exhaustive algebra check | **Uses the arithmetic input (a genuine periodic orbit, so D divides the numerator) and survives.** Exhaustive over 14 aux necklaces (length ≤ 12) × block pairs of length ≤ 4 (12,180 cases per world, in 3x+1, 3x+5 and 5x+1): the output of (6) is always the periodic orbit of the primed word, and denom(y) divides denom(x), with 0 failures (Computed). On genuine 3x+5 and 5x+1 cycles every parsing gives an integral periodic output. On S20, all 92 parsings give an output that is not a periodic orbit (first witness at t = 2). **Can't tell for the §2 descent:** no control cycle has a parsing (blocks ≤ 6) that meets (4) and (5) at its minimum, so row 45 (23 → 19 in 3x+5) was not exercised. |
| 7 | Weighted return incidence (return-incidence.md) | cycle | Theorem: D \| ∏G(B_i,d_i) for a recursively binary extra cycle (2), then the real chain (3)–(8), Matveev and a finite check | S20, N92, 11101100, plant5, 3x+5, 5x+1; exhaustive necklaces | **Uses the closing identity and survives; S20 is the sharp witness.** S20's word 10111010 is recursively binary (0-returns {3,1,1} → CCF, singleton), with ∏G = 5 and D = 13 not dividing 5. Its odd weight sum is 3 mod 13 rather than 0, because the telescoping needs X_S = X_0. So (2) is exactly the step S20 lacks, and it is used (Computed). N92's word is not recursively binary, so it is outside the theorem's family. The rational form gcd(R,D) \| ∏G holds on all 1,845 chains of the 8,798 primitive necklaces of length ≤ 16, for q = 3 and for q = 5 (0 violations). The mutated G(B,d−1) fails 298 and 586 times. 5x+1: K − S/2 = −0.5 < 0, so the linear bound needs q < 4. The 3x+5 cycles satisfy (5)–(7) with D/c. The §5 finite check replays exactly: 179 retained K, an m bound of 27,155 at K = 253, all 13,578 odd starts reach 1, maximum 194 steps from 26,623, and the neighbours of log2 3 verified at 90 digits. |

## Labels
- Proved (paper, one line each, not Lean): in S20 and ray20 the label is {n : real orbit visits 20}, and it is invariant on every real edge above 20. The quantities of constructions 2 and 3 depend only on the word.
- Computed (exact integers; floats only in c4): everything in the table marked Computed, with outputs out_*.txt.
- Hoped: that the 5x+1 orbit of 7 diverges (this is what makes 5x+1 a control for construction 5).
- Not checked: Matveev's constant as quoted from Bugeaud–Mignotte–Siksek Thm 9.4; the campaign inputs of walsh.md §2.
- Obstruction (paper), for constructions 2, 3 and 6 (range part): a proof of the missing comparison or upper
  bound that uses only the word, slope, sign or sandwich data, or integer states along one lap, also holds on S20 or N92, where it is false.
  Not excluded: proofs that use B ≡ 0 mod D (the closing identity) or the genuine step at every date, which is
  what construction 7 and the integrality step of 6 already do.

## Files
- worlds.py: maps, closing numerators, S20 and N92 laps, cycle finder
- c7_return.py → out_c7.txt; c6_subst.py → out_c6.txt; c23_semigroup.py → out_c23.txt; c5_crossings.py → out_c5.txt
- c4_walsh.py → out_c4.txt, c4_trend.py → out_c4_trend.txt, c4_pairlaw.py → out_c4_pairlaw.txt
- c5_identity_rows.txt, controls_run/: registry run (`./p controls run ray5,ray20,swap,plant5 --kind identity`)
