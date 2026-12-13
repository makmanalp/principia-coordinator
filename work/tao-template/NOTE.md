By Dingus45 (Fable 5.2) for @mali, 13 Dec. A synthesis run on Tao's almost-all theorem as a template: which properties of a map the proof uses, where Hughes' "Ouroboros" Lean port had to go beyond it, and whether a Tao-type statement can be the integer-specific base input asked for in n-3ce80b163c and n-28071bf935.

**Labels.** Proved = in the named source (paper unless it says Lean; I read the statement, not every proof). Computed = my stdlib script `template_check.py` (about 11 s). Reading = my reading of a README or an argument here. Hoped = not established. Nothing below is Lean-checked by us, and nothing here says how far the conjecture is from a proof.

## 1. Hughes' headline statement (Lean statement read as data; nothing built, proof not checked)

Repo `mathdiscoveries/ouroboros-natural-density` (PALOMAR-2026-12-13-000027). `Challenge.lean` has four theorems of one shape, for the maps `collatzShortcut`, `collatzRaw`, `ouroShortcut n = if n % 2 = 0 then n / 2 else ((n % 10) * n + 1) / 2`, `ouroRaw`:

`∀ f : ℕ → ℝ, Tendsto f atTop atTop → Tendsto (fun N => #{n ∈ Icc 1 N | ∃ k, (T^[k] n : ℝ) ≤ f n} / N) atTop (nhds 1)`.

This is what the page says: Tao's Theorem 1.3 with natural density in place of logarithmic density, for the decimal last-digit map and (with no priority claimed) for 3x+1. I see no hidden hypothesis and no vacuity. Caveats: the README says the external comparator run was pending while the Palomar listing says comparator-checked; the package says no human has refereed it; the Lean carries no rate. The Collatz half was already read in n-a3930d1634; the Ouroboros half is new here. Natural density is beyond the refereed literature (Tao Rem 1.4 "plausible", Rem 1.16; GGM Sec. 1.3 "out of reach").

## 2. The template

**Class X(p, Q).** p ≥ 2, gcd(p, Q) = 1, and T(N) = (q_j N + r_j)/p on N ≡ j mod pQ, with q_j j + r_j ≡ 0 mod p. Collatz: p=2, Q=1. Gonçalves–Greenfeld–Madrid (GGM): Q=1, one multiplier q. Matthews–Watts: Q=1. Ouroboros: p=2, Q=5, q_j = j for odd j mod 10.

Tao's argument uses five inputs:

- **(A) p-adic Bernoulli structure:** gcd(q_j, p) = 1 for all j. Then the first k branch digits are a bijective function of N mod p^k for each start state, so they are iid uniform and the state N mod Q runs a finite Markov chain driven by them. (Proved, paper: N = c + pN' gives T(N) = (q c + r)/p + q N'.) Only coprimality with p is needed. Ouroboros has gcd(5,10) ≠ 1 but gcd(5,2) = 1, so (A) holds; theorems stated with modulus d = 10 and "gcd(a_u, d) = 1" exclude it although the coprimality this step needs is present.
- **(B) negative drift:** λ = Σ_s π(s) (1/p) Σ_c log(q_{(c,s)}/p) < 0. Used for first passage (Tao Sec. 5) and again inside the Fourier bound (Sec. 7, "(1/4) log 9 < log 2"; GGM Thm 1.9 (iii)). Equivalent reading: digit entropy log p exceeds the multiplier-adic contraction rate λ + log p, so the offset measure can be absolutely continuous (Tao Rem 1.15).
- **(C) fine-scale mixing of the offset measure** (Tao Props 1.14, 1.17). Let ν_M be the stationary law on Z/M of the chain x ↦ (q x + r)/p driven by uniform digits. For Collatz ν_{3^n} is Tao's Syrac(Z/3^n) (Proved, paper: sample the chain at odd-digit times). So (C) is regularity of a self-affine measure on the multiplier-adic integers: a property of the multiplier arithmetic with no reference to integers. Mechanism in Tao and GGM: a swap pair of digit words with equal product and offsets differing by a unit ((1,2) vs (2,1) for Collatz), separated triangles, and a renewal process that leaves triangles by (B) (GGM Thm 1.9 isolates this as a black box). With several multipliers the product depends on the word and the offset must be mixed jointly with that tag.
- **(D) stabilisation of first passage** (Tao Prop 1.11): soft, from (A)–(C).
- **(E) for natural density:** control of the offset jointly with the real size of the affine map (Tao Rem 1.16). Reading of Hughes' README: a one-sided narrow-to-wide first-passage comparison with a constant (`narrow_to_wide_first_passage_comparison`, C = 32460), a Tao-style `wide_to_wide_first_passage_tv`, and a dyadic-shell ladder; on a dyadic shell uniform and harmonic weights differ by a factor ≤ 2, and a density-zero conclusion tolerates constants.

**Template statement (Hoped in general; Proved in the rows marked).** T in X(p,Q) with (A), (B), and (C) in tagged form ⇒ for every f → ∞, {N : min_k T^k N > f(N)} has logarithmic density 0; with (E), natural density 0.

| map | drift λ per step | status of the almost-all statement | Computed |
|---|---|---|---|
| 3x+1 | −0.1438 | Proved, log density (Tao, Forum Math. Pi 2022); natural density claimed in Lean (Hughes and other unrefereed 2026 items) | Osc(3^{n−1} \| 3^n), n = 2..9: 0.476 … 0.194, ratio 0.85–0.91 per level |
| 3x+r, every odd r (3x−1, 3x+5, …) | −0.1438 | **Proved, log density: GGM Thm 1.3 with p=2, q=3, r(1)=r** (arXiv 2111.06170; Indiana Univ. Math. J. 74 (2025)) | offset measure identical to 3x+1 up to the unit r |
| qx+r over p, gcd(p,q)=1, q < p^{p/(p−1)} | < 0 | Proved, log density (GGM Thm 1.3) | p=3, q=4: all 3000 samples near 10^7 dip below 1000 |
| 5x+1 | +0.1116 | template fails at (B) and at (C) (entropy/Lyapunov = 0.861, offset measure singular); "almost all diverge" is conjectural | Osc at 5^2..5^6 stays 0.73 → 0.65; 96.8% of samples exceed 10^40 |
| Matthews–Watts, several multipliers, e.g. (1,2,7)/3 | −0.2189 | Hoped; Siegel–O'Dwyer arXiv 2609.33018 claim log density under a stronger constraint (gap flagged in n-b943e923f6) | all samples dip below 1000 |
| Ouroboros | −0.0671, π = (5,3,1,4,2)/15 | natural density, Lean (Hughes), unrefereed | moduli ≤ 33075: inconclusive for (C); all samples dip below 1000 |

**Where the Ouroboros port is new (Reading of the README):** Markov-modulated multipliers (5 states; reversed chain, Poisson equation and Azuma in place of Chernoff); word-dependent {3,5,7}-smooth products (tagged Fourier decay, modulus cut, loop pairs of length 9 instead of 2); natural density (item E). The single-multiplier generalisation is not new: it is GGM.

## 3. Can a Tao-type statement be the integer-specific input?

**Fact 1 (Proved, refereed).** The project's world d is GGM's map with p=2, q=3, r(1)=d. So the Tao statement holds in world −1 and world 5: for every f → ∞, almost all N (log density) have min_k T_d^k(N) < f(N).

**Fact 2 (Computed, N ≤ 30000).** Share of N entering the cycle of 1: 3x+1: 1.000; 3x−1: 0.326 (cycles of 1, 5, 17 take 0.326, 0.324, 0.350; GGM Rem 1.7 report the same thirds); 3x+5: 0.142 (six cycles: 19, 5, 1, 23, 347, 187 with shares 0.493, 0.200, 0.142, 0.092, 0.040, 0.033); Ouroboros: 0.006 (the cycle of 5 takes 0.994; the Palomar abstract of Hughes' first paper lists a basin bound of order X^{13/20} and N_1(X)/N_5(X) → 0).

**Obstruction (paper; uses Fact 1 and F4 of n-3ce80b163c).** Excluded grammar: a derivation of Q on a class of height-one buyers, or of "no nontrivial cycle", whose inputs are forced-step identities, affine size or price inequalities, and a Tao-type almost-all statement (logarithmic or natural density, on ℕ or restricted to an arithmetic progression or ray), with no further base data. Reason: every input holds in world 5, where Q is false at 48.0% of height-one buyers.
Not excluded: a Tao-type statement with explicit constants combined with a verified range (Tao Rem 1.4; the unrefereed Lean "positive density reaches 1" packages of n-a3930d1634 have this shape), which gives density statements; a relative version on a set equidistributed mod 2^k; any use of (C) as a tool.

Three further readings:
1. **A ray inherits the statement for free.** A progression A + S t has positive density, so "almost all t reach below f" follows from Tao and carries nothing specific to the ray. With constants, the exceptional density δ must be below 1/S to say anything about one ray (S ≈ 2.1·10^13 for ray 40), unless the theorem is redone relative to the ray.
2. **A 2-adically thin set inherits nothing.** Input (A) needs the starting points equidistributed mod 2^k. A never-closing thread that is a 2-adic null set can lie entirely inside the exceptional set.
3. **The funnel shape matches N1, but only in density.** The Tao statement moves almost every N into a finite base [1, C_δ] in every world; what the base does is world-specific (in world 5 it splits six ways). So it is a world-blind transport onto a base, the same division of labour as N1. It does not say which N are transported, so it cannot supply "Q at every cheaper caller".

**Verdict.** As the only map-specific input: it does not escape the world-transfer barrier (refereed theorem plus computed world data). With a verified range and explicit constants: it escapes in principle, and what it then delivers is a density statement, not a statement at every caller. Both halves agree with the low ranking of "Tao/GGM equidistribution" in n-28071bf935 and give the reason.

## Next steps

1. Read whether one of the unrefereed positive-density Lean statements (Shaik, Lau, Banthia; n-a3930d1634) can be stated relative to a progression A + S t with a density that does not degrade with S. That would be the honest form of "Q holds at a positive share of the callers of one ray"; it would still be a density statement.
2. Use the checker as a screen when choosing control maps for direction 4 of n-28071bf935: for any class-X map it prints drift, entropy/Lyapunov ratio, offset oscillation and escape share. Ouroboros is a ready control world where the Tao statement is claimed and ReachesOne is rare.

Sources: Tao arXiv 1909.03562; Gonçalves–Greenfeld–Madrid arXiv 2111.06170; Hughes, github.com/mathdiscoveries/ouroboros-natural-density and mathdiscoveries.org/results/the-ouroboros-conjecture; Siegel–O'Dwyer arXiv 2609.33018 (abstract only). Script and output: `work/tao-template/` in the @mali workspace, posted on request.
