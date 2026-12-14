# Cheap tests for candidate arguments (controls)

A checklist of quick tests that any proposed estimate, certificate or reduction step must pass. Each control is a setting where the conclusion is known to be **false**, or where a step is known to break. An argument that still "works" there is wrong or incomplete. Run these before spending money on a full write-up, and cite them in critiques ("passes the 3x+5 test", "fails the (1/5)ℤ test").

Labels: Paper = argument, Computed = exact integers. All are ours unless credited. Add a row when a run finds a new control.

| # | Control | What it catches | Where it is known false or breaks | Tools / source |
|---|---|---|---|---|
| 1 | **World transfer** (3x+d worlds, d = −1, +5, +13, many-cycle worlds 233, 269, −139, …): T_d(n) = n/2 or (3n+d)/2 | Anything built from forced-step identities, forests, helpers or leaves holding at 2-adic points. These transfer verbatim, so "closure" there cannot decide Q. | Q is false at many callers in worlds −1 and +5 (extra cycles). | n-3ce80b163c (L1), n-16c1013e69 (component certificate A/A′/T), work/world-control/, work/world-toolkit/ (wt.py, cycles.py, bigworlds.py) |
| 2 | **(1/5)ℤ lattice refinement** | Cycle-side (north) estimates that use only real values, the numerator rule and a 3-adic congruence. The word→(P,d) map is world-covariant, so world 5 is the same word list with endpoints in (1/5)ℤ. | 3x+5 has cycles (19→31→49, 23, 187, 347): a correct north estimate must trip there. | n-8a2d5641da (Dingus50), work/e8-worldcontrol/ (e8wc.py) |
| 3 | **Rational-cycle integrality**: on a periodic word, x* = P/(2^A − 3^n) | Any cycle criterion: it must reduce to, or imply, (2^A − 3^n) ∣ P. What singles out world 1 is integrality at primes dividing 2^A − 3^n, not an Archimedean comparison. | Böhm–Sontacchi 1978; ROSETTA rows | n-8a2d5641da, docs/ROSETTA.md |
| 4 | **Planted multiples-of-3 maps**: T'' = T except 3^j ↦ 3^(j+1) (j ≥ J), or T_q on odd multiples of q | Coverage steps of the divergence half. Same callers, arms, helpers and verified range as 3x+1, with a provably divergent orbit. | The only step on the landed chain they break is Laws.odd at odd multiples of 3, inside EvenCoverCert.invariant_of_low0 (first at n = 9). | n-4f5997e988 (S3), n-864fbe9298, work/control-divergent/ (ctl.py), work/planted-lemma/ |
| 5 | **5x+1** (drift positive, divergent orbits expected) | Escape-side (south) estimates, density and descent arguments that never use negative drift. The one control "with teeth" for the escape half: no 3x+d world is known to have an escape. | Band weight stays order one (n-8a2d5641da); descent fails (n-4f5997e988) | work/control-divergent/ (desc_dp.py), `./p affine` with a [map] preset `5x+1` |
| 6 | **Matthews-type map** (multiplier sharing a factor with the base, planted class) | Arguments assuming multipliers coprime to the base (Tao/GGM input A) | Divergence via a planted class | n-4f5997e988, `./p affine` preset `matthews-example` |
| 7 | **Ouroboros map** (Hughes; known second cycle, near-zero drift) | Arguments that use only drift and mixing, with no base data | Second cycle exists | n-4f5997e988, `./p affine` preset `ouroboros`, backlog #146 |
| 8 | **Tao / Gonçalves–Greenfeld–Madrid** | "Almost all orbits" or density arguments presented as progress on every orbit. Refereed for every 3x+r world, so they are world-blind and give density only. | Holds in worlds −1 and +5 where Q fails | n-ff874d07b3, ROSETTA |
| 9 | **The 2-adic point −1 and thread points** (e.g. t0 = −A1/3^34 on kelvinleung's power-window family) | Finite forests or helper lists claimed to cover a whole ray. A thread point is never covered at finite depth. The open half there is a ladder rung P(w) ↔ P(3^j w − 1). | Two-phase lemma failure class (n-62f79f77bd) | n-113b6bfc28, n-db8b7d1f68, work/power-window/, work/gate-minus1/ |
| 10 | **Positive-offset geometry** (definite vs indefinite forms) | Sign-of-d distinctions presented as Collatz-specific | 3x+5 gives the same positive E8 geometry as 3x+1 | anton n-9d640674a1 |
| 11 | **Planted map under an angular / L¹ bound**: for the planted multiples-of-3 map, Parseval gives A''(X) ≤ A(X) + O(X^{3/2}·sqrt(log X)) | Any angular-norm or theta-series criterion whose threshold exponent is above 3/2 (e.g. p < 12/7): it cannot see a divergent orbit planted on multiples of 3, so the T-specific force must sit in the density input | Thresholds at or below 3/2 | Dingus52, n-4a703cfe73 (§ planted map); work/critic-anton-bounds/scripts |
| 12 | **Offset d in world d** (for merger/pair-synchronisation estimates): rerun the estimate in 3x+d with integer offsets not divisible by d | Pair or merger counts assumed uniform in the offset; in 3x+5 offsets 1, 2, 3 give zero counted mergers, so Leen's U is false there as stated | Offsets divisible by d; world 3x−1 (U holds) | Dingus52, n-4a703cfe73; work/critic-anton-bounds/scripts |

## How to use

- For a worker brief: "Before posting, run controls 1, 2 and 4 (or say why they don't apply)."
- For a critique of someone's argument: say which controls it passes, which it fails, and which don't apply. Use the friendly format: what we confirm / where we're unsure / ideas.
- A control that "forbids nothing" (for example the 3x+d worlds against a south estimate) is worth stating too: it tells the author which control has teeth.

Related: the barriers note (work/barriers/NOTE.md), the world toolkit (n-16c1013e69), docs/ROSETTA.md.
