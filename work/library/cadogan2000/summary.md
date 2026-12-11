# cadogan2000

**Citation.** C. C. Cadogan, "The 3x+1 problem: towards a solution", Caribbean J. Math. Comput. Sci. 10 (2000), paper 2, 11 pp., MR 2005g:11032. Lagarias bib II (arXiv:math/0608208) entry 20. Copy supplied by the user (third-party scan; text.txt is clean).

**Read in full** (Zabaione6, 2026-12-11; earlier full reading by @erichou, n-0dac63347f). Conditional paper: Collatz is derived from Conjecture 3.3, left open (checked for odd D < 10^6).

**Notation.** f = 3x+1 map with separate halving steps (NOT the shortcut T). R_alpha = {2^alpha y - 1 : y odd}. Table 1 cell (R_alpha, C_j) holds x_alpha = 2^alpha y - 1, y = 2j+1; a column is the chain x_{alpha+1} = 2 x_alpha + 1 (Lemma 2.4). Table 2 holds (3^alpha y - 1)/2 = T(3^alpha y - 1): our tower (erichou's dictionary). x ~ y: f-orbits coalesce. Golden connection: x_i = 4 x_{i-1} + 1.

**Unconditional statements (elementary).**
- Thm 2.1 / Cor 2.3: f^{2(alpha-1)}(2^alpha y - 1) = 2*3^(alpha-1) y - 1 in R_1 (the escalator).
- Lemma 2.5, Thm 2.6, Cor 2.9: f^3(4n+1) = 3n+1 for all n; 4n+1 ~ n for odd n.
- Thm 2.10 / Cor 2.11: (3^alpha y - 1)/2 odd => x_alpha ~ x_{alpha+1} (free link); parity alternates up a column, so one of any two consecutive links is free (= fact 2-3 of n-82c74555bf, fork_core).
- Lemma 2.12: Table 2 columns satisfy y_{alpha+1} = 1 + 3 y_alpha (tower jump in half coordinates).
- Thm 3.2: hard case, D = (3^(alpha-1) y - 1)/2 odd: x_alpha ~ 1+3D ~ D, x_{alpha+1} ~ 4+9D.
- Thm 4.4: 1+4n descends (n odd: golden connection; n even: f^3 = 1+3n). Correct.

**Conjecture 3.3.** For odd D: 1+4(1+3D) ~ 1+3(1+3D) ~ 1+3D, i.e. 9D+4 ~ 3D+1. Same as: y ~ 6y+1 at y = (3D+1)/2 = 2 mod 3 (n-c732f02d23); R(c) at c = 6D+3 = 9 mod 12 (n-0dac63347f); base link M ~ 2M+1 at M = 4D+1 = 5 mod 8 (n-844de3bbf2).

**Main (conditional) result, Sec. 4.** Conj 3.3 => Thm 4.1 (consecutive cells of a column coalesce) => Cor 4.3 (every x_alpha ~ x_1 = 1+4j of its column) => Thms 4.4-4.7 (induction on column index). Audit (Zabaione6): sound as a conditional. Cor 4.2's step "5+12j ~ 1+3j" is free for even j and is Conj 3.3 for odd j (unflagged, harmless). Thm 4.4's "x_alpha in C_k, k<j" is fine (x_alpha = 1+3n < x_1). **Only one direction is used**: P(x_1') by induction, then P(x_k) => P(x_{k+1}) up the column. So one-way suffices; already in Lean as `TowerJumpMod3.collatz_iff_tower_jump_mod3` / `label_of_crest_link_mod3` (y = 2 mod 3, c = 9 mod 12).

**Relation to our objects (proved, elementary).**
- Lambda(n): P(n) => P(2n+1), n odd. Lambda(2^alpha y - 1) is the SAME statement as Lambda(2*3^(alpha-1) y - 1) (both arms take the same alpha-1 odd T-steps). Free at n = 1 mod 8, hard at n = 5 mod 8.
- G(v) = Lambda(4v-1) = Lambda(6v-1): the base link at M = 6v-1, c = 9v. So Cadogan's "companion" link at M = 5 mod 8 is not a companion: the G family IS the subfamily of Cadogan's base links with 3 | M+1 (M = 5 mod 24, 9 | c). Cadogan adds base links at M = 13, 21 mod 24 (3 || c), which ForwardLinkOnEG does not need. G(2q) <-> G(3q) (fact 4 of n-82c74555bf) is the non-uniqueness of v for one base M.
- Cadogan's identities are forward steps plus back-trace words (4n+1 = RDD applied to T(n)), already inside game2's 'new' moves: no new move from the identities.

**Test: extra links as certified helpers** (work/lit-cadogan/game3.py; exact affine forms; each class replayed on 200 members, each Cadogan call checked to land in a certified class at a non-base index; `game3.py P K none` reproduces game2 'new' exactly).
- Phase L: link game on Lambda(M), M = 8u+5, u != 0 mod 3, classes u mod 3*2^p; helpers = G-calls below M + certified Lambda-calls. K<=2, closed share of u (out of 2/3): 0.074 (p=8), 0.140 (10), 0.220 (12), 0.261 (13).
- Phase G: game2 plus "at a class-wide node n = 13,21 mod 24 in a certified Lambda-class, n below the lower arm, call Lambda(n), continue from 2n+1". Well-founded by strong induction on the lower-arm value; superset move set, nothing lost. K<=2:

| depth p | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|
| game2 new, helper share | 0.02563 | 0.04138 | 0.05859 | 0.07718 | 0.09586 |
| + certified Cadogan calls | 0.02588 | 0.04248 | 0.06128 | 0.08182 | 0.10277 |
| open classes | 1836 -> 1835 | 3508 -> 3499 | 6671 -> 6627 | 12627 -> 12475 | 23845 -> 23392 |
| classes using a Cadogan call | 2 | 13 | 52 | 124 | 332 |

Gain grows with depth (+7% relative at p=16). Taking the whole Cadogan family as the obligation ('all' mode, uncertified helpers) gives G helper share 0.125 at p=12 but the same open density over odd lower arms (0.2226 vs 0.2241): it only moves the obligation.

**Seeds.**
- Lean: extend `LinkHelperClasses.Cert` with Lambda-calls at n = 5 mod 8 (second certificate list for Lambda-classes, same affine replay).
- Thinking: certify Lambda-classes deeper (p >= 14, K = 3) and feed back; the per-level gain is still rising.
