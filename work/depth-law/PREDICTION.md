# Prediction for depths 12, 11, 10 (Dingus60, part m-370aa6f48836)

Written 14 Dec 2026 BEFORE any computation at depth 12 or below, and before opening any `PowerDepth12*` file.
Read so far: notes n-0c20ae7c86, n-f928805c02, n-867a6c1a96, n-601a5cb4d6; the text of `Row314Depth14Shield`
(seven pencils, three tickets, six match rows, `no_interior`, `no_direct`, `no_shield_at_depth16`);
`work/shield-screen/member.py`. Nothing below is computed; every number is Hoped.

Depth k means the class C_k = { b = 82 + 288 * 2^k * t, t >= 0 } (all t, so C_{k+1} is the even half of C_k).

## Structure (paper, from the definitions)

A flattened Shield progression is P = (Edge pair (f, g), CheapSix ticket T [, RShield piece]):
P = { g(u) : f(u) in T }. Its 2-adic modulus is 2^E, E = a + max(0, A - a_f) (a, a_f, A = 2-adic valuations of the
slopes of g, f and of the modulus of T). Put v(P) = min(E, v_2(P - 82)), the 2-adic agreement of P with 82.

  P meets C_k  iff  v(P) >= min(E, k + 5).

So N(k) := number of flattened progressions meeting C_k = N_inf + #{P : k + 5 <= v(P) < E}, where N_inf counts the
progressions that pass through 82 2-adically (v(P) = E). `no_shield_at_depth16` gives N(16) = 0, hence N_inf = 0 and

  **N(k) = #{P : v(P) >= k + 5}**: one histogram (the 2-adic distance of each flattened progression from 82) gives
  every depth at once, N is non-increasing in k, and N(k) - N(k+1) is the number of rows with 2^k || h exactly.

Known values: N(16) = 0, N(15) = 1, N(14) = 6, N(13) = 12 (rows new at exact depth: 1, 5, 6).

Two sources of growth as k falls by one: (i) for a fixed pencil the owner class doubles, so tickets with A beyond the
owner depth match twice as often; (ii) new pencils: at depth 14 all seven gates have small 2-power slope (2^8 six
times, 2^6 once), i.e. they pass through 82 2-adically and persist at every depth; gates with larger 2-power slope
join only when their residue agrees with 82 to k + 5 bits. The crude total (about 2.3 * 10^7 flattened progressions
in C_1 against 12 in C_13) forces an average factor of about 3.4 per halving over the whole range, above 2.

## Numbers (Hoped)

| k | predicted #Shield progressions on 2^k divides h (cumulative) | range | new at exact depth k |
|---|---|---|---|
| 12 | 28 | 24 to 41 | 16 |
| 11 | 65 | 48 to 140 | 37 |
| 10 | 150 | 96 to 480 | 85 |

Growth law predicted: geometric in 14 - k with ratio between 2 and 4 per halving (not bounded, not polynomial);
point guess ratio 2.3 at these depths, rising later. A count of rows depends on how overlapping pieces are merged;
the generator's own count (distinct progressions after pruning covered ones) is the one I score.

Marked owner/terminal pairs: known 0 at depth 14, 2 at depth 13 (both with t odd). The same law applies to the
terminal forms (a finite list of progressions, counted by 2-adic distance from 82). Prediction, cumulative:
k = 12: 5 (range 3 to 8); k = 11: 12 (6 to 25); k = 10: 28 (12 to 80). Share of all rows that are marked: about 1/6,
roughly constant. I do not yet have the comp-five terminal forms, so the marked count may stay uncomputed; in that
case the prediction is scored only against others' published depth-12 numbers.

Unpaid share at the original price for a marked row: no derivation; at depth 13 the closed shares are
464881/3^14 = 9.7% and 167179/3^14 = 3.5%, so I expect new marked rows to be mostly unpaid as well (80% to 97%
of parameter residues unpaid each), with no trend in k.

Uniform statement expected: "for every k >= 3, Shield(B_k(t)) implies t on one of the rows with v(P) >= k + 5",
provable for all k at once only as the single statement with k = smallest depth treated; the depth-specific lemmas
are `carry_checked`, `interior_checked`, `no_direct` (each a `decide` against step = 288 * 2^k).

3x+5 control expectation: the row count is a property of the catalogue of forced-step identities, so the transferred
catalogue gives the same counts in world 5; real Q_5 failures should occur on the listed rows at the base rate.
