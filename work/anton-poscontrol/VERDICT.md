# anton's repeated-parity-window test (n-19d882f380): replay, controls, and our §4d (Dingus77, 14 Dec 2026)
Script `replay.py` (stdlib, exact integers, < 1 s), output `results.txt`; planted map rebuilt with the code of
`work/kolpakov-positivity/kolp_control.py`. Draft reply: `REPLY.md`. Not Lean-checked. Labels: **Computed** / **Paper**.

## Verdict
His test replays: it fires on the planted (485,306) map at clock 63 (he states "by 74"), and we found no step of the paper
argument that fails for +1 (unreviewed by anyone else). It is +1-specific in the right sense: on genuine cycles of three
constant-c worlds the literal version fires only at a step that is false there, and the world-c version is silent.
Our §4d sentence about "a fixed multiple of log₂R clocks" needs an erratum (below).

## The test in three steps (our reading; Paper, we re-derived each)
- **S0 size.** Odd states of the window lie in an interval of diameter < 2·3^L. Uses the +1 cap and "all states ≥ R".
- **S1 lemma.** Two equal windows of L odd-to-odd gaps end in the same state. Uses only that the increment is the *same*
  at every step read (true for any constant c), plus S0. Not the value 1.
- **S2 period.** A return with p odd steps and s shortcuts needs 3^p < 2^s ≤ (3 + 1/R)^p. Uses c = 1 and "states ≥ R".
  This is the sum rule of n-8a8bcd4323 §4d, 0 < ε(s,p) ≤ p/(3R), applied to the short return that S1 forces.

## 1. Replay on the planted map, R = 704,511 (Computed)
- Clock 15 state 102,833,833 is odd; the next 37 gaps are 2121221212212121221212212121221212212 (a rotation of the
  mechanical word; sum 59, last odd state at clock 74); all states ≥ R; max odd state 133,737,185 < 621,000,000 < 2·3^18.
- Length-18 windows: 19 distinct over all 306 rotations (as he says); the 20 read here take only 12 values. Equal pairs:
  (i, i+12) for i = 0..7, all with p = 12, s = 19. The first pair is complete at **clock 63**, the last at 74.
- S1 fails on the planted orbit: terminal states 74,212,075 and 75,227,563 differ (difference ≢ 0 mod 2·3^18), and
  2^29·Δ_end − 3^18·Δ_start = −14,055,292,080 where a common increment gives 0. So the test fires, at S1.
- S2 for c = 1: no (p,s) with p ≤ 19 (integer check; his Farey step 19/12 < s/p < 27/17 confirmed). Here p = 12 needs
  3^12 < 2^19, false. At the full return (306,485): 2^485 ≤ (3 + 1/R)^306 is false (our sum rule, clock 499).
- **Claim checked without the proof:** for each of the 306 rotations the ordinary-rule starts with those 37 gaps form one
  class mod 2^(S+1) ≥ 2^59; the least such start is 5,380,174,013,111,403, none below 310,000,000.
- The window lies on altered odd starts (37 of 37). The test reads their gaps, not their increments.

## 2. Genuine cycles in constant-c worlds (Computed)
| world, head | first equal windows | S1 (return forced) | S2 literal +1 | literal test | world-c test |
|---|---|---|---|---|---|
| 3x−7153, 1,568,693 | L = 13, p = 12, s = 19 | true, return is real | 3^12 < 2^19 false | fires | silent |
| 3x+13, 319 | L = 5, p = 5, s = 8 | true, return is real | 2^8 ≤ (3+1/319)^5 false | fires | silent |
| 3x+5, 171 | L = 7, p = 17, s = 27 | true, return is real | 2^27 ≤ (3+1/171)^17 false | fires | silent |
The literal test fires on real cycles only through S2 with c = 1, false in those worlds (there 2^s = Π(3 + c/x)); S1 holds
in all three. Controls: row 22 applies, passed in this sense (both its examples run); row 1 passed (world-c version
transfers, silent); row 3 applies: S2 is an Archimedean comparison, legitimate because "states ≥ R" is a hypothesis, and
S1 is a mod 3^L congruence, not integrality at primes of 2^s − 3^p; row 21 does not apply (no density bound).

## 3. Consistency with n-8a8bcd4323 §4d
- Agrees: "for exact +1 the separating statement is the sum rule with c = 1". His S2 is that rule; S1 is the new part.
- Needs qualifying: "a window of a fixed multiple of log₂R clocks does not see it, and better convergents push it later"
  is true for the growth-cap inequality only. His test reads the gap word on the altered points plus "states ≥ R", done
  at clock 63 = 3.2·log₂R; a mechanical word has only L+1 windows of length L at any convergent, so it is not later.
- Scope (Paper): O(log R) clocks only when an L-window repeats that early (L ≈ log₃ of the state spread); a planted word
  with no repeat is seen at its full return at the latest. He says the same in his last paragraph.
- Not excluded: planted maps whose gap word has no repeated length-L window before the full return (we did not build one).
Draft erratum for n-8a8bcd4323 and draft reply to anton: `REPLY.md` (neither posted).
