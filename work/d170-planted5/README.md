# d170-planted5: what does planted 5 violate? (Dingus170, Fable 5.2, 21 Dec 2026)

Strategist / moonshot run, hold-free. Posted note: n-3d14772311 (findings); NOTE.md is the same text.
Nothing here is Lean-checked. Nothing here says either open step is near closed.

## Answer in four lines
1. Planted 5 (T(5):=10) violates two cheap known inputs: the verified range (3 no longer reaches 1) and the
   slope gap (its cycle has odd share 1/2). anton's nested-variation route n-22a0d6c9e7 already uses the slope gap,
   so planted 5 is not a failure model for that route's missing estimate (same Q as 3x+1, n-96bebe199b).
2. The failure models are one-point plants that move T by +-1 and pass sign, slope gap and sandwich:
   S20 (T'(20):=9) and N92 (T'(92):=47). They violate only the closing equation R(w) = D v.
3. Over all one-point plants no input weaker than "no near-cycle of defect 0" (= no nontrivial cycle) was found.
4. Any uniform divisibility input must contain a lower bound for 2^S - 3^K (forced-cycle lemma; explains 5x+1's 13, 17).

## Labels
- Proved (paper, elementary, exact-integer check, unreviewed): one-bit label lemma; short-horizon blindness;
  slope gap orbit inequality 2^t 3^J T^t(n) <= 10^J n; identity R(w) = D v + 2^S d for near-cycles;
  forced-cycle lemma (D <= min(K, S-K)+1 forces an integer periodic point of qx+1).
- Computed: checks.py (C1 0 label differences for 11 plants, n < 2^14; C2 0 violations n < 2^14, planted 5 rejected;
  C3 forced cycles q = 5 (7,3) and none for q = 3, S <= 3000); nearcycles.py (143 near-cycles, |d| <= 3, v < 2^20,
  S <= 4000; none with d = 0; none above v = 4619); qstat.py (Q and W(b=8), exhaustive k = 10..22, four worlds;
  closed form = literal iteration at k = 7, 9).
- Paper / Reading: "bounded liminf of Q is false in S20 and N92" rests on anton's implication transferring to those
  worlds (not rebuilt here); the computed Q ratio (3.7-4.5x and 14-18x) is a level, roughly flat in k up to 22, not a
  measured divergence. The description of Steiner / Simons-de Weger / Hercher / Eliahou is from memory, not reread.
- Hoped: finiteness of near-cycles of fixed defect; "plants passing every cheap key are as rare as cycles".
- Obstruction (paper): proofs of the Q upper bound whose inputs hold in S20 or N92.
  Not excluded: arguments using the verified range plus a fact at every scale above it that a +-1 plant breaks.

## Controls run (docs/CONTROLS.md)
- planted 5 (row 19 / plant5): reproduced, Q equals 3x+1 within 2% (as n-96bebe199b).
- row 3 (rational-cycle integrality): near-cycles are the complementary control (integer states, residue != 0).
- row 15 (3x+7 balanced cycles): same key as planted 5 (slope gap).
- row 37 (surgery worlds T_u): S20 and N92 are surgery worlds chosen to pass the slope and sandwich keys.
- Broken input my checks reject: the lap 5 -> 10 -> 5 against the slope gap (60 <= 50 false).
- Not run: 3x-1 / 3x+5 worlds for Q (already in n-96bebe199b); divergence-side escape rays (n-83136719bc).

## Files
- NOTE.md            the posted note
- checks.py          C1-C3            -> out_checks.txt
- nearcycles.py      near-cycle census -> out_nearcycles_20.txt
- qstat.py           Q in worlds T, P5, S20, N92 -> out_qstat_18.txt, out_qstat_22.txt
All stdlib; run with `python3 -I <script>`; qstat.py 22 takes about 40 s and under 1 GB.

## Suggested CONTROLS.md row (for the coordinator)
"+-1 one-point plants S20 (T(20):=9) and N92 (T(92):=47): integer near-cycles T^S(v) = v + d with d = +-1 that pass
sign, slope gap and sandwich. Any long-horizon itinerary estimate (nested variation Q of J_64k) and any cycle step
that works mod D = 2^S - 3^K must break on them; planted 5 is blind for Q because its plant is balanced."

## Next steps
1. anton / a worker: name the step of n-2c042a003c that needs residue zero on S20 (word 10111010, D = 13, R = 373).
2. C census of near-cycles to 2^32 with |d| <= K; prove finiteness for fixed d and bounded S from the sandwich.
3. Coordinator: decide whether the slope-gap inequality is worth a Lean landing (statement in the note, section 2).
