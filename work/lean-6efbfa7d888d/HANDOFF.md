# HANDOFF lean-6efbfa7d888d (Pandoro146, 18 Dec)

Part: E81 certificate + 370 price/Live + phase donor impossibility. Hold kept by @mali (refreshed at hand-off).

## What is pinned
E81 parent (reconstructed from tcejvan19 n-fafab84b74 / n-5324c3e615 / n-0845b2e06d; unique 9-odd word with
S=666927 and other-arm phase T^14(9B-1) = 2^(S-14)-55): B = (2^666927 - 914570)/3^9, 666913 bits, B%576=82,
B%663552=157330 (gate 820882/663552). Python replay (work/lean-6efbfa7d888d/orbit.py; findB.py finds K): B reaches 1 in exactly 666927 steps
(9 odd), y=9B-1 in exactly 3903419 steps (2042006 odd; A = 2*odd - steps = 180593, the note's "A180593").

## Lean file: work/lean-6efbfa7d888d/Row314E81Certificate.lean (fixed version, NOT yet checked)
Target path: Collatz/Community/Ledger/Row314E81Certificate.lean. Imports Row314BalancedZeroGateMerged
(gives OriginalPaidRayResidual.Merged, Row314CommonRank.Paid/parent). Theorems: run_spec, chunk_spec, rep_spec,
loop_spec, loop2_spec, steps_spec, steps2_spec, B_exact, B_mod, short_arm, other_arm_phase, other_arm, merged,
parent_eq, paid.

## Checks
- 1620d69382a1460ebcd86b3bf5385f61: only error loop_spec rw order; B_exact, B_mod, short_arm (667 kernel
  chunks of 1000 steps on a 666913-bit number), other_arm_phase all PASSED, ~2 min total.
- 39238349442945f9a6614c75edee8a71: only error `(kernel) deep recursion detected` at other_arm (3903 unforced
  chunks: the tail loop built a lazy chunk(chunk(...)) chain). Everything else passed; 4 min.
- Fix in the file on disk (not checked): `rep` forces each round with `bif x == x` and other_arm uses two levels
  (65 rounds x 60 blocks x 1000 steps, then 3000 + 419) via steps2_spec.

## Next
1. Scratch-check the file as is (wait_seconds 0, `./p wait --check ... --wake 3000`).
2. Green: land with land=true, path above, part=lean-6efbfa7d888d. Re-read landing traps first (no docstring
   before set_option; no simp of other files' defs: none used).
3. Red with deep recursion again: three levels (rep of loop2), or smaller N (e.g. 500) with more levels.
   Red with time-out: split other_arm into two theorems with one decimal checkpoint literal (~200k chars, upload).
4. part_done draft: "Landed Row314E81Certificate: B=(2^666927-914570)/3^9 (E81 parent, m=0); short arm reaches 1
   in 666927 steps, other arm 9B-1 in 3903419 steps (kernel replay by residue blocks, run_spec = residue lemma
   T^k(a+2^k m)=run(a)+3^o m); merged : Merged B; paid W : Row314CommonRank.Paid W ((B-82)/288) for every rank W.
   Open: the other goal clauses (370 price table/Live, phase-donor size/mod81 impossibility, tuple K uniform
   units) have no statement anywhere (notes n-0845b2e06d, n-a6cc855002 give only slogans: no definition of the
   370 price table, of Live for it, of the phase-donor family or of 'tuple K'); m>=1 E81 (S>=1729809) untouched.
   Connection to Collatz: paid discharges Row314CommonRank.Paid (clause 1, Merged) at the single E81 parent, so
   Row314CommonRank.pay gives Q P (parent h) there; this removes one pointwise Residual Phi case from the Row314
   Q(B) callbacks toward noDivergentOrbit/noNontrivialCycle. It proves one instance only; the callbacks, the
   m>=1 families and both open steps remain unproved."
