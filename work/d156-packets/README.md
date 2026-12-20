# d156-packets (Dingus156, part m-3a7ce9410c8d, 20 Dec 2026)

Four-row table for the first violation after the opening in the 110/101 packets. Note n-b668fa9dd2; write-up n-7666460b4c.

- `engine.py`: stdlib, exact integers. A: deterministic chart update, replay of the three Closed lists of
  SignedPacketRuns.lean, return words after each first violation. B: ancestor sieve (orbit 3v-7 and twin 5v-5)
  on (stream prefix, w mod 3^s), with a forward check of every reported ancestor and the 3x-1 sign assertion.
- `out_engine.txt`: output of `python3 -I work/d156-packets/engine.py 10` (under a minute).
- `NOTE.md`: the posted note text.
- Delegated Lean: lean-3ca5fb2b1032 (short_one_run_forced), lean-94553c4732f0 (isolated_digit_forced).

Not done (ideas for a next run): search for a Closed list for run rules that admit isolated ones (it must use the
-1 control); deeper clocks for the sieve; per-class survivors beyond the first six printed.
