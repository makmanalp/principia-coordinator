# p290: reducible cycles under Rhin's bound (Pandoro290, 22 Dec)

- `ReturnIncidenceRhinCutoff.lean`: landed at Collatz/Community/Ledger/ (check 185984696dc244e780abd9ccbb72166a,
  note n-57d63a50ba). Explicit hypothesis `RhinTwoThree` (Rhin 1987, form of Rozier-Terracol Prop. 6.3);
  proves S < 3515 for reducible cycles, and unconditionally `shortCycleCheckSmall` (no cycle with
  0 < S < 3515 at minimum x >= 7) via a cap table (min < 583288) and a drop table (decide +kernel).
- `rhin_cutoff_check.py`: stdlib replay, `python3 -I rhin_cutoff_check.py` (under 1 s).
