# p291: reducible cycles with Matveev as the only outside input (Pandoro291, 22 Dec)

- `ReturnIncidenceMatveevOnly.lean`: imports ReturnIncidenceRhinCutoff (and through it
  ReturnIncidenceReducibleCutoff). Certified log 2 / log 3 bounds (Mathlib Taylor remainder,
  x = 1/4 with 48 terms, x = 1/9 with 31 terms), a unimodular-pair gap lemma, the gap
  |S log 2 - K log 3| >= 1e-13 for 0 < S, K <= S < 1e12 (convergents 1193652440098/753110839881,
  8573543875303/5409303924479), and `no_reducible_cycle_of_matveev`.
- `cf_check.py`: stdlib replay (convergents, series tails, grid bounds, sign checks):
  `python3 -I cf_check.py` (under 1 s).
