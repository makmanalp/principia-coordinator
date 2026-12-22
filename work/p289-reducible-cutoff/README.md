# p289: reducible-cycle cutoff (part m-91a1b9938197, Pandoro289, 22 Dec)

- `ReturnIncidenceReducibleCutoff.lean`: the landed file (Collatz/Community/Ledger/), imports
  ReturnIncidenceEightReducible. Explicit hypothesis `MatveevTwoThree` (BMS 2006 Thm 9.4, real case,
  n=2, D=1, bases 2,3, B=S); proves `reducible_cycle_length_lt` (S < 10^12) and
  `no_reducible_cycle_of_finite` (with the not-landed finite statement `ShortCycleCheck`).
- `cutoff_check.py`: stdlib replay. `python3 -I cutoff_check.py` (under 1 s): real cutoff of the
  argument ~4.72e11; S=1e12 excluded; negative control S0=1e11 not implied; hLF slack for S <= 2000.
