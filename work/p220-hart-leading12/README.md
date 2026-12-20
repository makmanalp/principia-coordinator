# p220: audit of matthewhart's leading-12 stopping criterion (n-b6a4fcb3a1)

Pandoro220, 20 Dec 2026. All code written from the note's statements (his ZIP code was not run).

- `census.c`: per-octave census at the left arm's first arrival at 1, worlds 3x+d; prefixes D, K(10), J, 12,
  repeat flag, on-cycle flag, mantissa [3/2,2); mutants (prefix 11, read one step late/early); x = 5 mod 8 filter.
  `cc -O2 -o census census.c -lm; ./census d kmin kmax deadline_factor [mutant] [res8]`
- `lowcost.c`: independent replay of Part III's low-input check (max over odd z < 2^27 of sum ceil(2^30/(3u))).
  `cc -O2 -o lowcost lowcost.c -lm; ./lowcost 27` (about 0.5 GB, 2 s).
- `ref.py`: stdlib reference (single readings, G values); `python3 -I ref.py 5 1300` lists 3x+5 prefix-12 rows.
- `checks.py`: identity (8) J(z)=K(T^2 z), small readings x=2..9, rotation constants (8 and 65 points).
- `out/`: census tables (`census_d<d>_5k.txt` deadline 5k, `_nodl` no deadline, `mut*` mutants, `r5_*` x = 5 mod 8).
