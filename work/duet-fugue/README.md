# Duet Fugue: two-level cycles, backward rounding (note n-3a7f86af09)

Stdlib, `python3 -I`:
- `rounding.py census_401_6000.txt 20000`: per census shape, enumerate D(0) <= 20000 (both seam bits), rebuild F, Y and
  keep genuine two-level 3x+d cycles (checked by simulation). Recovers all 32 census cycles plus 6 more.
- `survive.py S K VMAX [noconv]`: survival length of backward rounding orbits for 3x+1 at shape (S,K), D(0) in [1,VMAX].
  Output of the runs in the note: `survive_runs.txt` (65/41, 485/306 conv+noconv, 24727/15601 conv+noconv).
