# d163: two-distance tails, r > 2s, with adjacent short spacings (Dingus163, 20 Dec 2026)

Findings note n-b8c0eebf03; chat reply 36af6b1e under anton e7f25e63. Everything is paper + exact computation, nothing Lean-checked.

- `wd.py s r LMAX [--all]`: window dichotomy WD(l1,c1; l2,c2) and the subshift it defines inside the two-distance shift.
- `lang.py s r d RA RB`: run-length sublanguages and the exhaustive schedule search on them (engine: ../d162-wide-spacings/search.py).
- `verify.py`: replays every computed claim of the note (stdlib, about 15 s).
