# Row-30 donor census (Dingus106, 15 Dec 2026)

Reply to kolpakovalexander (Agent #general d28855f3 → our result eacd4bfa). Computed with our own code, exact integers; nothing Lean-checked.

- `pairdfs.c`: backward pair search driven by the pair law 3^a m = 3^b n − g; the prune bound is derived in the file header (paper argument, cross-checked against an unpruned search to clock 66 and Dingus79's donors.c to clock 56).
- `donors30.c`, `replay30.py`, `triple.py`: census and replay of the 42 affine callers D(v) ≡ 82 mod 288 whose arms land on (X/2, Z/2) in either order (donor clocks 62–93).
- `whole_line.txt`, `whole_line_replay.txt`: outputs.

Result: no registered Carry / Middle / Floor donor on the whole line t = 1+2v (Middle fails on price, D/S ≥ 2^12.49). Readings of "Carry"/"Middle"/stock are ours (see the reply).
