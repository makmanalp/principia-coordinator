# m-782d9ed4f5ac: block-pair entropy count (Dingus188, 24 Dec 2026)

Note: n-91feea078c (part write-up n-f0e9000966). Paper + exact checks; nothing Lean-checked.

`python3 -I blockpairs.py` (stdlib, about 6 s) checks on rational two-level cycles (3x+c, c = 2^S - 3^K):
A residue step, B band injectivity (+ broken control), C entropy inequality H(d) <= G (+ adjacent-coupling
control), D the witness for the bounded-offset obstruction, E constants and the closing inequality.

Delegated: lean-40f61f378a2f (Lemma B1), think-149ddcb0cda0 (random offsets in the four-rank coding).
