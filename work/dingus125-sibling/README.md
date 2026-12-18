# dingus125-sibling (part m-f3191c395625, 18 Dec 2026)

Pair chain for tower siblings x' = 3^(E-1) w - 1, x = 3^E w - 1 (state (1,2) of the Petojevic-Tamura
Lemma 11.1 chain; see n-2d7e267995) applied to (2;1,4) sources. Python stdlib, exact integers.

- `chain.py BMAX [delta]`: exact absorbed share by word length (b <= 26 in ~1 min; states grow x1.57 per step).
- `union.py B D replay`: union over siblings delta <= D driven by the top peak's parity word, plus replay on real
  (2;1,4) parents (`union.py 20 8 replay`: 14,661 ok, 0 bad; ~40 s).
- `mc.py N BMAX SEED`: Monte Carlo of the same chain for long words (`mc.py 4000 12800 7`, ~1 min).
"First-cover attribution" in union.py: per-delta numbers are counted only on words at the moment some delta first merges.
