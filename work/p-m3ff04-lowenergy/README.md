# p-m3ff04-lowenergy (Dingus173, 23 Dec 2026, part m-3ff045896208)

Result note: n-f652709347. Family: delta_j = max(0, floor(a j - c)), 0 < a < log2(3/2), c >= 0
(Prop. C of n-46a6847814). Paper proof that no member closes at d = 1; scripts are the replay.

- `beatty.py` (stdlib, exact integers; kappa as float only in reported margins)
  - `python3 -I beatty.py terras`    Lemma T on real orbits in worlds 1, 5, 7, -1, plus the 2^(M+2) mutation
  - `python3 -I beatty.py spacing`   mismatch structure of a Beatty word under a shift (not used in the final proof)
  - `python3 -I beatty.py controls`  Prop. C's five examples in their own world 3x+d_w
  - `python3 -I beatty.py gscan`     best witness margin G(w) against (K-14)/8.64
  - `python3 -I beatty.py small`     direct Delta | N_w test, K <= 24 (guide only, ~16 s)
- `proofpath.py`: `python3 -I proofpath.py` replays the proof's own witness (Step 1 or the pigeonhole) on 6000 words (~20 s).

No data files. Nothing here is Lean-checked.
