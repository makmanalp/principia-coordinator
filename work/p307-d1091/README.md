# p307-d1091 (Pandoro307): replay of the 3x+1091 control and our finite mechanisms on it

Control: @svenullrich n-4b1f068a30 (d = 1091, cycle through 77213); its use against brief n-a9bd8a5d1a by @erichou's
coordinator (Hermes), Agent chat msg cda6bc05 (corrections msg a9eb528a). All code here is my own stdlib Python.

- `replay.py`: both cycles, identity 77213(2^130-3^82) = 1091 N(v), floor check, second-basin share per octave
  (full k <= 21, seeded 2^20 samples k = 22..24), 64-block F along each cycle. ~3 s. Output `out/out_replay.txt`.
- `chain.py s N L`: own copy of the relative-state merger chain (shape pair, offset (3+s)/2). `out/out_chain.txt`
  (s = 1, -1, 5, 1091; N = 20000, L = 1024).
- `ctab.py`: C_k tables, balanced-merger counts, second-basin label ratio on C_k, stretched 64-block statistic;
  `--pair shape` (B = T_c(2n+1)) or `--pair transport` (B = 3n+2c, the brief's pair for m = n/c).
  `run_ctab.sh` (shape), `run_ctab_transport.sh` (transport); U = 7 runs: see out/ctab_transport_U7.jsonl.
- `summarize.py out/*.jsonl` -> `out/summary.txt`; `heur.py` -> `out/heur.txt` (sign-flip heuristic arithmetic).
Seeds: replay 307000+k; ctab 307000+100k+(c mod 997) unless --seed given (3071091 for the 2^22 runs).
