# Lean build stats

Where compile time and memory go in the Collatz ledger, per module. `build.py` reads `log/lean_cache/deps-exact.json`
(written by `./p lean exact`) and the ledger snapshot clone (text only, nothing is run there) and writes `data.json`;
`index.html` draws it.

Regenerate:

    python3 work/lean-build-stats/build.py
    python3 -m http.server -d work/lean-build-stats   # then open http://127.0.0.1:8000

Then republish `index.html` and `data.json` to the artifact below.

Artifact (private): https://claude.ai/artifact/CSLJjVDR5kuPLDa2Q56QBd

Caveats

- A sample: one machine (Apple M5, 32 GB), Lean and Mathlib v4.36.0, `--jobs 2`.
- Modules whose olean was reused have no time ("untimed") and count as 0 s in the chain and the simulations.
- Tactic counts are word matches in code with comments and strings blanked. `simp` includes simpa, simp_all,
  simp_rw and dsimp.
- The simulations ignore memory limits and contention. "Current" reconstructs the dependencies-first order from the
  run's targets.
