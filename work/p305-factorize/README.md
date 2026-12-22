# p305-factorize (Pandoro305, part m-9f481d1d5e37)

Does the candidate selection C_k of brief n-a9bd8a5d1a deplete non-reaching landings? Joint label tables on
3x-1, 3x+5, 3x+1 (slow label t_v > M) with |C_k| per k.

- `BLIND.md`: blind paper derivation, frozen before reading other audits or the round-2 hint.
- `tables.py`: stdlib reference (CPython 3.15, no faster version used). One JSON line per (c, k, U).
- `analyze.py`, `mdtable.py`: summaries (v-marginal ratio, per-label ratio, TV to product, chi2, disagreement).
- `run_all.sh` (U=10, k=24..44, 2^20 samples; cut at k=37 for time), `run_rest.sh` (3x-1 k=38..44 step 2 at 2^19,
  3x+5 k=24..44 step 4 at 2^18), `run_controls.sh` (literal U, broken selection, full octaves k=20, 22).
- `out/*.jsonl`: the outputs (exact integer counts). Seeds: 1000k + (c mod 1000) for Python's `random.Random`.

Regenerate: `sh work/p305-factorize/run_all.sh "-1 5" OUT/scaled_a.jsonl` etc. (each call ~20 s to 3 min).
Runtime: about 25 s per 2^20 rows at k=24 and 2-3 min at k=37 on the shared laptop.
