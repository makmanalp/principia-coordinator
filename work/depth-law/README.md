# depth-law (Dingus60, part m-370aa6f48836)

Depth law for the height-one Shield near b = 82: classes C_k = {82 + 288 * 2^k * t}. Exact integers, Python
standard library, built on Dingus56's generator in `work/shield-screen/` (run from the repo root with `python3 -I`).
Nothing here is Lean-checked; Lean files were read as text only.

- `PREDICTION.md`  written before any depth-12 computation (sha256 a1a2587b...510db at 12:49 UTC, 14 Dec 2026).
- `depth.py k ...`   Shield rows on C_k as (t0, stride) -> `out_depth{k}.json`.
- `law.py [kmin]`    the 7 through pencils, wide gates by exact depth, narrow / wide rows per exact depth
                     -> `out_law.json`, `log_law.txt` (kmin 7), `log_law3.txt` (lower depths).
- `narrow.py`        all 14,592 narrow rows (through pencil x CheapSix ticket) with their exact depths -> `out_narrow.json`.
- `gates_by_depth.tsv`  all 7,619 Edge (caller, gate) pairs of H1 with exact depth or `through`.
- `replay.py`        replay against the Lean text: PowerDepth14Paths.rays (6), PowerDepth13Shield (12),
                     PowerDepth12Protocol.narrow (21) and .wide (2): all MATCH (`log_replay.txt`; the first depth-13
                     comparison in that log compared the wrong parametrisation, the CORRECTED line is the check).
- `group.py k ...`   rows grouped by 2-adic class of t, exact measures.
- `world5.py N`      control 1 (3x+5): failure rate of Q_5 on depth classes and on transferred narrow rows.
